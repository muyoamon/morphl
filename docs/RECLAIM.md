# Reclaiming the compiler's garbage

A self-emit (`mplc src/mplc.mpl`) peaks at **668 MB** at its very end, and about 80% of that
is garbage nothing frees. This is the design for giving it back. It started as an arena per
phase whose survivors are copied out; the measurements below say a non-moving collection does
what the arena was for without what makes copying hard. What is proposed is neither: the
compiler frees what it owns, by rules its structures state, and the collector is kept only as
a stopgap tool and as the yardstick for how much there is to free.

Nothing here changes the language. §7.6 is unchanged for every program: storage nothing
`$free`s is never freed.

## What the problem is (measured, PERF.md 2026-11-30)

Boehm-instrumented runs of the committed seed, each object tagged with its allocation site,
the caller of `cons`/the string makers, and the phase that made it; output byte-identical to
the real compiler's. MiB at the allocator's rounded sizes.

- **The peak is the end.** Every phase allocates on top of everything earlier phases left, so
  a byte leaked by inference is still part of the peak when emit finishes.
- **The leak is ~524 MB**: inference leaves 226, lowering 228, emit 68. By kind: list cells
  234, persistent tries' path copies 147, runtime strings 71, other records 41, type nodes 21,
  the AST 9. The top 30 sites are ~350 MB; list cells have a long tail.
- **At emit's entry, 719 MB has been allocated and not freed, and 156 MB of it is reachable
  at all** — from the stack, any global, or emit's arguments. **563 MB is already
  unreachable**: nothing will ever read it, and nothing knows to free it.
- **Emit can reach 89 MB** of the 156: its arguments (`emit_program (st, program)`) and the
  globals of the modules it imports (`emit`, `types`, `ir`, `prelude`, `parser`, `lexer`).
  The other 67 MB is held but unreadable by emit: the AST (30 MB, held only by `mplc`'s stack
  frames) and inference's index tries (28 MB, `infer`'s global `ixtab`).

So dropping what is held at the boundary is worth ~60 MB at most. The 563 MB needs something
that can tell reachable from unreachable.

## Constraints any scheme has to meet

1. `bootstrap/mplc.c` still compiles with plain `cc` and nothing else (BOOTSTRAP: stage 2 is
   "cc, in seconds"), and the compiler still emits byte-identical C.
2. The emitted runtime is every program's, so nothing in it may change what a program does.
3. ASan/UBSan self-emits stay clean, and the instrumented-C method of measuring keeps working.
4. A correctness failure must be impossible, not unlikely: freeing something still read is a
   silent miscompile in the worst case. Keeping too much is only a weaker saving.

## Option 1: an arena per phase, survivors copied out (the original idea)

Inference and lowering allocate from an arena; at each boundary, what the next phase reads is
deep-copied to fresh memory and the arena is released whole. It reaches all 563 MB plus the
held 67, leaving roughly the 89 MB emit reads. Why it is not first:

- **There are no exact roots.** Callers' C frames hold pointers into the arena (`mplc`'s
  locals hold the parse result and the checked program); a copy must update every one of them,
  and the C stack cannot be updated. Copying needs every root to go through a known path.
- **Interior pointers are everywhere.** A `Str` is a pointer and a length and `slice` shares
  bytes, so most strings point into the middle of another; `at` answers a reference into an
  array; region fields (`rgat:`) are addresses inside a block. A copy has to map each interior
  pointer to its object and offset.
- **Sharing must survive.** Environments share tails, types are shared from many places and
  compared by `cid`, tries share subtrees across versions; a copy needs a forwarding table over
  every object it moves, i.e. a copying collector.
- **Every type needs a copier.** Emit knows every layout and could generate them, but that is
  a new emitted subsystem across the whole type table, for the compiler's benefit alone.
- **The survivor set is not "what emit reads", it is "what anything reads later"**, which
  includes `types.mpl`'s class tables, written in place and indexed by `cid`.

Each of these is solvable; together they are a copying collector with precise roots, which is
the most expensive way to get the saving.

## Option 2: mark at the boundary, sweep the rest (non-moving)

At a phase boundary, mark everything reachable — conservatively, from the stack, the registers
and the statics — and free everything else. Nothing moves, so interior pointers, slices,
sharing and `cid`s need nothing; a false pointer only keeps an object alive. This is Option 1's
saving minus the held 67 MB, which explicit frees can still take (the AST after checking,
`ixtab` after inference).

**Measured with Boehm** as the allocator, collection disabled except at the three boundaries
(`lower_ok`, `verify` and `emit_program` entries), `-O2 -ftrivial-auto-var-init=zero`, output
byte-identical:

| | peak | time |
|---|---|---|
| `malloc`, today | 668 MB | 3.9–4.3s |
| collect at the 3 boundaries | **456 MB (−32%)** | 4.5s |

The peak moves to the end of lowering, which then holds everything lowering leaked: a boundary
only helps the phase after it.

## Option 3: collect throughout

The same collector left to run when it likes. Measured the same way:

| Boehm free-space divisor | peak | time |
|---|---|---|
| 1 (collects least) | 439 MB (−34%) | 4.4s |
| 2 | 353 MB (−47%) | 4.9s |
| 3 (default) | **304 MB (−55%)** | 4.9–5.4s |

Two things matter to it:
- **`-ftrivial-auto-var-init=zero`.** A `nil` list node's unused union bytes are copied from
  uninitialised stack temporaries, and some hold stale pointers, which a conservative scan
  follows; without the flag the default setting peaks at 373 MB, not 304, and the boundary
  setting at 501 MB, not 456. It needs gcc 12+ or clang 16+.
- **Strings hold no pointers**, so allocating them atomically (`GC_malloc_atomic`) would spare
  the scan and any false retention through text bytes. The shim cannot tell a string from
  a record; the runtime can.

## Proposal

**Free by ownership; the collector is a stopgap, not a feature.** A collector answers "what is
reachable", which the compiler's structures can answer more cheaply and exactly for themselves:
each one says who made a node (a trie's generation, a list's own cells, a tree's one parent),
and freeing by that rule is what step 2 did. The language's contract is §7.6's: storage
nothing `$free`s is never freed, and `$defer` runs where it is written. A build that collects
behind the program's back is a different contract, and making it the compiler's default would
make the compiler the one program that does not live by its own rules. So:

- **The collected `mplc` is a tool, not a build option** (`tools/gc_mplc.sh`, `tools/gc_shim.h`):
  for a run that does not fit in memory otherwise, until the frees make it pointless. It is
  not built by `zig build`, nothing tests against it, and the runtime changes nothing for it.
- **The measurements above stay as the yardstick.** 304 MB is roughly what a self-emit
  actually needs; the gap between that and the default build is what ownership frees have
  left to take.

How the shim works and why it is sound for this program, checked against the seed: it maps
`malloc`/`realloc`/`calloc`/`free` to Boehm's `GC_MALLOC`/`GC_REALLOC`/`GC_FREE`, runs
`GC_INIT` from a constructor, and the seed is compiled with `-ftrivial-auto-var-init=zero
-lgc`. Every `free` in the runtime is of the runtime's own allocation; `$free` and `raw_free`
stay explicit frees; an address held as an `Int` is the address's value, which a conservative
scan finds; the compiler has no `$extern` and runs one thread. A runtime helper that kept an
address where the collector does not look would break it silently — one more reason it is a
tool and not the build.

Steps, each its own commit:
1. The collected build. **Done, then demoted** (2026-11-30): it reproduced the seed byte for
   byte, with and without `-g`, and every fixture's and the language server's C; a self-emit
   peaked at 304 MB against 668 MB, in 5.3s against 4.3s. It was `zig build stage2 -Dgc=true`
   and is now `tools/gc_mplc.sh`, outside the build.
2. Explicit frees for what is held but dead: the AST once `check` has answered, `ixtab`'s
   tries once inference ends.
   **Done** (2026-11-30): a self-emit peaks at 622 MB against 668 (669 → 647 for the index,
   → 622 for the syntax). Each is freed by an ownership rule the structure states, not by
   asking what is reachable:
   - **The index** (`I.ix_release`, at the end of every `infer_file_*`): a record owns the
     trie nodes of its own generation (`g`), every box they hold, and a leaf's first `n` list
     cells (`n` is new: the rest are the older leaf's it was copied from). Only records from
     the typing's first id on go; `root_env`'s, made before any typing, are every later
     typing's. A bucket's records from that id on are its list's head, since ids only grow.
   - **The syntax** (`Pa.free_srcs` in `check_ok` for the modules inference parsed,
     `Pa.free_items` in `mplc` for the entry file's): sound because nothing lowering hands on
     holds a node — `types`, `ir` and `emit` name none — and because **the AST is a tree**.
     It was not: `$derive` over a union placed each member's pattern in several arms by
     value, sharing its boxes (`tests/std/derive_test.mpl`, five boxes reached 6–7 times).
     `g_case` copies its pattern now (`Pa.copy_node`). A scan of every box reached from each
     parse of `src/`, `std/`, `lsp/`, the fixtures and `tests/std` finds none reached
     twice. **A new syntax generator must not place one node twice**; `free_node` would free
     its boxes twice.
   - `mplc build`'s `check_rec` keeps its lowering state for the records and frees nothing.

   A counted handle was considered for shared structures and is sound as a library under
   §7.6 unchanged: a constructed block's deferral belongs to its place, and a copy read out
   of it runs none (`tests/fixtures/ctor_copy.mpl`). Neither structure here needed one.
3. **Lists that carry their allocator** (designed 2026-11-30, below). List cells are 234 MB of
   the 524 MB leak, and no allocator written in a phase can reach them: `cons`'s `$alloc` is
   written in the prelude, so it is the root's wherever it is called (§7.6). Emit's leak, traced
   by allocating code (PERF.md, "What emit leaves, by scope"), is the same finding at small
   scale: of 59 MB, 14 MB is prelude list cells and 29 MB `$primitives` text; emit's own
   `$alloc`s are 14.

Dropped: an atomic text allocation in the runtime (it changed every program's C for the
collector's benefit alone) and making the collected build the default.

What stays open: the language server's children (`--check`, `--index`) are the compiler too,
and an ownership free in the shared code (inference, the parser) is theirs as well.

## Lists that carry their allocator (design)

**The idea.** §7.6 resolves `allocator` where `$alloc` is *written*. So a list template
written after `$decl allocator scratch` draws every cell from `scratch`, whoever conses, and
a list template written before it draws from the root. The allocator belongs to the
*container's definition*, and which allocator a list uses is a matter of which template its
`$specialize` names. Nothing in the language changes, and every piece already compiles.

**What is added to the prelude.**

- `scratch`: a bump arena in 64 KB chunks taken from the root. `alloc` rounds up to 16 bytes
  and opens a new chunk when the current one is full. `free` does nothing. A `mark ()`
  answers the current position, and `release (m)` gives back every chunk opened since `m`,
  with `raw_free`. Marks nest, so lifetimes that nest (a phase, a module inside it, a
  function inside that) are each one mark. The arena's own state is top-level cells,
  allocated before `$decl allocator scratch` and so from the root.
- `slist`: `list`'s template, written after that `$decl`. Its `rev_free` and `free` give
  nothing back, since `release` does.
- **A prop that keeps the two apart**: every cons cell carries `$prop heap "root"` or
  `$prop heap "scratch"`. §5.1 makes a block with an extra prop a subtype, so a prop on the
  scratch side alone would let a scratch list pass where a root list is expected. The same
  prop with different values makes the two types unrelated. Props have no layout, so the
  prop costs nothing at run time, but it is in the type, so every list struct's
  content-derived name changes once.

**What makes it safe, and what does not.**

- *The checker* refuses a scratch list wherever a root list is expected. The probe below
  passed one to `ints.length` and got `argument 1 is mu.<{…heap=s"scratch"…}>, expected
  mu.<{…heap=s"root"…}>`. A root structure such as a type node, an interface or the IR
  cannot hold a scratch list by accident. Moving one family to `slist` makes the checker
  list every place it crosses into something long-lived, and each crossing either copies
  (`P.keep`, a scratch list rebuilt from the root) or keeps that family on `list`.
- *Releasing* is the author's responsibility, as §7.6 says of every allocator. What a
  release can strand is a scratch-typed value reachable from something that outlives the
  mark: a global, or a result handed across the boundary. Both are visible in their types,
  so the audit is over the types of globals and boundary results, not over code paths.
- *ASan* sees a read after `release`, since the chunks are freed rather than reused: the
  probe's read after `reset` is a `heap-use-after-free`. The full suite's ASan steps and a
  regeneration's round 1 under ASan are the dynamic check, as for step 2.

**Not only lists.** Any `$alloc` written after `$decl allocator P.scratch` is scratch:
inference's `ix_*` nodes, lowering's `mx`/`dx`/`pt`/`mp` path copies (60 MB), emit's `dt_*`
(11 MB). The persistent tries are the 147 MB class, and a trie whose versions all die at
one mark can be scratch without the generation bookkeeping step 2 needed for the index.

**Where marks go.** Only measurement and the checker can say what is safe, but the obvious
first candidates are:

- inference's environment and working lists, marked at `infer_ok`'s start and released
  before lowering;
- lowering's per-function state;
- emit's per-output chunk lists and name tries.

`root_env`, the type language, `types.mpl`'s class tables, interfaces, the IR and the lowering
records (`mplc build`'s `check_rec`) stay on the root.

**The probe** (not committed) is the prelude's `list` and `slist`
templates, an arena and `reset`, all in one file. It conses 100,000 scratch cells, resets
and conses again, and is clean under ASan and UBSan. The mixing and use-after-reset cases
above are the same file, edited.

**Steps**, each its own commit and regeneration:

1. **The prelude only.** Add `scratch`, `slist`, `P.keep` and the `heap` prop on `list`,
   with nothing using them. Every list struct is renamed, and nothing else in the emitted
   C may change. Add a fixture for mark/release nesting and an ASan fixture for a read
   after release.
   **Done** (2026-11-30): `P.scratch` (`alloc`, `free`, `mark`, `release`) over 64 KB
   chunks, `$decl allocator scratch` at the prelude's end, and `P.slist` after it, whose
   `keep` copies a list's cells to the root (`slist.root`). A mark seals its chunk, so
   everything after it is in chunks `release` frees rather than reuses, which is what lets
   ASan see a read after release. The seed differs from the old one's only in names, in
   the prelude's new members and in the prelude's module record, which each importer
   builds and which grew from 25 members to 41 (+36 KB of C). A self-emit now peaks at
   630 MB against 622, and the old compiler peaks at 630 MB on the new source too, so the
   8 MB is the larger input, not the change in the compiler.
   `tests/fixtures/scratch_list.mpl` (2400000) nests marks, keeps a list past its mark
   and makes 1.8 million cells under the 20 MB cap, where it runs out of memory if
   `release` gives nothing back. The read after release is not a fixture: an ASan
   failure is not an answer `test-asan` can check. It was shown by the probe instead.
2. **One family in inference.** Move the environment entries (`infer.bind`, 24 MB) and the
   lists they use to `slist`, mark at `infer_ok`'s start and release at its end. Resolve
   each crossing the checker reports. Measure the peak, and check the output is
   byte-identical, ASan is clean and the full suite passes.
   **Done** (2026-11-30): `I.env` is a `P.slist`. Each `infer_file_*` marks on entry and
   releases on exit, after `ix_release`. Nothing outside a typing holds an environment:
   the templates, function literals and module records that do are the typing's `cx`.
   `root_env` is made at start-up, before any mark, so it is every typing's. The checker
   reported two crossings, both lowering's root block (`L.prims_from (I.root_env, …)`) in
   `check_ok` and `lower_rec`, which wants a root list. `I.root_list` is `root_env` kept
   once at start-up, and `half.mpl`, `lcheck.mpl` and the `lower`, `emit` and `tyio` test suites
   take it too. A self-emit peaks at
   **603–604 MB against 632** (−28 MB, −4.4%), in 4.45–4.59s against 4.46–4.84s. Round 1
   ran clean under ASan and agreed with the fixed point. Every fixture's, the language
   server's and `tests/std`'s C, and the self-emit with `-g`, are the old compiler's.
3. **Widen by measurement**: inference's remaining families and tries, then lowering's and
   emit's scopes, each change measured.
   **Inference's other lists** (2026-12-01): the 15 families only a typing holds
   (`tmpl_list`, `memo_list`, `skey_list`, `st_pairs`, `mod_list`, `fwd_list`, `fnlit_list`,
   `dfr_list`, `gp_list`, `def_list`, `res_list`, `fframes`, `pesc_list`, `hint_list`,
   `owns`) are `slist`s; the checker reported no crossing. The index's two families stay
   on the root (`ixtab` outlives a typing, and `ix_release` frees them), as does `strs`,
   which inference hands out. A self-emit peaks at **598 MB against 604** (−6 MB), time
   level: these lists hold little.
   - **What it found is a cost of the template itself.** Moved as first written, the
     same change peaked at 619 MB: the new source cost the old compiler 22 MB more to
     compile. `slist` held `$prop root $specialize list T` for `keep`, so each new
     instance instantiated a root list too. Without it the same source costs 1 MB more.
     `keep` is gone; a copy is written where it is needed (`I.root_list`'s `keep_env`).
   - **Measure from the repository with a relative path.** The same compiler on the
     same source peaked at 603 MB from `src/mplc.mpl` and 630 MB from a long absolute
     path, since site keys hold the file's name.
   - **Most of inference's 126 MB of list cells is not here.** It is the type language's
     rebuilt lists (`remap_tys`, `shty_tys`, `with_goal`, `props_insert`), key strings'
     `strs` and the AST's. Types live in `types.mpl`'s class tables for the run, so their
     lists are the root's, even though a rebuilt list that is never interned is garbage.
   **Lowering's type tries** (2026-12-01): written in place and rolled back by number.
   Lowering's tries keep old versions for §5.5's snapshots, not for a scope, and 97% of
   lowering runs under one (PERF.md, "Lowering's garbage"), so a scratch mark cannot reach
   them. The type index (`tytrie`) and the table by index (`tyix`) only gain entries, each
   numbered the next type index, and `put_snap` restores `ntypes`; so a rollback takes out
   of each touched bucket the entries numbered from the snapshot's `ntypes` on
   (`drop_tys`, `drop_ixs`, `IR.trie_drop`), and `add_ty` inserts in place (`IR.trie_put`,
   `IR.ix_own`). No undo log was needed: the entries carry their own number. A self-emit
   peaks at **569 MB against 598** (−29 MB of the trie's 31), with equal instructions
   (17.11 billion against 17.13). The first cut walked the whole of both tries at each of
   the 1,970 restores, which put `trie_items` at the top of the profile; a restore now
   visits only the buckets of the entries it drops.
   **`modix`** (2026-12-01): written in place, updates logged. Its entries are *updated*
   (`save_mod` replaces a module's entry), so numbering alone cannot roll it back. A
   branch's children are cells and a write replaces the leaf for its id; an update logs
   the entry it replaced on `st.mxlog` (`mods_list`), and `put_snap` writes back the
   updates logged since its snapshot, newest first (`mx_undo`), then clears the ids
   registered since, which `nmods` says (`mx_clear`). A self-emit peaks at **557 MB
   against 569** (−12 MB), cycles equal.
   - **The log reuses `mods_list` on purpose.** A list type of its own (`{id, leaf}`)
     saved more at run time (17 MB) but cost 12 MB of compiling, as `slist.keep` did: a
     new list specialisation over a large type costs a self-emit about that much, since
     the compiler compiles itself. Logging the old entry costs a copy of it per update.
   **Module entries** (2026-12-01): written in place, numbered. A member lowered
   (`note_prop`, 16,943 a self-emit, 40.7 MB) rebuilt the whole entry, nine boxes, copied
   `dix`'s path and logged the old entry on `modix`; 80% of them were to a module
   registered before the innermost live snapshot. Now an entry's `done`, `dix` and `rec`
   are its own cells, shared by every copy of it: a member is one `done` cell and one
   `dix` bucket written in place, numbered from `lstate.ndone` (`mdone.seq`, `md_seq`), and
   the module's id logged on `st.mdlog` (`IR.ints`, no new list type). A rollback visits
   the modules logged since its snapshot and takes back the entries numbered from its
   `ndone` (`md_undo`, `dx_drop`), and a record set since (`recseq`). An entry is never
   replaced now, so `save_mod` and `modix`'s update log are gone. A self-emit peaks at
   **520 MB against 557** (−37 MB), with 0.8% fewer instructions; the new source costs the
   old compiler nothing more to compile.
   **The lifted-function table** (2026-12-01): an array written in place, writes logged.
   `st.lifted` was a list, newest first, and filling an index `reserve_lifted` handed out
   copied the list down to it: a member's index is reserved before its body is lowered and
   the body lifts functions of its own (`replace_at`, 6.3 MB, PERF.md "Lowering's list
   cells"). Now it is an array of `IR.fn` indexed from `fnbase`, doubled as it fills with the
   old one freed (`lf_push`, `lf_grow`), and `lfull` says which entries hold a function
   rather than the placeholder. A fill logs the index and, when it replaces a function, the
   old one (`lf_set`, `lfks`/`lfold`, both existing list types); `put_snap` truncates
   `nlifted` and puts back what was logged since its snapshot (`lf_undo`). A self-emit
   peaks at **516 MB against 520** (−4 MB; the old compiler on the new source, 521).
   **The slot types** (2026-12-01): a stack in one array. Each `fresh_slot` consed onto
   `st.sltys`, and every nested `$func` literal reversed the enclosing function's list to
   set it aside and reversed it back after (`take_slots`, `restore_slots`), 7.2 MB of a
   self-emit's garbage. Now every function's slot types are in `slarr`, the current one's
   `nslots` from `slbase` on; setting a function aside is moving `slbase` past it
   (`slots_push`, answering its count) and putting it back is moving it down. Only a
   finished function's list is built (`take_slots`), since `IR.fn` keeps it. A self-emit
   peaks at **512 MB against 516**, with 0.25% fewer instructions.
   **Printing's de-duplication** (2026-12-01): a set written in place. A self-emit peaks as
   it prints, and `print_text` built a `dtrie` of the block keys seen by path copies and kept
   every piece in a list (7.5 MB at the peak, PERF.md "Emit's share of the peak"). The set is
   an array of buckets of key slices, freed after, and pieces are printed as they are found.
   A self-emit peaks at **507 MB against 512**.
   **Emit's name tables** (2026-12-01): bucket arrays from the start. The declaration map,
   the `$extern` symbols and the runtime's names were tries built by path copies and
   flattened once complete (10.4 MB of emit's garbage); each is built by one walk and read
   after, so it is the flat array of 1,021 buckets written in place (`nm_add`). A self-emit
   peaks at **500 MB against 507**.
   **Emit's function index** (2026-12-01): an array by index. `em_fnix` was a ten-level
   trie over `index mod 1021`, filled once per program by path copies (4.7 MB); keyed by
   `0..n-1`, it is an array of entries, the previous program's freed. A self-emit peaks at
   **494 MB against 500**, 2 MB of it the `fents` list specialisation no longer compiled.
   **Emit's type tables** (2026-12-01): arrays. By index an array of types, by content
   1,021 buckets in an array, each filled once per program. A self-emit peaks at **493 MB
   against 494**, with 0.8% fewer instructions.
   **A module's dependency graph** (2026-12-01): its members' free names found once
   (`fnms`), where `mod_sccs` asked twice, and the graph freed once its components are found
   (`sg_free`). A self-emit peaks at **488 MB against 493**.
   **Lowering from the arena** (2026-12-01): `lower.mpl`'s `$alloc`s and its own list
   families. Every `$alloc` written in `lower.mpl` is the arena's (`$decl allocator
   P.scratch` after its imports), and so are 28 list families, now `P.slist`; `strs` and
   the lowering records' lists stay on the root. `compiler.lower_ok` marks before making
   the state and releases once the program is lowered: nothing lowering hands on holds
   its storage, since the program is built by `ir.mpl`'s, `types.mpl`'s and the parser's
   constructors, all the root's. `lower_rec` marks nothing, because `mplc build` keeps
   its state for the records. A self-emit peaks at **459 MB against 488**.
   **Inference's name sets** (2026-12-01): written in place. `check_unique`, `prebind_props`
   and the capture check's sets used the index trie at generation -1, copying a ten-node path
   per insert and keeping every copy (~45 MB, PERF.md's census). Each set is now a generation
   of its own from a range record ids never reach (`set_put`), so inserts write in place, and
   the walk that made it frees it (`set_free`). A self-emit peaks at **406 MB against 460**.
   **Three small owned frees** (2026-12-01): a big module's part bodies once the part is cut
   (`part_step`), module names memoised per path and resolver (`Pa.mod_name`), and the
   parser's reversed group and block lists turned round with `rev_free`. A self-emit peaks at
   **391 MB against 409**.
   **Key strings** (2026-12-01): matched in place (`Pa.site_is`, `Pa.pos_is`) where they were
   built only to be compared, made in one allocation where they are kept (`Pa.site_key`,
   `Pa.pos_key`), and a diagnostic's prefix made only where it is said. A self-emit peaks at
   **362 MB against 391**.
   **Subtyping's assumptions** (2026-12-01): a stack in one array, a context its `{base, n}`,
   where a list consed one cell per goal in tail position. A self-emit peaks at **354 MB
   against 361**.
   **Sorting without copying** (2026-12-01): the type language's insertion sorts insert into a
   descending list and turn it round once, since their input is nearly always in order, and
   `canon_set` rebuilds its member list only when a member absorbs one. A self-emit peaks at
   **345 MB against 354**. Hash-consing type nodes by class was measured and rejected
   (PERF.md): ~16 MB at most, and a class leaves out a function's `frame` and a prop's `ty`.
   **A member's first pass seeded** (2026-12-02): `lower_prop_func` registers a module
   member at inference's type for it (`I.mod_types`, `seed_ty`) before lowering its body, so
   a recursive member reading itself is settled and its pass kept, where it was rolled back
   and lowered again. Not a free: garbage that is never made. Retries 1,711 → 149. A
   self-emit peaks at **322 MB against 345**, with 14% fewer cycles.
   **A self-naming value member in progress** (2026-12-02): `proto_ty`'s first pass, which
   is rolled back anyway, is on `lpstack`, so the `same` group beneath it no longer retries
   on reading its placeholder (31 nested retries). A self-emit peaks at **284 MB against
   322**.
   **An early solve solves only what is new** (2026-12-02): `solve_early` re-solved every
   answer a block had for as many rounds as it had answers, a type node per cell. Inference's
   own high water **242 MB against 264**; the peak, now the run's end, stays 284 MB.
   **A block of literal props is typed from its syntax** (2026-12-02): a pattern's
   `{$prop tag "cons"}` went through `infer_block` whole. Inference's high water **225 MB**, the
   run's end 226 MB in use against 236, the peak **275 MB against 283**.
   **A projected block keeps only the field read** (2026-12-02): `{ … }.ret` built a field per
   `$decl` and the block's type twice to read `ret`. Inference's high water **222 MB**, the peak
   **271 MB against 274**.
   **A `$fwd`'s completion rebuilds no field list** (2026-12-02): the completing `$decl`'s type
   goes on the `$fwd`'s scratch list, read when the fields are rebuilt at the block's end.
   Inference's high water **220 MB**, the peak **2 MB lower**.
   **Capture checks give their name lists back** (2026-12-02): `func_close` and its siblings
   free the mentioned, bound and parameter names they built once read. Inference's high water
   **216 MB**, the peak **4 MB lower**.
   **A pattern's tag type is built once per tag** (2026-12-02): `{$prop tag "…"}`'s type kept
   by its text (`tagc`), a trie never released. Inference's high water **214 MB**, the peak
   **3 MB lower**.
   **A block's typing state is given back at its end** (2026-12-02): `bst`'s six cells and its
   field list in building order. Inference's high water **211 MB**, the peak **3 MB lower**.
   **Emit's argument lists, literals and forward-declaration test** (2026-12-03): `emit_call`
   frees its argument temporaries' list, a string literal is one list joined and freed, and
   `own_fwd` compares in place. Emit's garbage **16.5 MB against 23.1**, 8.8 MB less in use at
   its end. The peak stays 268 MB: emit grows into the 59 MB lowering leaves free.
   **A type's class keeps its first node** (2026-12-03): 86% of inference's type constructions
   rebuilt a class, 99.9% of those exactly; the five main constructors answer the stored node
   (`hn_arr`, `id_eq`) and allocate nothing. In use at the end **183.1 MB against 204.2**, the
   peak **242 MB against 262**. (The 59 MB above is free heap inference's releases leave, not
   lowering's.)
   **A construction answering a stored node gives back its caller's lists** (2026-12-03):
   `raw_block_o`, `raw_union_o` and `t_func_o` free the lists `t_union`, `remap` and `canon`
   built for them; `t_union`'s argument is freed after it copies. Inference's garbage
   **18.8 MB against 55.6**, in use at the end **144.9 MB against 183.0**, the peak **203 MB
   against 242**.
   **Lowering's parameter lists, table copies and replaced trie leaves** (2026-12-03): `fn_ty`'s
   lists through `T.t_func_own`, `t_block`'s sorted props, the lifted table's arrays
   (`L.lf_free`), the function table's intermediate copies, `trie_put`'s old leaves and
   `find_groups`' arrays. Lowering's garbage **13.6 MB against 20.2**, in use at the end
   **135.3 MB against 145.3**, the peak **194 MB against 203**.
   **The class tables' buckets** (2026-12-03): nine 16,381-bucket arrays held each entry's
   key or types inline, 16.6 MB resident from the start and nearly all empty buckets. The
   wide field is boxed, and `ckey` holds its lists inline. RSS at the start **12 MB against
   23**, the peak **182 MB against 194**.
   **`mplc`'s stdout assembles each output as it prints it** (2026-12-03): emit held every
   output with its declarations in front, 14.9 MB for 9.2 MB of printed C. `C.emit_lazy`
   hands back the bodies and `print_text` gives each its declarations, prints it and gives
   it back. The peak **172 MB against 182**; lowering's high water (168 MB) sets it now.
   **Lowering's member and environment indexes are bucket arrays** (2026-12-03): two
   persistent ten-level tries, `mix_of`'s and `with_index`'s, were 13 MB of path copies in the
   36 MB scratch arena. Root arrays now, given back when lowering ends (`tab_release`).
   Lowering's high water **160 MB against 168**, the peak **165 MB against 172**.
   **Emit's chunk lists and function names** (2026-12-04): the reversed, keyed and sorted
   copies of the chunk list at emit's end are given back, and `fn_name` makes each name once
   (`em_fnm`). In use at the end **122.2 MB against 127.3**; the peak stays 165 MB.

