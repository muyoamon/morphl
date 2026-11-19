# Incremental lowering: a cache of what an unchanged module lowered to

Status: design. Steps 1, 2, 3a and 3b are done, the record holds what 3b found, emitted text is cached per module (3c, first piece), and a record reads back into the tables it describes (3c, second piece) (step 2: PERF.md, 2026-11-17, −3.4% on an edited build). Measurements are from 2026-11-17, on the committed
compiler (`1f483cd`), `mplc build morphl-lsp` in a warm copy of the repository.

## Why

A build with nothing edited is skipped (BUILD.md B7, `target_key`): 0.065s. A build with
anything edited pays the whole pipeline for the whole closure:

| edited build, medians of five | time |
|---|---|
| a comment in `lsp/morphl_lsp.mpl` (the entry) | 2.55s |
| a comment in `stage1/types.mpl` (imported by most modules) | 2.71s |
| a stub entry importing the same ten modules, `main` answering `""` | 2.32s |

The stub is the point: **~90% of an edited language-server build is lowering and
emitting the modules nobody touched.** The server's own module costs ~0.2s on top. A
comment-only edit compiles no object at all — every output's C comes out identical — so
the time is the pipeline, not `cc`.

The profile is flat (no symbol above 2% self): lowering ~52%, emit ~20%, inference
~10%, parse ~7%, verify ~5%, computing the target's key 3%. Inference is already cached
per module (§9's interface cache); nothing else is. Lowering also parses each module a
**second** time (`load_module` reads and parses the file the pipeline's `parse` already
parsed): 3.6% of the build.

## What makes it possible

**32 of the 40 outputs are byte-identical between the two programs** above — every
compiler module, the prelude included. That is `test-stable`'s property (CLAUDE.md:
"a module's emitted C is a function of its own source") holding at scale: function and
struct names are content-derived, linkage is local (`IR.fn.pub`), and nothing in a
module's own text depends on who imports it.

The eight that differ are the entry and seven `std` modules, and the difference is
always **code another module asked for, placed in the module that wrote its source**:

- **Template instances.** §4.9 places a specialisation where the template is written,
  so `std/core.c`, `std/seq.c`, `std/vec.c`, `std/map.c` and `std/json.c` gain the
  instances the server requests.
- **Members of a block literal's module, lowered on first projection.** A props-bearing
  block's prop functions are lowered only when projected (`lower_proj`), so
  `std/io`'s `b168_17` functions and `std/str`'s `b357_18_m5` exist only in the
  server's build.
- **Short-call wrappers** (`<module>_<callee>_dflt`, §3.4) are built in the callee's
  definition context, hence its file. Not seen in this pair; the same shape.

So a module's output is the union of a part that is a function of its own closure and
a part the program requested. A cache needs the two apart.

## Design

### Step 1: requested code gets an output of its own (done)

Every function whose *naming* module (`nmod`) is not the module whose own lowering made it —
an instance, a lazily lowered block member, a wrapper — is emitted in one per-program
output (`req.c`) instead of the file that wrote its source. Names do not change: they are
content-derived already, so a function is spelled the same whichever output holds it.
Afterwards every module output is a function of its closure, and `req.c` is the only
output that depends on the program.

Cost: `req.c` is recompiled whenever the requested set changes — most edits that add or
remove a use of a template — where today the template's own file is. Placement is not
semantics; `test-split`'s declared file lists change.

Check: the stub/server pair differs in exactly the entry and `req.c`.

Done as `mpl_req.c` (`req_file`; lowering refuses a module of that name). The rule is
lowering's `placed`, applied as a function enters the table (`add_lifted`, `put_lifted`): a
function stays in the file its source is in only while that file's own module is being
loaded (`st.loading`, set by `load_items`; "" for the entry), and a thunk always stays,
since its module's initialiser assigns it. A wrapper built at the end of the file is made
outside every module's load, so it is always requested code. Measured: the stub and the
server now share 39 of 41 outputs, against 32 of 40 — the two that differ are the entry
and `mpl_req.c`. Seven `test-split` programs have one.

### Step 2: no second parse (done)

`load_module` takes the items inference parsed (`st.srcs`, handed over by `check`)
instead of reading and parsing the file again. Worth ~3.6% alone. It also matters for step 3: a
cache hit should parse nothing, and lowering being the only place that re-reads source
would make that hard to see.

### Step 3: a lowered interface per module

On a hit, lowering does not lower the module. It **binds** what later lowering reads of
it, from a record written when it was lowered, and emit takes the module's output text
from the object cache. Key: the module's closure hash (`closure_hash`, which already
follows every `$import`) and the compiler's checksum, with the resolver and verify flag
as `target_key` has them.

What the record must hold is exactly what lowering and emit read of a module from
*outside* it. The inventory below is from `lstate` and emit's whole-program passes; step 3
starts by making it exhaustive, with an assertion build that lowers every module **and**
loads its record, and compares what each answers:

| read from outside | where | in the record |
|---|---|---|
| a member's kind, global, lowered type | `done` (`find_mdone`), `lower_proj` | name, kind, type (tyio), a function stub's key |
| the module record's type and slots | `mod_value`, `mrec` | its type; slots rebuilt from the stubs |
| a function's name, linkage, signature | emit's `key_at`, prototypes | `mod`, `nmod`, `rank`, `pub`, type, `thunk` |
| a thunk that is an alias | `collect_aliases`, `res_fn` | the alias's target (global, prim, extern) |
| a function that reports a pending call | `reporter_ids`, `passes_up` (§6a) | the flag |
| a constructor | `st.ctors`, `has_rg` | its `ctor_ent`, region type |
| a member's defaults for a short call | `fdefs` (`short_callee`) | none: parameters' AST from the parse, environment rebuilt |
| a template, a prop's source | `tmpls`, `opaqs`, `penv` | none: from the parse, bound as `fresh_mod_at` binds them |
| the specialisations the module built | `specs` (§4.9 memo) | their memo keys, so a later request is a hit and not a rebuild |
| its initialiser | `init:<module>`, `mpl_init_<mod>` | nothing: named by module, in its text |
| inference's facts at its sites | `ualloc`, `o:`, `c:` keys | nothing: only its own lowering read them |

**Indices are the hard part.** A global's index and a type's index are positions in
whole-program tables, so nothing in a record may hold one. Types are written as types
(tyio) and interned on load; a function is a stub added to the table on load — signature,
names, flags, no body — and its index is whatever it gets. Emit skips a stub's definition,
`verify` skips its body, and `self_tail` / `drop_records` leave it alone.

**The specialisation memo is shared across modules**, which is why step 1 comes first:
a module's own record lists the memo keys it requested, and loading it re-requests them,
so the instances are lowered again (into `req.c`) at the types the record names. That
keeps `req.c` correct without caching it, and keeps two modules asking for one
specialisation sharing it, as §4.9 needs.

#### 3a: the checking build (done)

`zig build test-lcheck` (`stage1/lcheck.mpl`; `lstate.lcheck`, `L.lc_leave`). With the flag
set, `load_items` renders each module's record as text once the module is loaded: its record
type, then each member's kind, lowered type, module and template (by path and key, never an
id), and for a global its function's name, `mod`, `nmod`, rank, `pub`, `thunk`, signature,
alias target and whether it is a constructor. Types go through `tyio` at the end. The driver
renders the record again from the finished program, decodes both, and compares them line by
line and type by type. It also prints what loading each module added to every
whole-program table, less what the modules it loaded added.

Over the language server and every fixture that imports something, **the record is the same
when loaded and when finished**, except for one pass:

- **`drop_records` decides across the whole program.** It empties a record thunk that nothing
  reads, so the result types of 54 `$import` members in the server change after load (counted
  apart). Four of the reads that keep a record come from **another output**: `compiler`'s
  `$decl IR $import "ir"` reads `ir.T` and `ir.P`, and `compiler.T` and `ir.T` read
  `types.P`. So in a program that imports `ir` without `compiler`, `ir.c` and `types.c`
  differ — a dependence on the importer that step 1's stub/server pair could not show,
  because both import `compiler`. `module_value.mpl` has two. **Fixed per module since**: a
  member's record is a root of `drop_records` (`pub_cands`), so it is never emptied, and
  `test-lcheck` checks none is (", emptied by drop_records: 0,"). Emitting a program that
  imports `ir` and one that imports `ir` and `compiler` now gives the same `ir.c` and
  `types.c` (before, three outputs differed). The cost: the server's C 7,891,394 → 8,449,461
  bytes (+7.1%), its emit 3.78s → 3.89s (medians of five), the compiler's own 7.33 → 7.96 MB.
  Keeping the records also took `compiler`'s `dedup_go` past an 8 MB stack: its recursion
  was inside `$decl` blocks, a frame per guarded block; it is tail calls now.

What loading adds, per table, for the server's modules (from `lcheck`'s output): types,
lifted functions, modules (the file, its specialisations, its block literals), `opaqs`,
`fdefs` (one per function: §3.4's definition contexts), `mranks`, `specs`, `tmpls`, and in
some modules `wraps`, `ctors`, `recvs`/`recvfns`, `effs`, `ldefs`, `fnmemo`, `aprov`,
`newptrs`. Every one of these is a table a hit has to rebuild or show it does not need. The
check covers what a record holds; 3b covers what is read from outside it.

#### 3b: what one load reads of another's (done)

The same build logs every hit of a table finder (`L.lc_hit`: `find_tmpl`, `find_tmpl_iid`,
`find_spec`, `find_ctor`, `find_fdef`, `find_wrap`, `find_fnm`, `find_ldef`, `prop_by_id`, and
`find_rcv` on both receiver lists) as the table, the entry's position from the list's oldest
end, and the load reading it, and every rank `next_rank` draws. An entry's **writer** is the
innermost load whose table lengths at its start and end bracket the position, the entry file
if none does. That is sound here because no rollback crosses a finished load: no module is
loaded twice over the server and the fixtures, and `put_snap` restores the module table with
every other, so a rollback that discarded a finished load's entries would have loaded it again.
A counter's writer is the load that drew its first rank. Module entries are not logged: every
`M.f` reads one, the log ran out of memory at 8 GB with them, and a hit rebuilds them whole.

Reads of an entry another load wrote, over the language server and the 75 fixtures that
import something (reads; distinct writer → reader pairs):

| table | server | fixtures | what is read | what a hit needs |
|---|---|---|---|---|
| `tmpls` | 351; 27 | 35; 19 | a template's record, written again by its first *user* (`ct_generics` on first use, the busy/done marks): `compiler`'s load rewrites `P.list`'s and every later module reads that | nothing: derived from the parse, so the next user recomputes it |
| `opaqs` | 405; 6 | 41; 6 | a prop's identity → its module (`note_opaqs`), read by `prop_by_id` for a parameter's prop: `std/str`'s by `fmt`, `json` and the entry | rebuilt with the module entry, from its props — **the 3a record does not do it yet** |
| `recvfns` | 110; 3 | 13; 2 | which lifted members capture their receiver (`find_rcv` by function index), so a projection is a closure over the target | **a per-function flag the record must hold** |
| `specs` | 52; 17 | 2; 2 | §4.9's memo: an instance an earlier load built, reused | its memo keys, re-requested, as step 3 says |
| `recvs` | 25; 6 | 7; 4 | a module's receiver binding, by module id | **in the record** |
| `wraps` | 24; 8 | 2; 2 | a short-call wrapper another load built (`parser`'s by `infer`, `lower`, `emit`, …) | nothing: requested code, rebuilt into `mpl_req` |
| `ctors` | 20; 4 | 8; 4 | a constructor's record by global index: its `drop`, types and region, for a call from outside | **the whole `ctor_ent`, where the 3a record has only the flag** |
| `fdefs` | 0 | 1; 1 | a member's definition context, for a wrapper built at the end of the file (`defaults_util`) | nothing: from the parse, environment rebuilt |
| ranks | 84; 21 | 3; 3 | counters of naming modules (a specialisation's, a block literal's) other loads drew from | nothing: none of those ranks names a function outside `mpl_req` |
| `fnmemo`, `ldefs` | 0 | 0 | | |

So the record grows by three facts: a member's constructor record, the receiver binding and
which members capture it, and the opaque identities a module's props registered (or the code
to register them again on load). The rank finding is a check in `test-lcheck`: of the ranks
another load drew from a counter, none names a non-member function outside `mpl_req`
(", ranks drawn across loads outside mpl_req: 0"). Drawn over every rank instead of only the
crossing ones, the same check matches 228 functions, so it can fire. It holds by step 1's rule:
a function made outside its file's own load is requested code.

**The record holds the three since** (`lc_ctor`, `lc_recvfn`, `lc_modfacts`): a `c` line
after a constructor's member with its whole `ctor_ent` (six types, `drop` and `fn` by key),
a `q` line after a member that captures its receiver, and per module an `R` line for its
receiver binding and an `o` line per prop identity registered against it. Writing them
showed the larger gap: **a load makes many modules besides its file's** — every
specialisation and every block literal with props — and the 3a record covered the file's
alone. The server's 21 loads make 692 modules, 671 of them inside a load (`lower` 168,
`types` 105, `ir` 89), and an importer reaches them through the memo and through `opaqs`.
Each now gets a record of its own (`sub`, `lc_subs`: the module ids the load made, less those
its nested loads made), and the comparison matches members by name, with every type as its
index in the finished table, because a member lowered later shifts every type position
after it. Over the server and the fixtures **nothing differs**; the server's records hold
835 `o` lines, 43 `R` lines and 2 `c` lines. What changes after a load is only members
lowered on first projection by another load (73 in the server, 8 across the fixtures),
which are requested code; no identity is registered and no record type settles after its
load. In the server every member that captures its receiver is one of those 73, so its `q`
lines are in the fixtures' records only.

Some reads run inwards, from a load nested inside the writer's, of what the writer did
before importing it: two constructor records `fmt`'s load wrote before its `$import
"std/str"` are read by `str`, and `compiler`'s rewrite of `P.list`'s template record by
`prelude`. A module's block members are lowered when first projected, which can be inside
another module's load, so what such a load writes is not all its own module's: on a hit of
the writer, the reader lowers it itself. That is requested code, which step 1 put in
`mpl_req`, and no record has to hold it.

#### 3c, first piece: emitted text cached per module (done)

Emit takes an unchanged module's outputs from a cache instead of emitting them again
(`C.emit_with`, `E.ehit`); lowering still runs in full. It rests on the property steps 1 and 2
made true: a module's outputs are a function of its closure. Rechecked on the stub/server pair
before building it, on the current compiler: 41 of 43 outputs byte-identical, the two that
differ `main.c` and `mpl_req.c`. A module's key (`mk_go` in `drive.mpl`) hashes its path and
text and its imports' keys, under the compiler's checksum, the entry's directory and the
resolver, which name modules. Its outputs (`<mod>.c` and its parts) are kept, declarations
in front, as `.morphl/obj/<key>.e`, named on the target's `.used` record and pruned with the
objects. A module whose emission raised a diagnostic or a note is not kept (`dirty`), since a
hit would drop what it said; a target with passes does not use the cache, since its keys know
nothing of what a pass does.

**The premise did not hold, and the cache found it.** `mplc test` builds every std test
through one cache, and `std/core_test` failed to link: `std/test`'s output, cached from a test
with an indirect tail call, drove §6a's trampoline after its indirect calls, and `core_test`'s
`main.c` defined no trampoline. An indirect call drove only in a program that had an indirect
tail call somewhere (`any_reports`), so the text of every module with an indirect call depended
on the program. Emitted for each std test with the old compiler, `str.c` and `vec.c` differ
between tests. Step 1's stub/server pair could not show it: both programs have one. Now every
indirect call drives and every program defines the block, a library's entry output too; the
compiler has no indirect call, so its own C gains only those definitions.

Measured where it was predicted (emit's per-module bodies and declarations were 9.3% of
emitting the server, PERF.md's profile method): an edited server build, a comment in the
entry, medians of five interleaved, **3.05s → 2.68s (−12%)**, compiling the same objects.
`zig build test-ecache` (`tools/ecache_check.sh`, ~2 min, part of `test`) is step 4's check
for this piece, in two halves. The premise: every std test, the server, a stub and every
fixture that imports something are emitted, and each module's output is one text in every
program that has it (22 outputs shared across 89 programs; with the old compiler it names
`str.c` and `vec.c`). The cache: a server built through outputs another program cached, and
again after `std/str.mpl` gains a member, links from the same objects as one built with nothing
cached. With one comment byte of one cached entry changed it fails. **The premise check had not been passing.** In the run that went with this piece, emitting one program segfaulted, and the script did not stop on that, so that program was never compared. Run properly, it named `vec.c`: the shared prototypes, statics and module-initialiser declarations were cut in function-index order, which is load order, so `std/vec`'s output declared `std/list`'s static before its own prototypes under `map_test` and after them under `vec_test`. Each depends only on the layouts cut before it, so emit now sorts each of those phases by key (`sort_new`), and every output is one text across the 89 programs.

#### 3c, second piece: a record read back (done)

`L.lc_load` fills a module entry's tables from its record: a `done` entry per member lowered,
each `global` a function **stub** (its signature, names, rank, linkage and thunk flag; no body
but an alias's, which is what `collect_aliases` reads), the constructor records, both receiver
lists, the prop identities, and the module's value built again where the load built it
(`mod_value`). The entry itself is the caller's, since a hit registers it from the parse as
`load_items` does. `test-lcheck` reads every record of the program back into a module of its
own in the finished program, in the order they were written, renders it again, and requires
the same text ("read back differently: 0"). What a record names outside itself — a function by
key, a module by path, a template by key — must be something an earlier record holds (`lcx`),
so a reference no record can satisfy is reported, not resolved against the finished program.
Dropping the reader's handling of any line kind, or flipping a stub's `pub`, makes it fail.

Reading back is what found the records were not closed, and three line kinds came of it:

- **A load's modules name each other in both directions.** A specialisation's instance module
  names the block literal its `nil` is, made after it inside the same load. A hit registers
  all of a load's modules before reading any (`lc_reg`).
- **`F`**: a constructor's `drop` (and shim) is named by its record and is no member, so no
  `m` line made a stub for it. Each is written before the `c` line, with the `m` line's
  function fields.
- **`t` and `i`**: a member's value can be a template that is no member of its own — an
  `$overload` of templates (`std/core`'s `equal` and `less`), an inline `$template`, an
  `$override` of a template (`override2_util`'s `mid`). These are registered while a member's
  body is lowered, which a hit does not do. A `t` line holds an overload's candidates by key;
  an `i` line holds a key ending in where the form is written, and the reader finds that form
  in the member's source and registers it as lowering did, in the environment the member's
  body sees (`lc_tsrc`); inference's identity must come out the same. An overload's template
  had no key at all (`#5` in the record); it is keyed where it is written now, `<mod>_v<l>_<c>`.

What this does not show is that a record holds **everything** lowering the rest of the program
reads of a module — only that what it holds survives the trip. Two things are known to be
missing for a hit, both outside lowering's tables: the code a load requested of other modules
(short-call wrappers, specialisations, deferred prop thunks, placed in `mpl_req`), which a hit
must request again in the same order so its ranks come out the same; and a function's §6a
reporter flag, which `reporter_ids` reads off bodies a stub does not have. An `i` line's
environment is not rendered, so a wrong one would pass here. Step 4 is the check for all of
that. Nothing writes records in `mplc build` yet: rendering one costs a load, and nothing reads
it.

### Step 4: verification

`zig build test-lcache`: every fixture, the `test-split` programs and the language server
are built twice — uncached, then with every module but the entry loaded from records —
and **every output must be byte-identical**. That is the only check that counts here: a
record missing a fact is a miscompile `verify` cannot see, of the same family as the
interned-index caches PERF.md records failing. The assertion build of step 3 stays as a
debugging mode.

## What it should buy

A leaf edit pays the entry's pipeline, the records' loading and `req.c`: from the stub
measurement, ~0.2s plus loading, against 2.55s. That was optimistic. A hit still parses
every module and reads its interface (parse is ~7% of an edited build, inference ~10%), and
computes the target's key. Removing the modules' lowering (~1.3s) and their emit (~0.45s)
and adding loading (~0.15s, PERF.md 2026-11-18) gives **~1.0s**; ~1.4s with lowering
cached alone. An edit to `types.mpl` invalidates every
module importing it and gains little. An edit to `lower.mpl` re-lowers `lower`,
`compiler`, `drive` and the entry and loads the rest.

Measured again with emitted text cached (PERF.md, 2026-11-19): an edited server build is
2.68s, of which lowering the modules is 43–56% (~1.1–1.4s) and the rest no more than ~0.5s
apiece (inference, emit's setup, verify). A lowering cache would take it to ~1.3–1.6s.

## Risks

- A fact left out of the record. Step 3's assertion build and step 4 are there for this.
- `lower.mpl`'s shape: two earlier attempts to restructure where module records are built
  blew up lowering `lower.mpl` itself, unexplained (CLAUDE.md, "Building the record only
  where the value is used"). A hit path in `load_module` is that region.
- Lowering is super-additive (CLAUDE.md): the stub measurement suggests the entry's own
  share is small, but loading many types into the table may cost interning time a lowered
  module would also have spent. Measured (PERF.md, 2026-11-18): interning every type of the
  server's program into a fresh table takes ~0.07s, and the signatures of the modules'
  functions ~0.05s, against ~1.3s of lowering them. Lowering the specialisations that
  modules request of each other again (312 functions in `mpl_req`) is at most ~0.1s. That
  makes the estimate an edited server build of ~1.4s, from 2.55s, before caching emitted text.
