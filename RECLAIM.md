# Reclaiming the compiler's garbage

A self-emit (`mplc stage1/mplc.mpl`) peaks at **668 MB** at its very end, and about 80% of that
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
     parse of `stage1/`, `std/`, `lsp/`, the fixtures and `tests/std` finds none reached
     twice. **A new syntax generator must not place one node twice**; `free_node` would free
     its boxes twice.
   - `mplc build`'s `check_rec` keeps its lowering state for the records and frees nothing.

   A counted handle was considered for shared structures and is sound as a library under
   §7.6 unchanged: a constructed block's deferral belongs to its place, and a copy read out
   of it runs none (`stage1/fixtures/ctor_copy.mpl`). Neither structure here needed one.
3. The next ownership frees, by the leak tables (PERF.md, "The leak, by kind and by phase"):
   inference leaves ~226 MB and lowering ~228 MB at a self-emit's end, mostly list cells and
   persistent tries' path copies. Each wants the rule its structure states, found and checked
   as step 2's were (a scan that no box is reached twice, ASan, byte-identical output).

Dropped: an atomic text allocation in the runtime (it changed every program's C for the
collector's benefit alone) and making the collected build the default.

What stays open: the language server's children (`--check`, `--index`) are the compiler too,
and an ownership free in the shared code (inference, the parser) is theirs as well.
