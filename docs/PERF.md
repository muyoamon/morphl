# Performance log

Measurements are expensive here — the whole-compiler run is twenty to thirty
minutes and several of the figures below cost that each. Record them rather than
re-derive them. Every row says which tree it was taken on, because a number
without that provenance is not comparable to anything.

`CLAUDE.md` carries the *conclusions*; this file carries the numbers and how to
reproduce them.

## How to take a measurement

```
# always under the cap; never raise it, never run detached
(ulimit -v 3000000; MORPHL_STATS=1 ./zig-out/bin/morphlc --run src/emit_c.mpl src/<f>.mpl >/dev/null)
```

| variable | what it adds |
|---|---|
| `MORPHL_STATS=1` | allocation profile: totals, buckets by construct, per-function bytes, most-allocated block literals |
| `MORPHL_CALLS=1` | rank the per-function table by **calls** instead of bytes |
| `MORPHL_INCLUSIVE=<fn>` | bytes allocated between one function's entry and return, outermost activations only |
| `MORPHL_TRACE_READS=1` | one line per `read_file`, which counts module loads |
| `MORPHL_PROGRESS=<MB>` | **heartbeat**: one stderr line every `<MB>` allocated, and a `stopped:` line saying where a capped run died |

`perf record -g --call-graph=dwarf -F 199` on a ReleaseFast build for time.

## Watching a run instead of autopsying it

A final profile says where the bytes went. It cannot say where the run *was*,
which is the only question a capped run leaves — and for a long time the answer
to "how far did it get before it OOMed" was "nobody knows". `MORPHL_PROGRESS`
is that answer. It prints one line per `<MB>` allocated:

```
[progress]      64 MB  t=     7.1s (+  3.2s)  calls=     22054626  depth=  14  in ir.mpl:cons
[progress]      80 MB  t=    12.2s (+  5.1s)  calls=     35042159  depth=  83  in lower.mpl:blk_acc
[progress]     128 MB  t=    24.8s (+  6.4s)  calls=     70682031  depth=  46  in ir.mpl:cons
stopped: out of memory after 25.1s, 0.13 GB and 71529062 calls, 64 frames deep, in `free_names` (lower.mpl)
```

Three things make it worth the two lines it cost:

- **The `+` column is the time answer.** A stretch that takes 6.4s to allocate
  16 MB is doing a great deal of computation per byte; one that takes 1.6s is
  not. Slow phases are a gap in the column rather than something to infer.
- **The file, not just the function, names the phase.** The innermost frame is
  very often `cons` and says nothing; `lower.mpl:blk_acc` versus
  `types.mpl:with_goal` versus `emit.mpl:emit_args` says which half of §9.1 the
  run is in. It is `Func.file`, which `makeFunc` takes from `current_file` when
  the closure is built — so for an ordinary function it is where it was written,
  and for a `$prop` of a **specialised template** it is the specialisation site,
  since §4.9 re-evaluates the body there. Hence `lower.mpl:cons` rather than
  `prelude.mpl:cons`, which is the more useful reading: it names whose data
  structure is being built.
- **`stopped:` is recorded at the failing allocation, not at the report.** By
  the time the profile prints, the stack has unwound and `current` is back at
  the top level. The snapshot is taken in the allocator, on the first refusal —
  everything after it is unwinding.

It costs one compare per allocation when off, and nothing measurable when on
(the `half` run below took 3548s against 3595s without it). To force a quick
test of the OOM path, *lower* the cap rather than finding a bigger input:
`(ulimit -v 200000; MORPHL_PROGRESS=16 … lower_dump.mpl src/front.mpl)` dies
in 25 seconds.

**One trap, found the hard way: `Io.File.stderr().writer()` is positional.** It
`pwrite`s from an offset of zero, while the heartbeat appends to fd 2 with a raw
`write` — it has to, since it runs inside the allocator callback where the `Io`
instance is out of reach. So the final profile wrote back over the start of the
file and ate the first **29 of 44** heartbeats, leaving a timeline that began at
1920 MB and looked like the feature had only started working late. `main.zig`
now uses `writerStreaming` for stderr, which shares the file offset so the two
interleave in the order written. Anything else that writes to a fd this program
also writes to must do the same.

## Why the type table grows: §5.5 placeholders are interned and never removed

Dumping the interned table and grouping the renderings says it outright. A
`v<N>` is a §5.5 placeholder; `fresh_var` mints a new id per derivation and
`T.same` compares ids, so `&^v26` and `&^v41` are different types that can never
share an entry:

| table | types | contain `v<N>` | share | duplicates modulo the id | share |
|---|---|---|---|---|---|
| `ir` | 439 | 128 | 29.2% | 76 | 17.3% |
| **`front`** | 1,382 | **722** | **52.2%** | **652** | **47.2%** |
| `lower` | 1,253 | 330 | 26.3% | 213 | 17.0% |

Over half of the front end's table holds a placeholder, and **47% of the whole
table is exact duplicates of each other differing only in an id** — thirty-five
separate entries for `&^v?`, seventeen copies of one cons cell, seventeen of one
list type.

Nothing removes them. `intern` is unconditional, and `take_snap`/`put_snap` roll
back the lifted functions, modules, specialisations and templates around a
discarded first pass but **not the table** — so every discarded derivation
leaves its placeholder types interned permanently. The count therefore tracks
the *number of derivations*, not the program.

That is also why closures are superadditive. By set arithmetic on the dumps:

```
front 1382 + lower 1253, shared 461  ->  UNION = 2174
half actually interned 6062          ->  3888 types exist in NEITHER alone (64%)
```

### The obvious fix does not work, and the reason is worth keeping

Canonicalising every placeholder-bearing type to one entry in `intern` (with
`canon_ty` answering for itself, since such a type has no representative). The
`ty_placeholder` stand-in was itself a `var`, so `has_var` stayed true of it and
`emit_structs`/`c_type` kept their existing skip-and-refuse behaviour.

The table shrank exactly as predicted — **`ir` 439 -> 341 (-22%), `lower`
1,253 -> 1,019 (-19%)** — and `lower.mpl` gained **three check errors**:

```
no field 'inner' common to every member of this union (§5.1)   x2
no field 'kind'  common to every member of this union (§5.1)   x1
```

Those come from `lower_proj`'s union case, which means a `$match` **narrowing
failed**: the scrutinee stayed a union where it should have narrowed to a `ref`.
So something reads a placeholder type *back from its index* and depends on its
structure — `fn_ty` reconstructing a function type from its param and result
indices is the most likely path, though which site was not established.

**The interned entry for a placeholder type is load-bearing even though the type
never reaches a layout.** Reverted.

The design that should work is a **side table**: keep placeholder types interned
exactly as today, so `ty_at`, `fn_ty` and `canon_ty` read back precisely what
they do now, but hold them apart from the main table that `find_ty` scans and
`emit_structs` walks. That halves the scan — which is where the 31% of calls
goes — without changing a single answer.

## `mplc` — and what stage 2 is worth in practice

§8's `at`, `alen`, `array` and `args` had no C backend, so no driver could be
emitted at all. With them in, `src/mplc.mpl` is a real command-line compiler.

**It was built without stage 0 in the loop**, which is the point. The existing
stage 2 was compiled from the *old* backend and cannot emit `args` — but it
compiles the *current* source, so it can build an array-capable successor,
provided what it emits does not itself use `args`. `selfc.mpl` reads `./target`,
so it does not:

| | | |
|---|---|---|
| `stage2c` emits `selfc.mpl` | 163s | -> `stage2b`, 712,200 bytes, has the array backend |
| `stage2b` emits `mplc.mpl` | 163s | -> **`mplc`**, 712,160 bytes |

Six minutes. The same two steps through stage 0 would have been three hours.

What it is worth on real inputs:

| input | `mplc` | stage 0 | output |
|---|---|---|---|
| `src/lexer.mpl` | **<1s** | — | 3,370 lines, md5 `4eb88bb4…` — **identical** |
| `src/types.mpl` | **1s** | **15s** | 9,387 lines — **identical** |
| `src/selfc.mpl` | 162s | ~5400s | 64,551 lines, and the C builds a working compiler |

The last row is the strongest check in the set. `mplc` emitting the compiler's
own driver differs from what the *old* backend emitted for the same source by
**12 diff lines in 64,551** — and all twelve are the intended change, the five
runtime lines for `mpl_argc`/`mpl_argv` and the three for the new `main`.
Nothing else moved.

**The 15x on `types.mpl` against 33x on `selfc.mpl` is worth noting.** The small
input pays stage 0's fixed ~11ms startup and `mplc`'s own process start against a
much smaller body of work, so the ratio compresses. Large workloads show the real
figure; small ones understate it.

## Stage 3 reached: the compiler is a fixed point

BOOTSTRAP's last gate is *"Stage 2 and stage 3 output identical byte-for-byte."*

| step | | |
|---|---|---|
| stage 0 emits `selfc.mpl` | 5390s, **1.15 GB** | 63,906 lines |
| `cc -O2` | | 708,016-byte binary = **stage 2** |
| **stage 2** emits `selfc.mpl` | **164s** | 63,906 lines |
| `cc -O2` | | 708,016-byte binary = **stage 3** |
| **stage 3** emits `selfc.mpl` | **178s** | 63,906 lines |

```
ba8e65e7b6ae1e0a2e350ecd3c30c0ef  selfc.c      (stage 0, interpreted)
ba8e65e7b6ae1e0a2e350ecd3c30c0ef  s2_self.c    (stage 2)
ba8e65e7b6ae1e0a2e350ecd3c30c0ef  s3_self.c    (stage 3)
```

All three agree, not just the two the gate asks for — so stage 2 also reproduces
the interpreter exactly on a 63,906-line output. The two binaries are identical
once compiled from the same *filename* (md5 `5794b478…` both ways); the earlier
difference was gcc embedding the source path. And stage 3 independently
reproduces the `lexer.mpl` reference from earlier, md5 `1ccce388…`, 3,365 lines.

**The correction worth recording: stage 3 is `cc(stage2(selfc.mpl))`, not
`cc(stage2(compiler.mpl))`.** The first attempt linked the library and got
`undefined reference to 'main'` — which is exactly what the "no top-level `$decl`
named `main`" diagnostic has been saying on every whole-compiler emit, correctly
dismissed as "not an error for a library" while simultaneously being handed to
the linker. `compiler.mpl` is §9's pipeline *as values*; the thing that is a
program is the driver, and the driver is what stage 2 *is*.

Cost of the trip, for scale: stage 0 needs **5390s** for this emit and stage 2
needs **164s** — **33x**. The 90-minute measurement cycle that shaped this entire
file is now three minutes.

## Where the compiled compiler's memory actually goes

The emitted runtime calls `mpl_alloc(sizeof(mpl_tN))` at every `$new`/`$alloc`,
so **the allocation size names the type**. Instrumenting `mpl_alloc` with a
size histogram and dumping it from `mpl_panic` — five minutes of work on the
generated C — said it outright. 20.78M allocations, 3.62 GB before the bound:

| size | calls | MB | share | what it is |
|---|---|---|---|---|
| **136** | **14,565,500** | 1,889.1 | **51.0%** | `IR.fns.node` — element `IR.fn`, 8 fields, three list nodes inline |
| **>=512** | **3,344,453** | 1,636.4 | **44.2%** | `mods_list.node` — element `mod_ent`, 7 fields, three list nodes inline |
| 64 | 983,375 | 60.0 | 1.6% | |
| 120 | 229,995 | 26.3 | 0.7% | |

Two types out of 644 are **95% of everything**, and each has exactly two
allocation sites, both reached through prelude's `cons`. Field-for-field the C
structs match `IR.fn` and `mod_ent`, which is how they were identified.

Note the shape of the difference from stage 0: compiled makes **fewer**
allocations (20.8M against 46.7M) and each is far **fatter**. Inlining trades
count for width.

### The two fixes

- **`put_lifted` was 1.5L² cells.** It turned `st.lifted` around, replaced one
  entry, and turned it back — three full rebuilds of the function table per
  lifted function, the same defect as `append_ty` and `put_mod` and the one
  left unfixed. `st.lifted` is newest first and `reserve_lifted` hands out the
  index immediately before, so the entry is at **position 0**: copy the prefix,
  share the tail, and the common case costs nothing.
- **`mod_ent`'s four list fields are boxed.** §7.2 inlines a block's fields and
  §7.5 sizes a union to its widest member, so a field holding a list embeds the
  whole node, and a node is `element + 16`. Inline, `done`/`env`/`penv` are 120
  bytes each and the entry is 496; behind `$alloc` they are 8 and it is 72 —
  **5.8x smaller**. Stage 0 never showed this because it boxes anyway: a `Value`
  is 16 bytes and anything wider goes behind a pointer, so its cons cell is 64
  bytes whatever it holds.

Both are behaviour-neutral, checked three ways: 150/150 and 100/100, all 42
fixture `cc` steps cached, and the emitted C for `ir.mpl` **byte-identical**
(11,445 lines) before and after. And both help stage 0 as well —
`lower_dump.mpl` over `lower.mpl`:

| | before | after |
|---|---|---|
| allocated | 0.23 GB | **0.19 GB** |
| time | 433s | **372s** |
| calls | 1,056,123,458 | **883,647,116** |

**The generalisable part: a stage-1 memory question is answered on the compiled
side, not the interpreted one.** Stage 0's own profile cannot separate list
specialisations — they all share prelude's single `cons` literal, so its
histogram lumps 41M cons cells into one `{head tail}` row. The compiled C
separates them by *size*, because inlining makes each specialisation a distinct
struct. The instrument that found this does not exist on the stage-0 side and
could not.

## Stage 3 is blocked, and the blocker is §7.5's layout meeting BOOTSTRAP §3

The reusable stage-2 compiler exists: `src/selfc.mpl` reads its target from
the file `./target`, so one binary emits C for any input without `args` (which
has no backend). Stage 0 emitted it in 85m30s / 2.65 GB as 63,843 lines, and
`cc -O2` produced a **708 KB** binary — against 2.07 MB at `-O0`. Verified under
stage 0 first: byte-identical to the reference for `lexer.mpl`.

Then it cannot emit `compiler.mpl`:

| bound | result |
|---|---|
| 4 GB | `mpl_panic("out of memory")` after 116s |
| 7 GB | `mpl_panic("out of memory")` after 239s |

**Stage 0 does the same job in 2.65 GB; compiled needs more than 7 GB.** The
cause is representational and measured, not a leak. §7.5 lays a union out as
`struct { int64_t tag; union { …all members… } }` **sized to its largest member**,
and §7.2 puts a block's fields inline — so a `P.list` cons cell holds its element
*by value*. Measured across the 32 list-node types in the compiled compiler:

| compiled list node | bytes | element |
|---|---|---|
| widest | **512** | 496 |
| next | 224 | 208 |
| next | 200 | 184 |
| median tagged union | 48 | — |
| **stage 0, any element** | **64** | boxed to 16 |

The relation is exactly `node = element + 16` — tag plus tail pointer. So the
widest list costs **8x** stage 0 per element, and cons cells are ~88% of all
allocation.

**Stage 0's boxing is what keeps its memory down.** A `Value` is 16 bytes and
anything wider goes behind a pointer, so a cons cell is 64 bytes whatever it
holds. The compiled form inlines instead — which is what makes field access free
and is the right call for speed — and with `malloc`-and-never-free (BOOTSTRAP §3)
that width is never reclaimed.

So **§7.6's regions are now on the critical path for stage 3**, having been
deferred on the grounds that stage 0 does not free either. That reasoning held
while the interpreter was the only consumer; it does not survive the compiled
side being 2.6x hungrier.

Two cheaper moves before regions, both source-level:

- **Box the wide elements.** CLAUDE.md already says "box the *list*, not its
  elements" for the recursion rule; the memory argument now points the other way
  for *wide* elements specifically. A cons holding `&^T` instead of `T` is 24
  bytes instead of 512 for the worst case here.
- **Narrow the wide unions.** The 496-byte element is one of the big ones —
  `ir.mpl`'s `proto_expr` has 23 members, and a union is as wide as its widest.

Neither is needed for stage 2, which is met. Both are needed for stage 3.

## Stage 2's gate is met: byte-for-byte

`src/self_emit.mpl` is §9's pipeline through `emit`, and `main` returns the
emitted C and nothing else — so stdout *is* the artifact and can be diffed.

| | |
|---|---|
| emit the driver | **87m42s, 2.65 GB**, 63,744 lines of C |
| `cc -O0 -Werror` | 0 errors, **2,065,320-byte binary** |
| stage 2 emits `src/lexer.mpl` | **3,365 lines / 71,854 bytes, in ~1s** |
| against stage 0's output | **byte-for-byte identical** |
| stage 2's own C, fed to `cc` | 0 errors |

Three independent paths agree on one MD5 — `1ccce388fb21a06154ffd9836003627c`:
stage 0 through `emit_c.mpl`, stage 0 through this driver, and the compiled
stage-2 binary. A fresh re-run of the binary reproduces it again.

That is BOOTSTRAP's stage-2 gate in full: *"Typechecks its own source; binary
reproduces stage 1's behavior."* Two executions of identical stage-1 source — one
interpreted by Zig, one compiled to native code through 63,744 lines of generated
C — agreeing on all 71,854 bytes of a non-trivial output.

On this workload stage 2 is **~20x**: 32.8ms against 652ms.

**What stage 3 needs, and why it is suddenly cheap.** The gate is "stage 2 and
stage 3 output identical byte-for-byte", which means stage 2 has to emit C for
`compiler.mpl` rather than for `lexer.mpl` — a one-line change to the driver's
literal path, or `args` in the backend. And at 20x, the emit that takes stage 0
**88 minutes takes stage 2 about four**. Every measurement in this file has been
gated on 7-to-90-minute runs; that constraint is about to disappear.

## Stage 2 runs, and the interpreter was worth 23x

`src/self.mpl` is §9's pipeline — `parse` -> `check` -> `verify` — as a program
with **no `args`**: the input path is a string literal, so nothing in it needs
`args`/`at`/`alen`, none of which has a C backend. §8's `read_file` *is* emitted,
so the file is read at run time like any other.

| | |
|---|---|
| emit | **88m42s, 2.65 GB** (cap 3.00) |
| output | **63,832 lines of C** |
| emit diagnostics | **3** — the three §6a groups whose members differ in signature. "No `main`" is gone: this driver has one |
| `cc -O0 -Werror` | **0 errors** |
| binary | **2,069,544 bytes** |
| answer on `src/lexer.mpl` | **91** functions lowered, 0 check errors, 0 verify errors |
| stage 0's answer | **91** |

So a natively compiled morphl compiler read 369 lines of real morphl off disk,
resolved its `$import`, inferred it, lowered it and verified the result — agreeing
with the interpreter exactly.

**And then the number this file exists for:**

| | time |
|---|---|
| stage 0, interpreted (3 samples) | 0.615 / 0.614 / 0.608s |
| stage 2, compiled (20 runs) | 0.535s total — **26.8ms each** |
| stage 0's fixed startup alone | 0.011s |

**~23x.** The estimate here was 5x: `lookup` + `eval` + `bindParams` +
`callValue` + `evalArgs` measured ~80% of interpreted time, and removing 80%
caps you at 5x. It came out at 23x because eliminating the interpreter does not
only delete that 80% — it makes the rest faster too. Compiled code indexes a
frame slot where stage 0 walks a scope chain comparing names (§7.2), holds a
record as a C struct by value where stage 0 allocates a `Block` and boxes its
values, calls directly instead of through `callValue`, and gets `cc`'s register
allocation on top. **80% of the profile was the interpretive machinery; it was
not 80% of the cost.**

One more note on the startup figure: 11ms, not the seconds one might assume from
"stage 0 parses all 8,327 lines of stage 1 at `$import` time". Parsing is cheap
— it is 15 MB of allocation at Zig speed. Interpreting is what costs.

What this is *not*: stage 2 stops at `verify`, so it cannot yet emit C and there
is no stage 3. And the driver's path is a literal, so a real command-line
compiler still wants `args`/`at`/`alen` in the backend.

## Stage 2's gate: the compiler compiles itself

`emit_c.mpl` over `compiler.mpl` — every module, transitively — then `cc` on the
result:

| | |
|---|---|
| emit | **90m40s, 2.62 GB** (cap is 3.00) |
| output | **63,599 lines of C** (55,590 at `7fd95b7`; the compiler has grown 14%) |
| emit diagnostics | **4**, all documented: "no top-level `$decl` named `main`" (not an error for a library) and three §6a groups whose members differ in signature |
| `cc -O0 -c` | **0 errors, 0 warnings** |
| object | `compiler.o`, **2,173,408 bytes**, **1,131 functions**, 642 structs, 16 undefined symbols — all libc |

Three bugs stood between the previous state and this, and all three were found by
*running* it rather than by reading:

- **`alias_at` and `emit_fwds` were not tail-recursive.** Both walk the whole type
  table with the recursive call inside a `$decl` block, and §7.7 makes that a real
  frame. They nest — `emit_fwds` holds a frame per entry *and* calls `alias_of`,
  which holds another — so 6,348 types became **8,763 nested calls and 48 MB of a
  64 MB stack**, and the run died with `call depth limit exceeded`, not OOM, at
  2.48 GB. CLAUDE.md warns about this shape twice; neither site had ever been deep
  enough to trip it until the type count quadrupled. Fixed by lifting each body
  into a helper (`alias_hit`, `emit_fwd1`).
- **`lower_top` re-bound a module with inference's type.** §4.14 makes a module a
  namespace with no layout, so lowering gives it the empty block, while inference's
  type still lists every member as a field — right for checking, not a layout.
  §9's own re-exports (`$decl ir IR`, `$decl types T`) therefore emitted a thunk
  declared to return the member block and returning the empty one. Those were the
  **only two `cc` errors in 63,609 lines**. It now binds `ty_at (st, f.result)`.

**The stack limit is a first-class constraint now, alongside the memory cap.** At
6,348 types, any O(n) non-tail walk over the type table costs ~35 MB of the 64 MB
interpreter stack, so the margin is thin by construction. A capped run reports
`OutOfMemory`; a deep one reports `call depth limit exceeded` and names the file
and line — read which one you got before reaching for memory.

What is still missing for a *runnable* stage 2 is not optimisation: every driver
opens with `$call args ()` / `$call at (argv, 0)` and none of `args`/`at`/`alen`
has a C backend. `front.mpl` shows the way round it — it embeds its input as a
string literal, and `read_file` *is* emitted — so a driver with a literal path
needs no new intrinsic at all.

## The whole compiler completes again — and the type count has quadrupled

`lower_dump.mpl` over `emit_c.mpl`, the transitive closure of everything:

| | at `7fd95b7` | today |
|---|---|---|
| result | completes | **completes** |
| allocated | 1.40 GB | **2.51 GB** |
| interned types | 1,470 | **6,348** |
| time | 19m25s | ~82m |
| | `check errors: 0`, `verify errors: 0` | `check errors: 0`, `verify errors: 0`, 1,122 functions |

It has been OOMing on every tree since `7fd95b7`. It completes again — but the
reason it was dying is now visible, and it is not the thing this file has been
chasing. **The type count went 1,470 → 6,348, a factor of 4.3.**

The per-module counts did *not* move. Re-measured on today's tree against the
figures recorded above:

| module | recorded | today |
|---|---|---|
| `ir` | 432 | 439 |
| `infer` | 865 | 865 |

So the type *language* is unchanged and no module grew. What grew is the
**combination** — and §4.9 is why that is possible: specialisation is memoised
per interned argument type, so anything that splits type identity splits every
specialisation built on it, and that only shows in a closure large enough to
instantiate the same list at both variants.

The prime suspect is §4.2a's `kind` on `t_ref`, which landed after `7fd95b7`:
`same` compares it (§5.3 makes `&T` and `&^T` different types, correctly), so a
list of `&T` and a list of `&^T` are two specialisations where they used to be
one. That is a hypothesis, not a measurement — the test is to count how many of
the 6,348 differ only in a ref's kind.

**This is now the biggest lever by a wide margin.** Allocation against type count
has an exponent of 1.6–3.5 in the table above; 6,348 → 1,470 would be worth more
than every fix in this file put together. It also explains why memory grew only
1.8x while types grew 4.3x: the T² term is gone, so the table no longer costs
quadratically to build. Without that fix, 6,348 types would have been **40M
`cons` calls in `append_ty` alone**.

One reading note on the timeline: the last two heartbeats (+353s at depth 373,
then +613s at depth 2 in `ir.mpl:show`) are the post-lowering passes and then
`lower_dump` rendering its output — not the compiler.

## `half` completes: parse + infer + lower under the cap

§9.1 up to `check`, as a program — the driver that had never finished.

| tree | result |
|---|---|
| before this work | **OOM at 29m20s** |
| + `append_ty` as a banker's queue | OOM at 59m (~60% further into the program) |
| + `with_props` cached on the module (`penv`) | **completes: 75m40s, 2.68 GB** |
| + `put_mod` sharing the untouched tail | **completes: 75m21s, 2.22 GB** |

Three fixes, all the same shape — a table rebuilt in full to change one entry —
and all measured before and after:

| | `front` | `half` |
|---|---|---|
| before | 0.60 GB / 402s | OOM |
| `append_ty` banker's queue | 0.50 GB / 438s | OOM (60% further) |
| `with_props` → `penv` | 0.46 GB / 437s | 2.68 GB / 75m40s |
| `put_mod` shares the tail | **0.41 GB / 441s** | **2.22 GB / 75m21s** |
| total | **-32% for +9.7% wall** | **OOM → 2.22 GB of 3** |

`put_mod` itself went 81.94 MB → **29.54 MB** across the same 7,175 calls. Not
the whole 81.94, which says the average position is about a third into the table
rather than near the head — `note_prop` is not always touching the most recently
registered module. The fix cannot be worse than the old one either way, since
`p <= M`.

The type count is **identical at 6,062** before and after, which is the check
that matters: these change how often a list is rebuilt, never what it holds.

```
check errors: 0   verify errors: 0   types: 6062   901 functions lowered
```

**The type count is the whole explanation, and it is 6,062.** The front end alone
interns 1,382 and `lower.mpl`'s own closure 1,244 — the union is **2.3x their
sum**, because §4.9 monomorphises per argument type and the combined closure has
far more distinct list element types than either half. That is why `half`
behaved like the whole compiler rather than a midpoint, and why predicting from
lines was off by twenty-five fold.

It also settles why `append_ty` mattered so much more here than on the front
end. At T = 6,062 its old `sum 2k` rebuild is **36.7M `cons` calls by itself** —
more than the *entire* front-end run's 8.98M — where at T = 1,382 it was 1.9M.
A term that is quadratic in the type table is invisible on small inputs and
decisive on large ones, which is exactly the shape that makes it easy to test on
the wrong workload and dismiss.

The last heartbeat before the end is worth noting: the final 128 MB took
**540.6s against a steady ~250s**, at a call depth of **707**. That is the
post-lowering passes (`mark_self`, `collect_edges`, `find_groups`) at n = 901,
and the depth says something there recurses deeply. Not chased yet.

## What is actually left in lowering, ranked by the right instrument

`front`, with `MORPHL_CALLS=1` — the ranking that catches a scan which does not
allocate, and therefore the one the byte profile cannot give. 1,057,535,768 calls:

| function | calls | share |
|---|---|---|
| `eq_int` | 420,783,338 | **39.8%** |
| `same` | 178,279,446 | **16.9%** |
| `eq_str` | 157,696,965 | 14.9% |
| `same_fields` | 102,205,576 | 9.7% |
| `add` | 93,547,122 | 8.8% |
| `cv_eq` | 26,567,251 | 2.5% |
| `mem_ty` | 20,232,320 | 1.9% |
| `cons` | 6,809,557 | **0.6%** |
| `reaches` | 1,359,584 | **0.13%** |

`cons` is 77% of the *bytes* and 0.6% of the *calls*. Type comparison — `same`,
`same_fields`, `cv_eq`, `mem_ty`, `same_tys` — is **329M calls, 31%**, and it is
what drives most of the `eq_int`/`eq_str` above it. That is `find_ty`'s linear
scan: 169,607 interns against a table averaging ~691 entries.

Lowering's quadratic terms, all of which key off a table that grows with the
**whole program** rather than with the file being lowered:

| term | cost | status |
|---|---|---|
| `append_ty` — table rebuilt per new type | O(T²) allocations | **fixed** |
| `find_ty` — table scanned per intern | O(I·T) comparisons | live, **~31% of calls** |
| `put_mod` — module list rebuilt per prop state change | O(M · saves) | live, **17.8% of memory** |
| `put_lifted` — lifted list rebuilt **3x** per lifted function | 1.5·n² allocations | live, est. 7% of cons |
| `find_groups` — n² reachability pairs, and `and` is strict so both run | O(n²·E) | live but **negligible** |
| `lookup` — benv scan | flat at ~16.8 (measured) | linear |

**`find_groups` is the cautionary one.** Reading the source, it is n² pairs and
§7.1's strict `and` doubles the queries — and the measured call count,
1,359,584, matches that structure almost exactly (2 x 572² x 2). The structure
was right and said nothing useful: each query returns immediately because the
edge list is short, so the whole thing is 0.13% of the run. Predicting the count
from the shape is easy; predicting the cost is not.

**`put_mod` is the real one.** 81.94 MB across 7,175 calls — 17.8% of the run
and 22.5% of all cons bytes. Its comment says "the table is small — one per
block with props"; it is **865 modules** for the front end alone, rebuilt in
full every time `note_prop` changes one entry's `done` field. Same shape as the
two already fixed.

## Where `half` actually spends its hour

The surviving tail of that run, at 64 MB a line — the first timeline this
project has had of a capped run:

| MB | t | +s | in |
|---|---|---|---|
| 1920 | 2100.6s | +100.5 | `lower.mpl:cons` |
| 2048 | 2308.3s | +106.2 | `lower.mpl:cons` |
| 2112 | 2417.6s | +109.3 | `ir.mpl:cons` |
| 2368 | 2832.4s | +100.4 | `lower.mpl:bind_ent5` |
| 2560 | 3129.4s | +99.6 | `lower.mpl:cons` |
| 2752 | 3440.3s | +103.5 | `lower.mpl:lres` |
| 2816 | 3545.8s | +105.4 | `lower.mpl:bind_ent5` |

```
stopped: out of memory after 3548.1s, 2.75 GB and 8130645297 calls,
         129 frames deep, in `cons` (ir.mpl)
```

Four things this says that a final profile could not:

- **The back half of the run is flat, not decelerating.** Every step from 1920
  to 2816 MB costs 98–109 seconds, i.e. 0.63 MB/s, with no trend. The whole run
  *does* decelerate — the first 1920 MB averaged 0.91 MB/s — but by this point
  the quadratic terms have stopped growing relative to the work.
- **All fifteen samples are in `lower.mpl` or `ir.mpl`.** Parse and infer are
  long finished; the hour is lowering, and nothing else.
- **3.27 billion calls for 896 MB — 3.65M stage-1 calls per megabyte.** That is
  the number to beat, and it is a *rate*, which the totals could never give.
- **`bind_ent5` is the innermost frame in 3 of 15 samples** — which is a *hint*
  and not a measurement, and the distinction matters. Fifteen samples is far too
  few to read 3/15 as "20%"; the byte profile from the same run says `bind_ent5`
  is **172.37 MB, 6.1%**, and that is the number to use. What the heartbeat is
  good for here is direction, not magnitude: it put a four-line `benv`
  constructor in the frame often enough to be worth looking at, and the byte
  profile then says it is the third-largest row. Counting the `benv` cons cells
  with it, the environment is ~11% of the run.

## Five ways these measurements have lied

1. **A `zig build --prefix out<N>` snapshot captures stage 0 only.** Stage-1
   sources are read at *run time*, so two such binaries run whatever is in
   `src/` now. Comparing them to A/B a stage-1 change compares a program with
   itself. To A/B stage 1: fix the binary, edit the `.mpl`, run, restore.
2. **A capped run's block count is a constant, not a measurement** — every OOM
   reports whatever fits in the ~2.1 GB left for blocks. The only signal a
   capped run carries is *completed or not*, plus the profile up to the wall.
3. **Validate the artifact.** A run that hit the cap leaves an empty file, and
   `cc -c` on an empty file reports no errors, which reads exactly like success.
   Check line counts. Keep stderr visible — a run that failed in 3s otherwise
   looks like a fast run.
4. **Emitting a file that imports the file you edited recompiles your edit.**
   Output differing after a stage-1 change is expected, not a semantic
   regression: the extra frame slots are your new `$match` arms.
5. **A stage-1 change is compiled by stage 1, so measure it on a workload that
   contains the file you edited.** `front` does not compile `lower.mpl` and
   reported −8.8% of calls; `lower` and `half` do, and reported +9.5% and +35%.
   Measure both ways, always. (In that case the cause turned out *not* to be the
   added code — see "The side table" — but the asymmetry is real and would hide
   any regression that was.)

## Stage 0 throughput — measured, and flat

| quantity | value | varies with program size? |
|---|---|---|
| time per name lookup | **0.054 µs** | no (flat over a 1000x range) |
| slots compared per lookup | **~16.8** | no (16.3 / 16.8 / 17.1 / 16.8 / 15.1) |
| scopes walked per lookup | **1.35** | no |
| module loads per module | **exactly 2** | no |
| fixed startup (parsing stage 1 at `$import`) | **~15 MB** | no — constant for a 1-line input |

So the interpreter is linear and well behaved. **Time is linear in stage-1
calls**; what grows is how many the compiler makes.

## The shape of the problem: stage 1 is ~cubic in program size

Taken at `9e29dc0`-ish (before the leaf fix and the redundant-deref removal),
`emit_c.mpl` over each module. "lines" is the transitive `$import` closure.

| module | lines | types | time | alloc | blocks | lookups |
|---|---|---|---|---|---|---|
| prelude | 111 | 13 | 0.09s | 0.02 GB | 11,788 | 0.69M |
| lexer | 480 | 97 | 0.84s | 0.02 GB | 138,463 | 14.4M |
| parser | 1,096 | 257 | 6.42s | 0.05 GB | 497,243 | 124M |
| types | 1,399 | 235 | 17.70s | 0.05 GB | 624,009 | 340M |
| ir | 1,789 | 433 | 41.87s | 0.10 GB | 1,463,437 | 749M |
| verify | 3,192 | 853 | 26.44s | 0.23 GB | 3,777,217 | |
| infer | 3,662 | 866 | 59.52s | 0.25 GB | 4,053,650 | |
| emit | 4,322 | ~900 | 42.56s | 0.36 GB | 4,538,176 | |
| compiler | 8,327 | 1,470 | **OOM** | >3 GB | | |

1.28x the lines costs ~2.2x the work — an exponent near **3.2**, uniform across
functions (`cons` 2.4x, `lookup` 2.2x, `token` 2.2x). Extrapolating to 8,327
lines gives ~75 billion lookups ≈ 67 minutes, which is why the whole compiler
dies partway rather than merely being slow. Time is *not* superlinear per unit
of work; the work itself is.

## Cost tracks the interned type count, not the line count

Predicting from lines failed outright. `half.mpl` — §9.1 up to `check`, so parse
+ infer + lower — is 6,216 lines of closure, between `emit` (4,336, completes at
0.36 GB in 42.6s) and `compiler` (8,341). Interpolating on lines predicted
**~3 min and ~0.8 GB**; it **OOMed after 28m45s**, behaving like the whole
compiler rather than a midpoint.

The predictor that works is the number of types `intern` ends up holding:

| module | lines | types | emit time | alloc |
|---|---|---|---|---|
| ir | 1,789 | 432 | 41.9s | 0.10 GB |
| verify | 3,192 | 852 | 26.4s | 0.23 GB |
| infer | 3,662 | 865 | 59.5s | 0.25 GB |
| emit | 4,322 | 960 | 42.6s | 0.36 GB |
| lower | — | 1,195 | — | — |
| compiler | 8,327 | 1,470 | OOM | >3 GB |

Allocation against type count has an exponent near **1.6** from 432 to 960, and
near **3.5** from 960 to 1,470 — a knee above roughly 1,000 types. That is what
separates completing from dying: `half` adds `lower` (1,195 alone) to `infer`
(865) and lands past it; `front` (parse + infer, no `lower`, no `ir`) stops at
865 and completes.

It also explains the non-monotonicity the line-count view could not: `ir` is
1,789 lines and took 41.9s while `verify` is 3,192 lines and took 26.4s — `ir`
carries the 23-member `proto_expr` union, so its *types* are expensive even
though its lines are few. **§4.9's monomorphisation is the cost**, and the way
to make a smaller experiment is to cut type surface, not files.

## Whole compiler (`emit_c.mpl src/compiler.mpl`)

| tree | result |
|---|---|
| `7fd95b7` | **completes**: 18m30s, 1.57 GB, 55,590 lines (reproduced twice) |
| `45d3682` (+§4.1 rule) | OOM |
| + coercion fixes, μ alias, import fix | OOM |
| + `unroll` memo | OOM at 27m02s |
| + lazy coercion message | OOM at 28m18s |
| + inline block header, + `find_ty` digest | OOM at 24m11s |

Bisected by reverting one stage-1 file at a time against a fixed binary: **no
single change is pathological** — the §4.1 cleanup tips it and the backend work
tips it, independently. Something that completes at 1.57 GB and dies on any
modest addition was already at the wall. `ulimit -v` bounds address space, not
arena bytes, so the headroom is much smaller than 1.57-vs-3 suggests.

## Memory composition

`emit_c.mpl src/types.mpl`, after subtracting the ~15 MB fixed startup (which
appears as `(top level)` in the function dimension and as `slots` + `other` in
the bucket dimension — the same bytes counted two ways):

| bucket | MB | share of the part that scales |
|---|---|---|
| block | 26.2 | 68% |
| cell (80% of these are list tails) | 7.6 | 20% |
| builtin (string building) | 4.4 | 11% |

Blocks and their tail cells are **~89% of everything proportional to the work**,
and 72% of blocks are `P.list` cons cells at 64 bytes an element.

## Three quarters of all calls are §8 intrinsics

`emit_c.mpl` over `emit.mpl`, **504,229,882 calls total** (`MORPHL_CALLS=1`,
which counts builtins as well as morphl functions):

| | calls | share |
|---|---|---|
| `eq_int` | 287,202,221 | **57.0%** |
| `eq_str` | 47,550,886 | 9.4% |
| `add` | 30,909,348 | 6.1% |
| `sub`, `lt`, `len`, `byte` | 13,764,131 | 2.7% |
| **all §8 intrinsics** | **379,423,000** | **75.2%** |
| `same` + `same_fields` | 83,093,461 | 16.5% |
| everything else | ~40M | 8% |

§2.1 makes an intrinsic an ordinary shadowable name, so `$call eq_int (a, b)` is
a full call: resolve `eq_int` up the scope chain to the root block, evaluate two
arguments onto the arg stack, dispatch through `callValue`, pull both operands
out with `wantInt`, then do one machine comparison. **The operation is free; the
context around it is not**, and most of that context is a name lookup for a name
that cannot change.

This is why `Interp.lookup` is 44.7% of wall time — 287M of those resolutions
are `eq_int`. It also means resolution caching is not a 44.7% opportunity spread
thinly over the program: three quarters of it sits on a handful of root-block
names whose binding is fixed for the whole run.

## Call profile, whole compiler

| function | calls |
|---|---|
| `val` (the identity, §5.4) | 979,203,118 |
| `same` | 324,820,615 |
| `same_fields` | 191,452,684 |
| `cv_eq` | 50,371,011 |
| `cons` | 46,068,274 |

## Changes measured, source-level A/B against a fixed binary

| change | effect | kept? |
|---|---|---|
| shared `Shape` + shared prop slots + count in shape | `types.mpl` block values 349 → 162 MB | yes |
| 16-byte `Value` (box `str`/`float`/`group`) | 162 → 121 MB | yes |
| ephemeral `{…}.name` blocks | whole compiler 28.5M → 23.4M blocks, 19m48 → 18m31 | yes |
| balanced join for `say` (was quadratic `concat`) | emit `types.mpl` 0.98 → 0.21 GB | yes |
| `unroll` memo | emit `types.mpl` 0.21 → 0.07 GB, 3.06M → 0.66M blocks | yes |
| lazy coercion message (`show` was eager) | 59s → 46s (~21%); `show` inclusive 15.22 → 0.39 MB | yes |
| inline block header (8 bytes off every block) | block values 31.0 → 26.3 MB (−15%); **~8% slower, unexplained** | yes |
| leaf `same` by tag instead of `show` | ~21% | yes |
| `find_ty` structural digest | **no measurable win**; adds 81M `ty_hash` calls | **reverted** |
| drop 121 redundant `val`/`ival`/`eval_*` calls | emit `emit.mpl` 48.1s → 41.4s (**~14%**) | yes |
| intrinsic fast path (cache a call site's resolved builtin) | correct and removes 379M of 504M resolutions (`lookup` 40.9% → 27.6%); **wall-clock benefit not pinned down** — see below | yes |

## §5.4's identity calls — how many are actually needed

§5.4 derefs a reference **wherever a value is expected** (call arguments,
projection targets, `$match` scrutinees, `$set`'s RHS, `$new`'s operand) and
keeps it in three places: function results, `$decl` initializers, block fields.
The prelude's `ival`/`sval`/`val`/`tval`/`eval_*` are the escape hatch for those
three — and `val` was the most-called function in the compiler at **979M**.

Measured, not assumed: of 223 call sites, **121 were redundant**. A cell or a
boxed field passed straight to a call needs no deref, because the argument
position already provides one — verified directly:

| written | result |
|---|---|
| `$call bump (c)` where `c` is `$mut $alloc 5` | 6 |
| `$call howlong (cell)` where `cell` is `$mut $alloc ints.node` | 1 |
| `$call howlong (two.tail)` — boxed field, no `val` | 1 |

They were concentrated in the recursive list walks (`find_mod`, `find_spec`,
`find_mprop`, `find_mdone`, `find_tmpl`), which called `val` on their own tail at
every step — which is why the count reached a billion. What remains is the case
that genuinely needs it: a helper returning a boxed field from one arm and a
value from another otherwise types as `<&T, T>` and every caller fails.

Still open as a language question: whether that residue deserves a form (`$val e`)
rather than a library call, so the cost is legible instead of hidden.

## The intrinsic fast path

§2.1 makes an intrinsic an ordinary shadowable name, so every `$call eq_int
(a, b)` resolved `eq_int` up the scope chain to the **root scope** — the last
link, holding ~80 intrinsics as slots, scanned linearly. With 379M of 504M calls
being intrinsics, that was the dominant cost of the whole interpreter.

`prim_cache` remembers what a call site's callee resolved to. Sound because
§4.10 makes visibility *positional*: a node sits at one position, so the
bindings in scope where it evaluates are the same on every evaluation — a
`$func` body resolves against its finished block, an initializer against what
precedes it. `MORPHL_VERIFY_PRIM=1` re-resolves on every hit and fails on a
mismatch; clean over `prelude`, `lexer`, `parser`, `types`.

What it is worth in wall time is **unresolved**, and three separate attempts to
pin it disagreed:

| workload | without | with | ratio |
|---|---|---|---|
| `types.mpl` (42.5M calls, 0.05 GB) | 18.0–20.0s | 14.9–16.3s | **1.24x** (tight, repeatable) |
| `emit.mpl` (504M calls, 0.36 GB) | 47.9–54.2s | 1.3–16.7s | 3x–37x (wildly variable) |
| whole compiler (3 GB) | 24–28 min | 27m24s | **~1.0x** |

Every one of those runs was output-validated; the `emit.mpl` runs were checked to
`md5` and are byte-identical to the uncached output, exit 0, empty stderr — the
fast ones really do the work. Things ruled out: build differences (the last A/B
used **one binary** and a runtime flag), drift (interleaved), a large fixed cost
(`emit_c` on a one-line file is 0.01s and 3,126 calls).

What does not add up: `types.mpl` runs 42.5M calls in 18s (2.4M/s) while
`emit.mpl` runs 504M in 50s (10M/s) — the same interpreter four times slower per
call on the smaller workload. Until that is understood, no speedup figure from
`emit.mpl` should be quoted. **Treat the fast path as worth ~1.2x**, on the
evidence of the one workload whose timings are stable, and note that the whole
compiler — the case that matters — shows nothing, because it is memory-bound.

`perf` also failed here: a matched pair gave `lookup` 40.9% → 27.6%, implying
~1.17x, which happens to match `types.mpl` but not `emit.mpl`. Under
`--call-graph=dwarf` perf copies 4 KB of stack per sample; whether that distorts
these shares was not established.

## The front end compiles and runs (`src/front.mpl`)

§9.1's pipeline stopped at `infer` — parse + infer, no `lower`, no `ir` — as a
program, with its input embedded so the answer depends on nothing outside. It
emits, compiles under `cc -O0 -Werror`, runs, and **agrees with stage 0**.

| | |
|---|---|
| emit | 7m37s, 0.62 GB |
| output | 28,341 lines of C |
| `cc -O0 -Werror` | clean |
| answer | **3**, the same as stage 0 |
| emit diagnostics | 1 (§6a declining to contify a group whose members differ in signature) |

It took two miscompiles to get there, both of which had been sitting under the
whole-compiler runs where nothing could see them:

- a `$prop` whose value is a `$union`, replayed on its second and every later
  projection as a zeroed struct — §7.5's discriminator reading 0, which selects
  the *wrong member*. The first projection was always right, so no fixture
  caught it and `verify` cannot: it "does not re-derive each node's type from
  its children".
- §3.3's top-level expressions never lowered at all, so `parser.mpl`'s §2.2
  arity table — twenty-three `$call add_kw (…)` — was empty in the compiled
  parser, which then knew no keyword.

The second is the one worth remembering as a *measurement* lesson: it was
invisible to every check stage 0 runs, because stage 0 evaluates those items
like any others. Only compiling and running the output found it.

## The differential shrinks the loop, and that is the lesson

Two miscompiles were found by compiling `src/front.mpl` (parse + infer) to C
and running it against stage 0. The **first** attempt cost 7–10 minutes an
emit, which is a terrible debugging loop and tempts you into guessing.

Cutting the driver down to what actually reproduced the bug cost one edit and
took the loop to **12 seconds**:

| driver | closure | emit | reproduces |
|---|---|---|---|
| `front.mpl` | prelude, lexer, parser, types, infer | 7m14s | yes |
| parse-only | prelude, lexer, parser | **11.7s** | yes |
| lexer-only | prelude, lexer | 4s | no (agrees) |

The lexer-only run is the half that matters: it *agreed* (33 tokens both ways),
which is what localised the fault to the parser without reading any code. Then
`Pa.dump_file` — the S-expression printer stage 0's parser also has — turned
"the answer is -8" into a tree to diff, and the diff named the bug outright
(`unknown keyword '$decl'`).

**Bisect the pipeline before bisecting the source.** A 35x faster loop is worth
more than any amount of staring, and the intermediate driver is five lines.

## The type table was quadratic (`append_ty`)

§9.3's table is append-only and indexed, and appending to an index-ordered
immutable list was `reverse (cons (t, reverse (xs)))` — two full rebuilds per
**new** type. Over a program with T types that is `sum 2k` = **T² cons cells**,
and the table is the one structure that grows with the *whole* program rather
than with the file being lowered, which is why it read as superlinear the
moment another module joined the closure.

The prediction and the measurement agree to 0.15%, which is the useful part:

| front end (T = 1,382) | before | after |
|---|---|---|
| allocated | 0.60 GB | **0.50 GB** |
| `cons` calls | 8,981,698 | **7,077,228** |
| reduction | — | **1,909,924** |
| predicted (`sum 2k`, k < 1382) | — | 1,907,000 |

**The obvious repair costs 30% in time, and the reason is worth keeping.**
Holding the table newest-first makes the append one cell and reads index `i` of
`n` at position `n-1-i`. But `find_ty` *scans*, and the types asked for
constantly — `Int`, `Str`, unit, the booleans — are interned **first** and so
have the smallest indices. Newest-first moves exactly those from the head of
the scan to its tail: 145,860 of the front end's 147,242 lookups are hits, and
they went from position ~10 to ~1,372. That is 200M extra comparisons against
the 248M extra calls measured. The first diagnosis blamed `ty_at`; both moved,
but the scan is the big one.

So the table is a **banker's queue**: `tsettled` oldest-first holding indices
`0..nsettled-1`, `tpend` newest-first for O(1) append, merged when pending
outgrows settled. `nsettled` doubles at each merge, so the merges total
`1 + 3 + 7 + … ≈ 2T` cells over the run instead of T², and `find_ty` scans
settled first, putting the hot types back at the head.

| front end | baseline | newest-first | banker's queue |
|---|---|---|---|
| allocated | 0.60 GB | 0.50 GB | **0.50 GB** |
| time | 402s | 521s | **438s** |
| total calls | 1.028G | 1.276G | **1.059G** |
| types | 1,382 | 1,382 | 1,382 |

87% of the time regression comes back and all of the memory win stays. The
emitted C for all 21 fixtures is byte-identical throughout, both straight and
through `fold` — which is the check that matters, since the indices the table
hands out must not change.

**`half` still does not fit, and that is the finding.** Both the old and the new
run consume the full 3 GB, so the honest comparison is how far each got. The
lexer is the control — a fixed cost for the closure, and it is the same in both:

| at the wall | original | banker's queue |
|---|---|---|
| `advance` (lexer) | 650,151 | 657,927 (+1.2%) |
| `find_ty` | 522,075 | 828,621 (**+59%**) |
| `bind_ent5` | 1,068,101 | 1,737,887 (**+63%**) |
| `lres4` | 421,666 | 635,268 (**+51%**) |
| time to wall | 1760s | 3595s |
| `cons` share | 87.5% | 82.1% |

So the same 3 GB now buys **about 60% more of the program lowered** — a much
bigger effect than the front end's 17%, because the T² term grows with the
closure and so hurts most where the closure is biggest. It is still not enough,
and what is left is what this file already named: `cons` at 82.1% and 44.2M
`{head tail}` cells. Linked lists, not the type table.

## The side table: rejected, and the reason generalises

The idea was sound and the measurement on the wrong workload said so. §9.3's
table answers two questions — "what is type `i`", which must be dense and
positional, and "have I seen this type", which needs no position because an
entry can carry its own index. Splitting them lets a scan skip the §5.5
placeholders, which are 52.2% of the front end's entries and can never match a
real type. Placeholders kept their own entries and indices, so unlike the
canonicalising attempt above nothing read back differently: `ir` stayed at 439
types with zero errors and all 42 fixture `cc` steps stayed cached.

| workload | contains `lower.mpl`? | calls | time |
|---|---|---|---|
| `front` | no | **−8.8%** | **−8%** (441s → 406s) |
| `lower` | yes | **+9.5%** | **+13%** (433s → 489s) |
| `half` | yes, + superadditively | **+35%** | **+40%** (at equal allocation) |

The first version stored `{index, type}` pairs, which cost one
`$specialize P.list proto_tyent` and **+28 types in `lower.mpl`** (1,253 →
1,281). The obvious diagnosis was that §4.9 monomorphises the optimisation's own
source into the closure being measured, so it pays for itself twice.

**That diagnosis was wrong, and the second version proved it.** Storing the same
thing as two *parallel* lists of `T.tys` and `IR.ints` — both already in the
file's surface — took the added types from 28 to **4**, and changed the
regression by nothing:

| variant | `lower` types | `lower` calls | `lower` time | `front` calls | `front` time |
|---|---|---|---|---|---|
| baseline | 1,253 | 1,056,123,458 | 433s | 1,056,067,752 | 441s |
| `{idx,ty}` pairs | 1,281 (+28) | +9.5% | **+13%** | −8.8% | −8% |
| parallel lists | 1,257 (**+4**) | +10.6% | **+12.7%** | −6.1% | −6% |

So the added code was never the cause. The real one is that **the partition's
benefit scales with the placeholder fraction, and break-even is near half**:

| closure | placeholders | result |
|---|---|---|
| `front` | 722 / 1,382 = **52.2%** | **−6 to −9%** |
| `lower` | 330 / 1,253 = **26.3%** | **+10 to +13%** |

Partitioning removes half of `front`'s scan and only a quarter of `lower`'s,
while *any* partitioned structure costs more per entry than a plain walk — the
parallel version has to `$match` two lists in lockstep, roughly doubling the
per-entry work. Below ~50% placeholders that loses.

And the reason it loses so easily is the thing to remember: `T.same` **already**
rejects a placeholder in one tag check, so the entries being skipped were the
*cheap* half of the table all along. That was visible in the very first
estimate — predicted 15–20% of calls on `front`, measured 8.8% — and should have
been read then as "the mechanism is smaller than it looks" rather than as a
magnitude error.

Both versions reverted. The three fixes that worked (`append_ty`, `with_props`,
`put_mod`) all **removed work from an existing path** rather than adding a
structure to avoid work, which on this evidence is the shape that pays.

## §6a's last refusal, and why it was never a performance question

The three "a mutually tail-recursive group whose members differ in signature is
not contified yet" diagnostics were the only place a *documented* spec guarantee
did not hold in the emitted compiler: §7.7 makes TCE mandatory, and those groups
were emitted as ordinary functions, so a deep enough input would overflow the C
stack rather than loop. They are now contified through a general path — per-member
parameter variables and an out-parameter — and `mplc.mpl` emits **zero**
diagnostics where it emitted four, `compiler.mpl` the one that is not an error.

The groups were `sub_seen`/`sub_step`/`sub_ref` (`types.mpl`'s subtyping loop, a
parameter type differing) and `join_pass`/`join_two` plus `join_all`/`join_step`
(`emit.mpl`'s O(L log n) joiner, two and three parameters against one and three).
The joiner is split into four functions precisely so that "passing the tail as a
parameter keeps every call in tail position" — and that extra parameter is what
made the signatures differ, which is what disqualified the group. **The change
made to keep the recursion in tail position is what stopped the backend
eliminating it.**

The stack limit is not the instrument for checking this, and that is worth
recording: `mplc` and its predecessor both segfault on `types.mpl` at
`ulimit -s 512`, because the compiler's stack is dominated by legitimately
non-tail recursion over the AST and the IR, and three contified groups do not
move it. What shows the difference is a fixture built for it —
`mutual_sig.mpl`, 2,000,000 alternations at `-O0`: the old backend emits no group
function and the program overflows, the new one answers 9.

The regeneration also cost one extra round trip to a mistake worth naming.
`$mut $alloc P.boolean` is storage that starts **`true`**: §4.8a makes a `$union`
evaluate to its first member and `P.boolean` is `$union (true, false)`. The flag
that selects between the two contification paths started set, so every ordinary
function took the general path's variable naming. Nothing in the checker or in
`verify` can see it — the types are identical — and it surfaced as `q-2_0` in the
C, three minutes of compiling later. For a flag that must start false, write the
union in the order you want: `$mut $alloc $union (false, true)`.

Two measurement notes came out of the work.

**Finding them needed a compiled compiler, and a driver that could speak.** The
diagnostics only appear on a whole-compiler emit, which costs stage 0 about ninety
minutes; `mplc` does it in three, but `mplc` prints *only* C, because §8 gives
`print` (stdout) and `panic` (stderr, then abort) and nothing between — a warning
would corrupt the artifact. `src/emit_diag.mpl` is the same pipeline with the
diagnostics on stdout and the C discarded, and it turns a ninety-minute question
into a one-second one. Worth building early for anything that reads a diagnostic
at scale.

**The refusal's message named nothing, which is the lesson.** It said that *a*
group differed in signature and not *which*, so the only way to find out was to
re-derive the tail-call SCCs by hand. Adding the member names and their signatures
to the message was the first change made and the one that made the rest cheap.
A diagnostic that reports a category rather than an instance costs whoever reads
it the entire investigation.

## The initialisation-order bug, and why nothing caught it

`mpl_init` assigned the emitted statics in index order, and a global's index is
its position among the *entry file's* top-level `$decl`s — so the entry file's
globals were assigned before every lifted function, a module's members included.
§4.14 makes `$import` evaluate the module's block where it stands, so that is
backwards: a top-level `$decl` whose initializer called into an import read a
zeroed static.

The instructive part is the instrument. Nothing in the project could see it:

- **Stage 0 does not have the bug**, so every `.mpl` file in the tree ran
  correctly and every suite passed. "It runs under the interpreter" is worth
  nothing for an ordering question the interpreter decides differently.
- **`verify` could not see it.** It checks what the tree asserts about itself, and
  the tree asserted nothing about initialisation order until this change gave it
  `fnbase` to assert.
- **`cc -Wall` could not see it.** The C is well-formed; the statics are assigned,
  just late.
- **Every emit fixture passed**, because a fixture's answer comes from `main`,
  which runs after `mpl_init` finishes. Only a top-level `$decl` that *reads*
  across the boundary is affected, and no fixture had one.
- **The compiler's own driver is immune by accident.** `mplc.mpl` does everything
  inside `main`. So the whole bootstrap — stages 1, 2 and 3, byte-identical
  outputs and all — was built on top of it without noticing.

What found it was compiling a driver that had never been compiled before, and it
presented as a **segfault on a one-line input**. `tests/fixtures/init_order.mpl`
turns that into arithmetic: 106 correct, 101 if the ordering regresses. Making it
arithmetic needed care — the module member has to be a non-`$func` `$decl`,
because a `$func` member is a plain C function and needs no initialisation, so
nothing would be observable at all.

The lesson worth keeping: **the differential is only as strong as the shapes it
covers.** Stage 0 against stage 2 on real files had been run many times and is
the project's best check, but every one of those runs went through a driver whose
work lives in `main`. A whole class of programs — the obvious way to write a
driver — was outside every test in the project.

## Devirtualising §6a's indirect case bought no speed

Predicted a win, measured none. Worth recording because the mechanism was real
and the reasoning was the usual one.

Every indirect tail call in the emitted compiler — fifteen of them — was a call
to an aliased `not`, `and`, `or` or `isub`, which §7.3 makes a *thunk* and so a
call through a function value even though the callee is a compile-time constant.
Resolving them took the compiler's emitted C from 15 marked tail calls and 121
indirect calls to **zero of each**, and shrank it (`lexer.mpl` 3,388 → 3,323
lines, `types.mpl` 9,465 → 9,428), because an indirect call needs a temporary for
the pair and a cast where a direct one is a single line.

`and`, `or` and `not` are among the most-called things in the codebase, so this
looked like it had to pay. It did not:

| emitting | before | after |
|---|---|---|
| `types.mpl`, three runs | 0.41 / 0.39 / 0.45s | 0.45 / 0.40 / 0.39s |
| the whole compiler, once each | 185.4s | 189.2s |

Flat, within the noise this box shows. An indirect call through a static that is
written once is well predicted by the hardware, and 121 sites — however hot — are
not where 2.6e9 calls go. The change is worth having because §7.7 is mandatory
and this was the last place it did not hold for anything stage 1 contains, not
because it is faster.

The instrument that mattered was not a profiler at all: `grep -c` on the emitted
C for the marker emit already writes at each unhandled site. A backend that
*reports* where it fell short of a guarantee can be audited with a count, which
is how the fifteen were found and how they were confirmed gone.

## §6a's trampoline cost nothing, because it is emitted conditionally

The pending block, the argument union and the driver are emitted **only when the
program contains an indirect tail call**. After the alias devirtualisation the
compiler contains none, so its own C carries no trampoline at all — and
regenerating for the change reached a fixed point in *one* iteration instead of
the usual two, which is itself the evidence: the backend change is inert on its
own source.

That is worth stating as a principle rather than an accident. A backend
obligation that only some programs incur should be paid by those programs. The
alternative design BOOTSTRAP §6a anticipated — "every function returns a value or
a pending call" — would have changed all 2,266 functions' calling convention and
cost every call in every program, to serve a construct the compiler never uses.
What made the cheap version possible is letting the pending call travel *beside*
the value (a static block plus a flag) rather than inside it (a wider return
type), which needs no signature change at all.

The one thing to watch if this is ever revisited: the flag is tested after every
indirect call site and after every direct call to a reporting function. Both sets
are statically known and, in the compiler, empty. In a program that does use
function values heavily the test is a load and a well-predicted branch, and it has
not been measured — there is no workload in the tree that exercises it.

## The swing is the derivation count, and one rejected fix should be reopened

The section below records the observation; this one explains it, and the
explanation was already in this file — "Why the type table grows" says the count
"tracks the *number of derivations*, not the program", because `take_snap`/`put_snap`
roll back the lifted functions, modules, specialisations and templates around a
discarded first pass **but not the table**.

That is the whole mechanism. The retry in `lower_prop_func` fires for a member
whose first pass read an *unsettled* sibling (`lstate.nplace`), so:

- perturbing `infer.mpl`'s `ctx` changes which members read an unsettled sibling,
- which changes how many members are lowered twice,
- which changes how many discarded derivations leave placeholder types interned
  permanently,
- which is why the count is **bistable** rather than noisy: the retry set is
  discrete, so a run lands in one basin or the other.

**Correction to that last point.** It first looked as though only `mplc.mpl` showed
the swing, because `half.mpl` and `compiler.mpl` came out identical between the two
sources — but that comparison used the *new* binary, and the new binary is
insensitive to the perturbation. Re-measured against the binary that is sensitive,
**every closure containing `infer.mpl` shows it**:

| input | sensitive binary + pre-prop `infer.mpl` | + prop-check `infer.mpl` | insensitive binary, either |
|---|---|---|---|
| `typecheck.mpl` | 6,463 | 2,736 | 2,735 |
| `half.mpl` | 6,064 | 2,344 | 2,343 |
| `compiler.mpl` | 6,457 | 2,730 | 2,730 |
| `mplc.mpl` | 6,468 | 2,741 | 2,741 |

So `half.mpl` is the cheapest reproducer, not `mplc.mpl`. And the two binaries are
**byte-identical** on inputs whose closure does *not* contain `infer.mpl`
(`lexer.mpl` 69,817 bytes, `types.mpl` 187,027 — identical), diverging only on
those that do. That is a narrower and less alarming statement than "two compilers
disagree": the divergence is confined to inputs including the module that was
perturbed.

**Method note, because it cost several wrong conclusions.** Replacing the harness
binary between two A/Bs invalidates the comparison across them. This file already
warns that stage-1 sources are read at run time, so a snapshot binary captures
stage 0 only; the same trap has a second form — a *stage 2* binary captures stage
1 at the moment it was built, so measurements taken before and after installing a
new `bootstrap/mplc.c` are not comparable. Fix the binary across the whole
question, not just within each pair.

**"Which table size is canonical" is the wrong question**, and it was worth
retiring: the table holds garbage whose quantity depends on retry accidents, so
there is no canonical size. Both artifacts contain everything load-bearing — emit
skips a placeholder-bearing type (`T.has_var`) — and differ in junk plus index
renumbering. The evidence for behavioural equivalence is the fixed point and the
byte-identical differential on `lexer.mpl` and `types.mpl`, *not* the extra
typedefs being dead: sampling the μ-alias typedefs in the larger artifact shows
some referenced once elsewhere and some not at all.

**What the bigger basin costs, measured.** Stage 0 lowering `mplc.mpl` in the
6,468-type configuration, with `MORPHL_PROGRESS=4`:

| MB | elapsed | Δ per 4 MB | depth | innermost |
|---|---|---|---|---|
| 121 | 236.6s | +27.3s | 38 | `types.mpl:cons` |
| 141 | 368.8s | +58.0s | 33 | `ir.mpl:found` |
| 153 | 442.2s | +8.5s | 26 | **`ir.mpl:find_ty`** |
| 157 | 504.1s | +61.9s | 116 | `ir.mpl:e_local` |
| 161 | 574.7s | +70.6s | 167 | `lower.mpl:cons` |

Three things to take from it. It is **not a loop** — it advances, so an earlier
8h15m run of the same job would have finished eventually rather than hanging.
`find_ty` appears *by name*, which is the linear scan this file already put at
~31% of calls. And the cost per unit of allocation rises monotonically while
`depth` climbs to 167, which is the non-tail recursion over the table that
CLAUDE.md flags as a stack hazard at this size.

The sharpest single number: **161.8M calls in 574.7s = 280k calls/sec**, against
the 2.34M calls/sec this file records for a whole-compiler emit. Same machine,
same interpreter, **8x lower call throughput** — that is what the junk costs.

## Rolling the table back: done, and it was the right target

**Result.** §9.3's table is now saved in `take_snap` and restored in `put_snap`,
alongside the lifted functions, modules, specialisations and templates that were
already being rolled back:

| | at `7fd95b7` | before | **after** |
|---|---|---|---|
| whole-closure table (`mplc.mpl`) | 1,470 | 6,468 | **1,404** |
| `half.mpl`, sensitive binary + pre-prop `infer.mpl` | — | 6,064 | **1,098** |
| `half.mpl`, + prop-check `infer.mpl` | — | 2,344 | **1,101** |

So the **bistability is gone** — the two basins, 3,720 entries apart, are now 3
apart, and that residual is real source difference rather than instability. The
table is **4.6x smaller** on the full closure and lands *below* the figure from
before the regression, which settles what the 4.3x growth this file documented
actually was: the placeholder types left behind by discarded derivations.

**The one line that made the earlier attempt fail.** It died with `nth: index out
of range`, and the recorded cause — `st.sltys` holds type indices and is not
snapshotted — was not it: `lower_prop_body` already brackets slots with
`take_slots`/`restore_slots`, so the enclosing frame's slot types all predate the
snapshot. The real hazard is in `lower_prop_func`:

    $decl und   $if again ($call put_snap (st, sn)) 0
    $decl fty   $call fn_ty (st, lf0)      <- reads lf0's interned *indices*

`lf0` is the function the discarded pass built, and `fn_ty` resolves its `params`
and `result` *through the table*. Roll the table back first and those indices
dangle. Computing `fty` **before** the rollback fixes it, because a `T.proto_ty`
is structural and survives; the second pass re-interns whatever it needs. The
other two rollback sites need no change — they read `v0.ty` and `b0.val.ty`, which
are already structural.

Why discarding is sound: every type the first pass interned was derived against a
placeholder, the tree that named it is thrown away, and nothing outside the pass
holds its index — `idx` is reserved *before* `take_snap` precisely so it survives.

**What it is worth beyond the size: unmeasured, and one attempt failed to test it.**
`find_ty` is a linear scan and was ~31% of calls, so a 4.6x smaller table ought to
be proportionally cheaper per intern. The obvious A/B — stage 0 lowering
`types.mpl`, same binary, `lower.mpl` swapped — says nothing, because that closure
barely exercises the effect:

| | table | time |
|---|---|---|
| with the rollback | 207 | 133.4s |
| without | 228 | 137.5s |

A 9% smaller table and a 3% time difference on one run each is noise. The reduction
only becomes large on the *whole* closure (6,468 -> 1,404), and stage 0 on that
takes hours, so the honest position is that the speed benefit is **not
established**. Two precedents in this file argue for leaving it that way rather
than assuming: interning identifiers was predicted at 1.4-1.7x and delivered 1.05x,
and devirtualising the alias thunks removed every indirect call in the compiler and
moved the clock not at all. The size reduction and the end of the bistability are
the results; treat any speed claim as untested.

**Method: three ways the thing under test changed underneath the measurement.**
All three happened while doing this one fix, and each produced a plausible number
that meant something other than what it looked like.

1. **A stale binary.** An A/B across two harness binaries is not an A/B. Fixing the
   binary *within* each pair is not enough; it has to be fixed across the whole
   question.
2. **The fix in the input rather than the compiler.** The first attempt to test this
   change measured nothing, because the binary doing the lowering was compiled from
   the old source while the change sat in `src/lower.mpl` — the *input*. Stage-1
   sources are read at run time, which makes stage-0 A/Bs trivial and stage-2 A/Bs
   treacherous, because a stage-2 binary freezes stage 1 at the moment it was built.
   To test a backend change, build a binary *from* the changed source and run that.
3. **Two concurrent jobs mutating the same file.** A throughput A/B that swapped
   `lower.mpl` between fixed and unfixed ran at the same time as the stage-0
   differential, so the differential compared a fixed `mplc` against an *unfixed*
   stage 0 and reported `lexer` and `parser` as DIFFERS. The giveaway was that
   `types` — emitted after the swap had been reverted — was identical. Nothing in
   the check could have caught it, because it never looked at what source it read.

The differential now fingerprints `src/lower.mpl` with `md5sum` before and after
and refuses to call the result valid if it moved. Worth doing for any comparison
that reads stage-1 source: it is the only thing that distinguishes "the two
implementations disagree" from "they were not given the same program".

**Superseded below.** The two sections that follow diagnose the instability and
record the measurements that led here; they are kept for the method, not as live
guidance.

**Reopen "roll the table back".** Of the three attempts recorded here, two failed
for reasons that generalise (a placeholder's interned entry is load-bearing; a
partitioned scan costs more per entry than it saves below ~50% placeholders). The
third — rolling the table back in `take_snap`/`put_snap` — failed with `nth: index
out of range` because `st.sltys` holds type indices and was not snapshotted. That
is a missing snapshot field, not a principle, and it is the fix that matches the
diagnosis exactly: the discarded pass's entries are garbage *by construction*.
Doing it would collapse both basins into one and remove the pathology.

**Now measured.** A counter on `lstate`, bumped at each of the three `put_snap`
rollbacks, compiled into a binary so the run finishes in seconds. Same binary,
same target (`half.mpl`), only the input's `infer.mpl` differing:

| input `infer.mpl` | retries | types |
|---|---|---|
| pre-prop | **7,370** | 6,064 |
| prop-check | **6,177** | 2,344 |

The retry count differs in the predicted direction, so discarded derivations
feeding the table is confirmed, and the `take_snap` fix rests on something real.

Two results that were *not* predicted and matter for how to read it:

- **The relation is not linear.** 1,193 extra retries yield 3,720 extra types —
  ~3.1 types per marginal retry against an average of 0.8 (pre) and 0.4 (post). So
  it is not the retry *count* that swings the table but *which* members retry: a
  rollback on a member with a large derivation interns many placeholder types, one
  on a small member few. That is why the table is bistable rather than noisy — the
  step is in the identity of the retrying members, not in a smooth total.
- **6,177 retries happen in the good configuration too.** The basin we are in
  still discards ~6,000 derivations, each leaving placeholder types interned
  permanently. So rolling the table back is not only about collapsing the
  bistability; it removes junk from both basins, which is the larger prize.

**Instrument note.** The first version of this counter printed each retry as it
happened, to watch a run that might not finish. That does not work: `print` is
stdout, stdout is block-buffered when redirected, and a run killed by `timeout`
discards the buffer — 25 minutes produced a 0-byte file. There is no stderr
intrinsic to write to (§8's documented gap; `panic` aborts), so incremental
visibility from *inside* stage 1 is not available at all. Either let the run
finish, or instrument stage 0, where `MORPHL_PROGRESS` writes to fd 2 with a raw
`write` precisely so it cannot be buffered or lost.

**Still unexplained, and both are measurements rather than guesses.** A binary
built from the old source plus one unused `ctx` field is *equally* sensitive to the
input (6,064 / 2,344, identical to the unmodified one), yet adding that same field
to the input reproduced the table-size change. Sensitivity of a *binary* and
sensitivity to an *input* are different axes, and an earlier isolation here
conflated them. Whatever makes the prop-check binary insensitive is therefore not
the field.

## The type table's size swings 58% on an inert edit

Standing item in this file: the whole-compiler type table holds ~6,300 entries
where the front end alone needs ~1,470, because §5.5 placeholders are interned
unconditionally and never removed, and ~47% of the entries are duplicates modulo
placeholder id. Two attempts to attack the placeholder side were tried and
reverted (above).

**A new fact, found by accident and confirmed by a single-variable A/B against a
fixed binary: adding one *unused* field to `infer.mpl`'s `ctx` block takes the
table from 6,468 entries to 2,736**, the emitted C for `mplc.mpl` from 69,769
lines to 67,289, and the μ-alias typedefs from 4,050 to 1,562. Nothing about any
program's meaning changes: the emitted C for `lexer.mpl` and `types.mpl` stays
**byte-identical to stage 0's**, the fixed point holds, and `mplc.mpl` emits zero
diagnostics either way.

| `infer.mpl` | table | emitted lines | typedefs |
|---|---|---|---|
| committed | 6,468 | 69,769 | 4,050 |
| + one unused `ctx` field | 2,736 | 67,289 | 1,562 |
| + the §4.10 prop check (which also adds a `ctx` field) | 2,741 | 67,791 | 1,565 |

The third row is what found it. The prop check happens to add a field to `ctx`,
and the drop was initially mistaken for an effect of the check — the isolation
above is what showed the check contributes only its own 502 lines.

**Do not read this as a 58% win to bank.** What it says is that the junk half of
the table is *unstable*: its size is a function of an irrelevant detail of one
block's field count, which means `intern` is sensitive to something it should not
be. The mechanism is **not known**. `ctx` is mentioned by nearly every function in
`infer.mpl`, so its interned identity is load-bearing for a large share of the
table, but why perturbing it should *halve* the placeholder duplicates rather than
shift them is exactly the question. Until that is understood, the smaller table is
a coincidence that happens to be correct, not a design.

The lesson for method: this was found because a line count moved in the wrong
direction and got chased instead of accepted. A 1,978-line *decrease* from a
change that only adds code is the kind of discrepancy worth three minutes of A/B.

## Hypotheses tested and rejected

Recorded so they are not retried blind.

- `IR.find_ty`'s linear scan (hash made it *worse* at 94 types; at ~900 a stored
  digest measured no better — in stage 1 a list walk costs one call per cell
  regardless, so only *skipping* the walk can pay)
- `append_ty`'s O(n) rebuild — **this rejection was wrong**, and it is the best
  example in this file of the wrong instrument. It was tested on the *clock*
  (141s vs 135s) and dismissed, but the cost was never time: it was T² cons
  cells, a fifth of everything a run allocated, and the binding constraint is
  the cap. See "The type table was quadratic" below.
- `T.unroll` as a hot spot *before* it was memoised (507 real unrolls of 4,480)
- `check_unique` (stubbed at full scale: still OOM)
- the μ-alias scan (identical block count with and without)
- the group-retry predicate (old self-only test also OOMs)
- module reloading as a leak (**exactly 2 loads per module**, no cascade)
- `lookup` scan width growing with program size (flat at ~16.8)
- devirtualising the alias thunks as a *speed* change (see above: 121 indirect
  calls removed, wall time unmoved)

## `T.same` on unions was 76% of the compiled compiler, and canonical order made
## the set comparison unnecessary

Taken on the tree at `5200da0` plus the `$if`/`$set` union-slot fix, with
`perf record -g` on `cc -O2 -g -fno-omit-frame-pointer` of `bootstrap/mplc.c`.
This is the first profile of the *compiled* compiler by time rather than by
allocation, and it is cheap — one 160s run against stage 0's ninety minutes — so
it should be the first instrument reached for from now on.

`mplc src/mplc.mpl`, 694,928 samples:

| symbol | before | after |
|---|---|---|
| `same` | 56.90% = 90.7s | 48.10% = **42.5s** |
| `mem_ty` | 13.06% = 20.9s | **absent** |
| `same_set` | 3.33% = 5.3s | **absent** |
| `tys.length` | 1.73% = 2.7s | **absent** |
| `same_tys` | — | 8.84% = 7.8s |
| `reaches` | 13.03% = 20.7s | 25.17% = 22.2s |
| `find_ty_at` | 2.53% = 4.0s | 4.73% = 4.2s |
| **whole emit** | **159.5s** | **88.3s** |

**1.8x, and the output is byte-identical** — 68,592 lines, `cmp` clean, which is
the only check that matters here: if a positional walk had disagreed anywhere,
`intern` would have handed out a different index and every `mpl_tN` after that
point would have moved.

The mechanism, and the arithmetic that confirms it. §3.6 makes a union a *set*, so
`same` compared two unions with `same_set` — a length check plus `subset_tys`,
which is one `mem_ty` per member and one `same` per candidate: O(n·m) on members
that may themselves be big unions. But **a union is now canonically ordered by
construction**: `t_union` is the only caller of `raw_union` and always passes
`sort_tys`. So `same_tys`, the positional walk already used for groups, `$func`
parameters and `$overload` candidates, answers the same question in O(n).
Predicted saving 69.3s, measured 71.2s — 3%.

Two things worth carrying:

- **The canonical order was introduced for §7.5's discriminators, not for this.**
  Making the member order part of the type so a tag belongs to the type rather
  than to the writing happened to make set comparison redundant. The speed was
  found afterwards, by profiling, not predicted.
- **`find_ty_at` was 2.53%, so the type-table *scan* was never the problem.** That
  is the fifth time in this codebase a structure's scan length was suspected when
  the cost was the price of one comparison — `IR.find_ty`, `append_ty`, `T.unroll`,
  `Scope.findLocal`, and now this. The scan still drives the O(T²) `same` calls
  (`intern` compares against every entry), but halving `same` is what paid.

`reaches` is now the largest single non-`same` cost — 22.2s, unchanged in absolute
terms and only larger as a share because the total shrank. It is `lower.mpl`'s
repeated graph reachability with a list-based `seen`, used to find §6a's strongly
connected components; Tarjan computes them in one pass. That is the next lever, and
after it `intern`'s O(T²) `same` calls, which want a structural hash rather than a
scan — note that holding the table newest-first was already tried and cost 30%,
because a hash is not a scan and that attempt was.

## §6a's SCC search ran two depth-first searches per *pair*, not per node

Same tree, same instrument, immediately after the `same` fix above.

`find_groups` walked `i` over all n functions, `scc_of` walked `j` over all n, and
each pair called `reaches` **twice** — so 2n² depth-first searches over the tail-call
graph, each one scanning the whole edge *list* per visited node. At n = 2,480 that is
**12.3 million** searches to find three groups.

Mutual reachability is an intersection, so it needs two searches **per node**, not per
pair: `j` is in `i`'s component exactly when `i` reaches `j` and `j` reaches `i`, and
"reaches `i`" is forward reachability on the edge list turned around. `reach_from`
accumulates the reachable set instead of answering one question about it, `rev_edges`
builds the reversed list once, and `scc_of` becomes two `mem_int` tests.

| | emit `mplc.mpl` | output |
|---|---|---|
| pairwise `reaches` | 86.5s | 68,644 lines |
| per-node `reach_from` | **62.7s** | 68,644 lines, **byte-identical** |

2n² searches → 2n, a 2,480x reduction in search count for 1.38x on the whole run —
`reaches` was 22.2s of 86.5s and it is now absent from the profile. Predicted 64.3s,
measured 62.7s, within 2.5%. `q1 == q2` byte-for-byte is the check that matters: the
same three components are found, so §6a contifies exactly what it did before.

Each search is still O(V·E), because `reach_edges` rescans the edge list per visited
node; grouping edges by source into an adjacency list would make it O(V+E). That was
**not** done, because after this change reachability does not appear in the profile at
all and there is nothing left to win there.

### Where the compiled compiler spends its time now

62.7s total, after both fixes (159.5s → 62.7s, **2.54x**):

| symbol | share | absolute |
|---|---|---|
| `same` | 64.24% | 40.3s |
| `same_tys` | 11.86% | 7.4s |
| `find_ty_at` | 6.46% | 4.1s |
| `has_var` | 2.57% | 1.6s |
| `lookup` | 1.57% | 1.0s |
| `cv_eq` | 1.45% | 0.9s |
| `find_mdone` | 1.10% | 0.7s |

Type comparison is **76%** again, and now it is unambiguously `intern`: the table is
scanned with `same` against every entry for every type interned, so it is O(T²)
comparisons with T = 6,348. `find_ty_at` at 6.46% is the scan *loop*; `same` is the
comparisons it asks for.

The fix is a **structural hash** cached on the type, making interning O(1) expected —
and note that this is *not* the thing that failed before. Holding the table
newest-first was tried and cost 30%, because it reordered a scan whose hot entries
(`Int`, `Str`, unit, the booleans) are interned first and so sit at its head. A hash
does not scan at all, so that failure does not transfer. Count it before believing it
anyway.

## A structural hash on every type: `intern`'s comparisons, 4.3x cumulative

Measured first, for once, and the measurement is what shaped the design. An
instrumented `emit_diag` counting `find_ty` calls and scan steps over `mplc.mpl`:

| | |
|---|---|
| `find_ty` calls | **1,199,073** |
| scan steps (`same` calls from the table) | **275,020,404** |
| average scan length | **229** of 6,348 entries |
| cost per comparison | **146 ns** (40.3s / 275M) |

146 ns says the comparisons were not cheap tag checks: the table is mostly *block*
types, so `same` went into `same_fields`, which does an `eq_str` per field name and
recurses into field types. So every type now carries a structural hash and `same`
settles a mismatch with one integer compare.

| | emit `mplc.mpl` | output |
|---|---|---|
| before (per-node reachability tree) | 62.7s | |
| with the `h` field but the old `same` | 68.2s | |
| with the hash guard | **37.4s** | 69,244 lines, **byte-identical** |

The `h` field costs **5.5s** on its own — every type value is one word bigger and
every constructor computes it — and the guard saves **30.8s**. Net 1.68x, and
**159.5s → 37.4s, 4.26x** over the three changes.

**The soundness condition is one-directional and it decided the whole design.**
`same (a, b)` must imply `hash_of (a) = hash_of (b)`; the converse need not hold,
since equal hashes only cost a fallthrough to the structural walk. So the hash is
built from a deliberate *coarsening* of what `same` compares, and anything `same`
ignores is excluded:

- `frame` is **not** hashed — `same`'s `func` case does not compare it, so two
  functions differing only in §5.3a's closure flag are one type.
- a field contributes its name's **length**, not its name — equal strings have equal
  lengths, so this cannot separate an equal pair.
- a prop contributes its value's **tag**, not its value — `cv_eq` requires matching
  tags, and the payload is left out rather than audited.
- a prop's `ty` is not hashed at all, because `same_props` does not compare it.

**The one real bug the audit found was intersections.** §3.6 makes an intersection a
set and it is deliberately *not* canonicalised — unlike a union, which `t_union`
sorts — so `same` compares intersections with `same_set`, order-insensitively. A
positional fold would have given two *equal* intersections different hashes, interned
one type twice, and had the backend lay out two C structs for it. `hash_tys_comm` is
a commutative fold for that case alone. It did **not** show up in the byte-identity
check, because reordered intersections do not arise while compiling the compiler —
which is exactly why it needed reasoning rather than a test run. `types_test`'s
`t66`–`t69` pin it, along with the `frame` exclusion.

Two smaller notes. `hash_of` names every compound tag rather than using a catch-all:
§4.7 narrows a catch-all to the *union* of what is left and §5.1 can only project a
common prefix, but `h` sits at a different position in each member, so `t.h` on that
union does not typecheck. And `same` had to be split into a guard plus `same_deep`
placed *after* it, because §4.10's source order will not let the guard name a
declaration below it.

### Where the compiled compiler spends its time now

37.4s, and the shape has changed — the top entry is a **contified group**, §6a
having folded `same` and `same_deep` into one function with a dispatch loop:

| symbol | share | absolute |
|---|---|---|
| `mpl_grp1` (`same` + `same_deep`) | 49.10% | 18.4s |
| `find_ty_at` | 13.10% | 4.9s |
| `hash_of` | 9.88% | 3.7s |
| `same_tys` | 5.63% | 2.1s |
| `has_var` | 5.24% | 2.0s |
| `lookup` | 2.84% | 1.1s |
| `find_mdone` | 2.02% | 0.8s |

**The constant factor is now close to the floor for a linear scan, and what is left
is the scan.** 275M iterations at ~65ns each is the call into `same`, two `hash_of`
dispatches and an integer compare — there is no structural walking left to remove.
Going further means reducing the *number* of iterations, which is a different change:
either cache each type's interned index on the node (a `$mut` field set on first
intern) or bucket the table, which needs integer arrays that BOOTSTRAP §2 does not
give stage 1 — the root block's arrays are monomorphic at `Str`.

## Rejected: caching the interned index on the type node

Built, measured, reverted. Recorded because the reasoning that motivated it is
appealing and wrong, and the shape of the error is reusable.

The idea: give every type a `$mut $alloc` cell holding its §9.3 index, so a lookup
is a field read instead of a 229-entry scan. Copying a type copies the *reference*
(§7.3), so every copy of one node shares one cell — the hash-consing arrangement
a compiler normally uses.

| | emit `mplc.mpl` |
|---|---|
| cache cells present, compiler without the cache | 34.9s |
| the cache in use | **37.1s** |

**Slower by ~2.2s**, with `c1 == c2` byte-identical so it was always *correct*. The
hit rate says why:

| `ty_find` | count |
|---|---|
| cache hits | 40,818 |
| cache misses | 880,947 |
| **hit rate** | **4.4%** |

**`ty_find`'s job is interning, and interning is by nature a question about a node
that has just been built.** Lowering derives a type bottom-up — `t_block (…)`,
`t_ref (…)` — and *then* asks whether it is already known. The node handed in is
therefore fresh every time and its cell is empty every time, so the cache pays an
allocation per type constructed and answers 4.4% of the lookups. A node cache can
only help *repeated lookups of a stored node*, which is `emit`'s pattern —
`IR.find_ty (ts, t.result)`, `(ts, xs.head.ty)`, where the node came out of the
table — and that is at most 279,583 of 1,200,953 lookups, 23%.

So the split measured beforehand was read the wrong way round. 921,370 of the
lookups being in `ty_find` said "cache here"; what it actually meant was "these are
the lookups a node cache cannot serve". **Count the hit rate, not the call count** —
a cache's value is in the hits, and the two numbers can point in opposite
directions.

Extending it to `emit` was not done. The cell cost is already sunk at construction,
so emit's reads would be upside — but ~4.2s of scan against a −2.2s floor lands
inside this box's noise (the same compiler measured 37.4s and 34.9s on comparable
input), and it needs `tsafe` plumbed through `IR.program`, which is the short-call
arity trap.

**What interning actually wants is a content-addressed map**, hash to bucket, which
is O(1) rather than a 229-entry scan. That needs integer arrays, and BOOTSTRAP §2
keeps the root block's arrays monomorphic at `Str`, so stage 1 cannot express one
today. That is the honest blocker, and it is a §8/BOOTSTRAP question rather than a
lowering one.

For the record, the staleness rule was sound and is worth keeping if this is ever
revisited: `tsafe` is the minimum `ntypes` the table has ever been rolled back to,
and a cached index is trusted only below it, because §5.5's snapshot truncates the
table and every index at or above a rollback target is handed out again.

## Per-module headers: measured as worthwhile, attempted, reverted

The whole-program header is 249 KB of the compiler's ~1.9 MB of emitted C, and every edit
regenerates it, so every output recompiles. A header per module would fix that, and the
measurement says the share each module needs is small — distinct struct names mentioned per
output, against 674 in the table:

| module | share | module | share |
|---|---|---|---|
| `lower` | 41% | `types` | 11% |
| `emit` | 28% | `parser` | 10% |
| `main` | 28% | `ir` | 9% |
| `infer` | 26% | `verify` | 8% |
| `compiler` | 5% | `lexer` | 5% |
| | | `prelude` | 0.3% |

The median module needs about 10%, and those are the types each *body* mentions — a header
needs only what its **exported signatures** name, so smaller again. Crucially a module's
header would depend on that module's code alone, because a struct's name comes from the
type's content: editing `emit.mpl` could not change `types.h`.

**Three of the five pieces worked.** Per-type include guards (`#ifndef mpl_tN_D`), which are
what make a type definable in several headers — sound precisely because a content-derived
name means two definitions under one guard *are* the same definition. A per-module type
collection (`tys_of_mod`), walking every node's `ty`, every slot and every signature. And the
restructuring itself: `mpl_rt.h` for the runtime, §4.16's declarations and §6a's driver; a
`<mod>.h` and `<mod>.c` per module; `#include` lines emitted per output, with `join_files`
dropping them for a single-artifact target, since concatenating *is* inlining an include.

**It failed on the transitive closure, and that is the thing to get right first.** Compiling
the result gave **3,196 `unknown type name` errors**. `tys_of_mod` collects the types a module
*mentions*, but a struct definition names its field types, so those need a forward
declaration present too — the set has to be closed over **both** by-value and pointer edges,
and `emit_struct_at` closes only the by-value ones (which is all it ever needed when one
header held every type). `emit_fwd1` was also left unguarded, so a repeated `typedef struct X
X;` is an error in its own right.

### Second attempt: both fixes made, and a third defect underneath

Both fixes were then made and are sound in isolation:

- **The guards were split into `_F` and `_D`.** A forward declaration and a definition are
  *different* guards for one type, because a header that needs only a pointer emits the
  typedef and not the struct — sharing one key suppresses the definition where it is wanted.
- **`close_tys` closes the set over every edge that requires a declaration** — a block's
  fields, a group's items, a union's members, a reference's pointee, an array's element, a
  `μ`'s body — to a fixed point, terminating on set *size* because the set only grows and is
  bounded by the table. §5.5 makes the reference graph cyclic, so a size test is the right
  termination condition rather than a visited check.
- Checked against an independent analysis of the same graph: for `effect.mpl`, 22 types with
  `prelude` 12, `effect_util` 6, entry 8; for `parser.mpl`, 221 with `lexer` 82, `prelude` 12,
  entry 154.

The errors fell from 3,196 to **2,735** and changed character. The remaining one is not
completeness but **ordering**: a header defines a struct with a pointer field whose typedef
is emitted in a *later* header — `mpl_t95655782043184525` is used at line 440 and declared at
2076. Separate compilation would be fine, since each header emits its own closure's typedefs
before its own definitions; the *concatenated* form is not, because header A's definitions
precede header B's declarations.

Two things follow for whoever picks this up. `mpl_rt.h` names types in §4.16's extern
declarations and §6a's driver signatures, so it needs the closure of *its own* content — the
restructure removed all type emission from it without accounting for that. And the
concatenated and split forms want *different* orderings, which the single ordering
`join_files` produces cannot satisfy: every declaration in the program must precede every
definition for concatenation, while a header must be self-contained for separate
compilation. Emitting all forward declarations in `mpl_rt.h` would fix the ordering and give
up the incrementality, since that file would then change whenever any type is added.

Reverted again, for the same reason as the first attempt: it emitted C that did not compile.
The tree is at 237/237. The measurement above still says the feature is worth having; what it
needs is that ordering question settled *first*, not another round of patching.

One design decision from the attempt is worth keeping whatever comes next. Emitting the
`#include` lines rather than leaving them to the build is right: a file that names its own
dependencies can be handed to any C compiler, and the single target that cannot use them is
the one that does not need them. §6a's driver has to stay whole-program regardless, because
its pending block is shared *state* like `mpl_argc` — a copy per file would break a chain
that crosses one.

## Where a compile's time goes, and what that says about caching it

The one number that orders the incremental-compilation work, on `src/types.mpl` through
stage 0:

| driver | phases | time |
|---|---|---|
| `lower_dump.mpl` | parse + infer + lower + **verify** | 47.7s |
| `emit_c.mpl` | parse + infer + lower + **emit** | 60.9s |

So **emit is at most 22% of a compile** — less than that, since the 47.7s includes a verify
pass the 60.9s does not — and parse + infer + lower is about 80%. Caching a module's
*emitted C* therefore buys a fifth of the compiler's own time plus whatever `cc` costs; it
cannot buy the rest. What would is caching the **interface** a module presents to its
importers, which §3.3 already makes a first-class thing (`check_file`'s type *is* every
top-level name with its solved type) and §5.5 already makes serialisable (a de Bruijn binder
carries no name, so a type needs no relocation on read and re-interns to the same entry
because interning is by `T.same`).

Two things still stand in the way, and neither is a performance question:

- **The IR names a function by a flat whole-program index.** `e_global` carries `fn`, a
  position in the function table, so two independently lowered modules would collide. The
  emitted *name* has not had this problem since it became `mpl_f<mod>_<rank>`; making the
  tree agree with the name is finishing that work rather than new machinery. The type table
  has the same shape of problem — an interned index is a whole-program position — so a
  cached fragment has to carry its types structurally and re-intern on load.
- **A `$template` exports its *body*, not a type.** §10.7 checks it at the
  specialization site. `P.list` is a `$template`, so **prelude's interface includes
  prelude's body and everything imports prelude** — a prelude change is genuinely a
  whole-program change. That is correct rather than broken, and it costs nothing in
  practice: prelude checks in 0.07s, so it is the one module simply not cached. It sets
  the shape of the payoff: editing a leaf (`emit.mpl`, `lower.mpl`) is one module,
  editing `types.mpl` re-checks its importers, editing `prelude.mpl` is everything.

  A non-scalar `$prop` was listed beside the template here and does not belong. Its
  value is `cv_opaque` in the block's type, which is summarisable and which `tyio`
  writes; lowering keeping the prop's *source* (`lstate.mods`) is a backend matter and
  not part of the interface.

### Step one: linkage made local

`is_exported` used to be a whole-program answer — `gref_of` walked every function body
collecting global references and `xmod_add` exported any whose module differed from the
referrer's. That is finer than the local rule (235 of 1,298 functions exported) and finer is
the defect: a module's emitted text depended on who called it. Demonstrated by A/B against a
fixed binary, on two programs differing only in the entry file:

```
$decl main $func () $if ($call P.not (false)) 7 0                        # a
$decl main $func () $if ($call P.or ($call P.not (false), false)) 7 0    # b
```

Under the old rule `prelude.c` differs between them — `mpl_fprelude_3 /* or */` is `static`
in `a` and external in `b` — which is exactly the dependency a per-module cache cannot have.
Under `IR.fn.pub` (set at the two places lowering builds a module member) the two outputs are
byte-identical, and `zig build test-stable` is that check. It also removes emit's second full
tree traversal; `xt_of`'s, for §4.16's symbols, is now the only one.

The price is `cc`'s, not morphl's. The compiler is the worst case for the new rule — it is a
library of modules, so **1,258 of 1,290** functions are members against the old rule's 235,
and only the 32 lifted lambdas and §3.3 effect functions stay `static`:

| whole compiler | old rule | local rule |
|---|---|---|
| emitted C | 2,027,093 B | 1,994,240 B |
| `static` definitions | 2,147 | 85 |
| `cc -O2` | 11.4s | 13.3s |
| binary | 995 KB | 1,145 KB |
| emitting `types.mpl` | 0.23–0.26s | 0.22–0.23s |

The text is slightly *smaller* — `static ` leaves 2,062 lines and prototypes move into the
header instead of being duplicated per output — `cc -O2` costs 17% more and the binary 15%
more, because nothing can be internalised or dropped, and run time does not move. And the
direction is not uniform: `types.mpl` as an entry file goes from 29 of 212 exported **down**
to 4, since its top-level `$decl`s are entry-file globals and nothing imports the entry file.

The check that no codegen changed: emitting `types.mpl` with each binary gives 10,448 lines
either way, and all 102 differing lines are one `static`/non-`static` pair each plus the count
comment. Three-pass regeneration reached its fixed point at pass 2 (`r2 == r3`), as a change
that alters output rather than only naming must.

### Step two: naming made local

Step one made a function's **linkage** a property of the function; this makes its **name**
a property of its source. Six identities were drawn from arrival order — the emitter's
temporary counter, the group index, a `$specialize`'s module, a `$prop`'s `cv_opaque`, a
props-bearing block literal's module, and a member's rank — and `CLAUDE.md` has the full
table and the reasoning. The measurement side:

- The decisive probe is **load order**, not contents: two programs sharing `lexer`,
  `parser` and `prelude`, with the extra import placed *before* the shared ones so every
  counter in lowering is at a different value. Placed *after*, the shared modules are
  lowered first in both and match trivially — that version of the probe reported success
  and meant nothing.
- Residue over the six fixes, on `lexer.c` + `parser.c`: whole output → 88 lines → 58 →
  6 → **0**. Each fix was located by classifying the diff rather than by reasoning about
  it.
- `prelude.c` still differs between the two programs, and that is correct: it owns the
  `P.list` specialisations and the larger program needs more element types. 23 of 39
  functions shared, **zero renamed** — the text grows by gaining instantiations, never by
  relabelling. §4.9 makes the instantiation set a whole-program fact; only its *naming*
  had to stop depending on the program.
- Emitted whole-compiler C: 1,872,192 bytes without the member-rank change against
  **1,876,011** with it, so content-derived member names cost ~0.2% here — far less than
  the +24% the struct and function renames cost earlier, because a prop index is short.

**Two process failures worth more than the numbers.** Reusing `r1`/`r2`/`r3` as artifact
names across two regeneration runs mixed binaries from different trees into one
comparison, and produced an elaborate and entirely false story about self-compilation
oscillating with period 2. And `cc ... | head; echo $?` reported `head`'s status, so a
compile that failed read as one that passed. A regeneration script now uses fresh names
per run and tests `cc`'s status explicitly. Both traps are already in `CLAUDE.md`; both
were walked into anyway.

### What a per-module interface cache is worth, measured before building one

Inference is the phase a cached interface skips, so the decomposition that matters is
`typecheck.mpl` (parse + infer, no lowering) per module against the whole closure, under
stage 0. Each figure includes the module's imports, so the third column subtracts them:

| module | closure | own body |
|---|---|---|
| prelude | 0.07s | 0.07 |
| lexer | 0.26s | 0.19 |
| parser | 0.99s | 0.73 |
| types | 2.63s | 2.56 |
| ir | 3.98s | 1.35 |
| verify | 5.33s | 1.35 |
| fold | 4.18s | 0.20 |
| infer | 8.27s | ~4.7 |
| emit | 9.45s | ~4.5 |
| compiler | 23.78s | ~8.1 |
| **mplc (whole)** | **26.85s** | 3.07 |

The marginals sum to ~26.8s against the whole closure's 26.85s, so **inference is
additive** — there is no superlinear cross-module blow-up, and skipping unchanged
modules' bodies captures nearly all of it. Re-inferring the worst single leaf is 17% of
the full run, about **6x**.

**An earlier version of this measurement was wrong and nearly got built on.** Nine
modules compiled independently summed to 6.25s against the whole closure's 36.05s, and
the 5.8x gap was read as cross-module cost. It excluded `compiler.mpl`, which carries
**634 of the whole program's 636 types** — the other two are `mplc.mpl`'s own. It is the
aggregator, not a leaf, so that was the whole program compared against its parts. Adding
it takes the union of leaves to 657 types and leaves **2** types in the closure that no
module produces alone. The real combination premium is 463 → 636, **1.37x**; the
"2.3x the sum" figure recorded earlier is dated, as that note says itself.

That comparison is only possible because step two made struct names content hashes: type
sets from *separate* compilations can now be compared by name.

**An interface needs nothing but the type, and the paragraph that used to stand here
said otherwise because of a bug in my own probe.** `check_source` takes
`(src, base, path)`; called `(src, path, …)` it resolves every `$import` against a *file*
instead of a directory, `read_module` answers "", and the import's type comes back `⊥`
with no diagnostic. From that one slip came three recorded conclusions — that an
`$import`'s field type is `!`, that a `$specialize`'s is (`tys:!`), and therefore that
the interface is not the type but inference's unexposed `cx.mods` registry plus a
per-member tag for the ~5% of members that are a `$specialize`, `$template` or `$import`.

All of it was false. Checked with the arguments the right way round, prelude's interface
taken directly and taken through an `$import` serialise to the **same 280 bytes**, props
and `copaque` identities included, and a `$specialize`'s type is the specialised block
with its props. `tyio` already writes down what a cache needs.

What survives is the §10.7 point, which is about a template's *body* rather than its
type: a module exporting a `$template` exports the body, because the body is checked at
the specialization site. There is one such module (`prelude`) and it checks in 0.07s, so
not caching it costs nothing.

The same slip had `tyio_test` round-tripping interfaces whose imports had all failed, so
its type counts were understated — lexer 73 → **83**, parser 120 → **153**, types 161 →
**219**, ir 90 → **136**, all still round-tripping clean. The larger input then found a
real defect: the chunk joiner put its recursive call inside a `$decl` block, which §7.7
makes a real frame, and `types.mpl` died with "call depth limit exceeded at 8799 nested
calls". `emit.mpl`'s joiner is split into four functions to keep every call in tail
position and carries a comment saying why; this one now is too.

### The interface cache, wired and measured

`infer.mpl` can load a module's interface from disk instead of inferring it. Off by
default (`cx.cdir` empty), because §9 makes the build a program and whether to cache is
the build's decision; `src/cached_check.mpl` is the build that turns it on.

| whole closure (stage 0) | time | vs uncached | hits/misses |
|---|---|---|---|
| uncached | 27.90s | — | — |
| cold, populating | 42.46s | 1.5x slower | 0 / 10 |
| warm, unchanged | **10.39s** | **2.7x** | 10 / 0 |
| warm, one leaf edited | **14.00s** | **2.0x** | 9 / 1 |

**Two wrong designs preceded this, and each was found only by measuring.**

**The encoding had no sharing.** A type is a tree and a module's interface mentions the
same types once per signature, so writing each as a tree gave `ir.mpl` a **792 KB**
interface against a 50 KB source, and `types.mpl` 560 KB — 1.43 MB over the closure.
Reading that back cost *more* than inferring, so the cache hit and lost: 12.56s cold
against **15.68s warm**. Back-references (`R<n>` for a type already written) took the
total to **32 KB, 44x smaller**, and `emit.mpl` warm from 15.68s to 6.62s. `ir`'s closure
has 136 distinct types; the information was always small.

Writer and reader number types identically because both register a type **after** its
children, so a child can never reference its parent — sound precisely because §5.5 makes
recursion explicit as `μ`, which makes a type a finite tree.

**The key was on the import's source, not its interface.** `compiler.mpl` imports
everything, so adding a *comment* to `emit.mpl` changed `emit`'s source hash, hence
`compiler`'s key, hence a miss on the most expensive module in the program: editing one
leaf cost 24.06s against 24.53s uncached — no gain at all. Keying on each import's
serialised **interface** hash fixed it (9 hits, 1 miss), because a comment does not move
an interface. It also deleted the separate fingerprint walk, which had been re-reading
and re-parsing the whole closure on every run.

**And the first interface-keyed version gave the saving straight back.** Computing a
module's own interface hash by re-running `show_ty` — chosen deliberately so the hit and
miss paths would agree by construction — cost one serialisation per module per run and
took warm from 8.52s to 24.12s. The hash is free on both paths: on a hit the string was
just read, on a miss just written. `iface_read` returns it alongside the type.

**Against the ~6x predicted from inference being additive, this is 2.0–2.7x.** The
prediction assumed skipped inference was free to replace. It is not: ~234 KB of interface
is deserialised on every run by a byte-at-a-time reader under stage 0, and the entry
file's own work is never cacheable. Both are interpreter costs of the kind stage 2 removes
~20x of, so the same cache compiled should look better — unmeasured, and not claimed.

`prelude` is deliberately not cacheable: §10.7 makes a `$template`'s body part of its
interface and a type cannot carry a body. Its importers key on its **source** hash
instead, which is conservative in the right direction — a comment in `prelude`
invalidates everything, and §10.7 makes a prelude change whole-program anyway.

### The cache compiled: the gap was interpretation

| whole closure | stage 0 | compiled | speedup |
|---|---|---|---|
| uncached | 27.90s | 0.84s | — |
| cold, populating | 42.46s | 1.278s | 1.5x slower |
| warm, unchanged | 10.39s | **0.142s** | **5.9x** |
| warm, one leaf edited | 14.00s | **0.314s** | **2.7x** |

Inference being additive predicted ~6x; under stage 0 the cache gave 2.7x, and the
shortfall was attributed to the byte-at-a-time reader and the non-cacheable entry file.
Compiled, warm is **5.9x** — so the attribution was right and the remaining gap was
interpretation, not design.

The edit case is 2.7x for a structural reason rather than an implementation one: editing
`emit.mpl` means re-inferring it, and `emit` is one of the two costliest modules in the
closure. You cannot skip work on the file you changed, so 0.314s is near the floor for
that edit.

Cold stays 1.5x slower in both, which is the one-off cost of populating.

### `mpl_init`'s module order was derived, and derived wrongly

Measuring the cache compiled is what found it. The benchmark crashed with **SIGFPE**
before printing: `mpl_init_infer()` ran before `mpl_init_types()`, so an `infer`
top-level `$decl` reached `types.mpl`'s `hmix` and computed `mod hmod` while that static
was still zero.

`mods_of` takes the order a module's functions *first appear* in the function table, and
the comment on it claimed that was §4.14's dependency order because "a module a module
imports has a lower first index". **The reverse is true.** A module's own `$import`
member reserves its index *before* the imported module's members are lifted, so an
importer always sorts ahead of its dependency — every initialiser ran before the ones it
depended on. Latent since `1311b42`; `mplc` escaped it only because `compiler.mpl`'s own
statics happen not to touch another module's during init.

`IR.program` now **carries** `mods` — the order in which each module's loading completed,
appended in lowering right after `force_props` returns, which is dependency order because
§4.14 finishes a module before the importer's next member. `emit_mod_calls` walks that,
filtered to modules that have an output so a call can never name an undefined
`mpl_init_<mod>`.

Ordering by *highest* index was the tempting shortcut and is wrong: for a module whose
last top-level item is an import, the importer's maximum index is lower than its
dependency's. The order has to be recorded, not inferred from indices.

`fold.mpl` carries the new field, which is the fourth rebuild site this stretch has
needed threading — after `pub`, `nmod` and `file`.

### A premise worth checking: the missing-module diagnostic

The plan listed "make a missing module report a diagnostic" as a small fix with
disproportionate value, on the grounds that `read_module` returning `""` produced a
silently empty module and that silence was what let four false claims survive four probes.

**The premise was wrong.** A missing module reports with a span and the resolved path, and
always did. The silence was the *drivers* throwing `r.errs` away — printing `T.show` of a
type or a round-trip count and never looking at the diagnostics. The lesson belongs to the
probe discipline already recorded here, not to the compiler.

Checking it found a real adjacent bug, though. `read_file` answers an option and both
passes flattened it to a string, so an unreadable file and an **empty** one were the same
case — and §3.3 makes an empty file a valid empty block, so importing one reported
"cannot read" for a file read perfectly well. Fixed in both passes;
`fixtures/empty_import.mpl` pins it.

### Where a compiled build actually spends its time, and the type table's trie

**Every phase share recorded above this point came from stage 0, and they do not
transfer.** Measured compiled, on the whole closure:

| phase | time | share |
|---|---|---|
| parse + infer | 0.82s | 2.0% |
| **lower** | **38.33s** | **94.6%** |
| verify | 0.62s | 1.5% |
| emit | 0.74s | 1.8% |

So "inference is ~80%" and "emit is at most 22%" are stage-0 facts. Under the
interpreter, `lookup`/`eval`/`bindParams` dominate and inference really is most of
parse+infer+lower; compiled, that overhead vanishes and **lowering is essentially the
whole compile**. This also re-reads the entries above correctly: "emitting the whole
compiler 159.5s -> 37.4s" was always parse+infer+lower+emit, and `T.same`'s hash guard,
the SCC fix and interning were all *lowering* costs. The file had been measuring
lowering and calling it emit.

It also means the interface cache's 5.9x is 5.9x of 2.0% — a full warm rebuild goes
38.69s to ~37.99s, **1.8%**. The cache works as measured; applying its speedup to a whole
build was wrong.

**`perf` on the compiled binary put 77.9% of lowering in interning**: `same` 28.9%,
`find_ty_at` 14.8%, `hash_of` 12.3%, `same_fields` 10.1%, `same_props` 7.0%, `same_tys`
4.8% — and `find_ty_at`'s callers are `find_ty` <- `ty_find` <- `intern`. With 1,199,073
lookups over an average scan of 229 of 6,348 entries, the scan alone is 275M comparisons.

**A hash trie over the table took lowering 41.4s -> 27.4s (1.51x) and the pipeline
40.5s -> 28.5s (1.42x)**, with the emitted C **byte-identical** on `lexer`, `types`,
`parser` and `ir` — the only check that counts, since §9.3 makes an index a type's
identity and one disagreement renames every `mpl_tN` after it. `find_ty_at` is gone from
the profile.

Three things about it. It is an *index*, not a replacement: the banker's queue still
answers `ty_at` and `all_types`. It is persistent, so §5.5's `put_snap` restores it by
restoring one reference — and omitting that restore would leave the index naming types a
rollback discarded, handing back an index past the end of the table. And the buckets are
**1,021**, not 1,024: `hash_of` answers a small per-tag constant for each of the nineteen
leaf types, which bucketing on the low bits directly would pile into one bucket.

**The prediction was 2.5x and the result was 1.42x, and the post-trie profile says why.**
The `same` family is still 65% — `same` 24.0%, `same_fields` 15.9%, `same_props` 11.3%,
`same_tys` 7.5%, `hash_of` 6.8%. `same` was never only the table scan; the step-count
arithmetic treated it as if it were. Reading the source found the second caller:
`unroll_find` is another linear scan keyed on `same`, and `unroll` is asked constantly —
every structural question about a type asks it first. That is the next opportunity and
the same shape as this one. It needs its own structure or the trie made generic over a
`$template`, because `types.mpl` cannot import `ir.mpl`.

### Hash-consing the comparison: built, measured, rejected

After the trie, `find_ty_at` is gone from the profile and the `same` family is still
**65%** of lowering — `same` 24.0%, `same_fields` 15.9%, `same_props` 11.3%, `same_tys`
7.5%, `hash_of` 6.8%. So `same` was never only the table scan, which is what the 2.5x
prediction for the trie assumed.

**The remaining cost is one deep comparison per successful lookup, and it is large.**
Bounded by an unsound A/B — `same` answering on the hash alone, against a fixed binary:

| | time |
|---|---|
| sound: hash guard + deep compare | 25.07s |
| hash equality only (UNSOUND) | **7.88s** |

**68% of lowering is `same_deep` verifying that two equal types really are equal.** Each
level is already hash-guarded, so the descent happens only when hashes match all the way
down — which for two equal types is the whole tree. Trusting the hash is not an option: a
collision would silently merge two distinct types, with no `cc` error, which is a
miscompile rather than the loud duplicate-definition the *naming* hash produces. The
7.88s is a ceiling, not a candidate.

**Hash-consing was the obvious fix and it does not work.** The whole mechanism was built:
a `tid` cell on the nine compound shapes, a trust floor obeying §5.5's rollback rule
(`tid_ok`, lowered in `put_snap` — the `tsafe` rule below), `set_tid` from `append_ty`, and
a fast path in all nine arms of `same_deep` where `a` and `b` are already narrowed so
`tid` costs no extra dispatch. It typechecks, and it preserves every index: emitting
`lexer` and `parser` stayed byte-identical.

It measured **slower**: 25.20s to **26.79s**. The cell costs ~1.6s — the same order as the
~2.2s the earlier node-index cache cost — and the fast path buys nothing, so it never
fires.

**The reason is a misreading of this file's own neighbour, and it is worth naming.** The
design rested on "lowering interns a field's type before the block containing it". That
sentence is about **struct emission order**: *when* a field's type is interned it gets a
lower index than its block, which is why emitting structs in index order is dependency
order. It does **not** say every subterm is interned, and in general none is — `intern` is
called on a node's type, not on each subterm. So a freshly derived parent's children carry
no id, both sides of a child comparison need one, and the guard fails every time.

That is the *same* failure as the node-index cache rejected at a 4.4% hit rate. The
distinction argued for this attempt — that it reads the **children's** indices rather than
the parent's, which are always set — is real and irrelevant, because the children are not
interned either. **Both attempts failed because interning asks about something freshly
built.** That is now the second entry of this shape; the four above it are the mirror
image, attacking a scan's *length* when the cost was per-comparison.

**What it would actually take: recursive interning** — interning every subterm as it is
built. That makes the fast path fire, and it changes what §9.3's table *is*: `all_types`
feeds `IR.program` and emit writes a struct per entry, so every intermediate type becomes
an emitted struct. A much larger change with real costs, not a tuning tweak. The 3.3x is
still there for whoever wants it.

### Caching a field's interned index: two sound guards, both defeated by rollback

The hash-consing entry above put the index on the type **node** and the fast path never
fired, because structurally equal types are distinct objects and a freshly derived
child never carries one. Putting it on the **field record** fixes that completely: a
field is built by the code that interned its type, so the index is there exactly when it
is useful — and it is free to produce, since `lower_item` already computes
`intern (st, v.ty)` for the slot two lines above where it builds the field, and throws it
away.

The prize, bounded by unsound probes against a fixed binary:

| | time |
|---|---|
| current (sound) | 25.5s |
| field comparison O(1), **no validity guard** | **16.5s** |
| child comparison O(1) everywhere | 9.6s |
| `same` on the hash alone (floor) | 7.5s |

So **1.55x** is available from this one cache, and the mechanism demonstrably works: with
no guard, the fast path fires and the time falls.

**It is defeated by how often §5.5 rolls the table back, and both sound guards were
measured.**

- **The global floor** — trust only indices below the least rollback target ever used,
  which is the `tsafe` rule recorded above when a node cache was first tried. **No gain
  at all.** `put_snap` runs on every recursive-member retry, so one early rollback at a
  low `ntypes` pins the floor near zero and nothing is ever trusted again.
- **Generation-keyed** — bump a counter on each rollback, trust only entries written in
  the current generation. **Negative: 27.0s against 25.5s.** Rollbacks are frequent
  enough that a cache is invalidated before it is used, and the two extra fields cost
  ~1.5s.

The blocker is therefore not the cache's design but that **rollbacks are frequent and
they reuse indices**. Any validity stamp written at cache time loses to that, because
whether an index is still good depends on rollbacks that have not happened yet.

**What would work: stop reusing indices.** Keep `ntypes` monotonic across a rollback while
still discarding the garbage entries. Then no index is ever stale, no guard is needed, and
the full 1.55x is available. The cost is that the table gains holes, so positional `ty_at`
breaks and needs an index-to-type map — a change to §9.3's representation, not a tuning
tweak. Note that keeping the *entries* as well was the old behaviour and was rejected for
making the table track the number of derivations rather than the program; keeping only the
*counter* monotonic is a different proposition and has not been tried.

**One coupling worth knowing before touching `T.field`.** Inference's `binding` is
`{name, ty}` and §5.1 makes it a `T.field`, which is how `prims_from` hands §2's root
block from inference to lowering with one converter. Adding a field to `T.field` breaks
that in the *wrong* direction — a two-field record is not a subtype of a three-field one —
so `binding` has to grow the same fields. It surfaced only on a whole-closure typecheck,
not on the two files that were edited.

### Monotonic `ntypes`: 1.63x, and unsound — reverted

The two entries above failed to build a validity *guard* that tolerated index reuse. This
one removed the reuse instead: `put_snap` restores the table's lists and the trie, so the
garbage a discarded pass interned is unreachable, but does **not** reset `ntypes`. An
index is then never handed out twice, a cached one is valid for the whole run, and
`both_tyid` is just "neither is -1".

It works, and it is fast:

| | time |
|---|---|
| HEAD (trie only) | 26.50s |
| monotonic `ntypes` + field `tyid` | **16.24s** |
| the unguarded probe, for reference | 15.74s |

**1.63x**, landing within 0.5s of the unguarded probe — the cache fires at full rate.
223/223 behavioural steps pass, including `test-emit`'s 23 fixtures compiled and run, and
the rollback change *in isolation* (before the cache) is byte-identical on `types`, `ir`
and `infer`, the three modules whose recursive members exercise rollback.

**And it is unsound.** Regenerating, pass 2 fails to compile:

    error: redefinition of struct or union 'struct mpl_t89297057521717570'
      struct mpl_t89297057521717570 { mpl_t4579778294262423 f0; mpl_str f1; ... };
      struct mpl_t89297057521717570 { int64_t f0;               mpl_str f1; ... };

Twelve struct names are defined twice, and the two bodies **differ** — `f0` is a block in
one and `int64_t` in the other. So these are two *different* types under one
content-hash name, which means some type's `h` no longer matches its structure. That is a
break in interning itself, not a bookkeeping slip: a parent's hash is built from its
children's, so a child must have been interned under the wrong identity.

The mechanism is **not identified**. Two candidates, neither confirmed: a field's cached
`tyid` naming an index that a rollback has since padded to `⊥`, so two fields compare
equal on indices that no longer describe them; or `seal_rec`'s re-interning of a `μ`'s
unrolling interacting with the restored trie. Both are about a cached index outliving the
entry it names, which is the same hazard the guards were for — removing index *reuse* did
not remove index *invalidation*.

**What this cost, and what it bought.** The suite did not catch it: 223 steps green,
23 fixtures compiled and run. `cc` on the whole compiler did, on the second pass — the
fourth time in this file that a C compiler re-deriving every type found what the morphl
suite could not, and the second time that a *bigger* program was the stronger test rather
than more tests. Anyone resuming this should start by finding the mechanism on the
smallest input that reproduces it, which is somewhere between the fixtures and
`mplc.mpl`; the 1.63x is real and the approach is close.

**Retracted — see the next entry.** The mechanism was found, and the 1.63x was not real:
almost all of it came from the comparisons the attempt answered wrongly.

### Monotonic `ntypes`, the mechanism: an index proves equality, not inequality

The patch above was never saved, so it was rebuilt from the description — monotonic
`ntypes` (`put_snap` restores the lists and the trie, keeps the counter, and pads the
discarded entries with `⊥`), a `tyid` on `T.field` (and on inference's `binding`, for the
coupling recorded two entries up), set where `lower_item` already interns the field's
type, and `same_fields` comparing two fields by `tyid` when both have one. The rebuild is
faithful: pass 2 fails `cc` on **the same struct**, `mpl_t89297057521717570`.

**The smallest input is one line**, `$decl M $import "infer"`:

| input | redefinitions |
|---|---|
| every stage-1 module and fixture, as the entry file | 0 (`compiler.mpl` aside) |
| every subset of `{infer, lower, emit, verify}`, imported | 2 exactly when `infer` is in it |
| each of `infer`'s own imports (`prelude`, `lexer`, `parser`, `types`, `tyio`), imported | 0 |

`infer.mpl` as the *entry* does not reproduce it and `infer` as a *module* does. That is
the whole clue: a module's members are **derived**, so §5.5 lowers recursive members
twice and rolls the first pass back — and rollback is what the patch changed.

**The mechanism.** Monotonic `ntypes` makes an index never be handed out twice, so two
fields with **equal** `tyid`s really do have one type. It does **not** make **unequal**
`tyid`s mean unequal types, and the patch assumed it did. A type is a structural value,
so one built in a pass that is then rolled back survives the rollback — `lower_prop_func`
keeps the first pass's `fty` on purpose — and its fields still carry `tyid`s naming
entries that are now `⊥` padding. When such a node is interned again, it meets a
structurally identical type whose fields carry the *live* indices, and `same_fields`
answers "different". Interning then breaks twice over:

1. **Duplicate entries.** `ty_find` misses the existing entry, `add_ty` adds a second with
   the same structure — so the same content hash, so the same C name, defined twice.
2. **`int64_t` fields.** `emit_fields` finds each field's type by a structural `find_ty`
   and writes `int64_t` when the search misses. That is why the two bodies differ: in the
   failing copy `f0` and two union members are `int64_t` where the other has blocks.

Both PERF.md candidates were close and neither was it: a cached index outliving its entry
is right, but what made it wrong was not that the entry was padded — it was that a
*different* index for the same structure was read as a different type.

**The sound version trusts the index for equality only** — equal `tyid`s answer `true`,
anything else falls through to the structural `same`. On the one-liner it removes the
redefinitions; on the whole compiler it reaches a fixed point, and it emits C
**byte-identical** to the unpatched lowering's on the same source, which says it changes
nothing but work. Interleaved, on the same box:

| self-emit of `mplc.mpl` | time |
|---|---|
| committed | 42.2 / 43.5 / 43.3s |
| sound (equality only) | 41.5 / 41.9 / 42.2s |
| the attempt as recorded (unsound) | 34.3 / 35.0 / 35.0s |

**2–3%, against 1.24x for the unsound version** (1.63x when this file first measured it,
on an older tree). So the speed was the wrong answers: the comparisons the unsound
version skipped are the stale-against-live ones, which are structurally *equal* — and an
equal comparison is a full `same_deep` walk, the expensive case, while an unequal one is
already cheap because the hash guard rejects it. Skipping them saved exactly the work
that had to be done. Reverted: 2–3% does not pay for a field on `T.field`, the matching
one on `binding`, and padding in `put_snap`.

**What this closes.** "Stop reusing indices" was this file's answer to why every cached
index lost to rollback. It removes reuse, and reuse was not the only hazard: **a type
value outlives the rollback that invalidated the indices inside it.** Any cache of
interned indices on type nodes or fields has to survive that, which none of the four
attempts does. The remaining routes are the ones already named — recursive interning
(every subterm interned as it is built, so no fresh node is ever compared deeply) or a
cheaper `same_deep` — and neither is a tuning change.

**Two habits that found it, worth keeping.** The reconstruction was confirmed by
reproducing the *exact* recorded failure, down to the struct name, before anything was
concluded from it. And the subset table — every combination of the top modules — turned
"somewhere between the fixtures and `mplc.mpl`" into one line in sixteen runs of a few
seconds each, because the compiled compiler makes each probe cheap.

### Recursive interning: the table would not grow much, and that is not the obstacle

The entry above closes the cached-index route and leaves two: recursive interning (intern
every subterm as it is built, so no fresh type ever needs a deep comparison — children
compare by index) or a cheaper `same_deep`. The worry about the first, recorded two entries
up, was size: "every intermediate type becomes an emitted struct". So it was measured
before anything was designed.

**Method.** Two numbers bound the table recursive interning would build, both on the whole
compiler (`mplc.mpl`):

- **The floor** — today's final table closed under subterms. A throwaway driver ran `check`
  and walked every entry's subterms (fields, props' types, params and results, members,
  `μ` bodies, references, arrays), deduplicating with the same trie interning uses.
- **The ceiling** — every compound type *constructed* while lowering. `types.mpl`'s nine
  compound constructors (`raw_block`, `raw_union`, `raw_inter`, `t_group`, `t_func_fr`,
  `t_ref_k`, `t_array`, `t_rec`, `t_over`) were wrapped to record each node into a global
  set (hash bucket, then `T.same`), switched on at the top of `lower_file` so inference's
  types are not counted.

| on `mplc.mpl` | entries |
|---|---|
| §9.3's table today | 1,836 |
| closed under subterms — **floor** | **1,982** (+8%) |
| compound types constructed while lowering, distinct — **ceiling** | **4,345** (~2.4x) |
| compound constructions while lowering, total | 92,542 |

(1,836 is with the instrumentation's own few types in the closure; uninstrumented the table is
1,811 and its closure 1,956 — the same +8%.) The closure splits blocks 779, unions 139, `μ` 53,
groups 1, arrays 1, functions 907, references 94, leaves 8.

**Reading it.** Almost every subterm of a final type is already interned — the closure adds
8%. The ceiling counts temporaries *and* everything built in passes §5.5 rolls back, which a
rollback truncates out of the table, so a real recursive-interning table lands between the
two. Emit writes a struct per block, union, group, `μ` or array — about 53% of entries — and
struct definitions are ~98 KB of the 2.19 MB the compiler emits. Even at the ceiling with the
same mix that is ~+140 KB, **about 6% more C**. And 92.5k constructions is 92.5k interning
lookups, each comparing children by index rather than walking them.

**So size is not what stands in the way; architecture is.** `types.mpl`'s constructors are
pure functions with no access to lowering's table, and inference builds types too, so
recursive interning means a table every type operation can reach — global, or threaded
through `T` — and a decision about whether inference shares it. That is the redesign to
scope next, together with how much of `same_deep`'s time it would actually remove, which
this does not measure: it bounds the cost of the table, not the saving.

**It found a miscompile on the way**, which is why the instrumentation is worth describing.
The recorder was `$fwd`'d beside the constructors, and its body names the global set written
further down. A `$fwd`'d function is lowered at the `$fwd`'s position, so the set's thunk —
and the trie type its initialiser names — were lifted early and out of source order, and a
module's initialiser ran in index order: the set was assigned before the value it copies,
and the first lookup dereferenced NULL. That is not an instrumentation bug. A four-line
module reproduces it — `$fwd f  $decl a 5  $decl b $call add (a, 1)  $decl f $func () b`
answered 1 where stage 0 says 6 — and the compiler's own C had three members out of order.
Fixed by ordering a module's initialiser by rank (`emit_mod_init`);
`tests/fixtures/init_fwd.mpl` is the regression test. The measurement was rerun with the
recorder's state moved above its first use.

### What recursive interning would save: ~3.2x, because 70% of the time confirms equal types

The entry above bounds what recursive interning would *cost* in table size. This bounds what
it would *save*. Under recursive interning `T.same (a, b)` is an index comparison, so the
saving is at most what `same` and its helpers cost today. Measured two ways on the compiled
compiler emitting `mplc.mpl`:

| | result |
|---|---|
| `same` inclusive (`perf`, frame pointers) | **70.4%** — the contified `same`/`same_deep` group is 69.8% |
| committed compiler, self-emit | 40.5 / 41.4 / 42.1s |
| probe: `same` answers from the hash alone | **12.1 / 13.2 / 13.4s** |
| pairs with equal hashes that `same` was asked to confirm | 320,417,043 |
| …of which `same_deep` said were *not* the same type | 1 |

The two agree: the profile says ~70% of the run is comparing types, and making that O(1)
leaves ~30%. The last two rows say where it goes — confirming types that are almost always
equal, with a full structural walk each, since a hash mismatch already rejects the unequal
ones cheaply. That is exactly what an index comparison replaces, and it is the same lesson as
the monotonic-`ntypes` entry from the other side: the expensive comparisons are the equal
ones.

**Not counted, so 3.2x is a ceiling:** the lookup recursive interning adds at each of the
92,542 constructions, making the table reachable from `types.mpl`, and inference's
constructions if it shares the table. None looks large beside 320M deep walks, but none is
measured.

**The probe found that the structural hash is linear, so its collisions are structured.**
The one disagreement:

    (Str) -> <{tag=s"none",},{v:Int,tag=s"some",}>
    (Int) -> <{tag=s"none",},{v:Str,tag=s"some",}>

`hmix (a, b)` is `a * 31 + b` mod `hmod`, so a type's hash is a polynomial in its leaves'
hashes, and swapping `Int` (1) and `Str` (3) between two positions of equal weight leaves it
unchanged. The argument recorded with the wider `hmod` — that a birthday collision over the
table is near 1e-10 — assumes a random hash, and this is not one. For comparison it is
harmless: `same` falls back to `same_deep` on equal hashes, which is why the real compiler's
output was right and the probe's was not (it warned `cannot coerce Int to Str` and emitted
different C). For **naming** it is a latent hazard: a struct's C name comes from this hash, so
two distinct *block* types that collide would share one — loud, a `cc` redefinition, not
silent. Today's collision is between function types, which emit no struct. Recursive interning
would not depend on the hash at all, comparing children by index; a non-linear mix in `hmix`
removes the naming hazard independently, at the price of renaming every struct.

**Done: `hmix` is non-linear** — `a * 31 + b` and then a scramble by a square (`hscramble`), split
at 10⁹ so it cannot overflow, since §8's bootstrap has no bitwise operators and `mul` panics. The
pair above went from sharing 281,841,995 to 72,416,274,090,152,254 and 35,318,159,790,175,216 —
the old values also show how little of `hmod`'s range a linear fold of small leaf constants used.
Rerunning the count over a self-emit: **0 of 320,417,995** hash-equal pairs are not the same type.
Every struct is renamed and nothing else changes; the self-emit is 40.0s, the same as before.

### Lowering's three linear scans, indexed: 1.45x

With types compared by class and `has_var` a field read (INTERNING.md), a profile of the 10s
self-emit put three plain list scans in lowering at **40.6%** between them — `lookup` 19.5%
(the name environment), `find_mdone` 13.6% (a module's lowered members by name), `find_mod`
7.6% (the module list by id). Each is now indexed by a persistent trie, *beside* the list
rather than instead of it, because each list's answer is "the first match" and the index has
to give exactly that one:

- **`find_mod`** — `lstate.modix`, keyed by the id's bits, changed at the three places the list
  is (`fresh_mod_ic`, `save_mod`, `put_snap`), and in the snapshot with it.
- **`find_mdone`** — `mod_ent.dix`, keyed by the name's hash, on the entry itself so a rollback
  restores the two together; each bucket is newest first, like the list. The two rebuild sites
  carry it, and `note_prop` adds to it. `member_ir`/`member_ty` still scan, being once per
  module.
- **`lookup`** — environments stay lists (extended a binding at a time; shadowing is first
  match), but a long-lived one gets an **index entry** on top (`with_index`): slot `-7`, name
  `$index`, carrying a trie of every binding below it. A lookup that reaches one answers from
  it and stops. Placed on a module's member environment, the root block, the entry file's
  globals and each thunk member's scoped environment. A module's environment is its members
  consed onto the intrinsics, so every reference to `add` or `concat` used to walk past every
  member to reach them.

Each was built and measured separately, and after each the *committed* compiler was timed
compiling the new source — the check for the source-shape blow-up that once made lowering
`lower.mpl` run out of memory — which stayed normal (9–11s):

| self-emit of `mplc.mpl` | committed | change |
|---|---|---|
| `find_mod` indexed | 10.2–10.8s | 9.6–10.3s |
| `+ find_mdone` indexed | 10.3–10.6s | 8.8–9.3s |
| `+ lookup` indexed | 10.9–11.9s | **7.6–8.0s** |

**~1.45x** over the three; the emitted C is byte-identical at every stage. Memory rose 5.6%
(2,509 MB against 2,376 MB), most of it the per-thunk scoped environments' indexes. Since the
start of the interning work the self-emit has gone from ~45s to ~8s, **~5.7x**.

### `occurs` pruned by `pv`: 7.5%, of a 12% share

Profiled again after the indexed scans, the self-emit (~7.4s) had no single leader; the largest
group was `T.occurs` and its two list helpers at **~11.9%** of self time — the walk asking
whether placeholder `R` appears in a type. A type whose `pv` flag is false holds no placeholder
at all (INTERNING.md), so it cannot hold `R`: `occurs` now returns `false` there before
matching, and since it recurses through its children the guard prunes every such subtree too.
Exact by construction — `occurs` finds placeholders only through its `var` case, and walks the
same children `has_var` does (fields, not props' types).

| self-emit | committed | `occurs` pruned |
|---|---|---|
| interleaved | 7.21 / 7.27 / 7.53s | **6.67 / 6.99 / 6.70s** |

**~7.5%**, against a 12% share: much of the time was on types that really do hold a placeholder,
which the guard cannot skip. Output byte-identical. The share was read off *self* time, which a
deep recursion does not distort; the inclusive figures do undercount here, because the compiler's
recursion exceeds perf's 127-frame stack limit and a truncated stack never reaches `main`. The
phases were timed directly instead — parse+infer ~1.9s, lowering ~3.8s, emit ~1.6s.

### The type and function tables, indexed by position: 10%

The same profile's second group was positional indexing: `P.list.nth` over the **type table**
(7.8% of self time — lowering's `ty_at`, emit's `type_at`) and over the **function table** (3.1% —
emit's `fn_at`, and `key_at`'s parallel name list). Each lookup walked from the head to entry *i*.

- `IR.ix_put`/`ix_get` reuse the type index's own trie as an index-keyed map: entry *i* filed
  under `i mod 1021`, a leaf scanned by index, so it is right at any table size.
- **Lowering** keeps it as `lstate.tyix`, added to in `add_ty` (the table's only append) and
  saved and restored by the snapshot beside the trie interning already uses.
- **Emit** builds both indexes at the top of every `emit_program` — the types, and one trie
  holding each function with its C name — in module storage, because `type_at` and `fn_at`
  take the table rather than the state at ~40 call sites. Nothing outside `emit_program` calls
  them, and each call rebuilds both first, so one program's index never answers for another's;
  `emit_test` and `compiler_test`, which emit several programs per process, pass.

| self-emit | committed | indexed |
|---|---|---|
| interleaved | 6.81 / 6.83 / 6.91s | **6.23 / 6.30 / 6.03s** |

**~10%**, against an ~11% share; output byte-identical. The self-emit is now ~6.2s, from ~45s
before the interning work: **~7.3x**.

### Lowering is super-additive, so there is nothing per-module to cache

The interface cache works because **inference is additive**: per-module marginals sum to
~26.8s against the whole closure's 26.85s, so skipping an unchanged module skips its whole
contribution. That property is what a per-module cache *is*. Lowering was assumed to share
it and does not.

Measured compiled, one `mplc` run per module — each row is that module's whole closure, so
the rows are cumulative, not disjoint:

| closure | structs | emitted lines | time |
|---|---|---|---|
| `prelude` | — | — | 0.010s |
| `lexer` | — | — | 0.022s |
| `parser` | — | — | 0.110s |
| `types` | 78 | 10,448 | 0.212s |
| `ir` | 143 | 13,263 | 0.494s |
| `verify` | 248 | 24,518 | 0.926s |
| `emit` | 357 | 40,219 | 1.773s |
| `lower` | 404 | 40,046 | 2.387s |
| **`compiler`** | **687** | **79,077** | **25.963s** |

**Per-module marginals sum to ~5.3s; the union costs 26.0s — 4.9x super-additive.**
Subtracting each module's dependency closure from its own: prelude 0.010, lexer 0.012,
parser 0.088, types 0.202, ir 0.282, verify 0.332, emit 1.179, infer 1.404, lower 1.793.
The arithmetic is coarse, because the dependency sets overlap and the subtraction
double-counts what they share — but it errs *high*, and no reading of it approaches 26.0s.

The same fact from the other direction: **`compiler.mpl` is 1.97x `lower.mpl`'s closure in
emitted lines and 1.70x in interned types, and costs 10.9x the time.** Two points on a
curve, so the exponent (~3.5 in program size) is not a law — but the direction is not in
doubt, and it is the opposite of additive.

**The mechanism is already recorded here, applied to counts rather than to time.** §4.9
monomorphises per argument type, so the combined closure has far more distinct list element
types than any part of it — the front end interns 1,382 and `lower`'s closure 1,244 against
6,062 for the union, 2.3x their sum. §9.3 then makes interning the dominant cost, and
`same_deep` is 68% of it on types that get *deeper* as the closure grows. So the cost
compounds in two directions at once: more lookups, each comparing bigger types.

**What that rules out.** Lowering's cost does not belong to any module; it belongs to the
combination. A module keyed on its own source cannot predict what it lowers *to*, because
which specialisations it needs is a property of the whole program (§4.9) — which is the
same fact recorded above as "a template-holding module stays program-dependent, and that is
correct". So the thing step one and step two were built toward — a module's output as a
function of its own source — is true of the **text** and false of the **work**.

**And it rules out the obvious next step specifically.** Caching a module's *emitted C* is
worth emit's share of a compiled build, which is **1.8%**, and it does not avoid lowering
that module, because its importers need the type table and specialisations that lowering it
produces. The stage-0 measurement that made it look worthwhile ("emit is at most 22% of a
compile") is one of the shares this file has already corrected: it was 22% of an
*interpreted* compile.

**What is not ruled out is caching the lowered IR**, which is a different proposition and a
much larger one. The load cost is favourable by construction — 687 types read structurally
and re-interned is 687 interns against the ~1.2M a derivation performs — so the super-linear
part is exactly what a cache would skip. It needs the IR serialised (`tyio` does types
only, and the tree is several times that), function indices relocated on load, and shared
specialisations resolved against whatever the importing program needs.

**Where this leaves the ordering.** `same_deep` comes first regardless: it is 68% of
lowering with a measured 3.3x ceiling, it pays on the first build as well as every later
one, it invalidates nothing, and it attacks the very super-linearity that makes
incrementality worth having. An IR cache built on top of today's interning would be caching
a cost that should not exist.

### Where the compiled compiler's memory goes, and `put_mod`: −27%

Measured on a self-emit by instrumenting the *emitted* C (no change to `src/`): every
`mpl_alloc((int64_t)sizeof(T))` site counts its bytes under `T`, `mpl_alloc` allocates
through Boehm's `GC_MALLOC`, and each phase entry collects and reports what is still
reachable. The output is byte-identical to an uninstrumented run, so this is the real
workload. The instrument is `meas/instrument.py` in a session scratchpad: a sed-level
rewrite of `bootstrap/mplc.c` plus `-lgc`, cheap to recreate.

| phase | allocated | share | live at its end |
|---|---|---|---|
| parse | 0.1 MB | ~0% | 0.3 MB |
| infer | 742 MB | 22% | 116 MB |
| lower | 2,423 MB | 71% | 225 MB |
| verify | 44 MB | 1% | 257 MB |
| emit | 211 MB | 6% | 230 MB |
| **total** | **3,421 MB** | | peak live 257 MB |

**About 92% of everything allocated is garbage by the next phase boundary**, and since the
compiled runtime never frees (BOOTSTRAP §3), its peak memory is the whole 3.4 GB. By type,
the largest single item was one list:

| bytes | share | what |
|---|---|---|
| 912 MB | 26.7% | the module list, rebuilt per update (`put_mod`) — 7.0M cells of 136 B |
| 939 MB | 27.5% | untyped: strings and arrays |
| 331 MB | 9.7% | environment lists (`benv` bindings) |
| 196 MB | 5.7% | lists of types |

**`put_mod` was the O(n) update of an immutable list, again** — the shape of `append_ty`
and `put_lifted`. `save_mod` rebuilt `st.mods` up to the entry on every update, though the
list answers only `find_mod_path`, by an entry's `id` and `path`, which never change after
registration; every lookup by id already went to the `modix` trie. So `save_mod` now
updates the trie alone, the list keeps each module as registered, and the dead list-based
`find_mod` is gone.

| self-emit | before | after |
|---|---|---|
| allocated | 3,421 MB | **2,505 MB** (−27%) |
| lowering's share | 2,423 MB | 1,523 MB |
| time (mean of 5, interleaved) | 9.59 s | **8.98 s** (−6%) |

The emitted C is byte-identical everywhere. **What it says about §7.6:** the biggest cost
was an algorithm, not a lifetime, and what garbage is left is short-lived and interleaved
with live data inside one phase — so whole-phase arenas would reclaim little without
lowering being restructured to build its keepers under an outer allocator. The untyped
919 MB is the next thing to attribute, by call site, before any allocator design.

### Strings: the union sort rendered every member, every time — −32%

The 919 MB of untyped allocation left after `put_mod` was measured the same way, with each
call to a string-building runtime function tagged by the morphl function containing it (a
comma expression in callee position, so the call itself is unchanged). It was almost all
`concat` (914 MB), and two sites made most of it:

| site | bytes | what |
|---|---|---|
| `T.show`, reached from `shty_addall` | 785 MB in 189,499 sorts | `t_union` orders members by rendering |
| `c_bytes` | 116 MB in 23,940 calls of ~5 KB | a literal's octal escapes, appended one byte at a time |

**The sort was CLAUDE.md's recorded trade, and its premise did not hold.** Rendering was
chosen over a structural comparator as correct and obvious, on the reasoning that it "runs
only when a union has two or more distinct members". But `remap`, `subst` and `unroll`
rebuild unions constantly, each rebuild re-sorts, and a rendering is proportional to the
whole type — members are often big recursive unions, so a render averaged over 1 KB. The
first attribution misled, worth knowing: wrapping calls into `show` from "outside the
rendering family" charged `show`'s own helper `show_sorted_add` with 797 MB, because it
was left off the family list while the real caller was put on it. A self-call is not a
caller.

**The fix keeps the order and stops repeating the work.** A rendering is a function of the
type's class — `show` prints exactly what `same` compares — so `sort_key` renders each
class once and keeps it, in a trie by `cid` shaped like `ctable`. Member order, and so every
§7.5 discriminator, is unchanged; the emitted C is byte-identical everywhere. `c_bytes`
collects its pieces and joins them in pairs (`join_all`), CLAUDE.md's rule for exactly this.

| self-emit | before | after |
|---|---|---|
| allocated | 2,505 MB | **1,705 MB** (−32%) |
| untyped (strings, arrays) | 919 MB | 165 MB |
| live at verify | 246 MB | 266 MB (the cache, +20 MB) |
| time (mean of 5, interleaved) | 9.41 s | **8.72 s** (−7%) |

Together with `put_mod`, a self-emit allocates **half what it did (3,421 → 1,705 MB)**, and
since the compiled runtime never frees, its peak memory halves with it.

### Environment lists: two allocation patterns in lookup code — −11%

The 333 MB of environment (`benv`/binding) list cells, attributed by allocation site and
then — because most sat behind `P.list`'s one shared `cons` — by the morphl function making
each `cons` call:

| site | share | what |
|---|---|---|
| `pt_leaf`, via `pt_kid` | 102 MB | a fresh empty leaf for every absent child of the name index |
| `dx_scan` (a *lookup*) | 35% of the `cons` calls | its hit answered as a fresh one-element list |
| `pt_add`, `ix_segment`, `with_scope`, `bind_params`, … | the rest | ordinary environment growth |

**Both are lookup structures allocating on the read side.** A trie's leaf boxes its list,
and the list node holds a binding inline, so an empty leaf is 152 bytes — and `pt_kid`
made a new one for each of the two children at each of `pt_depth` levels of a fresh path.
The trie is persistent, so one empty leaf serves them all; IR's type-table trie already
shared one (`trie_empty`), and now `ptrie`, `dxtrie`, `mxtrie`, emit's `ftrie`, `ctable`'s
`ctrie` and the rendering cache do too. And nine finders in `lower.mpl` — `dx_scan`,
`find_mdone`, `find_mprop`, `find_tmpl`, `find_spec`, `find_mod_path`, `find_rcv`,
`find_fnm`, `find_fdef` — answered a hit as `cons (xs.head, nil)`, "a list of zero or one";
every caller reads only `.head`, so they return the suffix from the hit instead.

| self-emit | before | after |
|---|---|---|
| allocated | 1,705 MB | **1,516 MB** (−11%) |
| live at the end | 270 MB | 230 MB |
| time (mean of 5, interleaved) | 8.57 s | **8.29 s** (−3%) |

Byte-identical output throughout. From the start of this measurement work a self-emit has
gone from **3,421 MB to 1,516 MB (−56%)**. What is left of the environment lists is
`pt_add`, `ix_segment`, `with_scope` and `bind_params` building environments — growth, not
repeated work.

### Retries nested: a member re-lowered 2^depth times — −68%

By 1684f97 a self-emit allocated **3,264 MB, against the 1,516 MB above**, and needed more
than 4 GB of address space, so a 4 GB-capped `mplc src/compiler.mpl` died in emit's
output join. Measured at eleven commits with each commit's own compiler, it was no single
change: lowering grew with every feature, far faster than the source.

| commit | closure lines | infer | lower | total |
|---|---|---|---|---|
| 9541132 (above) | 17,146 | 396 MB | 977 MB | 1,516 MB |
| 70181aa (places) | 18,102 | 420 | 1,268 | 1,844 |
| b232b65 (template application) | 18,957 | 468 | 1,465 | 2,098 |
| 828c804 (std/list) | 19,530 | 489 | 1,761 | 2,419 |
| 0795113 (defer step 4) | 20,637 | 541 | 2,193 | 2,916 |
| 1684f97 | 21,251 | 553 | 2,522 | 3,264 |

Source +24%, lowering +158%. Every site in the allocation profile grew about 2.5x, which
says *more work per line*, not a worse site — and counting calls said what: `lower_prop_func`
ran **55,562 times for ~2,300 functions**, and per member the counts were powers of two
(`prop_by_id` 4,096, `unseen_props` 2,048, the leaf `digits_int` 512).

**A member's §5.5 retry rolls back and redoes everything lowered beneath it**, so a member
first reached under *d* retrying ancestors is lowered 2^d times. And nearly every member of
lowering's big recursive group retried: a member retried whenever *anything* under it read
an unsettled member. Logged, 17,007 of 17,335 retries came from a read of the member itself
or of a *descendant*, and a descendant's read has already been answered by that descendant's
own retry; a read of an *ancestor* still in progress cannot be answered by a retry at all,
since that ancestor will roll this one back and redo it once it settles.

So a member now keeps a stack of the `$func` members in progress (`lpstack`) and the
shallowest depth read unsettled under it (`minread`), and retries only when **it itself**
was read — or when a read was of something not on the stack (`nunk`), the old rule kept for
the cases it does not understand. A read of an ancestor defers to the ancestor, and the
ancestor sees it because the depth is propagated upward.

| self-emit | before | after |
|---|---|---|
| `lower_prop_func` calls | 55,562 | **4,411** |
| lowering allocates | 2,522 MB | **300 MB** (−88%) |
| total allocated | 3,264 MB | **1,042 MB** (−68%) |
| time (mean of 3, interleaved) | 21.3 s | **6.5 s** (3.3x) |
| `mplc src/compiler.mpl` | dies under 4 GB | runs under 2 GB |

The output is the same program: the same 2,296 functions, 2,292 of them identical modulo
counter-numbered names (`next_rank` counted every rolled-back lambda, so the numbers shrink)
and four that lost an identity union-to-union re-tag their node no longer needed.

Two things on the way are worth keeping. **The first fix was half of it**: skipping the retry
on an ancestor read alone took lowering only to 1,382 MB, with the counts still powers of two
(2,052, 1,026, 513), because a read of a *descendant* still triggered one. And **a 4 GB cap
reads as a lowering blow-up**: an hour went into bisecting what turned out to be HEAD already
needing 4–4.5 GB — `regen.sh` runs under 8 GB, and the cap, not the change, was the wall.

### After the retries: three substitution and joining costs — −23%

With the retries gone a self-emit allocated 1,042 MB, and the profile changed shape: what
the retries had multiplied was gone, and what was left was proportional work plus a few
costs that were not. The instrument charged each allocation to its nearest caller outside
the type-rebuilding helpers (`remap` and its contified group, `cons`, `reverse`, the type
constructors), which is what put names on them — a per-function profile charges nearly all
of it to `remap`, which is called from everywhere.

| change | site | self-emit allocates |
|---|---|---|
| (start) | | 1,042 MB |
| `restrict` on a `μ` memoised by class pair (`xtable`) | `subst_members`, 152 MB | 867 MB |
| a solved system applied as one simultaneous substitution | `subst_all`, 113 MB | 825 MB |
| `sole_text` joins the outputs by `emit`'s balanced join; `put_mrank` moves to front | 25 MB, 15 MB | **801 MB** (−23%) |

Each kept the emitted program the same (sorted lines, modulo counter-numbered names) and
reached a fixed point.

- **`restrict` on a recursive type** keeps the members a pattern covers and unrolls each —
  a rebuild of every kept member, at every `$match` arm on a recursive type. It is a pure
  function of the two types, so it is cached on their `cid`s like `sort_key`'s renderings;
  `cid`s are never rolled back, so a hit is never stale.
- **Inference's `subst_all`** applied a solved system's equations one after another, and
  each whose placeholder occurred rebuilt the whole type. `compose_res` turns the sequence
  into one simultaneous substitution — `v_k` replaced by its type with the later equations
  already applied, built back to front — and `subst_many` walks once. Composition is exact:
  a sequence never revisits what it inserted, and neither does one walk.
- **A fourth was built, measured at −134 MB, and reverted, because it was unsound.** A
  placeholder substitution rebuilds every node it walks, including subtrees with no
  placeholder in them, and `pv` would say so in O(1) — but a block's `pv` leaves out its
  props' types, which `remap` rewrites and §6's conformance reads. Skipping on `pv` left a
  receiver's placeholder in a prop's type, and `recv_param.mpl`, `recv_ref.mpl`,
  `wrap_self.mpl` and the std suites failed with `cannot project '.push' from v65`. The
  self-emit could not show it: it was the same program, byte for byte, because the compiler
  has no receiver members. Doing it soundly needs a second construction-time flag that
  counts props' types — a field on every compound node and a rule beside each `pv` rule.
  **That is now done** (`pa`, below).

What is left is flat — the largest site is `emit`'s O(L log n) output join at 65 MB, then
renderings, environment tries, argument lists, verify's merge sort and the lexer's token
list, each 15–43 MB of work proportional to the program.

## Regeneration: 102s → 65s, by not compiling the same C at -O2 twice

`tools/regen.sh` is the fixed-point regeneration `CLAUDE.md` describes, as a script. A round
is one `cc` and one emit by the binary it made, and the binary is thrown away after that one
emit — so what matters is `cc` plus one run, not the binary's speed. Measured on the
compiler's own 4.0 MB of C, every level emitting byte-identical output:

| `cc` level | compile | emit by the result | round |
|---|---|---|---|
| `-O2` | 26.5s | 5.4s | 31.9s |
| `-O1` | 14.7s | 6.4s | **21.1s** |
| `-O0` | 7.7s | 13.8s | 21.5s, and a segfault on the default 8 MB stack |

`-O0` overflows the stack because only an optimising gcc turns a C sibling call into a
jump: the emitted compiler leans on that for recursions §6a leaves as calls, and needs
`ulimit -s 65536` without it. `-O1` is as fast and needs nothing.

The larger saving was the second round. The old sequence compiled `r2.c` at `-O2` to emit
`r3.c`, and then `zig build stage2` compiled the same file at `-O2` again to install it. The
script installs the candidate first, lets `zig build stage2` build it, emits the check from
the installed `mplc`, and puts the original back if the two emits differ — so the one `-O2`
build that has to happen anyway is also the one that is checked. It iterates rather than
failing when a change needs a third round (anything that renames structs).

| on a change to the emitted runtime | time |
|---|---|
| emit, `-O2`, emit, `-O2`, emit, `zig build stage2` | 102s |
| emit, `-O1`, emit, `zig build stage2`, emit | **65s** |

Both installed the same bytes. The failure path was exercised too: forced never to agree,
the script stops after its round limit, exits 1, and restores both `bootstrap/mplc.c` and
the installed `mplc`.

## The substitution skip, done soundly: −147 MB (−16%)

`pa` is `pv` with the props' types counted: whether a placeholder occurs *anywhere* in a
node. Each of the twelve constructors records it beside `pv`, from the same children plus,
for a block and a `with`, the props' `ty`. `remap` returns a subtree unchanged when `pa` is
false and the operation is about placeholders (`var`, `many`, `abs`); a bound-variable
operation (`shift`, `bnd`) always walks, since what it rewrites no placeholder flag sees.

| self-emit, same source | allocated | allocations | time |
|---|---|---|---|
| before | 915 MB | 16,988,165 | 5.6s |
| `pa` | **768 MB** | **14,452,395** | 5.3s |

Measured by counting bytes in `mpl_alloc` in the emitted C (an `atexit` total, nothing
else changed), both compilers emitting the same source and producing byte-identical C. The
extra word on every compound node is inside the figure. `pa` is true wherever `pv` is, so
this skips strictly less than the unsound version did; the two figures (−134 MB then, −147
MB now) are from different trees and do not compare. The receiver fixtures `pv` broke pass.

## Where a self-emit's memory goes, by kind (2026-11-05)

Measured on the compiled compiler emitting itself (`mplc src/mplc.mpl`, output
byte-identical to `bootstrap/mplc.c`), with every `mpl_alloc` call site counted and the
runtime's string builders and `P.list`'s `cons` made `noinline` so each records its caller
(and `cons` its caller's caller, under `-fno-omit-frame-pointer`). Reporting only; the
instrumentation is a script over the emitted C, nothing committed.

**1.29 GB requested in 23.6M allocations, 1.58 GB counting `malloc`'s own overhead, 1.51 GB
peak RSS** — nothing is freed, so peak is total. The same compiler allocating through
Boehm's `GC_MALLOC` instead peaks at **523 MB RSS** (heap 477 MB, 31 collections), so a
tracing collector's bound is about a third of today's peak.

| kind | count | with `malloc` overhead | share |
|---|---|---|---|
| `P.list` cons cells | 11.6M | 849 MB | 53.8% |
| other `$alloc` (tries, type and IR nodes, state) | 7.8M | 352 MB | 22.3% |
| `concat` | 3.6M | 350 MB | 22.2% |
| `int_to_str` | 0.55M | 18 MB | 1.1% |
| `read_file` | 141 | 8 MB | 0.5% |
| closure environments, function boxes, trait objects, arrays | 4 | ~0 | 0% |

- **`malloc`'s overhead is 18% of the total** (292 MB): 24-byte cons cells are 40 bytes
  each once the header and rounding are counted. A bump allocator would save that alone.
- **The hidden allocations are nothing**: the compiler makes two closure environments and
  two arrays. What an allocator does not reach today is the strings, not the emitted code.
- **`reverse` makes 4.8M cells** (the build-newest-first-then-reverse idiom), led by
  `verify.merge` (58 MB), `lexer.tokenize` (39 MB), `lower.append_exprs` (25 MB) and
  `lower.lower_args` (29 MB across two element types).
- **`concat`'s largest callers**: `tyio`'s pair-folding joiner (`join_pass`/`join_two`,
  100 MB — O(L log n) by design, and L is the whole emitted C), then `T.show`'s family
  (`join_strs` 40 MB, `show_fields` 37 MB, `show` 28 MB, `kshow*` 16 MB) and
  `lexer.scan_str` (20 MB in 16k calls, 1.2 KB each — a string literal's text appended to
  at each escape, quadratic in its escapes).
- **The largest non-list `$alloc`s** are lowering's tries (`pt_branch` 112 MB, `pt_leaf`
  31 MB, `mx_branch` 25 MB, `dx_branch` 14 MB) and `types.ckey` (25 MB).

"The substitution skip" above measured 768 MB requested on the tree of its day; this
tree's 1,285 MB is the same workload counted the same way.

## The 768 MB → 1,289 MB since 533b15b: mostly the input, and it scales as its square

The figure above (768 MB, 533b15b) and the one before it (1,285 MB) are both a self-emit,
but a self-emit's input is the compiler's own source, which grew. Fixing each axis in turn
— every compiler built from its commit's `bootstrap/mplc.c` with a byte counter in
`mpl_alloc`, at `-O1` — separates them:

| bytes requested | 533b15b's source (22,118 lines) | 57ca9bd's source (27,057 lines) |
|---|---|---|
| 533b15b's compiler | **769 MB** | 1,148 MB |
| 57ca9bd's compiler | 871 MB | **1,289 MB** |

The old compiler on 533b15b's source reproduces that commit's `bootstrap/mplc.c` byte for
byte, so the corner is the recorded measurement.

- **The input is two thirds of it.** The compiler's closure grew 22% in lines and the same
  compiler allocates 49% more for it: 1.22² = 1.49, so **allocation grows as the square of
  the source**, not linearly. That is the lowering super-additivity recorded in CLAUDE.md
  ("a module's cost belongs to the combination"), measured on allocation.
- **The compiler is a third: +13% on a fixed input**, mostly two steps. Sampled every ten
  commits on 533b15b's source, then bisected:

| commit | allocated | step |
|---|---|---|
| 533b15b | 769.0 MB | |
| `7f1ad75` §3.6's join keeps layouts, merges same-layout subtypes | 791.7 MB | **+26 MB**, +279k allocations |
| … 55 commits of a few MB each | 821.4 MB | +30 MB over all of them |
| `f40e444` `T.canon`: a type recursing through a group, written once | 871.0 MB | **+50 MB**, +699k allocations |
| 57ca9bd | 871.1 MB | |

Time moved more than allocation (6.2s → ~8.5s on the fixed input), but single runs on this
box spread by a second, so no time step is attributed.

## What grows faster than the input

Each allocation site was counted (as in "Where a self-emit's memory goes, by kind") over
ten inputs of increasing size — stage-1 modules compiled as the entry, from `lexer.mpl`'s
528-line closure to `compiler.mpl`'s 26,934 — and its bytes fitted against closure lines on
a log-log scale. The whole run's slope is **1.31**; the 1.22² of the section above is the
same thing seen across one step of source growth.

| input | closure lines | allocated |
|---|---|---|
| lexer | 528 | 7 MB |
| parser | 1,877 | 37 MB |
| types | 3,967 | 120 MB |
| tyio | 4,492 | **260 MB** |
| ir | 4,731 | 278 MB |
| verify | 7,163 | 345 MB |
| infer | 11,715 | 438 MB |
| lower | 15,203 | 607 MB |
| compiler | 26,934 | 1,280 MB |

**`tyio`'s jump was one function, and it was quadratic in a module's members.** Five
sites — lowering's binding trie (`pt_branch` 84 MB, `pt_leaf`, `pt_add`, `ix_segment` 28 MB
each) and `with_scope` 28 MB, ~195 MB of the self-emit — were near zero with `types.mpl` as
the entry and 36 MB the moment `tyio` *imported* it, flat after that until more modules were
imported. `lower_prop_thunk` built each non-function member's scope afresh: every member up
to itself (`with_scope`), then a new ten-level index trie over the whole segment
(`with_index`). A `$func` member already resolved against `penv`, made once per module, with
`later_members` putting source order back, and that is all a thunk needs — a later member
the root does not bind is an unknown name to the checker, so lowering never meets one.

| self-emit | allocations | allocated | time, three runs |
|---|---|---|---|
| before | 23.63M | 1,286 MB | 13.2, 13.9, 12.7s |
| thunks on `penv` | **19.45M** | **1,093 MB (−15%)** | 12.6, 13.5, 13.6s |

A compiler built from the changed source emitted the committed `bootstrap/mplc.c` byte for
byte, so nothing it lowers changed meaning.

The steepest sites left with real volume are rendering and string sets, not lowering:

| site | self-emit | slope |
|---|---|---|
| `concat` in `types.join_strs` | 40 MB | 2.77 |
| `cons` in `types.strs_insert` | 13 MB | 2.73 |
| `concat` in `types.kshow_fields` | 10 MB | 2.65 |
| `concat` in `types.show_fields` | 37 MB | 2.34 |
| `concat` in `types.show` | 28 MB | 2.30 |
| `concat` in `lexer.scan_str` | 21 MB | 2.14 (quadratic in a literal's escapes) |

The biggest single sites — `tyio`'s pair-folding join of the output (97 MB, 1.12) and the
`reverse`-built lists (`verify.merge` 35 MB, `lexer.tokenize` 32 MB, 1.1–1.3) — grow about as
the input does, and are constant-factor targets.

## Rendering a type: 107 MB to make 1.7 MB of union sort keys

The steep rendering sites in the section above (`show`, `show_fields`, `join_strs`, slope
2.3–2.8) had one outermost caller. Each renderer entry was wrapped in the instrumented C
with a depth counter, charging what it allocated to the caller of the outermost call:

| outermost caller | renderer | allocated |
|---|---|---|
| `types.sort_tys` (§7.5's member order) | `sort_key` → `show` | **109 MB** |
| `lower.infer_key` | `show_key` | 24 MB |
| `infer.memo_key` | `show_key` | 8 MB |

`sort_key`'s cache by class was working — 86,597 of 88,816 calls hit, and no member was
classless — so the cost was the 2,219 misses: **107 MB of allocation for 1.69 MB of keys**,
64 times the output, the longest 32 KB. `show` left-folded `concat` at each level, so every
level copied its children's text again: a rendering cost its length times its depth.

Two changes, both keeping the strings exact (the self-emit's C is byte-identical, and union
order is the most sensitive reader of them):

- **`show` writes chunks, newest first, and joins once** with the pairwise join `tyio` and
  `emit` already use, O(L log n).
- **A union's members are rendered by `sort_key`**, the per-class cache, rather than by
  `show`: every member of a union went through it when the union was built, so a nested
  union's members come back as cached strings instead of being rendered at each level.

| self-emit, same input | allocations | allocated | time at `-O2`, five runs |
|---|---|---|---|
| before | 20.16M | 1,131 MB | 10.2, 11.0, 11.1, 11.0, 10.9s |
| after | **19.16M** | **1,046 MB (−7.5%)** | 10.3, 10.2, 11.0, 10.9, 11.0s |

`sort_tys`'s share went from 109 MB to 22 MB. (These figures compile the tree with the
change in it, which is larger than the one the previous section measured, hence 1,131 MB
before rather than 1,093.)

**The same rewrite of `show_key` made it worse**, 33 MB → 55 MB: `concat` fell and the chunk
lists' cells rose by more. `show_key` renders many small types — memo keys for each
specialisation use — where a left fold copies little and a chunk costs a 24-byte cell plus
its share of a reverse and the join's passes. Chunks pay where a rendering is deep, and the
union sort keys are the deep ones. So `show_key` is unchanged. A per-class cache like
`sort_key`'s would suit it better, since its output is a function of the class too.

**And the per-class cache is what it wanted.** `show_key` keeps a trie by `cid` beside
`sort_key`'s (`ktable`), and `kshow` reads a child it renders with no binder skipped from it
too (`kshow_v`), so the types every specialisation use repeats are rendered once:

| self-emit, same input | allocations | allocated |
|---|---|---|
| before | 19.18M | 1,047 MB |
| the top-level call cached | 18.71M | 1,021 MB |
| its children too | **18.62M** | **1,016 MB (−3.0%)** |

The C is byte-identical, and time at `-O2` is level (five alternating runs each, means
11.21s before and 11.15s after).

At `-O1` the new compiler measured ~6% slower over three runs each; `perf` showed the same
profile, symbol for symbol, and at `-O2` — how `mplc` is built — the two are level. Measure
time on the `-O2` binary.

## Three lists that were reversed for nothing (2026-11-08)

Bytes requested through `mpl_alloc`, counted in the emitted C (the method above), the
committed compiler against the changed one, both compiling the **same** source — HEAD's
tree, so the input does not move with the change — and emitting identical C:

| self-emit, fixed input | allocations | allocated |
|---|---|---|
| before | 20.10M | 1,078.5 MB |
| `verify`'s sort merges the runs the list has | 18.44M | 1,037.4 MB (−41 MB) |
| `lower_args` in order, `append_exprs` of nothing | **17.76M** | **987.9 MB (−8.4%)** |

- **`verify.msort`** split the node indices into singletons and reversed every merge. It
  now merges the list's own non-decreasing runs and alternates direction by round, so no
  merge reverses: the walk pushes a node before its children, which were built before it,
  so the indices arrive mostly in order. `first_dup` reads adjacent pairs and does not care
  which way the result faces.
- **`append_exprs (xs, ys)`** reversed `xs` twice even when `ys` was empty, which is every
  call with no omitted default.
- **`lower_args`** reversed both accumulators at the end. An argument list is short, so it
  is built in order by plain recursion — head lowered first, as before.

Time at `-O2`, four alternating runs each: 12.92s before, 12.31s after.

What is left of the list items PERF.md named: `lexer.tokenize`'s reverse copies every token
once, and nothing in the language builds a list in order without one (tails are immutable;
a growable array copies more). The output join (`tyio`'s and `emit`'s pairwise fold,
~97 MB) is O(L log n) by construction and needs a primitive that joins many strings in one
allocation to do better.

## The output joined once (2026-11-08)

STRINGS.md has the attribution: `concat` was 171 MB of a self-emit, and 138 MB of it was
the pairwise joins (`emit`'s output 106 MB, `show`'s 12 MB) and `lexer.scan_str`, quadratic
in a literal's escapes. With §8's `concat_all`, the prelude's `join_chunks` replaces the
three pairwise joiners, and `scan_str` joins its pieces once. Counted as above, on HEAD's tree
compiled by the committed compiler and by the changed one, the output identical:

| self-emit, fixed input | allocations | allocated |
|---|---|---|
| before | 17.79M | 990.6 MB |
| after | **16.37M** | **835.4 MB (−15.7%)** |

Time at `-O2`, four alternating runs each: 12.23s before, 12.11s after — level. Since the
first entry in this file's memory sections (1.29 GB, 23.6M allocations, 2026-11-05) a
self-emit has come down by about a third.

A joiner must not answer through `P.list`'s `nth`: its `panic` arm leaves a set-but-unused
temporary, which the fixtures' `-Werror` without `-Wno-unused-but-set-variable` refuses, and
every program importing the prelude pulls it in. `join_chunks` matches the head instead.

## A rebuild of the language server: 16.7s → 10.7s (2026-11-13)

`mplc build morphl-lsp` with every object cached still took 17s, because parse, check, verify
and emit run before the cache is asked. Timed by phase with a driver stopping after each
(`C.parse`, `C.infer`, `C.check`, `C.verify`, `C.emit`) on `lsp/morphl_lsp.mpl`, which imports
the whole compiler, and profiled with `perf` on a frame-pointer build of the emitted C
(`-fno-omit-frame-pointer -fno-optimize-sibling-calls`, run with an unlimited stack) for
callers:

| phase | before | after |
|---|---|---|
| inference | 5.9s | 5.2s |
| lowering | 6.3s | 3.6s |
| verify | 0.5s | ~0 |
| emit | 4.7s | 1.7s |
| `mplc lsp/morphl_lsp.mpl`, whole | 16.7s | **10.7s** |

Each was a lookup scanning what an index answers, and none changed the emitted C (the
language server's 7.4 MB of it compared byte for byte, old compiler against new on the same
sources):

- **`later_members`** walked a module's members and looked every later one up in the root,
  per member lowered: quadratic in a module, 11%. A module records once which members shadow
  a root name and where each member is (`mod_ent_g`'s `shadow` and `mpos`), so a call reads
  only those.
- **Emit's `find_ty`** scanned the type table from the head at every argument, field and C
  type: 10%. `IR.hx_of` files the table by content as lowering's `tytrie` does.
- **`unroll`'s memo** was a list scanned with `same`: 11%. A `rec` with a class is found by
  `cid` (`untable`); one without still uses the list.
- **`verify`** asked `nth` of the function list at every call and closure: 5%. `vcx.ftab` is
  the table as an array.
- **`ct_id`/`ct_hash`** hashed the specialisation context, a rendered memo key, byte by byte
  at every compile-time identity: 7%. `T.hash_ctx` remembers the last one.

What is left is inference, now half of it: its environment is a list (`lookup` 12%,
`is_glob`'s `def_named` 4%), and `prop_cap_name`'s `mem_pstr` (4%) is a free-name list
against a bound-name list. An index over the environment has to survive `solve_early`'s
`env_take`, which rebuilds entries in place. And `check` does not use the interface cache
(`infer_ok`'s `dir` is ""), since lowering needs what typing a module records — its
`ualloc` keys — so every build types the whole closure again.

## `check` through the interface cache: 11.5s → 6.8s (2026-11-14)

A rebuild of the language server with every object cached, after the indexing above: 11.5s,
of which inference was 5.2s typing every module again. With §9's cache on in `check`, a
module whose interface is stored for its source and its imports' interfaces is read, and the
keys its typing gave lowering are replayed (BUILD.md, B7). 6.6–6.8s with nothing changed, a
comment added to `lsp/morphl_lsp.mpl`, or one added to `std/json.mpl` (its interface hash
does not move, so its importers hit). The emitted C was compared byte for byte with the cache
off, cold and warm, for `lsp/morphl_lsp.mpl` and `src/mplc.mpl` — the second warm from
interfaces the first stored, in a different load order.

What is left of a rebuild: lowering (3.6s, whole-program, super-additive) and emit (1.7s).

## Lowering on a rebuild: 14.8G → 10.7G instructions (2026-11-14)

What a rebuild of the language server still spends after the interface cache is lowering and
emit. Timings on this machine drift ±0.4s between runs, so these are `perf stat -e
instructions:u`, of a driver stopping after inference and one stopping after `check`, built
once from the committed sources and once from the changed ones, on `lsp/morphl_lsp.mpl`:

| | inference | inference + lowering | lowering |
|---|---|---|---|
| before | 17.80G | 32.60G | 14.80G |
| after | 17.80G | 28.53G | **10.73G (−27%)** |

The whole `mplc lsp/morphl_lsp.mpl` went 39.40G → 35.11G. Lowering's self time was found by
subtracting the inference-only profile from the `check` one, since its recursion is deeper
than `perf`'s 127-frame stacks. Emitted C byte-identical throughout:

- **`find_groups`** (§6a's components, 12%): per function, two depth-first searches that
  rescanned the whole edge list at every node, with list membership on top. Now adjacency
  arrays and visit stamps (`adj_of`, `dfs`), and a function with no tail call out or none in
  is not searched from.
- **`bot_in`** (9%): asked of every retried member's whole type. Memoised by class
  (`bttable`, the `cntrie` `unroll` and `canon` use).
- **`find_mprop`/`prop_rank`** (5%): scans of a module's members per member lowered. A
  module carries `mix`, its members by name with their position and the list from them, which
  `later_members` uses too, in place of the position trie.
- **Bucket keys** (8% of lowering in `hscramble`/`hmix`): lowering's environment and member
  tries and emit's name set hashed names with `hash_str`, whose scrambling exists for struct
  names. `T.key_hash` is FNV-1a with §8's bitwise operators; nothing is named from it.

## Inference's environment: 18.0G → 10.6G instructions (2026-11-14)

Inference was the largest phase left — 17.97G of the language server's 35.6G — and its profile
was name resolution: `lookup` 26.5%, `def_named` 10.6% (`is_glob`'s marks), and `mem_pstr`
10.4%. The environment is a list searched from its head, and a file's top level makes it
thousands of entries long (each name with its `$g:`/`$k:` marks), so a body naming a root
intrinsic walked all of it. Same method as the section above, on `lsp/morphl_lsp.mpl`:

| step | inference |
|---|---|
| before | 17.97G |
| the environment indexed | 12.72G |
| `ctnames` as a set | 12.29G |
| `markable` by class | 10.97G |
| a block of many props indexed | **10.56G (−41%)** |

The whole compile went 35.60G → 27.88G, about 9.9s → 7.0s; lowering is unchanged. Emitted C
byte-identical.

- **An index entry, `$ix`**, after each of a file's items once more than 32 entries stand
  above the last (`ix_after`), and on `root_env`. Its trie (`ixtab`, by the id its type
  carries) answers for everything below it: each name's first binding and its position from
  the far end, which is what `def_named`, `dfr_named` and `root_named` compare. It is built
  from the previous entry's trie, so the file costs one insert per binding. A walk that does
  not know it steps past it and is still right. `env_take` (`solve_early`) rebuilds entries
  in place, so a copied index entry is renamed `$ix-` and stops answering.
- **`cx.ctnames`** was scanned for every name a `$prop`'s `$func` reads (`prop_cap_name`), and
  holds a name once per block typed that bound it. It has a set beside it (`ctset`), and
  `prop_cap_name`'s bound names are one too. The profile called the scan `mem_pstr`: GCC's
  identical-code folding had merged `in_strs` into it.
- **`T.markable`** walked each parameter's whole type at every function typed. Memoised by
  class like `bot_in` (`mktable`).
- **A block of ten props or more** (a template body: `std/vec`'s) binds them all with their
  marks before any item, and every prop body read past them: indexed after `prebind_props`.

Two things tried and dropped: indexing after every block's items cost more than it saved
(14.7G), and after the items of a block of more than 32 saved nothing. `T.frame_bound` reads a
function's `frame`, which `same` ignores, so it is not a function of the class and cannot be
memoised the same way. What is left is spread out: `lookup` 5.9% (locals and the last 32 file
entries), `hash_str`'s scrambling 9% at type construction, `env_last`'s `occurs_some` 3.6%.

## Inference, the rest: 10.75G → 8.27G instructions (2026-11-15)

The same measurement on `lsp/morphl_lsp.mpl`, a driver stopping after `C.infer`, built from
each tree by the current `mplc`; instructions, then cycles and task-clock at the end, because
one step changed cycles and not instructions:

| step | inference |
|---|---|
| before | 10.75G |
| `hfv` stops at `pv`; `occurs_some` asks `has_var` once; `solve_once` skips a closed answer | 9.00G |
| `frame_bound` recorded at construction (`fb`) | 8.66G |
| `caps_frame` one walk; `prop_cap_name` no lookup of a kept name | 8.46G |
| a module's source hashed only with the cache on, by `key_hash` | 8.35G |
| the class table's bucket hash by FNV (`kmix`, `key_go`) | 8.28G |
| `check_unique` by a trie | **8.27G (−23%)** |

Cycles 8.77G → 6.18G (−30%), task-clock 2.37s → 1.77s. The emitted C is byte-identical
(`lsp/morphl_lsp.mpl`, `src/mplc.mpl`, old compiler against new on the same sources).

- **`solve_early` solved the whole file's system every time.** `s.res` keeps every equation
  the file's top level has solved, so each `$fwd` group completed re-solved all of them —
  rounds × equations × equations — and `env_last` asked `occurs_some` of every environment
  entry once per equation. A solved answer holds no placeholder anywhere (`pa`), so
  `solve_once` passes it through (`close_rec`'s `drop_var` rebuilt each union even when
  nothing dropped), and `occurs_some` answers a placeholder-free type with one field read.
- **`hfv`** (`recheck_one`'s `has_free_var`) asked `has_var` at the root only, then walked the
  whole type. `pv` records a superset of what it walks, so it stops at every subtree too.
- **`T.frame_bound`** was a walk to the references at every call's result and argument
  (`note_placed`). It cannot be memoised by class — a function's `frame` is not in it — but it
  is a function of how the type was built, so every constructor records it as `fb` from its
  children's, case for case with the walk it replaces, and the answer is a field read.
- **`caps_frame`** walked the environment for `is_glob` and again for `lookup`;
  `lookup_local` does both in one. `prop_cap_name` looked up a name it had already kept.
- **`load_go`** hashed every module's source with `hash_str` even with the cache off, for an
  interface hash only `key_imports` reads. Now not at all without a cache, and by `key_hash`
  with one (the interface and source hashes, both sides of `iface_read`).
- **`ckey_hash`** hashed a class key's strings with `hash_str` too. It still hashes the key
  itself (INTERNING.md: the bucket must not come from `h`), with FNV's step.
- **`check_unique`** compared each item with every earlier one. A name trie (`seen_add`)
  holds two bits per name, a `$fwd` and anything else; it saved 1% of cycles and no
  instructions, since the scan was pointer-chasing.

What is left is spread out: `lookup` 6% (locals and the last 32 file entries), `h`'s
hashing 5% at type construction (`raw_block`'s field and prop names, which name structs and
stay), `ct_find` 2.5%, `recheck_defers` 2.6%.

## A warm `mplc build morphl-lsp`: 5.45s → 3.96s (2026-11-16)

One edit to `lsp/morphl_lsp.mpl`, every other interface and object cached, 8 CPUs, three
runs each (5.34–5.53s before, 3.96–3.97s after). `perf` with frame pointers (a scratch
`cc -O2 -fno-omit-frame-pointer` of `bootstrap/mplc.c`) put **inference at 7.5%** of it,
lowering at ≥45% and emit at ~17%. So "inference's `lookup`" was the wrong target: the
symbol the self profile showed was lowering's. Mind gcc's `-fipa-icf` when reading a
profile: identical functions fold into one symbol, so emit's `mem_int` reads as
`types`' `ci_mem`, `tyio`'s `ent_at` as `ir`'s `ix_ty`, and lowering's `find_mdone` as
`dx_scan`. Name the callers before believing the leaf.

What the time was, by direct caller, and what it is now (each a list scanned per query):

| self | what | now |
|---|---|---|
| 11.1% | emit's `is_thunk` (`mem_int` over every thunk) and the alias chain behind `res_fn`, `alias_prim`, `alias_xsym`, at every global callee | each thunk resolved once (`thunk_ix`) into a trie by index |
| 5.5% | `tyio`'s `ent_at`: an interface's `R<n>` back-reference scanned every type read so far | `byi`, a trie by index; the writer's `seen_at` by `T.hash_of` (`byh`) |
| 6.5% | `obj_one` hashing every unit's C through `T.hash_str`, which scrambles each byte | FNV-1a in `mul_wrap`/`bxor` (`text_hash`); a hit still compares the text |
| 3.7% | `alias_of`: `T.same` against every earlier entry, per structured type | `em_tyhx` for the unrolling itself, `em_rechx` for a `μ` entry's |
| 3.0% | `emit_struct_at`'s `st.emitted`, a list | an IR index |
| 3.4% | a module record's members through `find_mdone` on `done` | the module's `dix` |

The emitted C is byte-identical for the compiler, the language server and nine fixtures.
Object and build-program names changed with the hash, so the first build after it
recompiles everything once.

## A cold `mplc build morphl-lsp`, and an edit to a big module (2026-11-17)

4 cores, 8 threads (i7-8565U). A cold build was ~27s: `cc` took ~23s of it, 48s of CPU at
`-O2` (27.6s at `-O1`), and one unit, `lower.c` (2.2 MB, 812 functions), took 14s alone,
so 8 jobs finished everything else and waited for it. `-ftime-report` spread the 14s over
every optimisation pass (parsing 0.2s, `scheduling 2` 14%), and no function was over 3,300
lines, so nothing one flag or one function would fix. A compiler built at `-O1` emits
the same C 22% slower (5.6s against 4.6s on a self-emit), so `-O1` is not the default.

Cutting a module of 400+ functions into parts of 192–512 KB (`emit_parts`, boundaries by
function-name hash) made 40 units of at most 2.85s each:

| | before | after |
|---|---|---|
| cold build | ~27s | 21.5–23.7s |
| warm, nothing edited | 3.96s | 3.87–4.03s |
| warm, one string in `lower.mpl` | 20.6s | 7.1–7.7s |
| `cc` phase alone, 8 jobs | 21.2s | 17.3s (10.7s at `-O1`) |
| `cc` CPU, serial | 48s | 57s |

Each extra unit costs ~0.2s of fixed `cc` work — `lower.c`'s parts take 16.9–17.4s against
its 15.3–15.5s whole, measured back to back — so the cold build is now bound by throughput,
not by the largest unit. The parts repeat only the runtime's statics, which `cc` drops.


## A warm `mplc build morphl-lsp`, the tables: 4.23s → 3.80s (2026-11-17)

Nothing edited, every object cached; five runs each, back to back, in two copies of
the project (two compilers in one project prune each other's interface caches, which
read as 5.7s). Medians 4.23s and 3.80s, −10%. With frame pointers, lowering is ~60% of the
run and flat; what came off was the table walks, and the compiler now uses §8's arrays
for the first time:

| self | what | now |
|---|---|---|
| ~8% | emit's `with_decls`: a ten-level `dtrie` walk per identifier of every output (`nm_get` from `took` and `refs`) and per chunk (`at_k`, `has_k` in `close`/`taken`) | the finished name tries flattened to 1,021-bucket arrays (`flat_of`), the chunks an array by position, and the selection an `Int` array per output |
| ~3% | `ir.mpl`'s trie (the type index `tytrie`, `tyix`, emit's `hx`/`ix`): ten levels, 840K lookups at ~2.8 entries a bucket | branches of 32 children in an array, two levels; `trie_add` copies the one it changes, so it stays persistent for `put_snap` |
| ~2% | `types.mpl`'s eight class-keyed tables (`ctable`, `rtable`, `ktable`, `bttable`, `mktable`, `untable`, `cntable`, `xtable`): fourteen levels each | 16,381-bucket arrays written in place — a `cid` is never reused or rolled back, so they never needed to be persistent |

The emitted C is byte-identical for the compiler and the language server. What is left is
lowering's own walks — `lookup`'s environment scan and its `pt_find`, `find_fld`,
`mx_find`, `dx_find`, each ~1–2% — which are persistent because `put_snap` rolls them
back, and `unroll` (~1.9%), whose self time is the dispatch of calls that mostly answer a
non-`μ` unchanged.

A compiler built at `-O1` overflows the default 8 MB stack on `mplc
lsp/morphl_lsp.mpl` (the committed one too; it runs with `ulimit -s unlimited`), which
`-O2` does not: another reason the cold-build `-O1` stays opt-in.

## A warm `mplc build morphl-lsp`, member lowerings: 3.77s → 2.87s (2026-11-17)

Counted in the emitted C: lowering the language server's closure ran `lower_prop_func`
**10,319** times and lowered **13,827** member bodies, for **3,848** member functions in the
output. §5.5's retry rolls back everything lowered since the member's snapshot, and that
was mostly members that never read it: `types.mpl`'s `show_to` reaches `sort_key`, which
reaches the rendering cache's seven helpers, and each retry of the `show` group lowered all
of them again — 34 times over the run. Halving the walks per lookup could not touch that;
not redoing the work could.

Before a `$func` member of an imported module is lowered, the `$func` members its strongly
connected component names outside itself are lowered first, outside its snapshot
(`pre_lower`). They cannot reach the component back, so none reads it unsettled; each would
have been lowered inside the pass anyway, and `force_props` lowers every member, so only
the order changes. The components are Tarjan's over member positions, edges from each
body's `Pa.free_names`, once per module (`mod_sccs`); a component whose list was found all
lowered is not looked at again in that run (`lower_epoch`). A block's or a specialisation's
module lowers members only as they are projected and is left alone.

| | before | after |
|---|---|---|
| `lower_prop_func` | 10,319 | 4,366 |
| member bodies lowered | 13,827 | 5,737 |
| `intern` | 840,255 | 435,024 |
| warm, nothing edited (medians of five, back to back) | 3.77s | 2.87s |
| self-emit | 4.17s | 3.55s |

The first cut walked each member's reach and blocked set per entry and gained ~5%: the
walk over a large recursive group was redone by every member of it (`reach_go` 9.6%,
`block_pass` 5.9%). Precomputing the components made the per-entry cost one list. The
emitted C changes — lambdas take their per-module ranks in the new order — so the first
build after it recompiles most objects.

## A no-op `mplc build morphl-lsp`: 2.70s → 0.065s (2026-11-17)

A profile after the member-lowering change was flat: lowering ~40%, emit ~19%, inference
~12%, parse ~8%, verify ~5%, no symbol over 2.1% self. Widening the type index's tries from
1,021 buckets to 16,381 changed nothing (2.70s against 2.70s, five each, back to back):
scan length was not the cost, the per-lookup call was — the sixth time in this file. What
the profile did say is that a build with nothing edited ran the whole pipeline to find all
40 objects cached.

So a target is keyed by what it is made from (BUILD.md, B7: `target_key`) and skipped when
the key and the executable are both there; the build program likewise (`build.key`). Three
costs followed the first cut down:

| no-op build, medians of five | time |
|---|---|
| before | 2.70s |
| target skipped; closure hashed with `T.hash_str`, imports by the lexer | 0.24s |
| FNV-1a (`text_hash`) over the closure's 1.5 MB, not a scrambled mix per byte | 0.17s |
| imports off the bytes, lexing only an oddly written one; the build program keyed too | 0.065s |

An edited build gains nothing from this; it still pays the pipeline above.

## An edited `mplc build morphl-lsp`: parse each module once, −3.4% (2026-11-17)

INCREMENTAL.md's step 2. Lowering's `load_module` read and parsed every module the
pipeline's inference had already parsed: 3.6% of an edited build, all of it under
`lower_ok`. Inference now keeps each module's items as parsed (`cx.msrcs`, `Pa.src_ent`,
by resolved path), `check` hands them to lowering (`st.srcs`), and `load_module` takes them
from there, reading the file only when lowering was not handed them (`lower_test`, a pass).
The emitted C is unchanged. Parse under `lower_ok` went from 3.6% of the samples to 0.

| edited build (a comment in the entry), medians of ten, interleaved | time |
|---|---|
| before | 2.74s |
| after | 2.65s |

The two compilers ran alternately, each in its own copy of the tree so neither pruned the
other's interface cache (`cache_for`); five back-to-back runs of each had not separated them.

## What a lowering-cache hit would pay to load types: ~0.05s against ~1.3s (2026-11-18)

INCREMENTAL.md's third risk: a hit binds a module's members from a record instead of
lowering them, so it must intern their types into the table itself. If that cost what
lowering the module did, step 3 would buy nothing. A scratch driver (not committed) checked
`lsp/morphl_lsp.mpl`, wrote types with `tyio` (one writer, so `R` back-references span the
whole file), and a second run read them back and `L.intern`ed each into a fresh `lstate`,
the way a hit would. Compiled, roots `src` and `.`, no interface cache, best of three:

| run | time |
|---|---|
| parse + infer | 1.69s |
| parse + infer + lower | 3.00s, so lowering ~1.31s |
| the same for a stub entry importing the same ten modules | 1.51s / 2.81s, lowering ~1.28s |
| read 653 types, the parameters and results of the non-entry modules' 3,600 functions (66 KB), and intern them: 1,266 entries once their parts are in | 0.06s |
| the same with every frame slot's type: 1,156 written, 1,288 entries | 0.06s |
| every type in the program's table: 4,534 written (231 KB), 4,534 entries | 0.09s |
| reading alone, any of the three files (mostly process start) | 0.02–0.04s |

So interning even the **whole** table costs ~0.05–0.07s, against ~1.3s of lowering the
modules, and the entry's own lowering is the difference between the two programs, a few
hundredths of a second. Reading back the whole table gives exactly as many entries as were
written, so the round trip neither splits nor merges a type.

The other cost of a hit is lowering again what loaded modules request of each other:
312 of the server's 4,094 functions are in `mpl_req`. `spec_with`, every specialisation
lowered anywhere, is 3.2% of the run's samples inclusive (`perf --call-graph fp`, which
undercounts through tail calls), so ~0.1s at most. A hit should therefore cost ~0.15s
where lowering the modules costs ~1.3s: an edited build of the server ~2.55s → ~1.4s, before
caching emitted text as well (emit is ~20% of an edited build, nearly all of it for the
unchanged modules).

## An edited `mplc build morphl-lsp` once emit is cached: lowering is 56% (2026-11-19)

INCREMENTAL.md 3c's first piece took an edited server build (a comment in the entry) from
3.05s to 2.68s, medians of five. What is left, from `perf record -F 4000 --call-graph fp` on
`bootstrap/mplc.c` built `-O2 -fno-omit-frame-pointer`, the build warm and the cache full,
inclusive shares of the run's 2.56s of samples:

| phase | symbol | samples | of the attributed 76.9% |
|---|---|---|---|
| lowering, all of it the modules' loads (`load_items` 44.6%; the entry's own is noise) | `lower_file` | 43.4% | 56% |
| inference, nearly all loading modules through the interface cache (`load_module` 10.9%, of which reading interfaces 2.9%) | `infer_file_c` | 15.3% | 20% |
| emit with every module cached: the program-wide setup (header, every prototype, reporters) | `emit_program` | 6.9% | 9% |
| verify, every function | `verify` | 5.2% | 7% |
| the cache's keys, reads and writes (`ec_emit` less emit) | | 3.0% | 4% |
| the target's key (`closure_hash`) | `target_key` | 2.2% | 3% |
| hashing every output's C to name its object | `objects` | 1.8% | 2% |

23% of the samples have no usable chain — `malloc` and the kernel, mostly, whose callers are
lost without frame pointers in libc — so a phase's time is its share of 2.56s (a floor) to
its share scaled by 1/0.769 (if the lost samples fall alike). `mpl_utf8_ok` is 3.1% self:
every source file is read and validated by `target_key`, by the cache's keys and by
inference, three times each.

So a lowering cache (INCREMENTAL.md steps 3c–4) still has ~1.1–1.4s to take, less ~0.15s of
loading records (2026-11-18 above) and some of verify's 0.13–0.17s too, since a stub has no
body to verify: an edited server build of **~1.3–1.6s** from 2.68s. Next after it is
inference at ~0.4–0.5s, nearly all of it parsing modules and reading their interfaces. The
cheap ones: reading each source once instead of three times (~3%), and `emit_program`'s
setup, which is whole-program work redone for every module the cache already has (~0.2s).

## What lowering again from records costs: ~0.35s against ~1.5s (2026-11-19)

INCREMENTAL.md 3c's third piece lowers a program a second time with every load read from its
record (`L.lc_replay`). This is what that second lowering costs, measured before `mplc build`
uses it. A scratch copy of `lcheck.mpl` (not committed) stops after a chosen phase, so phases
are the differences between wall times. Compiled `-O2`, roots `src` and `.`, no interface
cache, every module a hit:

| stop after | server | `mplc.mpl` |
|---|---|---|
| parse + infer | 1.9–2.1s | 1.65–1.7s |
| + lowering, no records | 3.45–3.6s (lowering ~1.5s) | 3.1–3.2s (~1.45s) |
| + lowering writing records | +0.2–0.35s | |
| + emit and the §6a facts | 4.7–4.8s | 4.0–4.1s |
| + the second lowering, every load replayed | 5.05–5.2s (**~0.35–0.4s**) | 4.4–4.5s (**~0.35s**) |

`perf record -F 2000 --call-graph fp` over the server's run, the samples of the second
lowering split by the innermost `lc_*` frame on their stack:

| where | before | after |
|---|---|---|
| the second lowering, from emit's last sample to the end | 0.44s | 0.38s |
| reading records (`lc_load`, not counting what it replays) | 0.23s | 0.19s |
| …of which decoding each record's `T` table (`lc_rdtys`, `tyio`) | 0.12s | 0.12s |
| replaying requests (`lc_evs`, not counting nested loads' records) | 0.10s | 0.09s |
| …lowering the members and specialisations asked for (`lower_prop`, `spec_args`) | | ~0.06s |
| …a nested load's own work before its record (`load_items` → `file_props`) | | ~0.05s |
| lowering the load's own specialisations' members again (`lc_relowers`) | 0.01s | 0.01s |
| the entry file, outside every replay | 0.03s | 0.03s |

Two scans in the reader were quadratic and are gone: `lc_fdef` found a member by walking its
module's list, where the module's `mix` index answers (`find_mprop` was 43 of 465 samples),
and `lc_opqs` asked whether an identity was registered by scanning every module's (`lc_has_opq`,
64): it asks this module's now, gathered once (`lc_opq_of`). A third, in `file_props_at`, was
in both lowerings: each member asked whether its name was already a member by scanning the
ones before it, and §4.1 makes that only ever a `$fwd`'s name, so it asks those.

What this says about the plan:

- **The prediction (~0.15s, 2026-11-18 above) was low by half.** It counted interning the
  types once; each record carries its own `T` table, so a type the 711 records share is
  decoded and interned once per record. One table for the whole cache would remove most of
  the 0.12s.
- **Re-lowering a load's own specialisations' members costs nothing**: by the time
  `lc_relowers` runs, the replayed requests have lowered nearly all of them.
- **Writing records costs about what reading them does** (`lc_leave` 0.34s of the first
  lowering, nearly all `lc_render`). A real build writes only the records of loads it missed.
- So a build where every module hits lowers in ~0.35–0.4s instead of ~1.5s, **~4x**. On
  2026-11-19's edited server build above that is ~2.68s → ~1.6–1.7s, before verify leaves stubs
  alone.

## `mplc build` lowers an unchanged module from its record: an edited server build 2.85s → 1.35s (2026-11-20)

`mplc build` now writes every load's record beside its emitted text (`obj/<key>.l`) and reads a
module from its record when its outputs and its record are cached and every module it imports
is read from its record too (INCREMENTAL.md 3c, fourth piece). Measured in a warm copy of the
repository: the server built once, then a comment appended to `lsp/morphl_lsp.mpl` before each
build. Five builds per compiler, interleaved, in two copies of the tree:

| | committed compiler | reading records |
|---|---|---|
| edited server build | 2.69–3.00s | **1.32–1.39s** |
| cold server build (mostly `cc`) | 33.6s | 31.3s |
| modules read from records | — | 21 of 21 |
| objects compiled | 0 of 43 | 0 of 43 |

No object was compiled in either column, so `main.c` and `mpl_req.c`, which no cache holds,
come out byte for byte what lowering everything makes of them. `perf` on the build, `-F 4000`,
inclusive:

| phase | before (2026-11-19) | now |
|---|---|---|
| lowering (`lower_file`) | 1.1–1.4s | **0.42s**: replaying the loads 0.39s, of which reading the records 0.20s |
| inference (`infer_file_c`, interface cache) | ~0.4–0.5s | 0.45s |
| emit | ~0.25s | 0.16s |
| verify | 0.13–0.17s | **0.02s**: a stub's body is a unit |
| parse | | 0.13s |
| the keys (`target_key`, `mk_go`) | | 0.15s |

What is left is spread out now. Inference is the largest part (parsing every module and reading
its interface), then reading records (the per-record `T` tables, 2026-11-19 above), then the keys,
which read every source twice more.

A build that misses pays for writing the records: about 0.3s of rendering on a cold server
build, and on an edited one only for the modules it lowered.

The first version read nothing, which is how it went unnoticed. Two bugs did it: the reader
checked the first record of a file it had decoded newest first, and the writer reversed a file's
records twice. Both builds still linked from the same objects, because a miss is lowered
correctly. So `tools/ecache_check.sh` now counts the records each build read, and fails under
ten. A third bug hid every `std` module: the key scan finds `$import` in a comment, so
`std/core.mpl` named itself as an import and failed the closure rule. A module's dependency on
itself is ignored now.

Three more bugs showed only when a record written in one program was replayed in another
(INCREMENTAL.md 3c, fourth piece). They were the missing imports, requests that hit, and what
the requests made. The fixes add logging to every build that writes records: a request that
finds what it asks for is logged once per load, found by a scan of the load's log. The
measurements above include it.

## `tests/std/derive_test`: 4 GB → 875 MB, by memoising the unrolling of a `μ` mid-knot (2026-11-26)

`tests/std/derive_test` peaked at **4 GB**, which made `zig build test` depend on how many steps ran
at once. One run under the 9 GB cap was killed while the same tree passed with `-j6`, and the
test took the same 4 GB under the committed compiler too. Nearly all of it was inference. The
LSP's `--check` child, which parses and infers but does not lower, measured 3.8 GB. Two lines did
it: `$specialize L.list ($call sh (none))`, a library template at a type whose members are
derived, cost ~610 MB on its own, and the `HM.map` lines after it ~0.8 GB more.

`perf` (`--call-graph fp`, on a frame-pointer build of `bootstrap/mplc.c`) put **80%** of the time
under `T.unroll`, nearly all in `subst_bnd` and `remap` rebuilding the body. The memo was never
hit. `untable` is keyed by `cid`, and a `cid` leaves out props' types (`same` ignores them). So
since P12 (STDLIB.md) a `μ` holding a placeholder anywhere (`occurs_all (t, -1)`) was not stored:
a settled `μ` of the same class would otherwise be handed members whose knot had not closed.
Deriving is what makes that the common case. Each derived member (`eq`, `lt`, `show`, `hash`)
takes another value of its own type, so while the list's body is typed every unrolling of the
list type holds placeholders in props' types, and each one rebuilt the whole body.

The hazard is real, and measured: storing such `μ`s in `untable` regardless took `derive_test` to
**660 MB**, and `derive_test` no longer compiled.

`vntable` is a second class-keyed table, only for `μ`s that hold a placeholder. An entry answers
only when `same_full` agrees with its key: `same`, plus every prop's type, compared recursively
without allocating. Below any node where neither side holds a placeholder (`has_pa`) the
comparison is plain `same`, which is exactly what `untable` already trusts. An intersection is
compared in order, so two orderings of one set can only miss. `untable` is unchanged, so a settled
`μ` is never handed a mid-knot unrolling, and a mid-knot one only ever gets an unrolling built
for a `μ` identical to it.

| | committed | `vntable` |
|---|---|---|
| `tests/std/derive_test` | 4 GB, 7.2s | **875 MB, 2.1s** |
| the language server (`zig build lsp`) | 2.0 GB, 6.3s | 1.9 GB, 6.2s |
| a self-emit (`mplc src/mplc.mpl`) | 1.3 GB, 4.3s | 1.3 GB, 4.5s (noise) |
| `zig build test`, default parallelism | killed at 9 GB, sometimes | passes, peak 7.6 GB |

Peaks are a systemd scope's (`MemoryMax=7G`), as `journalctl` reports them on exit. Part of
the gap to the unsafe 660 MB is probably `μ`s that are one type but differ in a placeholder's
number, which `same_full` keeps apart. That is unmeasured: count `vntable`'s hits and misses
before trying to close it.

## The first `$free`s: a self-emit's peak 1,428 MB → 1,299 MB, −9% (2026-11-28)

The first graduated feature (BOOTSTRAP §0.3). Prelude's `list` gained `rev_free (xs, acc)`
and `free (xs)` (`4084458`): each cell is released as it is read, through `raw_free` of
`box_ptr (xs.tail)`, as `std/list` does it, since `$free` takes only a name bound from its own
`$alloc`. They are sound only where nothing else holds the list or any suffix of it, so each
use below is a list its function built itself, from `nil`. `list_rev_free.mpl` is the fixture,
under a 20 MB cap that `reverse` overflows.

Peak RSS of `mplc src/mplc.mpl` (`getrusage`'s `ru_maxrss`), the committed binary and the
changed one interleaved, both compiling the same source and emitting identical C. The
before-figures drift by a megabyte or two between rows because each row's source moved:

| commit | change | peak before | peak after |
|---|---|---|---|
| `22c4cfc` | `lexer.tokenize` orders its tokens with `rev_free` | 1,428 MB | 1,403 MB |
| `4b91deb` | `verify`'s merge sort gives back each run it merges, and the sorted list | 1,404 MB | **1,313 MB** |
| `d5b7466` | `lower_call` frees the argument types it never reads; `finish_raws` orders with `rev_free` | 1,315 MB | 1,299 MB |

Time did not move (4.35–4.41s each side). Each was also checked under ASan and UBSan, with
`ulimit -s 2000000` because ASan's frames overflow 8 MB, and the C those builds emitted was
byte-identical. `verify` is the big one because its working set is all garbage once it
answers: the node indices it sorts are the whole program's.

**Tried and dropped: `append_exprs`.** Its backwards copy of `xs` is its own and could be
released as it is read. Peak stayed at 1,299 MB in three runs each, since `ys` is nearly
always empty (the 2026-11-08 change already skips that case) and otherwise a few cells. So
the 2026-11-05 list of `reverse` callers is used up: `verify.merge`, `lexer.tokenize` and
`lower_args` are done, and `append_exprs` is nothing now.

What is left is not temporaries. A self-emit's peak is still about five times the live set
measured earlier (~257 MB), because the garbage that remains belongs to structures that
outlive the function that built them. Measure what is live at the peak (the Boehm method,
"Where the compiled compiler's memory goes") before choosing between release by phase and
release by owner. One constraint for the by-phase route: a list cell's `$alloc` draws on the
`allocator` in prelude's lexical scope, which is the root. A phase cannot route its cells
to an arena without passing an allocator through the templates.

## What is live at a self-emit's peak: ~130 MB of 1,300 (2026-11-28)

Measured as CLAUDE.md describes, on a scratch copy of `bootstrap/mplc.c`. `malloc`, `free`
and `realloc` go through Boehm's `GC_MALLOC`, `GC_FREE` and `GC_REALLOC`, and each object
carries a 16-byte header tagged with its `mpl_alloc` call site (569 sites, each named by its
enclosing function). After a `GC_gcollect`, `GC_enumerate_reachable_objects_inner` sums what
is reachable per site. Snapshots are taken at `lower_ok`'s entry (inference done), at
`verify`'s (lowering done), and at exit, which is the peak: allocated-minus-freed only grows,
since emit frees nothing. The instrumented binary's output is byte-identical to the committed
C. Megabytes here are MiB.

| | inference done | lowering done | the peak, emit done |
|---|---|---|---|
| allocated so far | 651 MB | 992 MB | 1,386 MB |
| live | 123 MB | 168 MB | 126 MB |

Live is an upper bound: the scan is conservative, and the headers add 16 bytes per object.
So **about 87% of the peak is garbage nothing releases.** Of what is live after inference,
58 MB is prelude list cells and 33 MB the type tables (`raw_block`, `vntable`, `ix_branch`);
lowering's own state is gone by the end.

**A conservative collector needs `-ftrivial-auto-var-init=zero` on this C, or it reads
garbage as live.** Without the flag the same run reported 434 MB live, 111 MB of it every
cell inference's `cx.defer` ever allocated. Back-references (every reachable object scanned
for pointers into those cells) showed the lists linked to each other: a `nil` node's union
payload is never written, so it is copied around holding whatever stale stack bytes it had,
and some of those are pointers to old cells. That costs the real binary nothing, because
`malloc` does not trace, but it would defeat any conservative GC put under this output.

Garbage by site (allocated minus the most ever live in a snapshot; explicitly freed cells
count as garbage here too). The top 25 sites make 887 MB of it:

| garbage | site |
|---|---|
| 138 MB | the runtime's strings: `concat`, `int_to_str`, `concat_all` |
| 108 MB | `T.tys` cells, rebuilt by substitution and joining (`root_env0`, `lower_form`, …) |
| 98 MB | inference's `cx.defer`, all of it (below) |
| 89 MB | `Int` lists: lowering records' `lc_counts`/`lc_lens`, `verify`'s runs, `ci_insert` |
| 81 MB | `Str` lists, chunks of renderings: `show_to`, `pretty_to`, `emit_tcsig` |
| 52 MB | field lists: `insert_field`, lowering's `own_inits`, `step_wrap`, `rg_obj` |
| 50 MB | `IR.kids_of`, all of it |
| 46 MB | the lexer's token lists (the backwards one is freed since `22c4cfc`) |
| 40 MB | emit's chunks (`ch_merge`, `ch_take`, `mark_k`) |

**`cx.defer` is algorithmic waste, not a lifetime problem.** A self-emit defers 590 subtype
checks (`defer_check`, for a placeholder still unsolved) and re-parks them **428,344 times**,
across 6,716 calls to `recheck_defers` (at most 197 pending at once). The reason is that every
`infer_block`, nested ones included, re-checks *every* pending check at its end, and those
include the enclosing knots' checks, which the block's answers cannot touch. Each re-park
rebuilds the check with both types substituted again, so the cost is 240-byte cells plus the
substituted types.

What it means for releasing memory. Releasing a whole phase would need its survivors copied
out first, since they sit in the same allocator as its garbage, and a list cell can only
come from the root (above). That leaves per-site work: algorithmic fixes such as `cx.defer`'s
and `kids_of`'s, and `rev_free`/`free` where a function owns a temporary.

## Two algorithmic wastes gone: a self-emit's peak 1,300 MB → 1,175 MB, −10% (2026-11-28)

Both from the garbage table above, each measured as the maximum RSS of a self-emit, three
runs of the old and new binaries interleaved, with the new one's output identical to the old
one's from the same source.

| change | peak | time |
|---|---|---|
| before | 1,300 MB | 4.34–4.56s |
| `cx.defer`: a block rechecks only the checks parked inside it (`e13b40b`) | 1,196 MB | 4.21–4.43s |
| `IR.trie_put`: emit's tries are written in place | **1,175 MB** | 4.12–4.16s |

**`kids_of` had two kinds of caller, and only one could stop copying.** Counted by caller in
an instrumented build: each `trie_add` copies `trie_depth` = 2 arrays of 32 children, 68,318
copies in a self-emit. Emit's three tables made 28,446 of them: `ix_of` and `hx_of` (4,741
adds each) build a table once from nothing, and `mark_emitted`'s `st.emitted` (4,741) is only
ever replaced by its own update. None of them has an old version anyone reads, so
`trie_put` writes a branch's children in place and builds new arrays only for a path through
an empty subtree. That was the 21 MB.

Lowering's `tytrie` and `tyix` made the other 39,872 (9,968 adds each), and their old versions
*are* read: `take_snap` holds them and `put_snap` restores them. Stamping each branch with a
generation that `take_snap` bumps, and writing a branch in place only within its own
generation, was tried and measured: 7,516 snapshots against 9,975 adds, so nearly every add
follows a fresh snapshot, and it removed 30% of lowering's copies for **4 MB** of peak. Not
landed: 0.3% does not pay for an invariant ("only a snapshot holds an old trie") that a new
reader of `st.tytrie` would break silently. Making lowering's tables cheap needs rollback that
does not restore them, which is the index-reuse problem in CLAUDE.md's interning notes.

## `marks_of` stops where no mark is: a self-emit 4.3s → 3.95s, −9% (2026-11-29)

Found by a pilot of the compiler using `std` (BOOTSTRAP §0.3's row 3): emit's output buffer,
`say`'s chunk list, as one `std/str` text cleared after each cut. The pilot itself worked — a
fixed point, 19 MB off the peak at the same speed — but importing `std/str` into the compiler's
closure cost far more than it saved, out of all proportion to the module (`std/str` alone
compiles in 0.2s and 101 MB):

| self-emit | peak | time |
|---|---|---|
| HEAD's source | 1,175 MB | 4.3s |
| the pilot's source (emit imports `std/str`; `-L .`), HEAD's binary | 1,567 MB | 6.4s |
| the pilot's source, the pilot's binary | 1,548 MB | 6.4s |

`perf` put the added time in one place: `T.marks_of` with `marks_fields` and `marks_tys` went
from 9.9% of a self-emit to 25.5%. §5.3a's escape marks are collected from every call's
argument and result types while a body with a marked parameter is typed, and `marks_of` walked
each type to the end every time, with no exit — `std/str`'s types (texts, views, the allocator
trait objects) are big, so each walk grew. A mark is not identity (`same` ignores it), so the
answer cannot be cached by class as `markable`'s is; it is recorded at construction instead, as
`pv`, `pa` and `fb` are: `pm`, true when the node's own `marks` or anything `marks_of` walks has
one. `marks_of` answers a node without one at once.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,189 MB | 4.25–4.38s |
| `pm` | 1,205 MB | **3.91–3.98s** |

The output is byte-identical. The peak is 16 MB (1.3%) higher, one word on every compound type
node. Against the pilot's source the time went 6.4s → 5.0s, so importing `std/str` now costs
~1.0s rather than 2.1s, and still ~410 MB of peak: the memory side of that closure cost is not
`marks_of`, and is the next thing to find before the compiler moves to `std`. (The pilot also
needs every build of the compiler to name a root: `std/str` imports `"std/core"`, which
`mplc src/mplc.mpl` alone does not resolve.)

## What `std/str` costs in the compiler's closure: one fix, and where to hold a text (2026-11-29)

The `std/str` pilot above still cost ~410 MB of peak after `pm`. Counted per allocation site
and per phase (each typed `mpl_alloc` site tagged with its function and type, one binary run
over both sources), nearly all of it was inference: 496 MB allocated → 867 MB, against
+19 MB in lowering and +8 MB in emit.

**The largest site was algorithmic and is fixed.** `pesc_run` (§5.3a's calls to a function
still being typed, checked when it closes) rebuilt the whole pending list at *every* closing
function, though most have no call in it: 262,864 cells of 480 bytes in the pilot, 120 MB,
and 28.5 MB on today's source. `pesc_any` scans first, without allocating, and the list is
rebuilt only when a call is due.

| | today's source | the pilot's |
|---|---|---|
| before | 1,204 MB | 1,619 MB |
| `pesc_any` | **1,175 MB** | 1,497 MB |

Output identical; time unchanged.

**Most of the rest was where the pilot put the text, not `std/str`.** It made the text a field
of emit's `estate`, and `estate` is the first parameter of nearly every function in `emit.mpl`.
A text holds its allocator as an `M.any` trait object, and a trait object makes a type
`markable` (§5.3a: it may carry an escaping function), so every one of those parameters took a
marked deep copy of a large type while its body was typed: 187K more type classes (`ckey`),
67K more blocks, and `mark_tys`/`mark_fields`/`bind` among the growing sites. With the text a
module-level global of `emit.mpl` instead, and `estate` unchanged:

| self-emit | peak | time |
|---|---|---|
| today's source, today's binary | 1,175 MB | ~4.25s |
| pilot (global text), today's binary | 1,291 MB | ~4.3s |
| pilot (global text), its own binary | 1,271 MB | ~4.3s |

So the pilot saves 20 MB against ~116 MB for `std/str`'s own closure, about what `std/str`
costs compiled alone. **The rule this gives for moving the compiler to `std`:** keep a value
holding a trait object (any `std` container with an `M.any` allocator) out of the state blocks
that every function is handed; hold it where few signatures see it. And a container replacing
garbage worth less than its module's closure is a net loss.

## A type's temporary lists given back: a self-emit's peak 1,175 MB → 1,098 MB, −6.5% (2026-11-29)

The garbage table of 2026-11-28 counted explicitly freed cells as garbage, so it overstated
the sites that already give theirs back. Measured again as **net** bytes per site (each
`mpl_alloc` carrying a 16-byte header with its site, so `raw_free` credits it back): a
self-emit allocates 1,036 MB through typed sites and the runtime, frees 110 MB, and keeps 926.
The `Int` lists, 89 MB in the old table, are 33 MB net — `verify`'s sort and `rev_free` free
nearly all of theirs. What is kept, largest first: the runtime's strings 185 MB, `T.tys` cells
118 MB, field lists 71 MB, `Str` lists 69 MB, emit's chunk lists 40 MB.

A `T.tys` cell holds a type node inline, ~120 bytes, and the lists of them came mostly from
two shapes in `types.mpl`, both of a list the function itself builds and throws away:

- **Map, then reverse.** `remap_tys` (and its `_fields`/`_props`), `mark_*`, `unmark_*`,
  `make_frame_*`, `canon_*`, `sib_*`, `wrap_members` and `shty_tys` build their answer
  backwards from nil and `reverse` it, keeping the backwards copy. Every caller passes nil, and
  each step conses a fresh cell onto it, so `rev_free` gives each cell back as it is read.
- **`t_union`'s three lists.** The members deduplicated (`m0`), the members keyed and sorted
  (`shty_addall`, whose insertion rebuilt the prefix before each new member and left the old
  one behind), and the sorted list itself. Only the last is kept by the union. `m0` and the
  keyed list are freed once read, and `shty_ins` gives back each cell it rebuilds past.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,175 MB | 3.96–3.98s |
| after | **1,098 MB** | 3.94–3.95s |

Output byte-identical.

## The field lists' temporary copies given back: a self-emit's peak 1,097 MB → 1,078 MB, −1.7% (2026-11-29)

Net bytes per site again, on `e18e883`: the `Str` lists 88 MB, `T.tys` 86 MB, `T.fields` 64 MB,
emit's chunk lists 42 MB, `Int` lists 35 MB. A `T.fields` cell (a `{name, ty}` inline, also
inference's environment entry, `binding`) is ~136 bytes. Its cons and `reverse` calls charged
to their callers:

| caller | cells | |
|---|---|---|
| `bind` | 176,436 | inference's environment, which templates and `cffns` hold: kept |
| `rev_free` | 80,437 | the earlier fix, giving back as it goes |
| `remap_fields` | 63,163 | the same, read by `rev_free` |
| `ix_seg` | 49,351 | a file's entries copied oldest first for `ix_make`, then dropped |
| `lower_item0` → `lower_block`'s `reverse` | 22,590 × 2 | the block's fields, newest first |
| `env_take` + its `reverse` | 21,285 × 2 | |
| `upd_field`, `put_field` | 28,551 | a `$fwd`'s completion rebuilding the prefix: kept |
| `apply_res_fields` + `infer_block`'s `reverse` | 12,646 × 3 | |
| `rec_step` → `mod_value`'s `reverse` | 3,773 × 2 | |

Four changes, each to a list the function built itself from nil:

- **`apply_res_fields` reads `s.flds` as it is**, newest first, so consing its answers puts
  them in order: both `reverse`s (the input's and the answer's) are gone.
- **`env_take`, `lower_block` and `mod_value` reverse with `rev_free`** — the fields, and the
  block's slots and `fids` beside them, which are the same accumulator's.
- **`ix_make` frees `ix_seg`'s copy** once the trie is filled: an `ixent` holds the name and
  the type, never a cell.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,097 MB | 3.96–4.18s |
| after | **1,078 MB** | 3.97–4.16s |

Output byte-identical, and ASan/UBSan clean on the self-emit. What is left of the field lists
is `bind`, whose cells the environment's sharing keeps out of reach of a local rule.

## `join` builds no list to ask a question: a self-emit's peak 1,082 MB → 1,036 MB, −4.3% (2026-11-29)

Each `T.tys` cell tagged with the caller of `cons` (a header on its allocation, credited back
when it is freed): a self-emit makes 1,149,700 and frees 445,761. Of the 703,939 kept — live
ones included — the most came from `join`:

| caller | cells kept |
|---|---|
| `rev_free`, the answers of `remap_tys` and its kin | 192,055 |
| `join_atoms` | 133,122 |
| `sib_add` (both conses) | 113,016 |
| `reverse`: lowering's `join_tys` 53k, `param_tys` 15k, `infer_params_go` 13k, `arg_types` 4k | 86,601 |
| `keep_unless` (`drop_absorbed`) | 70,328 |
| `canon_keep`, `canon_set` | 43,586 |

`within` asks whether a join adds anything, and it is asked of nearly every join. It put each
side's atoms in a list, a union's members or a new one-cell list of the type itself, so most
joins cost two cells and kept them. `atom_into` asks the same of a type in place now, and
`join_in` adds a non-union to the members with no list either. The rest of `join` works on a
list made entirely of cells the one call conses, since the members are copied in by value, so
the call can give them back. `drop_absorbed` frees the list it filters as it reads it,
`sib_add` frees its `rest` copy (and `rev_free`s it onto the tail), and `join_union` frees the
members once `t_union` has copied them. The four `reverse`s of an accumulator built from nil
are `rev_free`s, and so is `join_tys`'s inner copy of the settled table.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,082 MB | 3.84–4.03s |
| after | **1,036 MB** | 3.82–4.11s |

Output byte-identical, and ASan/UBSan clean on the self-emit. Left: `rev_free`'s answers,
which are each a type's own list and go with the type, and `canon`'s, which are the same.

## Emit's output chunks are given back once joined: a self-emit's peak 1,036 MB → 1,007 MB, −2.8% (2026-11-29)

`say` conses every piece of C onto `st.out`, newest first, and `cut_out` joins them with
`P.join_chunks` once per declaration or output. The list was then dropped, and so was the
`[Str]` array `join_back` fills for `concat_all`: two words a piece in the array and a cell a
piece in the list, over every piece of a 9 MB output. Nothing else holds either. `say` alone
writes `st.out` and `cut_out` alone reads it, and `concat_all` copies the pieces' bytes. So
`cut_out` frees the cells (`strs.free`), and `join_back`/`join_fwd` free the array (`raw_free`
of `array_ptr`, since `array` is `mpl_alloc`). The pieces themselves are kept, because a piece
may be a literal, a slice or a string something else holds.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,036 MB | 3.81–3.91s |
| after | **1,007 MB** | 3.83–3.89s |

Output byte-identical, and ASan/UBSan clean on the self-emit.

## Emit's declaration lists are given back: a self-emit's peak 1,008 MB → 937 MB, −7.0% (2026-11-29)

Each cell of the chunk list and of emit's `Str` lists was tagged with the caller of its `cons`,
as for `T.tys` above. A self-emit makes 478,126 chunk cells, frees none, and has 8,915 chunks:
`sort_new` and `ch_sort` sorted them with a merge sort over lists, which copied each half at
every level (`reverse` 237k, `ch_merge` 130k, `ch_take` 93k) and kept every copy. Of the `Str`
cells the top three were `with_decls`'s. `guarded` joined each chunk's seven pieces into a fresh
string, copying its text once more for every output that takes it (277k cells and that copy).
`took` listed the identifiers of every text that `refs` reads (186k). `take_one`'s list of
the pieces an output takes was never given back either.

- **The sort is in arrays.** It is a bottom-up merge sort over two arrays of the chunks, then
  one cell per chunk for the answer, and both arrays are given back. A tie takes the left run,
  as the list sort did, and a stable sort's order is unique, so the output is the same.
  `sort_new` frees the old cells of the chunks it moved (`ch_drop`), since nothing but
  `st.chs` held them.
- **`guarded` conses the pieces onto the output's list** rather than joining them. Its list is
  joined once by `with_decls`, which then frees it.
- **`refs_in` frees the identifier list** once `refs` has read it.

| | peak | time, 3 runs |
|---|---|---|
| before | 1,008 MB | 3.73–3.99s |
| after | **937 MB** | 3.74–4.02s |

Chunk cells made went 478,126 → 41,866, and `Str` cells kept went 1.86M → 1.36M. Output
byte-identical, and ASan/UBSan clean on the self-emit. The largest `Str` callers left are
outside emit: `reverse` (267k), the parser's `seg_push` (182k) and `free_names` (138k), and
`types.mpl`'s `fnames_of` (132k) and `strs_insert` (111k).

## A class key no class keeps is given back: a self-emit's peak 935 MB → 855 MB, −8.6% (2026-11-30)

The `Str` list's `reverse`, counted by its caller with the cells each call copies: 266,954 in
all, `fnames_of` 132k, `pnames_of` 64k, `emit_args` 53k, `freed_take` 13k. The first two
build the field and prop names of a class key (`ckey`, `types.mpl`), and that led to the key
itself. Every compound constructor builds a key of four boxed lists (kids, field names, prop
names, prop values), each for the key alone, and asks `cid_for` for its class. Most keys find
one, and that key, its four boxes (`$alloc`) and its lists' cells were dropped. A self-emit
made 166,552 of each box.

- **`cid_for` frees a key it does not keep** (`key_free`), on a hit and when a child is not
  interned. A new class keeps its key, as before.
- **The key's lists are put in order with `rev_free`**: `fnames_of`, `pnames_of`, `pvals_of`,
  `kids_of` and `fkids_of` each reverse an accumulator they built from nil. So do `emit_args`
  and `freed_take`.
- **`norm_path` joins its segments once**: the segment list (`seg_push`, 182k cells) is put
  in order with `rev_free`, separated, joined by `P.join_chunks` and freed. It was folded
  pairwise through `concat` and dropped.

| | peak | time, 3 runs |
|---|---|---|
| before | 935 MB | 3.97–4.03s |
| after | **855 MB** | 3.78–4.05s |

Output byte-identical, also through absolute, `./` and `..` paths, and ASan/UBSan clean on the
self-emit. The parser's `free_names` (138k cells) is left: each of its callers in `infer.mpl`
and `lower.mpl` keeps its answer differently.

## The int lists: a self-emit's peak 855 MB → 839 MB, −1.9% (2026-11-30)

`IR.ints`, `T.cints` and the rest are one specialisation, `P.list 0`, so one tagged `cons`
covers them all. A self-emit makes 4,191,929 cells and already frees 3,310,843. Of the 881,086
kept:

| caller | cells kept |
|---|---|
| `ints_onto`, `with_decls`'s `close` | 357,872 |
| `reverse`: `take_slots` 123k, `restore_slots` 64k, `disc_of` 30k, `bind_params` 20k, `fn_ty_c` 15k | 265,701 |
| `fresh_slot` | 64,728 |

- **`close` gives its work list back as it takes from it.** The list started as the output's
  references consed onto `always`, which every output shares, so `always` is copied in front
  now and the list is the output's own. Its `sel` array is freed after the join.
- **`restore_slots` `rev_free`s its argument**, which is always what `take_slots` answered.
  `disc_of` and `bind_params` do the same with their accumulators, and `fn_ty_c` frees its two
  copies.

`take_slots`'s own `reverse`, of the newest-first `st.sltys` (123k), is left. `spec_inst` and
the template-value case save that list (`sy`) and put it back after the body is lowered, and a
nested function's take and restore in between would free the cells `sy` holds. Freeing it
would mean saving the slot count instead and dropping back to it.

| | peak | time, 3 runs |
|---|---|---|
| before | 855 MB | 3.77–4.14s |
| after | **839 MB** | 3.84–4.14s |

Output byte-identical, and ASan/UBSan clean on the self-emit.

## Emit's strings: fewer copies of the output, and names made once — a self-emit's peak 841 MB → 780 MB, −7.3% (2026-11-30)

A self-emit's RSS peaks at its very end, as the output is written (838 MB at 3.67s of 3.75s,
sampled every 20 ms), so everything emit allocates is live at the peak. Tagging the first
allocation of each runtime string maker with its caller (`concat_all` with the caller of
`P.join_chunks`) attributes 115 MB in 4.3M strings, 26 bytes on average, plus `malloc`'s
minimum chunk on each:

| caller | MB | strings |
|---|---|---|
| `compiler`'s `sole_text` | 24.0 | 2 |
| `with_decls` | 14.8 | 35 |
| `out_of` (each chunk's text) | 8.9 | 9,004 |
| `assign` | 8.3 | 306,140 |
| `cut_file` | 8.3 | 109 |
| `part_step` | 4.8 | 84 |
| `emit_expr0` | 4.3 | 410,150 |
| `oct3` | 0.8 | 377,556 |
| `slot_name` | 0.5 | 250,828 |
| `ty_name` + `ty_hnum` | 4.5 | 231,756 |
| `fresh_tmp` | 0.4 | 180,038 |

**The output was held three times over at the end.** `sole_text` joined every output into one
string only to read it for repeated declaration blocks, then joined the pieces it kept. Each
output's body (`cut_file`) stayed live after `with_decls` had copied it. And a big module's
part was joined (`part_step`) to be said and joined again.

- `sole_text` reads the outputs one by one, carrying what it has seen (`dedup_next`). Every
  output ends a line and every block, so it reads what the joined text held.
- `cut_file` answers a string of its own always (`cut_ownd` says whether a cut is one) and
  frees what it made on the way. `decl_one` frees a body once `with_decls` has put the
  declarations in front, unless the answer is the body itself.
- A part's bodies are said as they are (`say_all`) and joined once, by `cut_file`. With `-g`
  they are joined first, as before, so `say_lined` writes the same `#line`s.

**Names were made at each use.** `t<k>` and `s<k>` come from tables of the first 4,096
(`nm_pick`), a byte's octal escape from a table of 256 (`oct_tab`), and a type's hash and
struct name are made once per index per program (`em_hnum`, `em_tname`, sized beside
`em_tyix` by `emit_program`).

| | peak | time, 3 runs |
|---|---|---|
| before | 841 MB | 4.08–4.20s |
| after | **780 MB** | 3.75–3.81s |

Output byte-identical, on the self-emit with and without `-g`, every fixture and the language
server, and ASan/UBSan clean on the self-emit both ways. Left: the statement pieces emit builds
with `concat` only to `say` (`assign`, `emit_expr0`, `emit_args`, `call_expr`), whose
intermediates die at once. Saying the pieces instead needs a `say` of several pieces that
`-g` reads as one.

## Emit's statements said as their pieces — a self-emit's peak 780 MB → 734 MB, −5.9% (2026-11-30)

`  <dest> = <rhs>;` was made by four `concat`s, each a string kept for the run (§8's runtime
never frees what nothing `$free`s), only to be said and copied into the output. A temporary's
declaration, a slot's, a parameter's and every call's right-hand side were the same shape.
Measured on the self-emit by tagging the runtime's string makers with their caller, as above:

| caller | before | after |
|---|---|---|
| `assign` | 306,904 strings, 8.3 MB | 0 |
| `emit_expr0` | 411,057, 4.3 MB | 91,857, 1.2 MB |
| `emit_args` | 214,624, 2.9 MB | 0 |
| `call_expr` | 53,649, 1.2 MB | 0 (gone) |
| `emit_slots` + `emit_params` | 148,937, 2.1 MB | 0 |
| `join_args` (calls) | 94,930, 0.7 MB | 0 |
| every runtime string | 3.31M, 88.6 MB | **2.08M, 69.0 MB** |

`say_ps` says a list of pieces, each a chunk of its own, and gives the list's cells back; the
chunks' cells go back when the output is cut (`cut_ownd`), so a statement leaves nothing behind.
With `-g` it joins them first, so `say_lined` sees the one piece it always saw and no `#line`
moves. `assign`, `say_decl` and `say_drive` are built on it, and a call's right-hand side is
pieces too (`call_ps`, `prim_ps`, `indirect_ps`, `binop_ps`, through `args_ps`), ending in
`semi`'s fresh `;\n` for `assign_ps`. Every list handed to `say_ps` must be fresh, since its
cells are freed.

| | peak | time, 9 runs |
|---|---|---|
| before | 780 MB | 3.72–4.08s, median 4.03s |
| after | **734 MB** | 3.78–4.23s, median 4.10s |

About 2% slower: five chunk cells per statement where there was one, each `malloc`ed and freed.
Output byte-identical, on the self-emit with and without `-g`, every fixture and the language
server, and ASan/UBSan clean on the self-emit both ways.

## What a self-emit leaks, and three sites of it gone — peak 737 MB → 678 MB, −8% (2026-11-30)

Measured as "What is live at a self-emit's peak" above (Boehm, `-ftrivial-auto-var-init=zero`,
each object tagged with its `mpl_alloc` site), with two additions: each object also carries
the `cons` or runtime string maker's **caller** (`__builtin_return_address` at the maker's
entry; a `reverse`/`rev_free` wrapper passes its own caller down, so the cells it copies are
charged to whoever asked), and frees are counted per site. A site's **leak** is what it
allocated less what was freed less what is reachable at the end, which is the peak. The
instrumented binary's output is byte-identical to the real one. Requested bytes, MiB:

| | before | after |
|---|---|---|
| allocated | 1,141 | 1,132 |
| freed | 702 | 753 |
| reachable at the end | 117 | 120 |
| **leaked** | **322** | **259** |

Before, by kind: persistent tries' path copies 126 MB (inference's `ix_branch`/`ix_leaf` 44,
lowering's `kids_of` 29 and `mx`/`dx`/`pt`/`mp` tries 30, emit's `dt_branch` 8), list cells
96 MB, runtime strings 50 MB (`join_back` 24), other records 50 MB (`mod_ent_g` 18). The three
taken:

- **The token list, 23 MB.** `tokenize`'s ordered list was read by the parser and never given
  back. `parse` frees it once `parse_tokens` answers, and `parse_tokens` builds its items with
  `rev_free`; a node copies what it keeps of a token.
- **`solve`'s rounds, 21 MB.** Each round's answers are only the next round's input, so a
  round after the first frees the list it read (`solve_go`/`solve_next`), and `solve_once`
  orders its answers with `rev_free`.
- **Inference's index fills, 44 → 29 MB.** `ix_make` adds a segment's 32+ names to the trie
  of the index entry below it, which that entry still answers from, so each add copied its
  path, including the nodes the previous add of the same fill had just made. A node now
  carries the generation that made it (`g`, the entry's id) and `ix_add` writes one of its
  own generation's nodes in place (`ix_in`); anything older is copied (`ix_copy`). What is
  left is the copied old paths, which the older entries need. `ix_put`'s other users
  (`cx.ctset`, `seen_add`, `ix_set`) pass no generation and copy as before.

| | peak | time, 3 runs |
|---|---|---|
| before | 737 MB | 3.69–4.17s |
| after | **678 MB** | 3.78–4.12s |

Output byte-identical on the self-emit with and without `-g`, every fixture and the language
server; ASan/UBSan clean on the self-emit both ways. Left, largest first: lowering's
`kids_of` (29 MB; its old versions are restored by `put_snap`), `join_back`'s strings (24),
`infer.bind`'s environment cells (23), lowering's `mx_branch` (14), and the AST (`parse_form`,
`group_items`, `parse_group`, `n_form`, ~22 MB), dead once lowering is done.

## `join_back`'s strings, by caller — `mplc` prints its pieces, peak 677 MB → 668 MB (2026-11-30)

The leak profile above, with `join_back`, `join_fwd`, `join_chunks` and `join_strs` wrapped
like `reverse` so their strings are charged to whoever asked for the join. Of the 24.5 MB:

| caller | leaked | what it is |
|---|---|---|
| `with_decls` | 12.9 MB | each output's text, declarations in front: the program's C itself |
| `cut_ownd` | 5.9 MB | chunk texts, the declaration store `with_decls` copies from |
| `norm_path` | 4.3 MB | resolved module paths |
| `fn_key_of`, `name_under`, `kshow_fields`, `own_fwd`, … | under 4 MB each | keys and names |

The first two are not waste: they are the output and what it is built from, needed until the
outputs exist. Freeing them earlier would not lower the peak either, which is the self-emit's
**end** (`rsscurve.py`: 668 MB at 3.65s of 3.71s, the first byte of output at 3.65s), so
anything made at the end counts in full. What was made there is `sole_text`'s join of every
output into one string, a copy of the whole 9 MB of C, for `main` to answer. `mplc` now
prints the deduplicated pieces as they are (`C.print_text`; `print` writes a `Str`'s bytes
and nothing else) and answers `""`. Other drivers and `link` still join.

| | peak | time, 3 runs |
|---|---|---|
| before | 677–678 MB | 3.93–4.30s |
| after | **668 MB** | 4.25–4.30s |

Output byte-identical on the self-emit with and without `-g`, every fixture and the language
server; ASan/UBSan clean on the self-emit both ways.

## The leak, by kind and by phase: ~524 MB of a 668 MB peak (2026-11-30)

The leak profile of the two entries above, with two changes. Each object is also tagged with
the **phase that allocated it**, set on entry to `infer_ok`, `lower_ok`, `verify` and
`emit_program`; the modules inference loads are parsed under `infer`. And everything is now
counted at the allocator's **rounded size**. The two entries above counted an allocation at
its requested size but a free and a live object at the rounded one, so their leak figures
(322 MB, 259 MB) are low by the rounding on everything freed. Their peak figures were measured
directly and stand. Counted consistently, the books close: 111 MB reachable at the end plus
524 MB leaked is 635 MB, against the 668 MB peak, which is the end of the run.

A leak is what a site allocated less what was freed less what is reachable at the end. MiB,
rounded sizes:

| | infer | lower | emit | total |
|---|---|---|---|---|
| list cells | 126 | 92 | 16 | **234** |
| persistent tries' path copies | 47 | 82 | 18 | **147** |
| runtime strings | 24 | 14 | 34 | **71** |
| other records | 4 | 36 | 1 | **41** |
| type nodes | 15 | 6 | 0 | **21** |
| AST and tokens | 9 | 0 | 0 | **9** |
| **total** | **226** | **228** | **68** | **524** |

Parsing the entry file leaks 0.4 MB and `verify` 1.4 MB. Allocated per phase: inference 593 MB,
lowering 383, verify 94, emit 303.

The largest sites:

| leaked | where | what |
|---|---|---|
| 40 MB | infer `ix_branch` (+ `ix_leaf` 7, `ix_copy`'s cells 7) | the environment index; older index entries read the paths copied |
| 30 MB | lower `kids_of` | the type tries, whose old versions `put_snap` restores |
| 24 MB | `infer.bind` | environment entries |
| 20 MB | `lower.mod_ent_g` | module entries, rebuilt on each update |
| 19 + 10 + 6 + 5 MB | lowering's `mx`, `dx`, `pt`, `mp` tries | path copies |
| 14 + 6 MB | emit `with_decls`, `cut_ownd` | the outputs and the declaration store |
| 13 MB | `types.raw_block` | block type nodes |
| 11 MB | emit `dt_branch` | the declaration name trie |
| 10 + 6 + 6 + 5 MB | `parse_form`, `parse_group`, `group_items`, `n_form` | the AST |
| 8 + 8 + 7 + 7 MB | `shty_tys`, `remap_tys`, `with_goal`, `props_insert` | rebuilt type lists |
| 7 MB | `infer.fn_key_of` | key strings |

The top 30 sites are about 350 MB; the list cells are spread thinly, the top dozen callers
under half of their 234 MB.

What it says:
- **Inference and lowering leave ~450 MB of garbage, and the peak is the end of emit.** Emit
  adds 68 MB of its own on top of everything the earlier phases never gave back, so memory
  those phases released before emit starts would be reused by emit rather than added to.
- **The persistent tries are the largest class a single change could reach** (147 MB, six
  tries in three passes): every update copies its path because an older version may still be
  read, by a snapshot (lowering's) or an older environment entry (inference's).
- **The list cells have no single fix**: per-site freeing is a few MB a commit.

Method, all in a scratchpad: `inst.py` tags each `mpl_alloc` site (Boehm, a 16-byte header,
`-ftrivial-auto-var-init=zero`); the `cons` functions and the runtime's string makers record
their caller's return address, which a wrapper around `reverse`, `rev_free` and the `join_*`
functions replaces with its own caller's; `gl_phase` is set at each phase's entry function;
`(site + phase, caller)` keys a table of allocated, freed and finally-reachable bytes, and
`addr2line` names the callers. The instrumented binary's output is byte-identical to the
committed C.

## The collected build: a self-emit 668 MB → 304 MB, −55%, ~25% slower (2026-11-30)

RECLAIM.md's step 1, since demoted to a stopgap tool outside the build (`tools/gc_mplc.sh`;
it was `zig build stage2 -Dgc=true`). It compiles the committed C with
`tools/gc_shim.h` `-include`d — `malloc`, `calloc`, `realloc` and `free` become Boehm's
`GC_MALLOC`, `GC_REALLOC` and `GC_FREE`, `GC_INIT` runs from a constructor — plus
`-ftrivial-auto-var-init=zero`, and links `-lgc`. The emitted C is unchanged. Its peak is the
yardstick for ownership frees: roughly what a self-emit needs.

| self-emit, 3 runs each | peak | time |
|---|---|---|
| `mplc` | 668 MB | 4.28–4.45s |
| `mplc`, collected | **303–304 MB** | 5.26–5.32s |

Its output is the seed byte for byte, with and without `-g`, and its C for every fixture and
the language server is the default build's. Without the zeroing flag the same build peaks at
373 MB, since stale stack bytes copied into `nil` nodes keep old lists reachable; collecting at
the three phase boundaries alone, instead of throughout, peaks at 456 MB (RECLAIM.md).

## What is held but dead, freed by ownership: a self-emit's peak 669 MB → 622 MB, −7% (2026-11-30)

RECLAIM.md's step 2: inference's index tries and the syntax, which a self-emit holds to the
end and emit never reads. Each is freed by a rule the structure states — who made a node —
rather than by asking what is reachable, which is what makes an explicit free safe here.

| self-emit, 3 runs each | peak | time |
|---|---|---|
| before | 669 MB | 4.04–4.52s |
| the index tries, at the end of each typing (`I.ix_release`) | 647 MB | 3.86–4.13s |
| and the syntax, after lowering (`Pa.free_srcs`, `Pa.free_items`) | **621–622 MB** | 4.16–4.61s |
| the collected `mplc`, before → after | 304 → **293–295 MB** | 4.96–5.34s |

- **The index** is persistent: a record's trie shares every node it did not change with the
  record it was filled from, and a leaf's list its tail with the older leaf's. A node already
  carries its generation (`g`, e8c76a9); a leaf now also says how many of its list's cells its
  generation consed (`n`), so a record frees exactly its own. Only the records a typing made
  go: `root_env`'s are made before any typing and every later one starts from it.
- **The syntax** was not a tree, and that was the one thing to check before freeing it: a
  scan of every box reached from each parse found five reached 6–7 times, all in
  `tests/std/derive_test.mpl`, where `$derive` over a union placed each member's pattern in
  several arms by value. `g_case` copies its pattern now; the scan finds none reached twice
  across `src/`, `std/`, `lsp/`, the fixtures and `tests/std`. Nothing `check` hands on
  holds a node (`types`, `ir` and `emit` name none, and no global does).

The emitted C of every fixture, the language server, `tests/std` and the self-emit with and
without `-g` is unchanged, and round 1 of each regeneration ran clean under ASan. The index
part alone took less than its 28 MB (−22), and the syntax more than the 30 MB counted as
"held" at emit's entry (−25), since freeing it before verify and emit lets them reuse it.

## What emit leaves, by scope: 72 MB, nearly all garbage, little of it per output (2026-11-30)

Measured before deciding where an emit-scoped allocator would go (RECLAIM.md). The committed C,
compiled over Boehm's collector with collection off except at a report — a full collection at
the entry of `emit_program`, each `emit_mod_one` and `cut_file`, and at exit — counting bytes
allocated, bytes the compiler `free`s itself, and what is live. Its output is the seed's.

| self-emit, cumulative | allocated | freed | leaked | live |
|---|---|---|---|---|
| `lower_ok` entry | 540 MB | 258 MB | 282 MB | 202 MB |
| `verify` entry | 876 MB | 368 MB | 508 MB | 207 MB |
| `emit_program` entry | 970 MB | 461 MB | 509 MB | 207 MB |
| exit | 1,274 MB | 693 MB | **581 MB** | 208 MB |

Emit allocates 304 MB and already frees 232 of it (its chunks and `st.out`). It leaks
**72 MB, and 1 MB of that is live at the end**: all of it is garbage. By where it is made:

| scope | allocated | leaked |
|---|---|---|
| the header (`emit_program` up to the first module) | 22 MB | 15 MB |
| the 13 imported modules' outputs, 36 parts | 203 MB | 28 MB (~0.8 MB a part) |
| the entry file's output and what follows | 79 MB | 29 MB |

So the peak (the end) carries 72 MB of emit's garbage. An allocator released at emit's end
saves nothing, since the end *is* the peak; one reset per output would leave roughly the
largest scope's own, so the module outputs' 28 MB is what per-output scoping reaches, and the
header and the tail need scopes of their own. Verify allocates 94 MB and leaks 1.4. The
phases before are the larger part: parse and inference leak ~265 MB, lowering ~226 MB.

**Where it is allocated** (the same run, every allocation made after `emit_program`'s entry
tagged with its eight return addresses, `-O1 -fno-inline` with frame pointers, minus what is
freed; 59 MB at requested sizes, the 72 above at the allocator's). By what makes the bytes,
which decides what an `allocator` written in `emit.mpl` could reach — none but the fourth row:

| made by | MB | what |
|---|---|---|
| `$primitives.concat_all` | 20.4 | each output's text: `with_decls` joining its declarations and body (14.3), and `cut_out`'s join of the body before that (5.9), a copy `with_decls` then copies again |
| `$primitives.concat` | 8.5 | pieces of C: names, literals, lines |
| prelude's `$alloc` (list cells) | 14.2 | `c_bytes` 1.9, `rev_free` 1.6, `reverse`, the chunk lists (`ch_down`, `ch_keyed`, `ch_up`), `ints_onto`, `refs`, … |
| emit's `$alloc` | 13.7 | its tries' path copies — `dt_*` (`names_k`, `dedup_next`, `nm_add`) ~11, `ft_*` (`em_fnix`) ~3.7 — and `own_fwd`, its records |
| ir's `$alloc` | 1.9 | `IR.ix_of`/`hx_of`'s tries |

Half is text, which no allocator makes (§7.6: `$primitives`' bytes are owned by no storage),
and a quarter is list cells whose `$alloc` is written in the prelude, so the root's wherever
they are consed. An emit-scoped `allocator` reaches 13.7 MB of 59 — and the largest of that
is persistent tries built once and never rolled back, which filling in place (as inference's
index was, e8c76a9) removes without any allocator. The text is the larger lever: the body is
joined twice, and the output, printed only at the end, is part of the peak.

## Inference's environment from the scratch arena: a self-emit's peak 632 MB → 604 MB, −4.4% (2026-11-30)

RECLAIM.md's step 3, step 2: `I.env` is a `P.slist`, and each typing marks the arena on entry
and releases it on exit. The environment's cells are made wherever `bind` conses and are
given back at once, since nothing outside the typing holds one. Lowering's root block reads a
root copy made once (`I.root_list`).

| self-emit, 3 runs each | peak | time |
|---|---|---|
| before (the old compiler, same source) | 632 MB | 4.46–4.84s |
| `I.env` scratch | **603–604 MB** | 4.45–4.59s |

The leak table's `infer.bind` was 24 MB, so other environment cells account for the rest;
they were not attributed separately. Bump allocation costs nothing measurable: time is level.

## Inference's other lists from the scratch arena: 604 MB → 598 MB, and what `slist.keep` cost (2026-12-01)

Fifteen more inference list families, the ones only a typing holds, moved to `P.slist`
(RECLAIM.md step 3). Measured from the repository (`src/mplc.mpl`, relative: the same run
from a long absolute path peaks 27 MB higher, since site keys hold the path), 2–3 runs each:

| compiler, source | peak | time |
|---|---|---|
| previous, previous | 603–604 MB | 4.48–4.69s |
| previous, the families moved, `slist` with `keep` | 625 MB | 5.18–5.20s |
| new, the same | 619 MB | 4.73–5.19s |
| previous, the families moved, `slist` without `keep` | 604 MB | 4.47–4.57s |
| new, the same | **598 MB** | 4.74–4.86s |

`slist.keep` read `$prop root $specialize list T`, so every `slist` instance specialised a
root list as well, and those fifteen cost 21 MB of compiling whether or not anything copied.
It is gone. What the families held is 6 MB; inference's list cells are mostly elsewhere: the
type language's rebuilt lists, `strs`, the AST.

## Lowering's garbage and its tries' old versions (2026-12-01)

What lowering leaves, attributed like emit's above but with Boehm's reachability: every
allocation from `lower_ok`'s entry to `verify`'s tagged with its eight return addresses (a
16-byte tag per object, which inflates the totals; the shares hold), and at `verify`'s entry a
collection and a walk of what is still reachable. Output byte-identical to the seed's.

Lowering allocates 416 MB, frees 104, and 30 MB is reachable when verify starts: **282 MB is
garbage**. By the module whose `$alloc` made it: the prelude's list cells 107, `lower` 101,
`ir` 47 (the type trie's arrays and IR nodes), `$primitives` text 20, `types` 7.

| garbage | made by | what |
|---|---|---|
| 35 MB | `mx_branch`, `mx_put`, `mx_leaf` | `lstate.modix`, modules by id |
| 31 MB | `kids_of` (ir) | the type trie's copied 32-wide arrays |
| 23 MB | `mod_ent_g` | module entries, rebuilt on each update |
| 22 MB | `dx_branch`, `dx_leaf`, `dx_add` | a module's members by name (`dix`) |
| 14 MB | `pt_branch`, `pt_leaf`, `pt_add` | environments' index entries |
| 8 MB | `mp_branch` | a module's member trie (`mix`) |
| 8 MB | `keep_key` | key strings |

The tries and module entries are ~133 MB, half of it, and none of it is reachable at verify.
Their old versions exist for §5.5's retries: `put_snap` restores the type trie, `modix`,
`tyix` and the module list (which holds `dix` and `mix`).

- **97% of lowering's allocation is made while a snapshot is live** (405 of 416 MB): every
  module member is lowered under its own retry snapshot (`lower_prop_func` and six other
  sites), so lowering is always under one. A scratch mark cannot model this. What a snapshot
  needs is the version it took, not everything made after it.
- **7,692 snapshots are taken and 1,970 restored** (26%): the old versions are used.
- **A third of the type trie's copies replace a node made since the innermost live snapshot
  was taken** (13,364 of 40,714 copies, 9.8 of 29.8 MB): no snapshot holds such a node, so it
  could be written in place, the generation rule step 2 used for inference's index. The other
  two thirds copy a node a live snapshot does hold.

Method: the snapshot-taking functions (`lower_prop_func`, `lower_prop_value`,
`lower_prop_thunk`, `lower_lambda`, `spec_build_inst`, `spec_expr_go`, `spec_knot`) save the
innermost snapshot's epoch on entry and restore it on return (a `cleanup` variable), and
`take_snap` starts a new epoch; each object's tag records the epoch it was made in, and
`kids_of` reads the tag of the array it copies.

## Lowering's type tries written in place: a self-emit's peak 598 MB → 569 MB, −4.8% (2026-12-01)

The type index (`tytrie`) and the table by index (`tyix`) kept a path copy per entry so §5.5's
snapshots could hold their old versions (the 31 MB `kids_of` row above). Both only ever gain
entries, numbered by type index, and `put_snap` restores `ntypes`: so `add_ty` writes them in
place and a rollback takes out, from each bucket an entry since the snapshot sits in, the
entries numbered from the snapshot's `ntypes` on (RECLAIM.md, step 3).

| self-emit | peak | instructions (5 runs) | task-clock |
|---|---|---|---|
| before | 598–599 MB | 17.13 billion | 4.66s |
| in place, rolled back by number | **569 MB** | 17.11 billion | 4.59s |

Wall times interleaved four times each looked ~5% slower (4.52–4.82s against 4.34–4.50s); the
instruction and cycle counts are equal, so it was noise. The first cut truncated by walking
both tries whole at each of the 1,970 restores, and `trie_items` led its profile at 4.3%; a
restore now visits only the buckets of the entries it drops.

## `modix` written in place, updates logged: 569 MB → 557 MB, and what a new list type costs (2026-12-01)

Lowering's module index by id is updated as well as added to, so a rollback needs the entries
an update replaced. A write now goes in place (a branch's children are cells), an update logs
the entry it replaced, and `put_snap` writes the logged entries back and clears the ids
registered since (RECLAIM.md, step 3). From the repository, relative path:

| compiler, source | peak | cycles (3 runs) |
|---|---|---|
| previous, previous | 569 MB | |
| previous, this change | 570 MB | 14.13–14.18 billion |
| new, this change | **557 MB** | 14.08–14.20 billion |

The first version logged `{id, leaf}` pairs in a list type of their own. It saved 17 MB at run
time, and the list type alone cost the self-emit 12 MB more to compile (569 → 581 MB with the
old compiler on the committed source plus that one `$specialize` and a global of it). The
leaf holds a module entry, a large type, and a list specialisation over one costs lowering
that much: the same effect as `slist.keep`'s 21 MB above. A change to the compiler's own data
structures is measured on its input as well as its output.

## Module entries written in place: a self-emit's peak 557 MB → 520 MB, −6.6% (2026-12-01)

Counted on a self-emit (counters in the emitted C, output byte-identical): `note_prop`, run for
each module member lowered, was 16,943 calls allocating 40.7 MB, about 2.4 KB each. Each
rebuilt the module's entry, nine boxes, several holding a list cell inline, copied `dix`'s
ten-level path, and logged the old entry for `modix`'s rollback. 13,540 of them (80%) were
to a module registered before the innermost live snapshot, so the update had to be undoable.
Registrations were 682 modules and 21.9 MB, `mix_of` 5.8 MB of it; 7,700 snapshots were
taken and 1,977 restored.

Now `done`, `dix` and `rec` are cells of the entry, numbered as they are written, and a
rollback takes back what was numbered since its snapshot in the modules logged since
(RECLAIM.md, step 3).

| self-emit | peak | instructions (3 runs) | cycles |
|---|---|---|---|
| before | 557 MB | 17.02 billion | 14.06–14.21 billion |
| entries in place | **520 MB** | 16.89 billion | 13.96–14.03 billion |

The previous compiler peaks at 557 MB on the new source too, so the change costs no
compiling. From the start of this work, a self-emit has gone from 669 MB to 520 MB, −22%.

## Rejected: filling the environment index and member trie in place (2026-12-01)

The leak attribution above charged `pt_branch`/`pt_leaf`/`pt_add` 14 MB and `mp_branch` 8 MB of
lowering's garbage, and both tries were built a path copy per entry. Neither is restored by
`put_snap`: an index is filled once (`with_index`, on top of the previous one, `ix_base`) and
`mix_of` from empty. So each branch was given its fill's generation and a fill wrote its own
branches in place, copying only an older, shared one (inference's index, e8c76a9).

It reached a fixed point with every output unchanged, and saved almost nothing: allocation
inside `with_index` went 10.9 → 9.7 MB over its 2,338 calls and inside `mix_of` 5.8 → 4.6 MB
over 2,337, 2 MB of the 990 MB a self-emit allocates; the peak stayed at 520 MB and
instructions fell 0.3%. The tries' garbage is not the intermediate copies but whole indexes,
garbage once the environment or module holding them is done with, and a fill's entries,
which are its data. Not landed.

## Lowering's list cells, by site and by list type (2026-12-01)

Re-measured at 520 MB the same way as the attribution above (frames above `malloc`, 14 deep,
Boehm reachability at `verify`'s entry; output byte-identical): lowering now allocates
321 MB, frees 104, and 31 is reachable, so 187 MB is garbage. Prelude cons cells are 105.5 MB
of it (218.5 allocated), text 20 MB, the environment index and member trie 21 MB, IR nodes
about 12.

Charged to the first caller outside the prelude, the cells have no dominant site: the
largest is 6.3 MB, and 45 sites make up 100 MB. By list type they fall into a few groups
(MB of garbage):

| list | garbage | where |
|---|---|---|
| `Str` | 15.4 | `Pa.free_names` 4.8 (3.2 of it `mod_sccs`'s `sg_names`), `strs_insert` 2.1, `free_sc`/`free_sc_items` 2.8, `mod_name` 1.5 |
| `benv`, the environment | 14.4 | `lower_item0` 4.5, `bind_params` 4.1, `with_props` 2.7, `narrow_arm` 2.2 |
| `IR.fns`, `st.lifted` | 11.0 | `replace_at` 6.3 (all from `put_lifted` under `lower_prop_func`/`_thunk`), `rec_drop` 1.7, `reserve_lifted` 1.2, `mark_self` 0.9, `lower_file` 0.8 |
| `IR.ints` | 10.6 | the slot types: `fresh_slot` 3.0, `restore_slots` 2.9, `take_slots` 1.3; `md_seq` 0.8 |
| `T.tys` | 7.8 | `shty_tys` 2.3, `join_tys` 2.1, `add_ty` 1.4 |
| module members | 6.7 | `note_prop` 3.4, `dx_write` 2.7: the `dxtrie` leaves' lists |
| `IR.exprs` | 6.5 | `lower_args` 6.0 (of 26.6 allocated) |
| props | 5.6 | `props_insert` 3.3, `pat_props` 1.3 |
| environment index | 4.3 | `pt_add`, `ix_segment` |

`replace_at` copies because a member's index is reserved before its body is lowered and
the body lifts functions of its own, so the entry is no longer at the head of `st.lifted`
when `put_lifted` fills it. The lifted table is a numbered table that `put_snap` restores by
count, the shape the type tries were (step 3's rollback by number). The slot types are
per-function bookkeeping saved and restored around each nested `$func`.

## The lifted-function table written in place: 520 MB → 516 MB (2026-12-01)

`st.lifted` became an array of `IR.fn` written in place, a write logged for `put_snap` to
put back (RECLAIM.md, step 3). Every output unchanged over 302 inputs; round 1 clean under
ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| before (committed compiler) | 520 MB | 16.99 billion |
| old compiler, new source | 521 MB | — |
| table in place | **516 MB** | 17.04 billion |

Lowering's garbage went 187 → 184 MB with the first cut, which kept every replaced entry
on the log and left each outgrown array behind: `replace_at`'s 6.3 MB went, and the array's
doublings (2.5 MB), the log (1.5 MB) and the final list (0.85 MB) came back. Freeing an
outgrown array and logging only a replaced *function*, not the placeholder a fill replaces,
took the peak from 518 to 516 MB. What is left of the group is `rec_drop` and `mark_self`'s
rebuilds of the finished table.

## The slot types as a stack in one array: 516 MB → 512 MB (2026-12-01)

`st.sltys` was a list consed per slot and reversed twice around every nested function
(`take_slots`/`restore_slots`, 7.2 MB of lowering's garbage). One `Int` array holds every
function's slot types, the current one's from `slbase` on (RECLAIM.md, step 3). Every
output unchanged over 302 inputs; round 1 clean under ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| old compiler, new source | 516 MB | 17.08 billion |
| slots in one array | **512 MB** | 17.04 billion |

## Emit's share of the peak, and what its outputs hold (2026-12-01)

A self-emit peaks at its very end, as it prints. At the phase boundaries (glibc's in-use
bytes, `mallinfo2`; RSS beside it):

| point | in use | RSS |
|---|---|---|
| `verify` starts | 396.7 MB | 453 MB |
| `emit_program` ends | 471.0 MB | 506 MB |
| `print_text` ends | 478.5 MB | **512 MB**, the peak |

Emit adds 74 MB and printing 7.5 more. Tracked from emit's start (frames above `malloc`,
Boehm reachability at `print_text`'s entry, output byte-identical), emit allocates 380 MB
and frees 296: **22 MB is reachable** when printing starts and **62 MB is garbage**.

The finished outputs are 14.6 MB of the reachable part (`with_decls`' texts: each output
with the declarations it names in front, so the 9.4 MB printed plus ~5 MB of declaration
blocks repeated across outputs, which `print_text` drops). Writing each output as it is
finished would therefore free at most ~15 MB, and it would break `mplc`'s contract that
an emit error leaves nothing on stdout: an error can come from any output's bodies, so
none can be printed until all are emitted.

The garbage, by what made it (MB): text 27.1 (`cut_ownd`'s join of each output's chunks
5.6, which `with_decls` then copies again; `emit_expr0` 3.4, `own_fwd` 3.2, `emit_fields`
1.9, `emit_fn` 1.7, `fn_name` 1.4, `emit_labels` 1.4, `c_str_lit` 1.3); the declaration
trie's path copies 10.4 (`dt_branch` 8.4, `dt_leaf`, `dt_add`); list cells 17.4
(`c_bytes` 3.8, `emit_args` 3.3, `ints_onto` 1.8, `ient_insert` 1.6); the function trie's
path copies 4.7 (`ft_branch`, `ft_leaf`). `print_text`'s own 7.5 MB, which lands on the
peak itself, is its de-duplication: another `dtrie` of the block keys seen, built by path
copies over every output, and the list of pieces.

## Printing's de-duplication as a set written in place: 512 MB → 507 MB (2026-12-01)

`print_text` dropped the declaration blocks repeated across outputs with a `dtrie` of the
block keys seen, built by path copies, and kept every piece in a list to print after; both
landed on the peak. The set is now 16,381 buckets in an array, the keys slices of the
outputs, written in place and freed after, and `print_text` prints each piece as it finds
it (`sole_text` still collects them to join). Every output unchanged over 302 inputs; round
1 clean under ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| old compiler, new source | 512 MB | 17.05 billion |
| set in place, pieces printed | **507 MB** | 16.99 billion |

## Emit's name tables as bucket arrays written in place: 507 MB → 500 MB (2026-12-01)

The declaration map (`build_map`), the `$extern` symbols (`xsyms_of`) and the runtime's
names were each a `dtrie` of ten levels, built by path copies and flattened once complete
into an array of its 1,021 buckets (`flat_of`): 10.4 MB of emit's garbage. Each is built by
one walk and only read after, so it is now that array from the start, a bucket written in
place per name (`nm_new`, `nm_add`). Every output unchanged over 302 inputs; round 1 clean
under ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| old compiler, new source | 507 MB | 16.97 billion |
| tables in place | **500–501 MB** | 16.91 billion |

## Emit's function index as an array: 500 MB → 494 MB (2026-12-01)

`em_fnix`, emit's function table by index (`fn_at`, `key_at`), was a trie of ten levels over
`index mod 1021` with a `fents` list per leaf, filled once per program in index order by path
copies: 4.7 MB of emit's garbage. Keyed by `0..n-1` and only read after, it is an array of
entries (`fe_fill`), the previous program's freed, and `fents`, a list specialisation, is gone.
Every output unchanged over 302 inputs; round 1 clean under ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| committed compiler, its own source | 500 MB | 16.91 billion |
| old compiler, new source (one specialisation fewer to compile) | 498 MB | 16.87 billion |
| index as an array | **494 MB** | 16.82 billion |

## Emit's type tables as arrays: 494 MB → 493 MB, −0.8% instructions (2026-12-01)

`em_tyix` (the type table by index, `type_at`) and `em_tyhx` (by content, `find_ty`,
`in_table`) were tries filled in place (`IR.ix_of`, `IR.hx_of`), whose every insert replaced
its bucket's leaf box. Now `em_tyix` is an array of types and `em_tyhx` an array of 1,021
buckets of entries, each filled once per program and the previous program's freed; `ix_of`,
`hx_of` and `hx_find` are gone from `ir.mpl`. Every output unchanged over 302 inputs; round
1 clean under ASan.

| self-emit | peak | instructions (3 runs) | cycles |
|---|---|---|---|
| old compiler, new source | 494 MB | 16.83 billion | 13.76–13.92 billion |
| tables as arrays | **493 MB** | 16.70 billion | 13.60–13.71 billion |

Less than the ~3 MB the attribution suggested: the leaf boxes were small and short-lived.
Most of the gain is time, since `type_at` is an index rather than two levels of branches and
a scan of a bucket.

## A module's member names found once, its graph given back: 493 MB → 488 MB (2026-12-01)

`mod_sccs` finds each imported module's components once, but asked `Pa.free_names` of every
member twice in doing so, once in Tarjan's walk (`sg_visit`) and once for each component's
outside names (`sg_ext`), and left both lists and the walk's arrays behind: 3.2 MB of
lowering's garbage. The names are now found once per member into the graph (`fnms`), and
everything of the graph but `comp`, which the memo keeps, is freed when the components are
found (`sg_free`). Every output unchanged over 302 inputs; round 1 clean under ASan.

| self-emit | peak | instructions (3 runs) |
|---|---|---|
| old compiler, new source | 492–493 MB | 16.70 billion |
| names once, graph freed | **488–489 MB** | 16.65 billion |

## Lowering from the scratch arena: a self-emit's peak 488 MB → 459 MB, −5.9% (2026-12-01)

Lowering's own storage dies with the program it makes: the IR's nodes and lists are `ir.mpl`'s
constructors', the types `types.mpl`'s, the diagnostics the parser's, and the strings the
runtime's. So `lower.mpl` writes `$decl allocator P.scratch` after its imports — every `$alloc`
in the file, the lowering state's cells, its tries, module entries, records and boxes, is the
arena's — and `compiler.lower_ok` marks the arena before making the state and releases it once
the program is lowered and the diagnostics read out. Then 28 of lowering's list families
became `P.slist`: everything but `strs`, which it shares with the parser and inference, and the
lowering records' lists, which `mplc build` keeps across loads (`lower_rec` marks nothing, so
its state is never released). The checker reported no crossing.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 488–490 MB | 16.75–16.77 billion |
| lowering's `$alloc`s from the arena | 467 MB | 16.67 billion |
| and its lists | **459 MB** | 16.67 billion |

Every output unchanged over 303 inputs; round 1 clean under ASan both times.

- **It found a lowering bug first.** A top-level `$mut $alloc` from a non-root allocator is
  `alloc_in`, a call, and `$mut` lowered its operand as not in tail position while handing
  back the operand's node: `verify` refused 13 thunks. Fixed on its own first
  (`alloc_view.mpl`), since the committed compiler had to know it to compile this.
- **The lists were worth 8 MB**, less than their share of lowering's garbage in the table
  above (the environment 14.4 MB, module members 6.7, the environment index 4.3). Why is not
  measured: the peak is emit's, after the release, so what counts is how much of what the
  release gives back emit's own allocations reuse.

## Rejected: emit's storage and lists from the scratch arena, released after emit (2026-12-01)

The same change as lowering's: `$decl allocator P.scratch` in `emit.mpl` (the hits `mplc build`
hands in kept above it, on the root), eight of its list families `P.slist`, and a mark and
release around `emit_program` in `compiler.emit` and `emit_with`. Correct — round 1 clean under
ASan once `chunks` stayed on the root (`ch_drop` gives its cells back one by one, and ASan
caught a `raw_free` of arena memory), a fixed point — and worth nothing: a self-emit peaked at
460 MB with it and without, instructions level.

- **The peak is emit's end** ("Emit's share of the peak" above), so a release after
  `emit_program` gives back memory only printing could reuse, and printing allocates little
  since its de-duplication set was rewritten.
- **Emit's garbage is not in its own families**: it is the runtime's strings (27 MB) and `strs`
  lists (`c_bytes`, `emit_args`), which the parser, inference and the outputs share. Taking it
  would need a release inside emit — per output or per function — over working lists of a
  scratch string-list type, while the pieces an output keeps stay on the root.

## What a self-emit leaves at 459 MB, by phase and site (2026-12-01)

A census of the seed: every allocation tagged with its phase (inference, lowering, verify,
emit, from each phase's entry function) and 24 return addresses above `malloc`, through
Boehm's allocator with the collector off; at `print_text`'s entry, where the peak is, one
collection and a walk of what is still reachable. Output byte-identical to the seed's. MB
below are real bytes: the census's own 32-byte header per object (138 MB of the raw total) is
taken out.

| | MB |
|---|---|
| still reachable (types and their tables, the IR, the outputs) | ~154 |
| garbage | ~230 |
| the rest of the 459 MB peak: malloc's headers and rounding, fragmentation | ~75 |

| phase | garbage | of it |
|---|---|---|
| inference | 137 | list cells 58, its own boxes 50, text 19, type nodes 11 |
| lowering | 65 | list cells 35 (other modules' lists), IR nodes 13, text 11, type nodes 5 |
| emit | 28 | text 18, list cells 8 |

The largest site by far was inference's **name sets**: `check_unique`'s `seen_add` 26 MB,
`prebind_props` 5, `ix_set` 4, and most of 10 MB the frames could not attribute. They used
the environment index's trie at generation -1, which always copies, so each insert copied a
ten-node path and nothing freed one. Then the hidden entries' key strings (`fn_key_of`
5.4, `check_one` 2.6, `alias_hit`, `root_mark`, `def_mark`, `glob_mark`; lowering's
`keep_key` 4.2), the type language's rebuilt lists (`with_goal`, `props_insert`,
`canon_*`, `strs_insert`, `shty_tys`, ~20) and never-kept type nodes (`raw_block`,
`t_func_x`, `raw_union`, ~13), parser lists inference asks for again (`group_items` 5.9,
`mod_name` 2.9 across both phases), lowering's IR from rolled-back retries (~13), and
emit's text (`cut_ownd`'s join 5.1, which `with_decls` copies again).

## Inference's name sets written in place: a self-emit's peak 460 MB → 406 MB, −12% (2026-12-01)

A set of names is the index's trie at a generation of its own (`set_put`, `set_gen`), drawn
from a range no index record's id reaches (`set_base`, 10⁹), so only its first insert
copies, from `ix_nil`, and every later one writes in place (`ix_own`). The walk that made it
gives it back (`set_free`, `ix_drop`): `check_unique` at its end, `prop_fn_cap` and
`prop_caps_in` after `prop_cap_name`. `cx.ctset` grows for the whole typing and is not
freed. The range matters twice: a context's `ctset` starts as the `ixtrie` union's first
member, a global leaf at generation 0, which must not be written; and record ids appear
in types (`$ix`'s `cv_opaque`), so the sets do not draw from `ixnext`.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 460–461 MB | 16.66 billion |
| name sets in place | **406 MB** | 16.65 billion |

54 MB against the census's ~45 MB of garbage: each copied node also paid malloc's header
and rounding. Every output unchanged over 303 inputs; round 1 clean under ASan.

## Three small owned frees: 409 MB → 391 MB, −4.4%, −1.1% instructions (2026-12-01)

Three sites from the census, each a value with one owner that nothing gave back:

- **A big module's part bodies** (`part_step`, 5.1 MB). A module split into parts (`lower`,
  `emit`, `infer` here) cuts each function's text with `cut_ownd`, keeps the pieces, says them
  into the part and `cut_file` copies them into its body. The pieces `cut_ownd` joined are
  now kept apart (`pstate.ow`) and freed once the part is cut (`strs_free_all`); one it
  answered without joining may be a literal or a chunk held elsewhere, and is kept.
- **Module names** (`Pa.mod_name`, ~6 MB with `norm_path`'s and `name_under`'s text). `ct_id`
  asks for the file's name at every identity it mints, and each call normalised the path and
  every root again. A memo keyed by path, base and roots (`mn_memo`) answers the second time;
  its entries are a tab-joined key and the name in the existing string list, so no list type
  is added, and a lookup compares slices of the key and allocates nothing.
- **The parser's reversed lists** (`group_items` 5.9 MB, `block_items` 0.9). A group or block
  is parsed newest first and turned round; the turned-round copy is made with `rev_free` now,
  which gives each cell back as it goes, and a one-item group frees its one cell.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 409 MB | 16.65 billion |
| three frees | **391 MB** | 16.47 billion |

Every output unchanged over 303 inputs; round 1 clean under ASan. The instructions are the
memo's: module names were worked out again at every identity.

## Key strings made once or not at all: 391 MB → 362 MB, −7.4%, −0.9% instructions (2026-12-01)

Re-run at 391 MB, the census put a self-emit's garbage at 162 MB, and the key strings were its
largest text: inference's `fn_key_of` 5.4 MB, `check_one` 2.6, `alias_hit` 1.5, `root_mark`
1.2; lowering's `keep_key` 4.2 and `alloc_ident` 1.4. Most were built only to be compared.

- **Matched in place.** `Pa.site_is (k, file, line, col)` and `Pa.pos_is (k, line, col)` say
  whether a key is `<file>:<line>:<col>` or `<line>:<col>` by reading its parts (`num_is`, a
  sign then digits, as `int_to_str` writes them), making nothing. Inference's eleven
  `in_strs (…, fn_key_of (cx, x))` lookups are `has_site`, `set_check`'s is too, and
  lowering's four `eq_str (…, keep_key (…))` are `Pa.pos_is`.
- **Made in one allocation.** A key that is kept (`Pa.site_key`, `Pa.pos_key`, lowering's
  `alloc_ident`) is one `concat_all`, its `int_to_str` parts and the array given back. Each
  used to be four nested `concat`s, three of them garbage.
- **Not made where it is not said.** `check_one` built `"argument <i> is "` for every argument
  it checked (§7.1: a `$decl` is evaluated whether or not anything reads it) and used it only
  on a refusal or a deferred check; it is `arg_why (i)` there now. `alias_hit` built
  `$al:<name>=` at every environment entry it passed, and compares slices instead.
  `root_named` built `$r:<name>` at every entry, and makes it once per walk.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 391 MB | 16.49 billion |
| keys matched or made once | **362 MB** | 16.35 billion |

29 MB against the ~18 MB of text the census counted: a short string pays malloc's header and
rounding about its own size again. Every output unchanged over 303 inputs; round 1 clean
under ASan.

## Subtyping's assumptions as a stack in one array: 361 MB → 354 MB, −1.7% instructions (2026-12-01)

`sub` records a goal before descending under a `rec` (`with_goal`), and the context it
threads held them as a list: a cons per goal, made in tail position, so nothing could free it
(`with_goal` 6.6 MB of the census's garbage across inference and lowering). A context is now
`{base, n}` over one array of goals (`goal_arr`, doubled as it fills): assuming a goal writes
it at `n`, and `mem_goal` scans `base` to `n`. A sibling branch has the same context and
writes over what a finished one left — sound because the walk is strict, so a branch is done
before the next starts. `sub` takes the stack's top (`goal_top`) as its base on entry and puts
it back on exit, so a `sub` reached from inside another would start above it; none is today,
since nothing the walk calls (`unroll`, `remap`, `subst`) calls `sub`.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 361 MB | 16.34 billion |
| goals in one array | **354 MB** | 16.06 billion |

The instructions are the allocation gone from subtyping's hot path. Every output unchanged
over 303 inputs; round 1 clean under ASan.

## Rejected: hash-consing type nodes by class (2026-12-01)

Counted in `cid_for` over a self-emit: of 167,779 class-keyed constructions, 144,668 (86%)
built a class that already existed — blocks 61,369 of 69,144, unions 42,342 of 45,588,
references 23,441 of 26,764, functions 9,044 of 17,608, arrays 8,468 of 8,661. Handing back
the class's first node would save little and is unsound:

- **The duplicates' own storage is ~16 MB of garbage** (`raw_block` 9.8, `t_func_x` 2.6,
  `raw_union` 1.2, `t_ref_k` 0.8). The lists a constructor is handed are its caller's, often
  shared with other types, so sharing the node frees none of them.
- **A class is not a node.** The key leaves out what `same` ignores — a function's `frame` and
  `marks`, a prop's `ty` — so two nodes of one class can differ there, and the class's first
  node would silently carry the wrong ones. A sound version needs a second table keyed on all
  of it (as `same_full` compares), and would share fewer nodes.

## Sorting without copying: 354 MB → 345 MB (2026-12-01)

Three insertion sorts were quadratic in the case they nearly always met, input already in
order: `props_sort` (a type's props, rebuilt), `show_sorted_add` and `kshow_sorted` (a union's
members, which `t_union` keeps in the order they render in). Each insert into an ascending
list walked to its end and copied every cell. They insert into a list kept descending now —
an in-order insert is one cell at the front — and turn it round once with `rev_free`, which
gives the cells back (`props_sort`, `strs_up`); the order is the same, equal names included.
`show_set_to` gives back the sorted keys' cells after pushing them. And `canon_set` rebuilt
its whole kept list, reversed, at every member to drop what the member absorbs, nearly
always nothing: `canon_drops` asks first. The list is a set there, which `t_union` sorts.

| self-emit | peak | instructions |
|---|---|---|
| old compiler, new source | 354 MB | 16.12 billion |
| sorted without copying | **345 MB** | 16.11 billion |

The census after it: `strs_insert` 5.0 MB of garbage → none, `canon_keep` 3.6 → none,
`props_insert` 6.6 → 2.1 (props that do arrive out of order). A self-emit's garbage at its
peak is 125 MB, against 230 MB at the first census (inference 47, lowering 55, emit 23).
Every output unchanged over 303 inputs; round 1 clean under ASan.

## A member's first pass lowered against inference's type: 345 MB → 322 MB, −14% cycles (2026-12-02)

**What the retries were.** Counted in `lower_prop_func` over a self-emit: 1,711 members were
lowered a second time, and 1,698 of those because the member had read *itself* unsettled
(`mr1` its own depth) — a recursive call, typed ⊥ while its own body is lowered, since
lowering derives a member's type and has no answer until the body is done. The other 13 read
a sibling unsettled (`nunk` grew). With the other snapshot sites, 1,984 rollbacks; each throws
away everything the first pass lowered beneath it, and the windows between a snapshot and its
rollback were what a census of the peak charged to "IR from rolled-back retries".

**Inference already had the answer.** A module's type is every member at its solved type, and
inference kept it in `cx.mods` until `ix_release`. `infer_file_c` now copies each finished
module's type out as a root list (`I.mod_types`, by resolved path), `compiler.lower_ok` hands
it to lowering (`lstate.imods`), and `lower_prop_func` registers the member at that type
(`seed_ty`: a function type with no placeholder left; ⊥ otherwise, as for a specialisation's
module) before its first pass. A self-read is then settled. The pass is kept when the type it
derives is the seed (`T.same` after `with_facts`) — lowered again against that type, it would
be this pass. On a miss it is rolled back and the member is lowered from ⊥ exactly as before,
so the rest of the function, the retry included, is unchanged. Over a self-emit: 3,600
members seeded, no misses.

| self-emit | peak | cycles | instructions | time |
|---|---|---|---|---|
| old compiler, new source | 345 MB | 13.69 billion | 16.15 billion | 3.9–4.0s |
| seeded first pass | **322 MB** | **11.77 billion** | **14.50 billion** | 3.5–3.6s |

`lower_prop_func`'s retries 1,711 → 149; all rollbacks 1,984 → 466.

**Outputs change, and should.** 47 of 303 inputs emit different C: 57 members now carry
inference's more precise type where the derived one was coarser — a ⊥ result inside mutual
recursion, a `μ` where lowering had an unrolling. Byte-identity with the old compiler is
therefore not the check; round 1 clean under ASan, the fixed point, and `zig build test`
passing are.

**It needed a region fix first** (the previous commit): a member reached first inside a
constructor's call inherited the constructor's region (`st.rgn`). Today's order never reached
one there; seeding did (`std/str`'s `proto_st`), and every program over `std/str` was refused.

**What is left.** 118 of the 149 retries are specialisation members (`prelude_list_*`), which
have no module type to seed from; 31 are an "unk" chain through `types:same` → `same_checked`
→ `same_ref` → `same_deep` → `same_fields`, a sibling read while it is in progress, whose
rollback windows are 64, 32 and 16 MB.

## A self-naming value member is in progress while its first pass runs: 322 MB → 284 MB, −10% instructions (2026-12-02)

Logged over a self-emit (every read of an unsettled member that is not in progress, and every
retry with its reason): the 31 retries counted as "unk" were one cascade, 16 + 8 + 4 + 2 + 1,
of `types:same_fields`, `same_deep`, `same_ref`, `same_checked` and `same`, each nested in the
next. Every one began with a read of `proto_ty`, `types.mpl`'s recursive `$decl`, while
`lower_prop_thunk` was lowering it against its §5.5 placeholder. Only `$func` members were on
`lpstack`, so the read was of something *not* in progress, which `lower_prop_func` answers by
retrying the reader, and the count grew under every member around it, so each retried too.
None of them could settle it: the placeholder is there until `proto_ty`'s pass ends, and since
`proto_ty` names itself that pass is rolled back and done again anyway, taking all of theirs
with it.

`lower_prop_thunk` now pushes a self-naming member onto `lpstack` for its first pass, so a
function beneath it reading it reads an ancestor, which the retry discipline already leaves to
the ancestor ("Retries nested"). A read of it is not passed on to the members outside
(`minread` put back when nothing shallower was read): none of them can see the placeholder.

| self-emit | peak | cycles | instructions | time |
|---|---|---|---|---|
| old compiler, new source | 322 MB | 11.54 billion | 14.50 billion | 3.7s |
| `proto_ty` in progress | **284 MB** | **10.45 billion** | **13.07 billion** | 3.3–3.4s |

Retries 149 → 103: the cascade's 31, and 15 specialisation members' reads of the same
placeholder. The peak fell by more than any one rollback window (64 MB at most) suggested,
because the cascade's windows were nested inside one another. Every output unchanged over 303
inputs; round 1 clean under ASan. What is left is specialisation members (`prelude_list_*`),
which have no module type to be seeded from.

## Rejected: seeding a specialisation's members from inference's memo (2026-12-02)

After the two entries above, a self-emit's 103 remaining retries were all specialisation
members (`prelude_list_*`), which have no module type to be seeded from. Inference memoises
each specialisation's type under the key lowering builds for it as the module's `isctx`
(`memo_key` + `ct_vals`, `L.spec_ictx`), so the memo, copied out like `mod_types`, seeds
them the same way: `seed_ty` by path, then by `isctx`, a member found among the block's
fields or props. 333 members seeded, no misses, and no retry left anywhere in a self-emit.

| self-emit | peak | cycles | instructions | emitted C |
|---|---|---|---|---|
| without | 284 MB | 10.54 billion | 13.08 billion | 9,534,346 B |
| specialisations seeded | 282 MB | 10.44 billion | 13.04 billion | 9,553,459 B |

Not worth it. The retries left were of small members, so the peak moved 2 MB and the time
within noise. And 24 of 303 outputs changed for the worse: a seeded member's result is
inference's `μ` while its body still derives the unrolling — one C struct under two type
indices — so emit puts an identity re-tag `switch` at the return (`proto_resolver`, `ctx`,
the type tables). Correct (round 1 clean under ASan, `zig build test` passing) and not
landed.

## Where a self-emit's 284 MB is, by phase (2026-12-02)

RSS and the heap (`mallinfo2`) at each phase's entry, on the seed; and a census as before
("What a self-emit leaves at 459 MB"), now with the scratch arena's bump allocations
attributed to their callers too:

| entry of | RSS | heap in use | free in heap |
|---|---|---|---|
| `infer_ok` | 23 MB | 1 MB | 0 |
| `lower_ok` | 264 MB | 149 MB | 91 MB |
| `verify` | 270 MB | 177 MB | 63 MB |
| `emit_program` | 270 MB | 179 MB | 62 MB |
| `print_text` | 283 MB | 236 MB | 17 MB |

The peak is now **flat**: inference reaches 264 MB on its own and hands 91 MB back (the arena,
the index tries), lowering and emit refill that space, and the run ends ~20 MB above it. So
both bounds have to come down for the peak to: what is held at the end, and inference's own
transient.

- **Held at the end, 236 MB**: garbage nothing frees, 92 MB (inference 46, emit 23, lowering
  22), and what is reachable — inference's types and their lists 75, lowering's IR 30, emit's
  outputs 26, the type language's tables made at start 17.
- **Inference's transient**: 67 MB of arena — `bind` 25 (environment cells), `solve_once` 24,
  `ix_seg` 7, `env_take` 6.
- Inference's root garbage, by site: `raw_block` 6.1, `bst`'s cells 4.1, `props_sort` 3.0,
  `free_names` 2.3, `shty_tys` 2.3, `kshow_fields` 1.8, `t_func_x` 1.8, `upd_field` 1.5,
  `put_field` 1.4, `param_names` 1.2.

## An early solve solves only what is new: inference's high water 264 MB → 242 MB (2026-12-02)

`solve_early` runs at every `$decl` completing a `$fwd` once no `$fwd` is open, and solved the
block's whole list of answers for `length` rounds, each round rebuilding the list: 151 early
solves over a self-emit, lists up to 63 long, ~90,000 cells, each holding a type node inline —
the arena's 24 MB under `solve_once`. The answers solved before are final (closed then, and
naming no `$fwd` completed since, or `res_open` would have stopped that solve), so solving them
again changed nothing. Now an early solve takes the answers added since the last one (`bst`'s
`nres`), solves those for as many rounds as there are of them, substituting the earlier answers
too (`solve_once`'s `tl`), and keeps the rest of the list as it was.

| self-emit | inference's high water (RSS) | peak | instructions |
|---|---|---|---|
| old compiler, new source | 264 MB | 284 MB | 13.05 billion |
| new answers only | **242 MB** | 284 MB | 12.96 billion |

The peak does not move: it is the run's end now (above), which this does not touch. Every
output unchanged over 303 inputs; round 1 clean under ASan.

## A block of literal props is typed from its syntax: inference 242 MB → 225 MB, peak 284 → 275 (2026-12-02)

The census after the early-solve change put a sixth of inference's root garbage under one
caller: a `$match` pattern, `{$prop tag "cons"}`, typed through `infer_block` like any block —
two prop passes, a `bst`, an environment with each prop's marks, a solve, and the block's type
built twice (`bt0` and `t1u`). 7.6 MB of it outlived inference as garbage (`raw_block`, `bst`'s
cells, `props_sort`), and more was arena. Such a block's type is a function of its syntax: each
prop's value (`const_of`) and base type (§3.1). `infer`'s block case now builds it directly
(`lit_block`, `lit_props`) when every item is a `$prop` with an int, string, boolean or unit
literal, the names are distinct, the block is not one a `$decl` or `$impl` claims, and the index
is off. It leaves what `infer_block` leaves: the name in `ctset`, and one placeholder number per
prop (`fresh`), so later placeholders are numbered as before. `prebind_props` no longer re-adds a
name `ctset` already holds; `ctnames` is written and never read.

| self-emit | inference's high water (RSS) | end of run, in use | peak | instructions |
|---|---|---|---|---|
| before | 242 MB | 236 MB | 283 MB | 13.03 billion |
| literal props from syntax | **225 MB** | **226 MB** | **275 MB** | 12.81 billion |

Pattern garbage 7.6 → 2.4 MB: what is left is the type itself, a block and its prop list per
pattern, which a cache by content would remove. Every output unchanged over 303 inputs; round 1
clean under ASan.

## A projected block keeps only the field read: inference 225 MB → 222 MB, peak 274 → 271 (2026-12-02)

After the patterns, the next caller in the census was `infer_proj_rest`: 6.0 MB of inference's
root garbage under the `{ … }.ret` idiom. Most of that is the block's code, typed as any code
is. About 3.5 MB was the block's own bookkeeping: a field record and cell per `$decl`
(`put_field`), the list rebuilt in order with the answers substituted (`apply_res_fields`), and
the block's type built twice (`raw_block`). Nothing reads that type but the projection, and
the projection reads one field. So `infer_proj_rest` notes the target's span and field
(`cx.pjline`, `pjcol`, `pjfld`). When `infer_block` types the block at that span, it records
only that field (`bst`'s `keep`). That holds only when no receiver claims the block, no `$impl`
is over it, and it has no `$fwd`, whose completion and `note_fwds` read every field. The index
(`cx.index`) keeps every field for hover and completion.

Every block that is neither claimed nor an `$impl`'s also builds its type once (`t1u` is `bt0`
there; both were `t_block (flds, s.prps)`).

| self-emit | inference's high water (RSS) | end of run, in use | peak | instructions |
|---|---|---|---|---|
| before | 225 MB | 226 MB | 274 MB | 12.78 billion |
| projected blocks keep one field | **222 MB** | **223 MB** | **271 MB** | 12.72 billion |

`bst`'s six cells per block (1.0 MB under projections, 1.5 MB in all) are still there. Every
output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## A `$fwd`'s completion rebuilds no field list: inference 222 MB → 220 MB, peak 272 → 270 (2026-12-02)

`upd_field` was 1.3 MB of inference's root garbage, nearly all of it in one place. A block's
fields are kept newest first, and the `$decl` completing a `$fwd` replaced the field the `$fwd`
reserved. That copied every field written between the two, through a non-tail recursion, once
per `$fwd` in a file that has dozens. The completion now goes on the block's `$fwd` list
instead, an entry marked `done` holding its type (`fwd_ent_d`). That list is in the scratch
arena, so it leaves no root garbage. `apply_res_fields`, which rebuilds the field list in order
at the block's end anyway, gives a reserved field its completion's type (`fwd_ty`, `fwd_done`).
A name bound twice, which is an error, still goes through `put_field` as before.

| self-emit | inference's high water (RSS) | end of run, in use | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 222 MB | 223.7 MB | 279 MB | 12.75 billion |
| completion on the `$fwd`'s list | **220 MB** | **221.7 MB** | **277 MB** | 12.77 billion |

The instructions rise 0.2%: each field of a block with a `$fwd` is looked up in that block's
`$fwd` list, about a hundred entries in the largest files. Every output and diagnostic is
unchanged over 303 inputs; round 1 is clean under ASan.

## Capture checks give their name lists back: inference 220 MB → 216 MB, peak 4 MB lower (2026-12-02)

`Pa.free_names` (2.3 MB) and `param_names` (1.2 MB) were the next lines of inference's root
garbage. They were not wasteful as walks. Each `$func` literal's close (`func_close`) asks
three things of its body: the names it mentions, the names it binds, and its parameters'
names. Those lists, a body's worth of cells each, were read once and dropped. A nested function's
body is walked again by every function around it. Nothing those lists answer holds a cell of
one: `first_cap` and `prop_cap_name` answer a name, `owns_names` a flag, `caps_marks` and
`own_params` lists of their own, and `ix_set` a trie of the strings. So each is given back after
its last read (`Pa.pstrs.free`). The places are `func_close`, `lit_caps`, `owns_func`,
`prop_fn_cap`, `prop_caps_in`'s free names and `dfr_need`'s. `prop_caps_in`'s bound names are
built onto the template's own generics, so they stay.

| self-emit | inference's high water (RSS) | end of run, in use | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 220 MB | 221.8 MB | 277 MB | 12.78 billion |
| name lists freed | **216 MB** | **217.9 MB** | **273 MB** | 12.78 billion |

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## A pattern's tag type is built once per tag: inference 132 MB → 130 MB in use, peak 3 MB lower (2026-12-02)

After literal-prop blocks were typed from their syntax (above), each pattern still built its
own type: a block node, its prop list, and the sort's copy, 2.4 MB of garbage. Nearly every
pattern is `{$prop tag "…"}`, whose type is a function of the tag text alone. `const_of` of a
literal reads no context. So `lit_type` keeps those in `tagc`, an index trie keyed by the text
and holding the type. It has a generation of its own (`set_gen`), is written in place, and is
never released, since `ix_release` drops only index records. A hit still runs `lit_note`, the
name in `ctset` and one placeholder number, so later placeholders are numbered as before.
Other literal blocks (more than one prop, a prop not named `tag`, a non-string value) are
built as before.

| self-emit | inference's high water (RSS) | in use there | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 217 MB | 132.3 MB | 274 MB | 12.78 billion |
| tag types cached | **214 MB** | **129.7 MB** | **270 MB** | 12.75 billion |

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## A block's typing state is given back at its end: inference 129.7 MB → 126.6 MB in use, peak 3 MB lower (2026-12-02)

`infer_block`'s state (`bst`) is six cells: the environment, the fields, the props, the
`$fwd`s, the equations and the solved count. They were allocated per block and never freed,
1.5 MB of root garbage. Each holds its list value inline, so the environment's cell carries a
binding and its type. Everything typed from them reads a cell into a parameter. Nothing keeps
`s` or a cell. So `infer_block` gives the six cells back at its end (`raw_free` of `box_ptr`),
and with them the field list in its building order. `apply_res_fields` has already copied
that list in order, and its cells hold the field records inline. The `$fwd` and equation lists
are scratch lists and are left to the arena.

| self-emit | inference's high water (RSS) | in use there | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 214 MB | 129.7 MB | 270 MB | 12.75 billion |
| state given back | **211 MB** | **126.6 MB** | **268 MB** | 12.75 billion |

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## Emit's argument lists, literals and forward-declaration test give back what they build: emit's garbage 23.1 MB → 16.5 MB, in use at its end 212.5 MB → 203.7 MB, peak unchanged (2026-12-03)

The census on HEAD put emit's garbage at 23.1 MB (text 13.9, list cells 8.2), spread thin.
Three sites were a third of it. `emit_args` built each call's list of argument temporaries
(2.5 MB of cells), which every user of it in `emit_call` only reads, so `emit_call` frees the
cells once the call is emitted. `c_bytes` consed one octal piece per byte of a string literal
(1.9 MB of cells; the pieces are `oct_tab`'s) and `c_str_lit` wrapped the result in four
`concat`s (0.9 MB of text). Now the literal is one list, joined once and its cells freed
(`c_bytes_on`, `joined_free`). `own_fwd` built `typedef struct <nm> ` to test a forward
declaration's prefix (2.2 MB of text). It compares slices in place now, and `slice` copies
nothing.

| self-emit | emit's garbage | in use at `print_text` | free in heap there | peak (`VmHWM`) | instructions |
|---|---|---|---|---|---|
| before | 23.1 MB | 212.5 MB | 16.6 MB | 268 MB | 12.765 billion |
| given back | **16.5 MB** | **203.7 MB** | 25.5 MB | 268 MB | 12.763 billion |

**The peak did not move, and the reason holds for the rest of emit's garbage.** Lowering
releases its scratch arena and leaves 59 MB free in the heap. Emit grows 48 MB in use into
that space, and RSS rises only 16 MB across it. The 8.8 MB no longer in use is now free heap
at the end instead. The high water stays where `malloc` placed the blocks that outlast emit.
Garbage freed during emit lowers the peak only if it changes that placement.

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## A type's class keeps its first node, and a rebuild of it is that node: peak 262 MB → 242 MB, in use at the end 204.2 MB → 183.1 MB (2026-12-03)

**Where the peak is set, corrected.** The previous entry said lowering leaves 59 MB free in
the heap. The phase marks are at each phase's *entry*, so the 60 MB of free heap read at
`lower_ok` is what *inference's* scratch releases leave, and it is still free when lowering
ends. The peak is the end of emit: in use there plus about 25 MB of holes. So anything still
allocated at the end — reachable or garbage, since nothing collects garbage — raises it one
for one.

**What is allocated there.** A dominator tree over the census's object graph at
`print_text` (every reachable object, every pointer between them, roots the globals and the
stack) put 72.6 MB of what inference allocated still reachable, nearly all types: 464 `μ`s
retaining 33.5 MB and block types 22.5 MB, besides the class table's keys (18.4 MB).

**Interning gave types a class, not one node per class.** Counting each constructor's
`cid_for` hits:

| self-emit | type constructions | class already existed | of those, exact |
|---|---|---|---|
| through inference | 121,888 | 104,667 (86%) | 104,657 |
| lowering | 20,668 | 16,465 (80%) | 16,368 |

"Exact" was measured in an instrumented copy: each node given an id interned from its class,
its children's ids (a prop's `ty` included) and a function's `frame` and `marks` — what the
class key leaves out — with a child found by its first box's address. 58 MB of the 146 MB
reachable at the end sat under duplicate nodes: 19 MB their own boxes, the rest the lists
their callers had built for them.

**So the five constructors that make 99% of the duplicates share** (`raw_block`,
`raw_union`, `t_func_x`, `t_ref_k`, `t_rec`). `hn_arr` keeps each class's first node by class
number. A construction whose class is kept and whose children are the stored node's very
children (`id_eq`: the same first box, or for a leaf the same class), with the same `frame`
and `marks`, answers the stored node and allocates nothing. It computes none of the node's
flags either. Anything else is built as before (`block_new` and its siblings), and kept if it
is the class's first. A node is never written or freed after it is built, which is what makes
sharing one sound.

| self-emit | inference's high water (RSS) | in use at `print_text` | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 211 MB | 204.2 MB | 262 MB | 12.82 billion |
| one node per class | **195 MB** | **183.1 MB** | **242 MB** | 12.80 billion |

The census agrees: what inference allocated and still holds at the end is 82 MB against 99
(reachable 26.8 against 72.6). Its garbage rose 26.5 → 55.6 MB, almost all list cells (49
MB): the lists a caller built for a construction that now answers a stored node and keeps none
of them. Freeing those where the caller owns them is the next step.

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## A construction answering a stored node gives back the lists its caller built for it: peak 242 MB → 203 MB, in use at the end 183.0 MB → 144.9 MB (2026-12-03)

Sharing left inference's garbage at 55.6 MB, 49 MB of it list cells. Nearly all were built
inside `types.mpl` for one construction, which kept none of them when it answered a stored
node: a union's sorted members (`shty_tys`, 10.8 MB), `remap`'s fields, members and props
(20.2 MB) and `canon`'s (3.7 MB).

The three sharing constructors have owning cores, `raw_block_o`, `raw_union_o` and
`t_func_o`, with a flag per list saying the caller built it for this call. When they answer
the stored node they free those lists' cells; the elements are inline, and the stored node
has its own. `raw_block`, `raw_union` and `t_func_x` are the non-owning wrappers every other
caller still uses. `t_union` passes its sorted list; `remap` its fields, props and parameters;
`canon` its fields and parameters, not the props it carries over from the old node. `t_union`
copies what it is given (`m0`), so `remap`'s and `canon`'s union lists are freed after it
(`t_union_own`, and `canon_node`'s union arm).

| self-emit | inference's garbage | inference's high water (RSS) | in use at `print_text` | peak (`VmHWM`) | instructions |
|---|---|---|---|---|---|
| before | 55.6 MB | 195 MB | 183.0 MB | 242 MB | 12.79 billion |
| lists given back | **18.8 MB** | **157 MB** | **144.9 MB** | **203 MB** | 12.80 billion |

With the previous entry, the peak is 262 MB → 203 MB, −23%. Inference now leaves 45 MB in use
(18.8 garbage, 26.3 reachable) against 99 MB, and every phase's garbage is under 21 MB again.

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.

## Lowering gives back its function types' parameter lists, its table copies and the trie leaves it replaces: peak 203 MB → 194 MB, in use at the end 145.3 MB → 135.3 MB (2026-12-03)

Lowering left 20.2 MB of root garbage, the largest phase's once inference's lists went back.
Six sources were about half of it:

- **A function type's parameter list** (1.8 MB). `fn_ty` and `fn_ty_c` build it for one
  `t_func`, which keeps none of it when it answers a stored node. They call `T.t_func_own`
  now (`t_func_o` with `own`). `t_block` does the same for the props it sorts, in both
  passes (`raw_block_o`).
- **The lifted table's arrays** (1.4 MB). `lstate` is scratch, so the last pair `lf_grow`
  made outlived it on the root heap. `compiler.lower_ok` frees them (`L.lf_free`) beside the
  release. Not in `lower_file`, since `lcheck.mpl` and `lower_rec` read the table after it.
- **Copies of the function table** (about 2.4 MB). `append_fns`, `drop_records` and
  `mark_self` each copied the whole list, and the last two built it backwards and copied
  again. The backwards copies are `rev_free`d, `drop_records` frees the list it rebuilt
  from, and `lower_file` frees `done`'s and `drop_records`'s once copied.
- **The IR trie's replaced leaves** (1.25 MB). `trie_put` builds a new leaf for each entry,
  and the old one is now freed (`leaf_free`). Only the trie's own branches reach a leaf, and
  only an empty leaf can sit in several slots, so an empty one is left alone.
- **The adjacency and `seen` arrays of `find_groups`** (0.4 MB), freed once the groups are
  found (`adj_free`).

`merge_tys`'s old halves of the type table stay: a snapshot may hold them, and `put_snap`
restores them.

| self-emit | lowering's garbage | in use at `verify` | in use at `print_text` | peak (`VmHWM`) | instructions |
|---|---|---|---|---|---|
| before | 20.2 MB | 94.5 MB | 145.3 MB | 203 MB | 12.89 billion |
| given back | **13.6 MB** | **85.1 MB** | **135.3 MB** | **194 MB** | 12.90 billion |

What is left of lowering's garbage is spread thin, each site under 0.7 MB.

Every output and diagnostic unchanged over 303 inputs; round 1 clean under ASan.


## The class tables' buckets are a word or two: peak 194 MB → 182 MB, RSS at the start of a run 23 MB → 12 MB (2026-12-03)

`types.mpl` keeps nine tables keyed by class (`ctable`, `rtable`, `ktable`, `bttable`,
`mktable`, `untable`, `vntable`, `cntable`, `xtable`), each an array of 16,381 buckets, and a
bucket is a list node held inline: its entry's full width. An entry of `cntable` and its
three siblings held a whole type (2 MB a table), `vntable`'s two (3.6 MB), `ctable`'s a key
(1.6 MB). They were 16.6 MB before a line was compiled, and almost all of it empty buckets:
outside `ctable` (21,526 classes) the tables held between 189 and 5,108 entries each.

The wide field of each entry is boxed now (`cent`'s key, `cnent`'s, `vnent`'s and `xent`'s
types), so an empty bucket is 32 to 40 bytes. `array` fills every element, so each table was
resident from the start; `malloc` mapped them separately, which is why the "in use" column
never showed them.

The key keeps its four lists inline in turn (`ckey`'s `kids`, `names`, `pnames`, `pvals`):
they were boxed to keep `cent` narrow, and `cent` now boxes the key once, only when it makes
a class. A lookup that hits, most of them, allocates four boxes fewer.

| self-emit | RSS at `parse` | in use at `print_text` | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 23 MB | 135.3 MB | 195 MB | 12.89 billion |
| boxed entries | **12 MB** | **134.4 MB** | **182 MB** | 12.84 billion |

`rtable` and `ktable` (a `cid` and a `Str`, 40 bytes a bucket, 0.6 MB each) are left as they
are.

## `mplc`'s stdout puts each output's declarations in front as it prints it: peak 182 MB → 172 MB (2026-12-03)

A self-emit's peak is the end of emit, and the largest thing emit held there was its own
answer: every output with the declarations it names in front (`with_decls`), 14.9 MB, for C
that prints as 9.2 MB — 7.6 MB of bodies and 1.65 MB of declarations, each declaration printed
once (`print_text` drops the repeats). The other 5–6 MB were declarations repeated in every
output naming them, and every output was held until the first was printed.

`mplc` writing to stdout emits lazily now (`C.emit_lazy`): emit hands back the bodies and
keeps its declaration context (`E.em_ldx`), and `print_text` gives each output its
declarations as it reaches it (`E.finish_one`), prints it without the repeats and gives it
back. The keys of the repeats it has seen are copies, since the text they were sliced from
goes. `mplc -o`, `mplc build` and every other caller of `C.emit` are as they were.

| self-emit | in use at `print_text` | high water at `print_text` | peak (`VmHWM`) |
|---|---|---|---|
| before | 134.4 MB | 182 MB | 182 MB |
| lazy | **126.9 MB** | **171 MB** | **172 MB** |

Emit now ends 3–4 MB above lowering's high water (168 MB), which sets the peak again.

## Lowering's member and environment indexes are bucket arrays: lowering's high water 168 MB → 160 MB, peak 172 MB → 165 MB (2026-12-03)

With emit's outputs printed as they are assembled, lowering's top set the peak: 146 MB in
use and no free heap at `lf_free`, 36 MB of it the scratch arena. Nothing in the arena is
given back before `lower_ok` releases it, so lowering's garbage there counts in full, and
over half of it was path copies of two persistent binary tries (the census's scratch
records, phase 10, without the header correction):

| arena, self-emit | MB |
|---|---|
| the environment index (`pt_add`'s branches and leaves, `ix_segment`) | 8.0 |
| a module's members by name (`mp_add`, `mix_of`) | 5.1 |
| `find_mdone`'s index (`dx_write`, `dx_add`), written in place already | 4.8 |

Both were ten levels deep, and every addition copied a path. A module's index is built
once (`mix_of`), so every copy but the last was garbage; an environment's (`with_index`)
was persistent over the index below it, so it copied that one's paths too.

Each is a bucket array now, sized to what it holds, by the name's hash. An index entry
holds its own segment's table and the entry below (`next`), which a miss falls through to;
the entries stacked are few (the root's, a module's, a file's). The arrays are the root's,
noted as they are made (`tab_note`) and given back when lowering ends (`tab_release`, from
the mark `lower_ok` takes), so a lowering kept for its records (`lcheck.mpl`, `lower_rec`)
keeps its own.

| self-emit | in use at `lf_free` | lowering's high water | peak (`VmHWM`) | instructions |
|---|---|---|---|---|
| before | 146.1 MB | 168 MB | 172 MB | 12.85 billion |
| arrays | **138.0 MB** | **160 MB** | **165 MB** | 12.78 billion |

The peak is emit's end again, 4–5 MB above lowering's.

## Emit gives back its chunk lists and names each function once: in use at the end 127.3 MB → 122.2 MB, peak unchanged (2026-12-04)

Two of emit's garbage sites (15.7 MB in all, the largest 1.7 MB) were at its very end or at
every call:

- **The chunk lists** (2.6 MB). `emit_program` copied `st.chs` reversed, copied that again
  keyed by name, and sorted the copy into a third list, only to read them into the
  declaration context. The first is `rev_free`d now, and all three are given back once
  read.
- **Function names** (0.75 MB). `fn_name` concatenated `mpl_f` and the key at every call
  site naming a function. Each name is made once now and kept by index (`em_fnm`); a said
  piece is never given back, so sharing one is sound.

| self-emit | in use at `print_text` | high water at `print_text` | peak (`VmHWM`) |
|---|---|---|---|
| before | 127.3 MB | 164 MB | 165 MB |
| given back | **122.2 MB** | 164 MB | 165 MB |

The peak does not move. Emit ends 4 MB above lowering's top with 19 MB free in the heap: what
it adds there is its large pieces (each output's joined body, the tables' arrays), which do
not fit the holes the smaller garbage leaves. Most of the rest of emit's garbage is `concat`
reached through tail calls, which the census charges to the caller (`emit_call`'s 1.6 MB,
`emit_cases`' 1.0 MB, `c_str_lit`'s 0.4 MB, all under `emit_expr0`).
