# Strings: design note

Status: **done; every step is in.** SPEC §8 and BOOTSTRAP §2 name `concat_all`; this note
keeps the reasoning, the measurements and the plan. STDLIB.md's D6 (the builder) is the
library half, updated with step 5. Who owns the bytes, and when they are released, is
TEXT.md's: it moves the allocating operations behind `$primitives` and revisits S3 for the
library.

| | question | status |
|---|---|---|
| S1 | what a `Str` is | **settled by SPEC §3.1**: immutable bytes, pointer + length, always UTF-8 |
| S2 | how text is built from many pieces | **implemented**: one primitive, `concat_all`, O(L) |
| S3 | whether there is a mutable byte buffer | **decided**: no — S2 makes it unnecessary |
| S4 | the compiler's own string building | **implemented**: one joiner, over S2 (steps 3–4) |

## What §3.1 and §8 give

A `Str` is immutable, two words, and always valid UTF-8; every operation counts bytes
(`concat len slice byte`), and code points are library (`std/str`'s `codes`). Two
consequences shape everything below:

- **`slice` costs nothing.** It shares the bytes, so a piece that is a slice of source text
  — most of what the lexer and the emitter hand around — is never copied until something
  joins it.
- **`concat` costs both operands.** It allocates `len a + len b` and copies both, so any
  fold over it copies the text once per step. Appending to an accumulator is O(L·n) for n
  pieces totalling L bytes (CLAUDE.md: "never build a string by appending"), and the cure the
  codebase adopted — collect pieces, fold adjacent **pairs** until one is left — is
  O(L log n): log₂ n passes, each copying the whole text.

Nothing in the language does better than O(L log n). A join in one allocation needs either
a primitive that does it, or a way to write bytes into memory and then call that memory a
`Str`, and §8 has neither: `raw_alloc` and `str_from_ptr` can make and adopt memory, but
nothing writes a byte to it, and those are FFI intrinsics that stage 0 refuses (BOOTSTRAP
§1.2), so the compiler could not use them anyway.

## What it costs today (2026-11-08)

Counted in the emitted C of the compiled compiler emitting itself (PERF.md's method: bytes
through `mpl_alloc`, `mpl_concat` made `noinline` and charged to its return address,
`-fno-ipa-icf` so gcc does not fold the three identical joiners into one), output
byte-identical to `bootstrap/mplc.c`:

| | bytes | calls |
|---|---|---|
| everything | 989.3 MB | 17.77M |
| `concat` | **171.1 MB** (17%) | 2.63M |
| — `emit`'s output join (`join_pass`/`join_two`) | **106.2 MB** | 300,822 |
| — `lexer.scan_str` | 20.7 MB | 16,825 |
| — `types.show`'s join (`ch_pass`/`ch_two`) | 11.6 MB | 49,655 |
| — the other ~2,000 sites together | ~33 MB | ~2.26M |

The output join is the one big thing. The emitted C is 5.37 MB in ~300k chunks, so its
18 passes copy it 18 times; and each pass also builds a list of half the chunks and reverses
it, ~600k more cells the table does not show. `scan_str` is quadratic in a literal's escapes
— it appends the run before each escape, then the escape — and `emit.mpl`'s `runtime_c` is
one literal of ~16 KB with hundreds of them. `show`'s join is the same pairwise fold over a
type's rendering.

And the joiner exists **three times**, byte for byte: `emit.mpl`'s, `tyio.mpl`'s and
`types.mpl`'s (`ch_*`), plus a fourth in `std/str`.

## S2. One primitive: `concat_all`

```
$call concat_all (parts)      // parts : [Str]  →  Str
```

The pieces of an array, in order, joined: one allocation of their total length and one copy
of each. `concat_all` of an empty array is `""`. No validation is needed — §3.1 makes every
piece valid UTF-8, and a concatenation of valid UTF-8 is valid — so it is as cheap as
`memcpy`.

**Why an array.** The root block cannot name a list — `P.list` is a prelude template — and
§8's arrays are generic and contiguous already (STDLIB.md P3), so `[Str]` is the one sequence
type an intrinsic can take. Filling one costs 16 bytes a piece, against the 24-byte cons cell
each piece already occupies in a chunk list.

**Why not the alternatives:**

- *A mutable byte buffer* (`buf_new`, `buf_write`, `buf_str`) would be a new kind of runtime
  value — storage whose contents change, which §5.3/§5.4 would have to type and alias — to
  get what a list of pieces and one join already give. It would also let a `Str` be made
  from bytes written one at a time, which the UTF-8 invariant (§3.1) would then have to
  check, where `concat_all` never needs to.
- *A raw-memory write* (`raw_copy (addr, s)`), with `str_from_ptr` to adopt the result:
  unsafe by declaration, a second copy and a validation pass on top, and unavailable to the
  compiler, since stage 0 has no FFI.
- *`emit` answering chunks* rather than one `Str` per output, so `mplc` prints them: it
  removes the join only where the text goes to stdout. `link` writes `<path>.c` with
  `write_file`, which takes a `Str`, and §9.1's `ofile` would change shape for every driver.
- *Overloading `concat`* with a `([Str])` candidate: one name fewer, but every `$decl c
  concat` alias becomes a group and every call site's resolution changes, for no gain over a
  name of its own.

**The name.** `concat_all` is what `std/str` already calls the same operation over a list.
Inside `std/str` the root's has to be reached before the module's own `$decl concat_all`
shadows it (CLAUDE.md: a shadowing `$decl` takes effect from its own line, and a `$func` body
naming itself is itself), so the module aliases it first, as `types.mpl` does `isub`.

## S3. No byte buffer

With S2, a builder is a list of pieces and one `concat_all`: O(L) in bytes, one cell and,
at the end, one array slot per piece. That is what a buffer would buy, without a new value
kind. STDLIB.md's D6 said "with P3, a builder over a growable byte array is better still";
it would not be — growing by doubling copies the text about twice, where `concat_all`
copies it once.

## S4. The compiler's own text

- **One joiner, in the prelude** (`P.join_chunks`, newest-first pieces in, a `Str` out):
  count the pieces, `array (n, "")`, fill from the far end, `concat_all`. `emit`, `tyio` and
  `types.show` use it, and their three copies go.
- **`scan_str`** collects its runs and escapes as pieces and joins once at the closing
  quote.
- What is *not* changed: the ~2,000 small `concat` sites, ~33 MB together, are two-operand
  appends of short strings where a join would cost more than it saves.

**Expected**: the output join from 106 MB of copying (plus ~14 MB of list cells) to one
5.4 MB copy and a 4.8 MB array; `show`'s and `scan_str`'s to a few MB; about **−130 MB of
989 MB**, with the emitted C byte-identical.

## Plan

1. **Documents** — this note, SPEC §8's Strings row, BOOTSTRAP §2's table. Done.
2. **The intrinsic.** Done, in every place a root name lands (CLAUDE.md, "Adding a
   root-block name"): stage 0's `concatAllFn` and its test list, `infer.mpl`'s `root_env`
   (`catall_t`), and `emit.mpl`'s `prim_fn` and runtime — `mpl_concat_all (const mpl_str *,
   int64_t)` sums the lengths, makes one `mpl_alloc` and copies each piece, and is handed the
   array's `.p` and `.n` as `run` is, since the runtime cannot name a content-derived array
   struct. As a value it gets emit's generated wrapper, like any intrinsic with none written
   by hand. Nothing in the compiler calls it yet, so it regenerated in the ordinary way, and
   the committed `mplc` knows the name before step 3 needs it. `concat_all.mpl` covers none,
   one and several pieces, multi-byte and empty ones, a million, and the intrinsic aliased
   and passed as a value, in both stages, compiled and under ASan.
3. **The prelude's joiner.** Done: `P.join_chunks` (pieces newest first, the array filled
   from the far end, so nothing is reversed) and `P.join_strs` (in order), each answering a
   single piece as itself, uncopied. `emit`'s output and its `c_bytes`, `tyio`'s output,
   `types.show` and `compiler.mpl`'s `sole_text` use it, and the three pairwise joiners are
   gone.
4. **`scan_str`** on pieces. Done: runs and escapes are pieces, joined at the closing quote,
   and a literal with no escape is the slice of the source itself.

   Measured on a fixed input (HEAD's tree, compiled by the committed compiler and by this
   one, the output identical and equal to `bootstrap/mplc.c`):

   | self-emit | allocations | allocated |
   |---|---|---|
   | before | 17.79M | 990.6 MB |
   | steps 3–4 | **16.37M** | **835.4 MB (−15.7%)** |

   More than the −130 MB expected: the passes' list cells went with the copies, and an
   escape-free literal is no longer copied at all.
5. **`std/str`**. Done: `concat_all`, `join` and the builder's `build` over the intrinsic,
   reached as `cat_all` above the module's own `concat_all`; `join` and `build` fill the
   array from the far end, as `P.join_chunks` does, so neither reverses its pieces any more.
   The fourth pairwise joiner is gone, `tests/std/str_test.mpl` gained the empty, single and
   many-piece edges (34), and STDLIB.md's D6 says so.
