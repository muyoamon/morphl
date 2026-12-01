# morphl

A statically typed, expression-only language with structural types and no syntax for writing
a type, and its self-hosting compiler to C.

- **Everything is an expression.** Blocks, declarations, functions, matches and templates all
  evaluate to values.
- **Types are inferred from expressions.** Where a type is needed — a pattern, a bound — an
  example expression is written and only its type is used.
- **Structural, never nominal.** A block is scope, record, module, namespace and trait at once,
  and a file is a block. Subtyping is the only implicit coercion.
- **Prefix notation with fixed arity.** Every compiler form is a `$keyword`; there is no
  precedence, no infix operator and no required separator. Intrinsics such as `add` and `print`
  are ordinary names.
- **Tail calls are mandatory**, so loops are recursion.

```
// Shapes are blocks; a tag is a prop, part of the type.
$decl circle { $prop kind "circle"  $decl r 3 }
$decl square { $prop kind "square"  $decl w 4 }

$decl area $func ($decl s $union (circle, square)) $match s (
  $case {$prop kind "circle"} $call mul (3, $call mul (s.r, s.r)),
  $case {$prop kind "square"} $call mul (s.w, s.w)
)

// Loops are tail calls, which the compiler must turn into jumps.
$decl sum_to $func ($decl n 0, $decl acc 0)
  $if ($call lt (n, 1)) acc ($call sum_to ($call sub (n, 1), $call add (acc, n)))

$decl main $func () $call add ($call area (circle), $call sum_to (100, 0))
```

[`SPEC.md`](SPEC.md) is the language (Draft 4) and the source of truth.

## Status

The compiler, `mplc`, is written in morphl and compiles itself: `bootstrap/mplc.c` is its own
output, committed, and every commit's must be what the previous commit's compiler produces from
the new source. It emits C, one output per module, and builds projects through `build.mpl`
programs. There is a standard library (`std/`) and a language server (`lsp/`). The language is
still a draft; [`SPEC.md`](SPEC.md) §11 lists what is open.

## Building

Needs Zig 0.16 and a C compiler.

```
zig build stage2                         # cc bootstrap/mplc.c -> zig-out/bin/mplc, in seconds
zig build -Doptimize=ReleaseFast         # stage 0, the interpreter -> zig-out/bin/morphlc
```

`zig build test` runs every suite, fixture and check. Run it inside a memory scope, since
stage 0 never frees:

```
systemd-run --user --scope -q -p MemoryMax=9G -p MemorySwapMax=0 zig build test
```

## Using it

```
zig-out/bin/mplc prog.mpl                # C on stdout
zig-out/bin/mplc prog.mpl -o prog        # compiled and linked by cc
zig-out/bin/mplc prog.mpl -L . -o prog   # with std/ reachable as "std/…"
zig-out/bin/mplc build [target…]         # a project's build.mpl (docs/BUILD.md)
zig-out/bin/morphlc --run --main prog.mpl   # the interpreter, for the bootstrap subset
zig build lsp                            # the language server, zig-out/bin/morphl-lsp
```

A program's answer is what `main` returns, printed; the example above prints `5077`.

## Changing the compiler

`zig build test` checks that `mplc src/mplc.mpl` reproduces `bootstrap/mplc.c` byte for byte,
so a change to `src/` needs the committed C regenerated, which takes two rounds to reach a fixed
point:

```
tools/regen.sh                           # ~70s; installs the new mplc
tools/reseed.sh --from <commit>          # walk the seed forward over commits since <commit>
```

## Layout

| | |
|---|---|
| `src/` | the compiler, in morphl: `lexer`, `parser`, `types`, `infer`, `ir`, `lower`, `verify`, `emit`, `compiler` (§9's pipeline as values), `drive` (`mplc build`), `mplc.mpl` and other drivers |
| `tests/` | the compiler's suites (`*_test.mpl`, run with `-L src`), `fixtures/` with their expected answers in `build.zig`, and `std/`'s tests |
| `stage0/` | stage 0: a lexer, parser and evaluating interpreter in Zig, whose only job was to run the compiler until it could compile itself |
| `bootstrap/` | `mplc.c`, the compiler compiled by itself |
| `std/` | the standard library |
| `lsp/` | the language server ([`lsp/README.md`](lsp/README.md)) |
| `tools/` | regeneration, the seed walk, differential sweeps and fuzzing |
| `docs/` | design notes and logs, below |
| `editors/` | Vim syntax files |
| `examples/` | small programs inside the bootstrap subset |

## Documents

- [`SPEC.md`](SPEC.md) — the language.
- [`docs/BOOTSTRAP.md`](docs/BOOTSTRAP.md) — the staged path to self-hosting and the bootstrap
  subset.
- [`docs/BUILD.md`](docs/BUILD.md) — `mplc build`, imports and roots, caching.
- [`docs/STDLIB.md`](docs/STDLIB.md) — the standard library's design.
- [`docs/STYLE.md`](docs/STYLE.md) — how `.mpl` source is laid out.
- [`docs/PERF.md`](docs/PERF.md) — the measurement log, including what was tried and rejected.
- The rest — `STORAGE`, `DEFER`, `TEXT`, `STRINGS`, `TRAITS`, `DERIVE`, `OS`, `INCREMENTAL`,
  `INTERNING`, `RECLAIM` — are the design records of individual features.

## License

MIT; see [`LICENSE`](LICENSE).
