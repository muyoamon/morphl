# The build program: design note

Status: **decided, nothing implemented.** SPEC §9 says what a build is — "the toolchain
evaluates a designated file (`build`) as an ordinary program and reads the block it produces"
— and §4.14 that the build supplies `$import`'s resolver. This note decides what neither
says: how the program runs, what it returns, how a name resolves, and what the language
lacks for writing one. The plan is at the end.

| | question | decided |
|---|---|---|
| B1 | how `$import "name"` resolves | `./` and `../` names relative to the **importing file**; every other name **logical**: the build's map, then its roots |
| B2 | a list written in place | a keyword, **`$array (e, e, …)`** |
| B3 | how the build program runs | **compiled** and cached, like `build.zig`; it does not import the compiler |
| B4 | what it produces | a **description** — targets, resolver, warning levels — which the toolchain acts on |
| B5 | the toolchain | **`mplc build`**, a subcommand of the compiler that exists |
| B6 | warnings | a **code** per diagnostic, and a level per code from the build |
| B7 | incremental builds | each output file's object cached by the hash of its C |

## B1. Resolution

Today the two passes disagree. Inference resolves a module's `$import` against the **entry's**
directory (`cx.base`) and lowering against the **module's** (`load_module`'s `P.dirname`),
harmlessly only while every module sits beside the one importing it; the language server
imports the compiler through a `-L stage1` root for exactly this reason.

The rule, in order:

1. A name beginning `./` or `../` is a **path relative to the importing file**. It is not
   logical: the build cannot override it, because it names a file and not a role.
2. Any other name is **logical**. The build's **map** is asked first (`"net"` →
   `"src/net_kqueue"`, per target), then each **root** in order. The entry's directory is the
   first root unless the build says otherwise, which is what every program today relies on.
3. The resolved path is the module's identity (§4.14's "loaded once"), as now.

What changes in the compiler is that resolution becomes **one value**, carried in `parsed`
beside `roots` and used by both passes, so they cannot disagree again; lowering stops
computing a base of its own. `mplc`'s `-L` becomes a root and gains `-I name=path` for a map
entry, so a build-less invocation can say everything a build can.

**SPEC §4.14** gains: "A name beginning `./` or `../` is relative to the file that imports
it, and is not logical." §9.1's "`$import` resolves relative to the entry" becomes "…as
§4.14 says".

## B2. `$array`

A build file is mostly lists — roots, flags, a command's arguments — and morphl has no way to
write one in place: §11 leaves variadic templates open, and a list is
`$call ($call ($call strs.empty ()).push ("a")).push ("b")`. A group is the right syntax and
the wrong type, and the unsafe reading of one works today —
`$call array_view ($call box_ptr ($new ("a", "b")), 2, "")` answers `[Str]` — but it is
counted by hand and reads garbage for a group that is not homogeneous.

`$array e` is a keyword of **arity 1** (§2.2): a group, or one expression for one element,
since `(e)` is `e`.

- **Type.** Every item must be a subtype of the first; the result is `&mut [T]` at the first
  item's type, as `array (n, first)` would be. The first item decides, as §4.8a's `$union`'s
  first member decides its value. An item that is not a subtype is an error at the item.
- **Value.** The items, evaluated left to right (§7.1), in a new array of that many elements.
- **Storage.** The first cut is `array`'s: elements nothing owns (§8). That is the same as
  every array made today, and a build program's lists live as long as it does anyway. Arrays
  over frame storage — so a literal in a loop costs nothing and is released with its scope —
  need an array to carry §3.5's kind as a reference does, which the checker does not track
  yet; that is open, below.
- **Empty.** `$array ()` has no element type to read and is an error; an empty array is
  `$call array (0, example)`, as now.

`[ … ]` was considered and rejected: it would be the first bracket syntax in a language with no
separators and no infix, and buys nothing a keyword does not.

## B3. The build program is compiled

`mplc build` finds `build.mpl` (searching upward from the working directory), compiles it to
`.morphl/build-<hash>` keyed by the hash of it and everything it imports, and runs that.
Interpreting was rejected: stage 0 refuses `Float`, `$extern` and the FFI intrinsics
(BOOTSTRAP §1.2) and runs ~20x slower.

**A build program does not import the compiler.** It imports `std/build`, which describes; the
toolchain, already compiled, does the compiling. That keeps compiling a build program to about
a second. A build program importing `compiler` would compile the whole compiler on every
change to it (~10s of emit and a whole-compiler `cc`), because lowering cannot compile a
program against a module it has not lowered. Two later steps, neither needed for this:

- **The compiler behind a process boundary**: a `compiler` module for build programs that runs
  an `mplc` child and reads its answer as JSON, as the language server does. Enough for
  §9's test discovery, which walks the AST.
- **External modules in lowering**: compiling against a module's *lowering interface* — each
  member's symbol, C signature, kind, constructor record and defaults — instead of its
  bodies, with specialisations emitted as weak symbols (a name derived from the template and
  its arguments is the same code wherever it is made). That gives a prebuilt compiler
  library, and separate compilation for any library. A project of its own.

## B4. What it produces

`main` builds a project with `std/build` and hands it to the toolchain, which passed it the
path to write to (`run` does not capture stdout, so the hand-over is a file of JSON,
`std/json`). A sketch, for this repository's language server and `std` tests:

```
$decl B $import "std/build"

$decl main $func () {
  $decl p   $call B.project ()
  $decl rel $call p.option ("release", false)                  // mplc build -Drelease
  $decl r   $call p.roots ($array ("std"))                     // every target's
  $decl lsp $call p.exe ("morphl-lsp", "lsp/morphl_lsp.mpl")
  $decl l1  $call lsp.roots ($array ("stage1"))                 // this target's
  $decl l2  $call lsp.cc ($array ($if rel "-O2" "-O1"))
  $decl t   $call p.tests ("std", "std", "_test.mpl")          // each std/*_test.mpl, exit 0
  $decl w   $call p.warning ("group-first-item", B.off)
  $decl ret $call p.done ()
}.ret
```

`project` is a constructor over vecs of **plain records** — a target is `{kind, name, entry,
roots, map, cc, argv}` — not trait objects, which §5.3a keeps out of a vec's allocated
storage when they refer to frame storage. `exe` answers a handle whose members amend its
record: `roots`, `import (name, path)` for a map entry, `cc`. A `command` target runs an argv,
for anything the toolchain does not know.

The language server reads the same file (`.morphl/project.json`) for its roots, map and
warning levels, where it reads `initializationOptions` today.

## B5. `mplc build`

`mplc build [target…] [-Dk=v…]`, and `mplc test`:

1. Find `build.mpl`; compile it if its hash is not cached (B3); run it with `--out`.
2. Read the project. For each target asked for (all by default): `parse` with the target's
   resolver (B1), `check`, `emit` its files (§9.1 already answers one per module), compile
   each to an object if its hash is not cached (B7), link.
3. For `test`, build each test target and run it; exit status 0 is a pass, as `std/test`
   already arranges.

`zig build` keeps stage 0, the bootstrap, regeneration and the compiler's differential tests.
`std` and the language server move to `build.mpl` once B5 works.

## B6. Warnings

A diagnostic gains a **code**: `""` for an error, which no build may silence, and a name for
a warning (`"group-first-item"`, `"no-main"`). The build sets a level per code — `off`, `warn`,
`error` — and `mplc` applies them, so the group-as-first-item warning is the first user and
gets no toggle of its own. `-W code=level` on the command line does the same without a build.

## B7. Objects cached by their C

A module's emitted C depends only on its own source, except a module holding templates, whose
instances it emits (CLAUDE.md, "a template-holding module stays program-dependent"); `zig build
test-stable` checks it. So an object is cached by the hash of its C text, which is sound for
every module including those, and `cc` — a whole-compiler `-O2` takes 13s — runs only for
what changed. Lowering stays whole-program: PERF.md measured it super-additive, so per-module
lowering would not be cheaper anyway.

`link` takes the objects rather than one `.c`, so §9.1's `link` grows a form over several.

## What is missing

| needed | today | |
|---|---|---|
| B1's rule, one resolver | roots; two passes, two bases | the compiler, SPEC §4.14 |
| `$array` | — | both stages' keyword tables, inference, lowering, emit; a two-step regeneration |
| list a directory (`std/*_test.mpl`) | the language server runs `find` | a root-block builtin |
| make a directory (`.morphl`) | — | a builtin, or `run ("mkdir", "-p", …)` |
| file freshness | `read_file` | a hash in `std` (nothing new); a modification time is optional |
| hand-over | `std/json`, `write_file`, `args` | nothing |
| warning codes | a message and a span | a field on `Pa.diag`, emit's notes, `mplc`'s levels |
| several objects | `link` writes one `.c`, runs `cc` once | `cc -c` per file, `link` over objects |
| `mplc build` | `mplc <file> [-L] [-o]` | the subcommand, `-I`, `-W` |

A builtin only the compiler's own source calls needs the two-step bootstrap (CLAUDE.md); one
only `std/build` and `mplc build` call does not, until `mplc.mpl` calls it.

## Open

- Arrays over frame storage (B2): §3.5's kind on an array type, so `$array` in a loop is free
  and released with its scope.
- `$alloc $array (…)`: elements from the allocator in scope, freed by `$free`.
- Running several `cc`s at once: `run` waits for its process, and §7.8 keeps concurrency out of
  the language; a spawn/wait pair is the platform's, when a build is slow enough to want it.
- Test discovery (§9: "walks it and generates a runner source") through the compiler behind a
  process boundary (B3).

## Plan

1. **Resolver** (B1): SPEC §4.14; one value in `parsed`, both passes; `mplc -I`. Fixes the
   two-pass disagreement, and the language server's `-L stage1` becomes unnecessary.
2. **`$array`** (B2): land the keyword with nothing using it, regenerate, then the uses.
3. **Builtins**: list a directory, make one.
4. **Warning codes** (B6).
5. **`std/build`** and **`mplc build`** (B4, B5), executables and command targets.
6. **Objects cached** (B7), `link` over objects.
7. **`mplc test`**, and `std` and the language server built by `build.mpl`.
