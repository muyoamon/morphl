# The build program: design note

Status: **decided; B1 and B2 are in** (`Pa.resolve_from`, `mplc -I`, stage 0's `./`; `$array`, SPEC §8), step 3's builtins (BOOTSTRAP §2's `list_dir`, `make_dir`), B6's warning levels (`mplc -W`), `std/build` and `mplc build`/`mplc test` (step 5), B7's cached objects (step 6), the repository's own `build.mpl` (step 7), and B8's passes (step 8). SPEC §9 says what a build is — "the toolchain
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
| B8 | §9.2's passes | the build **names** them; the toolchain compiles a compiler with them in, cached |

## B1. Resolution

Before this, both passes resolved every `$import` — a module's own included — from the
**entry's** directory (`cx.base`, `st.base`), so a module could not name a sibling unless it
sat beside the entry, and the language server imports the compiler through a `-L stage1`
root for exactly this reason. (Lowering's module records carry a `base` of their own, which
nothing resolved with.)

The rule, in order:

1. A name beginning `./` or `../` is a **path relative to the importing file**. It is not
   logical: the build cannot override it, because it names a file and not a role.
2. Any other name is **logical**. The build's **map** is asked first (`"net"` →
   `"src/net_kqueue"`, per target), then each **root** in order. The entry's directory is the
   first root unless the build says otherwise, which is what every program today relies on.
3. The resolved path is the module's identity (§4.14's "loaded once"), as now.

Resolution is **one function**, `Pa.resolve_from (from, base, rs, nm)`, which both passes
call: inference with `from` the directory of `cx.file` (a template's file while its
specialisation is typed, where its `$import` is written), lowering with the directory of the
module being lowered (`import_from`). The resolver `rs` is `parsed.roots`, which carries map
entries written `name\tpath` beside the roots, so nothing between `parse` and the passes
changed shape. `mplc` takes `-I name=path` beside `-L dir`, so a build-less invocation can say
everything a build can. Stage 0's loader is told the importing file (`current_file`: the
entry's is null, a function's own while its body runs) and follows `./` and `../`; the map is
stage 1's alone, since stage 0 runs only stage 1's drivers and the fixtures. `rel_import.mpl`
(47, also in `test-split`) and `lib/lr_mapped.mpl` (`test-link`, 11) are the tests.

**A module is named by its path, not its basename** (`Pa.mod_name`, both passes): relative to
the deepest of the entry's directory and the roots that holds it, without `.mpl`, every byte a
C identifier cannot hold made `_` — `rel_dir/rel_a.mpl` is `rel_dir_rel_a`; one under none of
them keeps its basename. The name is in its functions' C names, its output, `path_of` and every
compile-time identity either pass mints, so it is a function of the path and the resolver alone,
never of the importer: the compiler's own modules, under `stage1`, keep their names. Two
files given one name (`sn_a/util.mpl`, `sn_a_util.mpl`) are refused by lowering, naming both.
`same_name.mpl` (521431, also `test-split`) and `name_clash.mpl` (`test-reject`) are the tests.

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

- **Type.** Every item must be a subtype of the first; the result is `[T]` at the first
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

**Implemented** as one rewrite both passes call, `Pa.array_expand`: the block
`{ $decl $elems $call $p:array (n, e₁)  $decl $elem2 $set ($call $p:at ($elems, 1)) e₂ … }.$elems`,
names no source can write, `$p:at` bound beside `$primitives`' `$p:` names (`at` is not one of
its members and stays the root's). So a later item is refused as its store is — "cannot write
Str into storage of Int" — at the item, which is where each store stands. Stage 0 evaluates the
form directly. `array_lit.mpl`, `array_bad.mpl` (`test-reject`).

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
  $decl rel $call p.flag ("release")                           // mplc build -Drelease
  $decl r   $call p.roots ($array ("std"))                     // every target's
  $decl lsp $call p.exe ("morphl-lsp", "lsp/morphl_lsp.mpl")
  $decl l1  $call lsp.roots ($array ("stage1"))                 // this target's
  $decl l2  $call lsp.cc ($array ($if rel "-O2" "-O1"))
  $decl t   $call p.tests ("std", "_test.mpl")                 // each std/*_test.mpl, exit 0
  $decl w   $call p.warning ("group-first-item", B.off)
  $decl ret $call p.done ()
}.ret
```

`project` is a constructor over vecs of **plain records** — a target is `{kind, name, entry,
roots, map, cc, argv}` — not trait objects, which §5.3a keeps out of a vec's allocated
storage when they refer to frame storage. `exe` answers a handle whose members amend its
record: `roots`, `import (name, path)` for a map entry, `cc`. A `command` target runs an argv,
for anything the toolchain does not know.

**`std/build` is in** (step 5a). `project ()` reads the build program's arguments: `-Dname`
(`"true"`) and `-Dname=value` are options, `option (name, default)` and `flag (name)`, the
last for a name winning, and `--out <path>` is where `done` writes; with none `done` answers
the text, which `main` prints. A target's record is `{kind, name, entry, argv, roots, map,
cc}` with its lists in `$mut $alloc` cells; `exe`, `test`, `tests (dir, suffix)` (one test per
file, named by its path without `.mpl`) and `command (name, argv)` add records, and the first
three answer handles. The JSON is

```
{"roots":[…],"map":{name:path,…},"warnings":{code:level,…},"cc":[…],
 "targets":[{"kind":"exe","name":…,"entry":…,"argv":[],"roots":[…],"map":{…},"cc":[…]},…]}
```

every list in the order written, the project's roots, map, warnings and `cc` arguments applying
to each target before its own. `entries (dir)` and `files (dir, suffix)` split `list_dir`'s listing.
`tests/std/build_test.mpl` (`test-std`) checks the text byte for byte.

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

**Implemented** (step 5b), in `stage1/drive.mpl`, which `mplc` hands `build` and `test` to:

- The root is the working directory or the nearest above it holding `build.mpl`; every path the
  project names is from there. `-L dir` is a library root for the build program and every
  target, after the project's own — where `std/build` is found (`-L ../../..` in the test).
- The build program is cached by the hash of its **emitted C**, which covers everything it
  imports and the compiler that made it; a hit costs an emit (about a second) and skips `cc`.
  Its binary is `.morphl/build-<hash>`, run with `--out .morphl/project.json` and the `-D`s.
- A target is compiled by the pipeline `mplc -o` takes up to emit (`D.emit_file`), then
  through cached objects (B7, `D.compile_objs`): its resolver is the project's map, then its
  own, then the project's roots, its own and each `-L`; the project's warning levels; its `cc`
  flags; into `.morphl/bin/<name>`, a `/` in the name made `-`.
  `mplc build` takes every `exe` target, or those named; a `command` target runs its argv from
  the working directory, and only when named. A name no target has is an error.
- `mplc test` builds every `test` target, or those named, runs each — `PASS`/`FAIL` on
  stderr — and fails when any did, after running them all.
- The project is read by a reader for what `std/build` writes (objects, arrays, strings),
  not `std/json`: that would put `std` in the compiler's closure and a `-L` into every build
  of it, the self-emit guard and `tools/regen.sh` included.

`zig build test-build` (part of `test`) runs it over `stage1/fixtures/proj`: a build, its
program's output, a second build that compiles nothing of the build program, a `-D` target,
a passing test and a failing run, an unknown name, and a command target.

`zig build` keeps stage 0, the bootstrap, regeneration and the compiler's differential tests.
`std` and the language server move to `build.mpl` once B5 works.

**Done** (step 7): the repository's `build.mpl` has the language server, `morphl-lsp` from
`lsp/morphl_lsp.mpl` with `stage1/` as a root, and a test per `std/*_test.mpl`, all with the
project root `.`; `-Dasan` adds `-fsanitize=address,undefined` to every target through the
project's own `cc` (`std/build`'s `p.cc`, the JSON's `"cc"`, before a target's). `zig build`
runs `mplc build morphl-lsp`, `mplc test` and `mplc test -Dasan` in that order, since they share
`.morphl/`, and checks the tests' counts on stdout; `lsp` installs from `.morphl/bin/`. The
two programs that must fail are not `_test.mpl` (`tests/std/test_fails.mpl`, `tests/std/str_panics.mpl`)
and keep their own steps. Built as 22 objects, the server takes 72s cold, as one unit did,
and 18s warm, which is the emit.

## B6. Warnings

A diagnostic gains a **code**: `""` for an error, which no build may silence, and a name for
a warning (`"group-first-item"`, `"no-main"`). The build sets a level per code — `off`, `warn`,
`error` — and `mplc` applies them, so the group-as-first-item warning is the first user and
gets no toggle of its own. `-W code=level` on the command line does the same without a build.

**Implemented.** `Pa.diag` has a last field `code`; emit's `enote` takes one and `E.note_codes`
lists them. `compiler.levelled (notes, levels)` splits notes into `warnings` and `errors` by a
list of `code=level` entries, the last for a code winning and an unset code a warning, and tags
each with how to change it (`[-W no-main]`, `[-W no-main=error]`); `compiler.bad_levels` refuses
an unknown code or level. `mplc -W code=level`, among `-L` and `-I`, refuses a bad one before
compiling, prints the warnings and makes the errors fatal with emit's. The inference lints
(§4.8's dead candidates) are errors and carry no code. `test-stage2`'s "mplc -W" steps.

## B7. Objects cached by their C

A module's emitted C depends only on its own source, except a module holding templates, whose
instances it emits (CLAUDE.md, "a template-holding module stays program-dependent"); `zig build
test-stable` checks it. So an object is cached by the hash of its C text, which is sound for
every module including those, and `cc` — a whole-compiler `-O2` takes 13s — runs only for
what changed. Lowering stays whole-program: PERF.md measured it super-additive, so per-module
lowering would not be cheaper anyway.

`link` takes the objects rather than one `.c`, so §9.1's `link` grows a form over several.

**Implemented** (step 6), in `drive.mpl` (`objects`), for `mplc build`'s targets; `mplc -o`
and the build program still link one `.c`:

- Each output but the header is a translation unit of its own: a line naming the flags
  (`/* cc -O2 -c … */`), then `mpl.h`, then the output — what `test-split` compiles with
  `-include`. Its hash names `.morphl/obj/<hash>.o`, and the `.c` is kept beside it and
  compared on a hit, so a collision costs a compile and never a wrong object. Then
  `cc -O2 -o <exe> <objects…> <cc…>`.
- A target's `cc` list is split: the flags go to every unit, except `-l`, `-L` and `-Wl,`,
  which with any file (a host `.c`) go only to the link. So a flag with a separate argument
  is written joined (`-Idir`).
- **An output carries the declarations it names, and `mpl.h` is the runtime alone.** The
  header used to hold every layout, prototype, static and capture struct, so an edit adding
  a function or a type — a local `{ … }.ret` is one — changed every unit: 22 of the language
  server's 22 objects for four of five ordinary edits. Emit now cuts each declaration as a
  chunk (`mark`) and puts in front of each output the chunks whose `mpl_` names it holds,
  transitively, in their original order, each guarded (`#ifndef MPLH_<key>`) so the outputs
  still concatenate; `sole_text` drops the repeats. Two names that counted program-wide went
  with it: a frame `$new`'s C local is numbered within its function, and a capture struct is
  named by its function's key. The same five edits recompile 1 object each. A cold build is
  unchanged (73s), since `cc`'s time is the large modules' bodies.
- `mplc build` reports `<name> -> <exe> (k of n objects compiled)`. Each link records the
  objects it used, as `.morphl/obj/<exe>.used`, and after a command succeeds every object no
  record names is removed, with each record whose executable has gone. The build programs
  other than the current one go too, and the passes drivers (B8) another compiler made. So
  `.morphl/` holds what the latest build of each target used rather than every version ever
  compiled; deleting `.morphl/` is still the clean. Two builds of one project run side by
  side may now fail at the link, one having removed what the other compiled.
- **The units a build must compile are compiled in parallel.** Each is written as its `.c`
  first; then one is compiled by `cc` itself, and several by one `sh -c` script running
  `$MORPHL_JOBS` (else `nproc`) subshells, each taking every n-th unit, largest first, with
  every argument single-quoted. A failure is reported once all have finished, as `cc exited
  with status N compiling K units`; what compiled stays cached. A cold `mplc build
  morphl-lsp` (22 objects, 8 CPUs) went from 59.0s to 34.5s.
- **A big module's output is several units** (`emit_parts`): a module of 400 functions or
  more has its bodies cut after a function once a part holds 192 KB and the function's name
  hashes to 0 mod 8, or once it holds 512 KB. The boundaries follow the text, so an edit
  recompiles its own part and not the module, and the module's functions are all external,
  since one part calls into another. The language server's 22 objects became 40: a cold
  build went from ~27s to 21.5–23.7s on 4 cores (the `cc` phase is now bound by
  throughput, 57s of CPU, not by `lower.c`'s 14s), and an edit to `lower.mpl` from 20.6s
  to 7.1–7.7s. A target that wants a faster cold build more than a faster binary can pass
  `-O1` through `cc`, which comes after the `-O2`: the `cc` phase takes 10.7s rather than
  17.3s, and the compiler compiled so runs ~22% slower.
- A unit's name is FNV-1a of its first line, the header and its text (`text_hash`), and the
  build program's of its C; a hit still compares the `.c` it names, so a collision costs a
  compile.
- **Inference reads unchanged modules' interfaces** (§9's cache, `C.cached`), in
  `.morphl/iface/<n>`, `n` a checksum of the compiler's own binary (`/proc/$PPID/exe`), so a
  rebuilt compiler never reads another's. The cache is pruned as it is used (`C.cache_for`):
  a build removes every other binary's directory, since nothing will read it again, and
  storing a module's interface removes that module's interfaces at other fingerprints, so
  the directory holds one per module rather than one per edit. The language server keeps
  its cache the same way, under `$XDG_RUNTIME_DIR/morphl-lsp-cache/<n>`. `check` used to leave the cache off because
  lowering needs more than a module's type: the keys its typing records (`ualloc`'s
  overload choices, constructor notes, allocator sites, member facts). Those are stored beside
  the interface and replayed on a hit, and a specialisation's keys are kept by its memo key
  and handed on at every memo hit, so what a module stores holds every key its typing reached
  whichever module typed a body first. A rebuild of the language server went from 11.5s to
  6.8s, the same after a comment in the entry file or in `std/json`; the C is byte-identical
  with the cache off, cold or warm. `test-build`'s second build compiles nothing for `open`,
  whose module's member facts it has to replay — emptying them fails its check.
- **A target nothing it is made from has changed is not built at all** (`target_key`). Its
  key hashes the files its entry imports, transitively and at any depth (each `$import`'s
  string, read off the bytes, or the tokens when an import is written oddly), this
  compiler's checksum, and the target's resolver, levels, `cc` arguments with the contents
  of any file among them, and verify flag; it is the second line of the target's `.used`
  record. A build whose key is the one there, with the executable still in `.morphl/bin/`,
  says `(up to date)` and does nothing — no parse, no emit, no warnings. The build program
  is keyed the same way in `.morphl/build.key` (key, tab, its name), so an unchanged
  `build.mpl` is run without being emitted. A no-op `mplc build morphl-lsp` went from 2.7s
  to 0.065s; an edited build is unchanged. `test-build` removes the executables before the
  build that has to read every interface from the cache, since otherwise it would not run.

## B8. Passes

§9.2 makes a pass an ordinary function from `program` to `program`, written as a build
program calling `compiler.check`, the passes and `compiler.emit` in turn. Under B3 a build
program has no `program` to hand one, so the build **describes** the pipeline instead:

```
$decl a1 $call app.passes ($array ("passes/fold", "passes/inline"))   // in this order
$decl a2 $call app.verify (true)                                       // after each one
```

The toolchain generates a driver that imports `compiler` and each pass module and composes
them in the order written — each module exports `run`, a function from `program` to
`program`, the convention §9's tests follow for `name` and `run` — compiles it once, caches
it by the hash of the passes' sources and the toolchain's version, and compiles the target
with it. It is B3's mechanism applied to a generated program, so a pass gets the real typed
tree in process. Nothing is registered: the order is the array's, and a conditional pass is
an `$if` in `build.mpl`. The cost is a whole compiler compiled when a pass changes, and none
for a project with no passes.

Considered and kept for later: the tree written to a file, transformed by a binary that
imports only `ir` (`fold.mpl` imports `prelude` and `ir` alone) and read back through
`verify`, which §9.2 already says is how a pipeline finds out a pass was wrong. A pass would
recompile in seconds, but nothing serialises the tree's nodes (`tyio` has the types), and
every build would pay the round trip. And B3's external modules, which would make the
in-process form cheap.

**SPEC §9.2**'s example becomes the description, with the text saying the toolchain composes
the passes it names; "a pass runs in the *build*" stays true of the build as a whole.

**Implemented** (step 8), in `drive.mpl` and `std/build`:

- A handle's `passes ($array …)` adds module names and `verify (b)` sets the flag; a target's
  JSON has `"passes":[…],"verify":b` after its `cc`, and only when it has passes, so every
  other target's text is as it was.
- The driver is `.morphl/passes-<h>.mpl`: `$import "drive"`, one `$import` per pass, a `pipe`
  folding `D.step` over them, and `main` calling `D.pass_main (pipe)`. It is compiled through
  the **target's** resolver, which therefore has to reach `drive` and the compiler (a pass
  imports `ir` anyway): `stage1/` as a root. `h` hashes the driver's text, every file it
  imports transitively (`closure_hash`, reading each file's top-level `$import`s as §9's
  cache does) and the running compiler's binary, so a hit parses the closure and emits
  nothing. Its objects go through B7's cache like any target's, so a changed pass recompiles
  its own module and the driver's unit.
- The driver is run as `<root> <name> <entry> <1|0> (-L root | -W level | -c cc)…` and
  compiles the target exactly as `mplc build` would — it is `drive`'s own `compile_target`,
  with the passes between `check`'s `verify` and `emit` (`verify_go` → `pipe` →
  `passed_go`). `verify (true)` verifies after each pass and names it (`verify after fold:
  …`); either way `verify` runs once on what the passes left before `emit` (`verify after the
  passes: …`), since emit must not be handed a tree a pass broke. A failure is the driver's
  panic and then the build's.
- `stage1/fold.mpl` exports `run`. `test-build`'s `-Dpasses` targets run `fold` and the
  fixture's `passes/mark` (it says on stderr that it ran) and then `passes/twice`, which
  repeats every function and is stopped by the final `verify`. A cold build of the first
  compiles the whole compiler's objects, ~57s; again, 0.3s; the second, sharing them, ~5s.

## B9. Debug lines

`mplc <file> -g` writes `#line <n> "<file>"` directives into the C, so `gdb`, a sanitizer's
report and `perf` name `.mpl` lines; `-g` among the `cc` arguments after `-o <exe>` does the
same, and `-g` before `-o` is passed on to `cc` too. In `mplc build` a target gets them when
its `cc` arguments hold `-g`, as a `build.mpl` gives them on a flag:

```
$decl g $if ($call p.flag ("g")) ($call p.cc ($array ("-g", "-O1"))) ()
```

The repository's own `build.mpl` does, so `mplc test -Dg tests/std/rand_test` builds that test with
lines and `gdb .morphl/bin/std-rand_test` names `std/rand.mpl`'s; `-O1`, not `-O0`, because
only an optimising `cc` makes a C sibling call a jump, and a deep tail call between functions
overflows the stack without it. `test-std` builds one test that way.

Off by default, for two reasons. Without `-g` they change nothing `cc` produces. And they would
make the object cache (B7) miss on edits that change no code: an output's C is its cache key,
and a line moved moves every directive below it, where today a comment edit leaves the C as
it was. They are also why `bootstrap/mplc.c`, committed and compared byte for byte, is
emitted without them.

**What is noted.** Lowering notes, against the node it lowered to (`L.note_line`,
`IR.program`'s `lines`), every node on a line of its own rather than its parent's
(`lower_noted`), each item's line and each function's; only while `L.lines_on`, and the C
without `-g` is byte-identical to what it was. So a call or an `$if` written over several lines
names the line each part is on: `alias.mpl`'s `main` calls `pick` from line 38 and
`countdown` from 39. A node's own note wins over its item's or function's (`lines_fill`).
Emit makes a noted node's line the current one while its statements are emitted and puts the
one before it back after them (`emit_lined`), so a call's own statement, after its arguments',
is the call's line; it writes the current line before every line of C it starts
(`say_lined`), so nothing counts on past it as the lines after one directive would. A
function's header takes its body's line, a contified group's wrappers their members', and
what comes after a function is marked `<mplc>`, the compiler's. A node a pass makes has no
note: the line before it stands. Without `-g`, `lower` and `emit_expr` are one test and a
tail call more than they were, which measured as nothing on a self-emit (5.73s against
5.75s, both at `-O1`).

**Names.** Under `-g` a function's C name ends in its morphl name, its bytes a C identifier
cannot hold made `_` (`fn_name`): `mpl_frand_m8_mix` where it is `mpl_frand_m8`, so a backtrace
reads

```
#0  mpl_frand_m8_mix (…) at std/rand.mpl:33
#1  mpl_frand_m9_step (…) at std/rand.mpl:39
#2  mpl_frand_b52_14_m0_next (…) at std/rand.mpl:52
#3  mpl_fe_10_main (…) at tests/std/rand_test.mpl:67
```

and `break mpl_frand_m8_mix` (or gdb's `rbreak _mix$`) finds it. The key before the name is
what keeps two functions apart, as it is without `-g`, and the name is the function's own, so
a module's output still depends on its source alone (INCREMENTAL.md). gdb takes a function's
name from its DWARF entry, which is the C identifier, so a symbol alias (an `asm` label) would
not have shown.

**Caches.** A target's key holds its `cc` arguments already; its emitted text and lowering
records are kept under `emit-g` rather than `emit` (`ec_kind`), so a build with lines and one
without never share them. The compiler emitting itself with `-g` writes 293,622 directives
and 17.2 MB of C against 8.6 MB, in 6.0s and 1.48 GB against 5.7s and 1.32 GB.

## What is missing

| needed | today | |
|---|---|---|
| B1's rule, one resolver | roots; two passes, two bases | the compiler, SPEC §4.14 |
| `$array` | — | both stages' keyword tables, inference, lowering, emit; a two-step regeneration |
| list a directory (`std/*_test.mpl`) | the language server runs `find` | **in**: `$primitives.list_dir` |
| make a directory (`.morphl`) | — | **in**: `make_dir` |
| file freshness | `read_file` | a hash in `std` (nothing new); a modification time is optional |
| hand-over | `std/json`, `write_file`, `args` | nothing |
| warning codes | a message and a span | **in**: `Pa.diag`'s `code`, `compiler.levelled`, `mplc -W` |
| several objects | `link` writes one `.c`, runs `cc` once | **in**: `cc -c` per output, cached (B7) |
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
7. **`mplc test`**, and `std` and the language server built by `build.mpl`. **Done.**
8. **Passes** (B8): the generated driver, cached; `fold.mpl` as the first pass. **Done.**
