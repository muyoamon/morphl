# morphl-lsp

A language server for morphl, over stdio (LSP 3.17). It reports **diagnostics**: as a
document is opened, changed or saved, it is parsed and type-checked, and the checker's
errors are published against it. It answers **hover** — a name's type — and
**go-to-definition** — where a name was bound, or, for `M.f` with `M` an `$import`, where
the module binds `f`, and for a member `p.f` of any other value, where its `$prop` is written. It **completes** a name: what is in scope at the cursor, or after a
`.` what the target has, starting with the word typed so far. It finds a name's
**references** in the document, and **highlights** them there, and lists the document's **symbols** — its top-level names,
a block's members under it — and searches the **workspace's symbols**. It **renames** a name everywhere it is used, across files, or
says why it will not. Inside a call's arguments it gives **signature help**: the callee's
parameters, with their names where its definition is a `$func`, and the one being typed. It
gives **folding ranges**: each bracket spanning lines, each top-level item, a run of `$import`s
and a run of `//` lines, a range stopping above a line that starts by closing it, so a `}.ret`
stays in sight. And it gives **semantic tokens** for a whole document: keywords,
strings, numbers and comments from the text, and each name by what binds it — a namespace
(`$import`), a type (`$template`), a generic, a parameter, a function, a variable, a prop or a
method — marked where it is its own declaration, and a name the root block binds as a library
function or value. Classing a name types the whole file as references does, about a second
for a 2,500-line file, and a file that does not parse gets only the lexical tokens. For an unknown `X` written as
`X.f`, a **code action** offers `$decl X $import "<module>"` for each module under the workspace
with a top-level `f`, named through the deepest root holding it, and inserts it after the
document's last top-level `$import`; a program (a file binding `main`) is not offered.

## Building

```
zig build stage2 lsp        # zig-out/bin/mplc, then zig-out/bin/morphl-lsp
zig build test-lsp          # a recorded session, replies compared byte for byte
mplc build morphl-lsp       # from the repository's root: .morphl/bin/morphl-lsp
```

The target is the repository's `build.mpl`'s, which `zig build lsp` runs `mplc build` on and
installs from; a rebuild compiles only the objects whose C changed (BUILD.md's B7).

Linux only: each check runs the server's own binary again through `/proc/self/exe`.

## What it checks against

A document is checked as the file its URI names, with the editor's text in place of
what is on disk, so `$import`s resolve as `mplc`'s do — beside the file, then through
the search roots. The roots are the workspace's root folder and, in order, each entry of
`initializationOptions.roots`, a path relative to that folder or absolute:

```json
{ "roots": ["stage1"] }
```

With the morphl repository as the workspace, `std/…` imports resolve from the root;
`stage1` is needed only for a file that imports the compiler as `"compiler"`, as
`lsp/morphl_lsp.mpl` does.

An error raised in another file — an imported module, or a `$template`'s body checked
where it is used (SPEC §10.7) — is shown on the document's first line, naming where it is.
Only parse and inference run, not lowering, so the rare error only lowering reports is
not shown.

## Editors

**Highlighting** for Vim and Neovim is `editors/vim/`: a syntax file following the lexer
(comments, strings and their escapes — an unknown one is marked, as the lexer reports it —
numbers, `$keyword`s by kind, an unknown `$name` marked, the name a `$decl`/`$prop`/`$fwd`
binds, projections), folding on `{}` and `()`, and STYLE.md's two-space indent, 100 columns
and `//` comments. Put it on the runtime path:

```lua
vim.opt.runtimepath:append("/path/to/morphl/editors/vim")
```

(Vim: `set runtimepath+=/path/to/morphl/editors/vim` before `filetype plugin on`.) Both
take `*.mpl` for Maple; its `ftdetect` overrides that. `:setlocal foldmethod=syntax` folds.

**Both lines must run at startup**, before the first file is read — in `init.lua` or a
module it requires directly, not in a plugin's lazily loaded config. NvChad, for one, loads
`configs/lspconfig.lua` on its `FilePost` event, after the buffer has been taken for Maple
and before `editors/vim` is on the path, so neither the highlighting nor the server comes
up; there, put the `runtimepath` and `vim.filetype.add` lines in `lua/options.lua`. The
`vim.lsp.config`/`vim.lsp.enable` part may stay where the other servers are.

**Neovim** (0.10+):

```lua
vim.filetype.add({ extension = { mpl = "morphl" } })
vim.api.nvim_create_autocmd("FileType", {
  pattern = "morphl",
  callback = function(ev)
    vim.lsp.start({
      name = "morphl-lsp",
      cmd = { "/path/to/morphl/zig-out/bin/morphl-lsp" },
      root_dir = vim.fs.root(ev.buf, { ".git" }),
      init_options = { roots = { "stage1" } },
    })
  end,
})
```

**Helix** (`languages.toml`):

```toml
[language-server.morphl-lsp]
command = "/path/to/morphl/zig-out/bin/morphl-lsp"
config = { roots = ["stage1"] }

[[language]]
name = "morphl"
scope = "source.morphl"
file-types = ["mpl"]
roots = [".git"]
language-servers = ["morphl-lsp"]
```

## How it works

The compiled runtime frees nothing a program does not `$free` (SPEC §7.6), and a check is
nearly all garbage, so a server that checked in its own process would grow with every
keystroke. So each check is a **process of its own**: the server runs itself as
`morphl-lsp --check <buffer> <path> <out> [roots…]`, which checks the buffer as the
file `<path>` and writes every diagnostic to `<out>` as JSON (`std/json`). The process's
exit gives all of it back. The server passes `/dev/stdin` and `/dev/stdout` as `<buffer>` and
`<out>` and runs the child through `std/proc`'s `capture`, which writes the document to its
stdin and reads the answer off its stdout, so no file is written per request; every child
below is run the same way. It used to be a pair of temporary files in `$XDG_RUNTIME_DIR`,
written, read back and unlinked each time; that directory is memory, and the two take the
same time (hover and a check of `types.mpl` both about 0.19s either way), so what went is
the files and their names, not time. A child run by hand takes files as ever.

**A change is checked once the input is quiet.** A check of a large file takes most of a
second, and the server used to run one for each `didChange` before reading the next message,
so a request waited behind one check per keystroke: in `lower.mpl`, signature help after
eleven one-character changes came 5.5s later. Now a change only marks its document, and the
marked ones are checked whenever no message is waiting — anything read past the last message,
or fd 0 readable to a `poll` that does not wait — so a burst is checked once, at its last text,
after the request that came with it is answered (0.81s for the same eleven). Diagnostics for
the intermediate texts are never published. A recording on a seekable stdin is the exception
and is checked as each change arrives, so `zig build test-lsp`'s replies depend on the
messages alone; its second recording, piped in one write, pins the deferral.

**A keystroke sends the edit, not the document** (`change: 2`), and the server owns each open
document's bytes. The compiled runtime frees no `Str`, so with the whole text in every
`didChange` the server kept about three times the document for each keystroke — the message's
body, the text `std/json` copied out of its escapes, and buffers left by growth: 2.0 MB a
change of `lower.mpl` (640 KB), 10 GB over an hour's typing. Each document is now raw memory
of the server's own, a `Str` over it in `docs`; an edit is written into new memory and the old
freed, and closing frees it. Reading a whole-text change cost 5.5 ms, so time was never the
reason. What is read past a message stays in the input buffer behind an offset rather than
being copied out and back in, which kept up to 64 KiB a message in a burst, and the input is
read with `read(2)` into the server's own buffer, since `std/io`'s reader answers each chunk as
a `Str` and so kept every byte the editor sent.

Each message is given back once it is answered: its body, its header lines, and its tree with
the strings parsing copied (`J.free_parsed`). So is a check's output, its tree and the
published reply (`J.free`), and the child's argument array. Nothing the server keeps may
hold part of a message. A document's URI is its own copy (`doc_key`), freed on close, and so
are the roots `initialize` reads. Measured on `lower.mpl`, an open and close went from 1.4 MB
kept to about nothing, a change from 4.4 KB to under 0.3 KB of heap (massif; about 2 bytes,
with the rest bounded buffer growth), and a check of a file with 20 diagnostics from 11.5 KB
to 0.2 KB. `std/list` frees cells and reverses consuming the list (`free`, `rev_free`), and
`std/json`'s builders are constructors whose state is the caller's frame. Its `num` marks its
text its own, and a `\u` escape is written as a code point, not made a `Str` first. A reply to a
request is freed once sent, all but its `id`, which is the request's (`J.free_top` frees the
envelope alone), so a result holds no part of the request and no subtree twice; a string
made for one is `J.str_own`. What the children answer while a message is handled, each text
and its tree, is kept until the message is answered and then given back (`take`,
`give_back`), since a reply holds slices of the text. Files read from disk (go-to-definition
into another file, rename) are given back once used. Measured over 200 requests on a
two-file workspace: hover 8.1 → 0.1 KB a request, go-to-definition 12.0 → 0.2, completion
6.3 → 0.2, document symbols 10.2 → 0.0, an unknown method 0.8 → 0.0, rename 48.9 → 3.8 → 0.0.
The prelude's lists have no `free`, but their cells are laid out as `std/list`'s, so the server
frees its own the same way (`strs_free`, `strs_rev_free`, `keys_free`, `ins_key` consuming
what it inserts into): a child's arguments once it has run, with the `int_to_str`s among them
(`child_json`'s `own`), and rename's file lists and sorted places. A string a reply holds as an
object's key, which `J.free` leaves, and a refusal's reason (`why`) are `take`n. `std/io`'s
`c_path`, the NUL-ended copy of a path every open and `unlink` makes, is freed after the call.
Found with an `LD_PRELOAD` tracer counting live allocations by calling function in the server
alone — the children are `/proc/self/exe`, which valgrind cannot run, so under massif every
child failed and rename took its refusal path.

**`zig build test-lsp-memory` keeps it that way** (part of `test-lsp` and `test`). Its
recording, `lsp/test/memory.in` (`memory.py`), runs rounds of two changes, every kind of
request, and every fifth round a save and a second document opened, changed whole and closed,
all checked as they arrive. It asks `morphl/memory` — a request of this server's own, its
resident size from `/proc/self/status` — after ten rounds and again after forty more, and
fails when the server grew by 128 KiB or more between: 16 KiB now, 168 KiB before rename's
lists were freed, 8,040 KiB from the server before it freed its messages. Two things it found are fixed: `carry` was moved down only past
1 MiB, and input read from a file is rarely drained at a message's end, so it grew to that (64
KiB now); and `read_file` allocates a buffer for an empty file too, which `release` skips as
an empty `Str` (`read_text` frees it).

**A save checks every open document again.** A document's `$import`s are read from disk, not
from the editor's other buffers, so saving a module changes what the documents importing it
see; their diagnostics would otherwise stay as they were until they were next edited. The
server does not work out which documents import the saved one: it marks them all, the saved
one first, and the deferral above checks them together. A module none of them changed is a
cache hit, so each costs about its own file's inference.

**The children share §9's interface cache**, in `$XDG_RUNTIME_DIR/morphl-lsp-cache`: a module
whose source and imports have not changed since a check stored it is read rather than typed.
A check of `lsp/morphl_lsp.mpl`, which imports the compiler, takes 0.45s warm against 2.0s
cold; of `stage1/lower.mpl`, whose own 11,700 lines are most of the work, 0.61s against 0.87s
(2026-11-21). Warm, what is left is typing the document itself: of an index of one line of
`lower.mpl`, inference is 86%, parsing 10% and reading the imports' interfaces under 1%, and
starting the child about 0.01s.
Beside each interface are the keys its typing recorded for lowering, which inference reads
too (a member that frees its parameter, for `$free`'s check), replayed on a hit; an interface
without them is typed again. Only a module that typed with no diagnostic is stored, since a
stored module's errors would not be reported again; nor one with a `$template` or an `$override` in it, whose body is part
of its interface (§10.7). Without `$XDG_RUNTIME_DIR` there is no cache: `/tmp` is shared, and
a stored interface is trusted as the module's type. The server itself keeps the documents' latest text.

The checker's columns are bytes; LSP's are UTF-16 code units, so the server converts each
against the document's text, and widens a diagnostic's start to the token there.

**Hover and go-to-definition** run a child too, `morphl-lsp --index <buffer> <path> <out>
<line> [roots…]`, which types the buffer with the checker's index on (`C.infer_index`) and
writes what it found on that one line: each name read or bound there, its column and
length, its type, and its definition's file, line and column. Only the line asked about,
because rendering every name's type in a large file costs more than checking it (all of
`stage1/lower.mpl` is an 18 MB index and 6.8s; one line of it 0.68s, against 0.61s for the
check), and only in a child, because the server would keep what it parsed of the answer.
The definition comes from hidden environment entries a binder leaves while the index is
on, `$s:<name>@<file>\t<line>\t<col>`, so it follows inference's own scoping — source
order, shadowing, `$fwd`, props visible throughout their block — rather than a second
resolver's. Types are rendered for a reader (`T.pretty`), not as the compiler keys them (`T.show`):
`(Int) -> Int`, `option Int`, `list Str`, `Bool`, `leaf {v: Int, size = 4}`, a function-
valued prop as `name()`, an overload as its candidates joined by `or`, and `?` for a type
still unsolved where it is read. At most ten members a block and three levels deep, so a
module's record ends in `…` rather than in every member it has. A name the root block binds has
a type and no definition. A member of a value (`x.f`, `a.b.f`) whose `$prop` is not written
as a literal — a method, a nested block, a template — is an identity in the value's type
(`cv_opaque`), and the index keeps where each such prop is written by it (`psites`; for a
module read from the interface cache, from its syntax, `psites_of`), so that is its
definition. A `$decl` field, or a prop written as a literal, has a type and no definition,
since a block's type does not say where those were written. After a longer chain the
field is in this index only: to rename's it is a projection off something other than a
name, which it refuses rather than guess at.

**Completion** is a child of the same kind, `morphl-lsp --complete <buffer> <path> <out>
<line> <col> [roots…]`. It replaces the word at the cursor with a name no program binds,
`mpl__cursor__`, and checks the buffer with it (`C.infer_complete`): reading that name
records every name the environment there holds that starts with the word — the nearest
binding of each, with its type and whether it is a function — and projecting it records the
target type's fields, props or trait members. Text being typed often does not parse; then
the cursor's line is replaced by the name alone, after the `a.b.` it follows, and if that
does not parse either there is nothing to offer. `.` triggers it.

**Signature help** is a child too, `--sig <buffer> <path> <out> <line> <col> [roots…]`. It
finds the call the cursor is in from the tokens before it — the innermost `$call <callee> (`
not yet closed, skipping a group or a block opened inside it — and the argument it is at, by
the commas between. The callee's entry from the index on its line carries each signature
(one for a function, one per function candidate of an `$overload`) with its result and each
parameter's type rendered apart, since a type holds commas; when the entry's definition is a
`$decl` or `$prop` of a `$func`, its parameters' names come from that file's syntax. The
label is `f (n: Int, s: Str) -> Int`, a parameter with no name known being its type alone,
and the active signature the first with more parameters than the argument the cursor is at.
Text being typed rarely parses, so a buffer that does not is checked again with the call's
arguments, up to the end of the cursor's line, replaced by as many `)` as keep it balanced
(and the line breaks they held, so no line moves), and then with every bracket still open
around the call closed there. `(` and `,` trigger it.

**References** are a child too, `--refs <buffer> <path> <out> <line> <col> [roots…]`: it
indexes every line, rendering no types (`C.infer_uses`), and writes the uses whose definition
is the one the name at the position has — the definition itself among them, which the server
leaves out when `includeDeclaration` is false. A `$fwd`'d name's uses before its `$decl` and
after are one definition's, the `$decl`'s. Only uses the buffer spells there are written
(`spelt_at`): `$derive`'s members name their block and parameters at columns of the
`$derive` (DERIVE.md), which a reader's references and highlights must not list. Hover and
definition likewise take only an entry the document spells where it is: each use ends with its
name (`note_lc`), which the server compares with the text there (`spelt`). 3.7s for `intern` in `stage1/lower.mpl`, 274 of
them. **Document highlight** is the same child's answer without the URIs: the definition,
where it is in the document, marked as written (kind 3), and every other use as text (1), since
a use does not say whether it reads or writes. **Workspace symbols** are one child for the
whole workspace, `--wsym <buffer> <path> <out> <query> <n> [<label> <file>]… [roots…]`: every
`.mpl` file under the root (the `find` rename uses) and every open document, which is written
to a file of its own in `$XDG_RUNTIME_DIR` (or `/tmp`) for it, since the editor's text is not
the disk's — the one child that reads documents from files. It parses each and
answers the names `--symbols` would list whose name holds the query's characters in order,
case aside, each with its block as its container, at most 500, its columns already in UTF-16
units, so the server reads no file. A query over this repository's 347 files takes 0.3s.
**Symbols** (`--symbols`) only parse: a `$decl` or `$prop` at the top level, with its
kind from what it is bound to — a function, a module, a template, a block, a prop, a value —
and a block's members as its children. Both ranges are the name's, since the AST keeps where
a form starts and not where it ends.

**Rename** asks an `--uses <buffer> <path> <out> <name> <file> <line> <col> [roots…]` child of
each file: every place the file writes the name, classed by what `C.infer_uses` says is
there — a use of the definition at `<file>:<line>:<col>`, a field of a value, another
definition's, or nothing at all. The files asked are the definition's, the document, and, for
a file's top-level name, each `.mpl` under the workspace's root (`find`, run by
`P.capture`, hidden directories left out) that holds the name and an import ending in the definition's base name — the open
document's text where there is one, the disk's elsewhere. It answers a `WorkspaceEdit`, or an
error saying why not:

- the name is the root block's, or a field of a value, so it has no definition to follow;
- a file writes the name where the checker resolves nothing — a name it reports unknown, a
  projection off something other than a name — or, for a definition that is not a top-level
  name, as a field of a value: either might be this definition, and missing one would break
  the program without a word. A name written alone with no definition is the root block's
  only when the root binds it; otherwise it is unresolved too, since every other binder marks
  its definition;
- the definition's file, renamed and checked again, binds anything but exactly the renamed
  places to it, writes the new name somewhere unresolved, or has more errors — which is what
  catches the new name capturing a use of another binding or being captured, and §4.1's one
  binding per block.

A `$template`'s body is typed only where it is specialised (SPEC §10.7), so for the index
each template the file writes is typed once more after the file (`dry_tmpls` in
`stage1/infer.mpl`), each generic at its bound or a marker hovers show by its name (`T`), its
diagnostics dropped: a library's templates, which the library itself never specialises, resolve
like any other code — hover, definition, completion, a bound's members after `.`, references
and rename — and a generic is a definition to rename. A body specialised in the file is
recorded first, so a hover there shows the argument types.

What it does not follow: a module reached through a value other than its `$import`'s name
(`$decl ir IR`, then `ir.f`), which the checker sees as a field of a value; and an importer
that is not under the workspace's root. A rename of `std/seq`'s `array_seq` from its use in
`seq_test.mpl` takes 4.7s, most of it the two files' checks.
