# Incremental lowering: a cache of what an unchanged module lowered to

Status: design. Steps 1, 2 and 3a are done (step 2: PERF.md, 2026-11-17, −3.4% on an edited build). Measurements are from 2026-11-17, on the committed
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
  because both import `compiler`. `module_value.mpl` has two. A cached output must either
  fix the decision per module (never empty a member's record, at the cost in size this file
  records for `drop_records`) or put the decision in its key.

What loading adds, per table, for the server's modules (from `lcheck`'s output): types,
lifted functions, modules (the file, its specialisations, its block literals), `opaqs`,
`fdefs` (one per function: §3.4's definition contexts), `mranks`, `specs`, `tmpls`, and in
some modules `wraps`, `ctors`, `recvs`/`recvfns`, `effs`, `ldefs`, `fnmemo`, `aprov`,
`newptrs`. Every one of these is a table a hit has to rebuild or show it does not need. The
check covers what a record holds. It does not yet show that a record holds everything read
from outside: that needs the reads themselves counted (`find_mdone_m`, `find_ctor`,
`find_fdef`, the memo) by whether they cross a module, which is 3b.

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
