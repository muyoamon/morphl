# Incremental lowering: a cache of what an unchanged module lowered to

Status: design. Steps 1, 2, 3a and 3b are done, the record holds what 3b found, emitted text is cached per module (3c, first piece), a record reads back into the tables it describes (3c, second piece), a program lowered with every module read from its record emits the same (3c, third piece), and `mplc build` reads an unchanged module from its record (3c, fourth piece: an edited server build 2.85s → 1.35s, PERF.md 2026-11-20) (step 2: PERF.md, 2026-11-17, −3.4% on an edited build). Measurements are from 2026-11-17, on the committed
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
through one cache, and `tests/std/core_test` failed to link: `std/test`'s output, cached from a test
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
reads of a module — only that what it holds survives the trip. The third piece is that check.

#### 3c, third piece: a program lowered from its records (done)

`test-lcheck` lowers the program a second time with every load read from its record
(`L.lc_replay`) and emits it, taking each module's own outputs from the first emit as the
emitted-text cache would; `main.c` and `mpl_req.c` must come out byte for byte the same
("lowered again from records with 0 errors", and no `ROUNDTRIP` line). They do for the
language server, every std test, `mplc.mpl`, `lcheck.mpl` and every fixture that imports
something and lowers clean. Dropping the replay of `M` or `S` requests, or the `Y` facts, makes
it fail.

**What a load asks of code not its own.** A function goes to `mpl_req` when it is made while
another file is loading (`placed`). Instrumented, every such function in the server comes from
a request the loading file's own code made, outside any other request: a member of a
specialisation's module lowered on first projection (`M`: 478 of P.list's, std/list's,
std/map's), a specialisation of a function template (`S`: `std_core.map_opt`), a short call's
wrapper (`W`) or a deferred prop read (`P`). So a record now carries its load's requests in
order (`E` lines in a section of its own, `lstate.rqlog`, rolled back with §5.5's snapshots
since a request a discarded pass made was not made), its nested loads (`E L`), every
specialisation it made, its own templates' too (`E S`, the template by key and the argument
types; it is made again through §4.9's application, each generic a `tyhole`), and the
counters its own code drew from (`K`). Replaying them in order makes the same requested code
under the same names.

**A block literal's members are lowered with the block** (`lower_block`, outside a
specialisation): one projected from another module was that module's request, and a
replay could not ask again — the block's environment is a function's scope. That also takes
code out of `mpl_req` and puts it in the file it is written in: +0.3% of the server's C, the
compiler's own 8.20 → 8.40 MB. Inside a specialisation it does not terminate — a template
can specialise itself without end, and only lowering on demand keeps that finite — so a
replay lowers again, for real, the members its own specialisations had lowered
(`lc_relower`); their code is in the load's cached output.

**What the records lacked, found by comparing.** A function's captures (`v` lines: a
closure over a stub names a capture struct), a file's own short-call wrappers (`w` lines with
the wrapper's `F`: otherwise the next short call builds a second copy into `mpl_req`), a
constructor shim's own record (`C`), and two of emit's §6a facts, which emit decides over
bodies a stub does not have: which functions report a pending call and the callee types of
indirect tail calls. Those are a section of their own (`facts`, `Y`/`G` lines), which a
driver adds once the program is emitted; `IR.program` carries them as `xreps`/`xsigs`, the
seeds of `reporter_ids` and `tail_sigs`.

**And emit was not a function of each output's own content.** Five orders followed the type
or function table, which a replay fills in another order, so they depended on the program:
each output's declarations (now by key, each after what it needs — a typedef the types it
names, a struct the ones it holds by value, through an alias to the struct the alias names),
which of a `μ` and its unrolling is the struct and which the alias (by name now), the statics'
definitions beside `main`, the trampoline's argument union, and the shared `nodrop` function,
whose rank was its type's table index (its content hash now).

What was left before a build could use this is the fourth piece, below. `verify` needed nothing:
a stub's body is a unit. Emit needed nothing either, since a stub's module is always one whose
outputs are cached. Re-lowering a
load's own specialisations' members is a cost a hit pays; `K` lines are exercised by no
program here (dropping them changes nothing), since that re-lowering redraws most counters.

#### 3c, fourth piece: `mplc build` lowers through records (done)

`mplc build` lowers through `C.check_rec`. It sets `lstate.lcheck`, so every load lowered writes
its record, and it reads a load from its record wherever the build hands it one. After emit,
`C.emit_rec` adds emit's facts to the records written, and each one is kept beside the module's
emitted text as `obj/<key>.l` (`lr_store`, the same key). A record file holds one load: its own
record, its requests and facts, then the record of each module it made.

**A module is read from its record only when everything it imports is** (`lr_hits`, which
decides each module after its imports). A record names its imports' functions by key, and only
another record's stubs are registered under one. So a module lowered in full under a record that
names it would leave the reference unresolved (`lowering record: nothing holds …`, a check
error). Keys are Merkle hashes, so an unchanged module's imports are unchanged too. In practice
the rule only adds a condition when a record is missing.

**A load read from its record is still entered and left** (`lc_leave`'s `hit`), with no text.
Its interval is then a kid of the load around it, so the modules it made are not taken for that
load's own sub-records.

A record is used only when the module's emitted text is cached too, so stubs are always in
outputs emit is not asked for. Records are named on the target's `.used` record and pruned with
the objects. `tools/ecache_check.sh` (`zig build test-ecache`) now also checks that `main.c` and
`mpl_req.c` are what lowering everything makes of them: the server is built with the unchanged
modules read from records and must link from the same objects as a cold build. The check also
requires that records were read, at least ten modules per build, because its first run passed
with none read.

**A record written in one program has to replay in another**, and `test-lcheck` cannot show
that, because there every load replays in the order it was recorded. Three things were
program-dependent, and each one failed a build:

- **Imports.** A load's `E L` lines are the loads it made. A module that some other load had
  already loaded when the record was written is not among them. So `std/mem`'s record had no
  `E L std/list`, and in `json_test`, where `mem` is the first module to import `list`, the
  replay never loaded `list`. A replay now loads the file's own top-level imports first
  (`lc_imports`).
- **Requests that found what they asked for.** A specialisation, a member of a lazily lowered
  module (a specialisation's or a block literal's), a wrapper or a deferred prop read that
  another load had made first was logged nowhere. In another program the replay then made
  nothing, though the module's cached C calls it. Each is now logged too, once per load
  (`rq_again`).
- **What the requests made.** A record names modules by path and functions by key, and these
  were resolved only among records. A specialisation the replay's requests made had never been
  a record anywhere. Everything the requests make is now registered under its path and key
  (`lc_newmods`, `lc_newfns`).

`ecache_check` covers both cases: every std test is built through one shared cache, and a pair
of programs where `x`'s record holds only requests that hit (`pa`, `pb`). Each has to link from
the same objects as the same builds with every record and every cached output removed first.

**That comparison used to be against the records alone, because of a defect in the
emitted-text cache.** A cached output carries the declarations it names, and two of them
depended on the program that emitted it. `tests/std/io_test` built after the other tests linked a
different `str.o` from `io_test` built alone:

- **Identifiers in comments were scanned.** `str.c`'s `/* write */` (a function's morphl
  name) took `std/io`'s `$extern "write"` declaration in a program whose table held that
  extern's chunk, and nothing in one read from records, which held no such body. The scan now
  skips comments (`cmt_at`).
- **A μ and its unrolling were one struct under the name that sorted first**, chosen among
  the entries the table held. A program lowered from records interned the μ and not its
  unrolling, so the μ's own name was the struct there and a `typedef` elsewhere. Now a μ is
  always a `typedef` of its unrolling's struct, named by the unrolling's content; when no entry
  is the unrolling, the μ declares and defines it under that name (`rec_tag`). That's a
  function of the type alone.

It built and ran the same either way, but it recompiled outputs it did not need to, and it was
the one known way an output's text was not a function of its module's closure.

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
