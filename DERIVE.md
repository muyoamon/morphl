# Derived members: design note

How a block gets `eq`, `lt` and `show` without writing them: SPEC §11's open item, "Structural
`eq` and `show` derived for a block … generating them — at build time (§9), since there is no
in-language reflection — is open". Status: **accepted**, the decisions taken as
recommended; **all four steps are in** (`std/fmt`'s `value`; the keyword in both tables; the
expansion in `parser.mpl`; the tests and SPEC §4.10a).

## Why

A type takes part in `std/core`'s equality and order, and in `std/fmt`'s writing, through
members: `eq` and `lt` taking another value of the type (`eq_proto`, `ord_proto`) and `show`
writing itself into a text (`show_proto`). Every type that wants them writes them out by
hand, field by field, and keeps them in step with its fields: a field added and forgotten in
`eq` is a silent bug, since nothing checks that `eq` reads every field.

The members are mechanical: a field-by-field conjunction, a lexicographic comparison, a
field-by-field write. What makes them hard to provide today is that morphl has no way to
range over a block's fields: §9 keeps reflection out of the language, and a template cannot
iterate a block's layout.

## Where the members come from

Three places could produce them. Only the last works without new costs elsewhere.

**A pass on the typed program (§9.2, BUILD.md B8): too late.** A pass is handed the tree
`check` produced. By then the checker has typed `$call p.eq (q)` against `p`'s type and
judged `p` against `eq_proto`'s bound, so a member a pass adds is one nothing could have
called. A pass can rewrite what exists, not supply what the source needed in order to check.

**A pass on the syntax, named by the build: possible, and costly.** An AST-to-AST pass run
before `check` could insert the members. Three things stand against it:

- `compiler.parse` parses the entry file alone; inference parses each module when it
  reaches its `$import`, and lowering again. The pass would need a hook in module loading in
  both passes, which today has none.
- §9's interface cache, B7's emitted-text cache and the lowering records are keyed by a
  module's text (and its closure's). A module whose syntax a pass changes would need the
  pass set in every one of those keys, or a cache would serve a module as it was before the
  pass: a silent miscompile, which is the class of bug `test-ecache` exists for.
- The language server does not run a build's passes, so in an editor every derived member
  would be an unknown field: a red underline on every `p.eq (q)`.

**In the compiler, triggered by the block: proposed.** A keyword inside a block asks for the
members, and the **parser** expands it into ordinary `$prop` items before anything else sees
the tree. Everything goes through `Pa.parse`: inference, lowering, every module loaded, the
language server's children, and the caches, which are keyed by text the expansion is a
function of. So no other part of the compiler changes. It is a language feature, not a
build feature, and SPEC §11's "at build time" is the part of the item this note proposes to
drop: the expansion needs no reflection because it is syntactic.

## The form

```
$decl point {
  $decl x 0
  $decl y 0
  $derive (eq, lt, show)
}
```

`$derive` takes one operand, a name or a group of names, from `eq`, `lt` and `show`. It is a
block item, like `$decl` and `$prop`. The parser replaces it with one `$prop` per name, so
the block above is exactly the block with those props written by hand, and `point` conforms
to `ord_proto point` and to `show_proto`.

A top-level block like `point` has one value, though. A type with many values is made by a
function, which names its block before returning it, as `std/seq`'s `array_seq` does:

```
$decl mk $func ($decl a 0, $decl b 0) {
  $decl w {
    $decl x a
    $decl y b
    $derive (eq, show)
  }
  $decl ret w
}.ret
```

It is allowed only in a block that something names: the initializer of a `$decl` or a
`$prop` (`point`, `w`). The members must take "another value of the type", and a type is the
type of an expression (§2), so the expansion writes the parameter's default as that name,
`$decl other w`. §5.7 lets a parameter default, a type-only position, name the declaration
in progress, which is how `std/core`'s own example writes `pt`. Both shapes were checked by
hand: `mk` with `eq` written out as the expansion would write it compiles, and `p.eq` and
`C.equal (p, q)` answer as they should. Anywhere else (a block a function returns unnamed, a
template body, a constructor's `$new` block) is a parse error, "nothing names this block".
Constructors are the natural next case. Their name is their block's receiver (§4.10), and a
parameter defaulted to it is storage, so they need their own rule.

## The expansion

The fields are the block's `$decl` items, in order. `$prop`s are left out, because they are
part of the type (§4.10): two values of one type have the same props, so props cannot make
them differ. A `$fwd` is counted at its completing `$decl`.

The expansion knows only the fields' names, never their types, which it cannot know at
parse time. The overloads already choose by type at compile time, so the expansion calls
them:

- **`eq`**: each field compared with `std/core`'s `equal`, in field order, as nested `$if`s so
  the first difference stops the comparison. `equal` takes §8's `eq` for a primitive and the
  field's own `eq` member for a block (§4.8). No fields is `true`.

  ```
  $prop eq $func ($decl other point)
    $if ($call ($import "std/core").equal (point.x, other.x))
        ($call ($import "std/core").equal (point.y, other.y)) false
  ```

- **`lt`**: lexicographic in field order through `less`. A field less than `other`'s
  answers `true`, greater answers `false`, and equal goes on to the next field. No fields is
  `false`.
- **`show`**: `{x = 1, y = 2}`, through `std/fmt`'s `value`, an overload of the writers:
  `int`, `float`, `bool`, `quoted` for a `Str` (so a field's text reads unambiguously), and
  the `show` template for anything with a `show` member. A nested derived block writes
  itself the same way.

The modules are named with `$import` written in place, which is an expression (§4.14). So
a block using `$derive` needs no `$import` line of its own, and nothing the file binds can
capture the names. The cost is that the roots must reach `std/`, as they do for any program
using `std`. Each generated comparison carries its **field's** span, so a field the overload
has no candidate for is reported at that field, as `equal` would report it written by hand.

## What a field can be

- **A value of a primitive type, or a block with the member**: compared, ordered and written
  by the overload. A field whose block derives its own members is compared that way in turn.
- **Storage** (`$decl n $mut $new 0`): by what it holds, since §5.4 reads a reference as its
  pointee wherever a value is expected, and the call arguments here are such positions.
  Identity is not what "structural" means.
- **A union** (an option, a tagged sum): `equal` has no candidate for a union, so it is an
  error at that field. Deriving the members of a union, a `$match` on both sides by member, is
  the natural follow-up and is out of scope here.
- **A function or a trait object**: an error, since there is no meaningful equality, and
  `show` has nothing to write.
- **A generic field** in a template's body: impossible under the rule above, since a template
  body is not a named block. When it becomes possible, the overload is resolved per instance
  (§4.9).

## Shadowing

A member named `eq` or `lt` shadows §8's intrinsic for the whole block (std/core says so, and
says to alias it first). Written by hand, the author sees it; derived, the shadow is
invisible, and a member computing `$call eq (n, 0)` would silently call the derived `eq`
instead. The expansion is syntactic and can see it, so the parser **refuses** a `$derive` of
`eq` or `lt` in a block that also calls that name unqualified, and says to alias it first,
for example `$decl ieq eq` outside the block.

## What changes

| part | change |
|---|---|
| SPEC | `$derive` in §2.2's arity table and a section of its own beside §4.10; §11's item replaced by the union and constructor follow-ups |
| `stage1/parser.mpl` | the keyword (arity 1) and the expansion, at block parsing |
| stage 0 | the keyword in its table, refused when evaluated, as `$extern` is (BOOTSTRAP §1.2) |
| `std/fmt` | `value`, the writers' overload `show` needs, with `quoted` for `Str` (in) |
| the language server | nothing: hover on `p.eq` gives the derived member's type (definition does not answer a member reached through a value, derived or not) |

A keyword is two ordinary regenerations (CLAUDE.md): the support lands with nothing using it,
then the tests that use it. Nothing in `stage1/` will use `$derive`, so stage 0 never runs one.

## Tests

- `parser_test`: the expansion's shape for each name, no fields, a `$fwd` field, the
  refusals (an unnamed block, an unknown name, `lt` without `eq`, the shadowing case).
- A fixture, compiled-only, answering through every member: primitives, a nested derived
  block, a storage field, `C.max_ord` and `std/seq`'s `sort` over derived `lt`, `F.render` of a
  nested block.
- `test-reject` cases: a union field, a function field, the shadowing refusal.
- `test-lsp`'s session: hover on a derived member.

## Plan

1. `std/fmt`'s writers' overload, `value`, with its tests. **Done** (`fmt_test`'s `c36`,
   `c37`).
2. The keyword in stage 0's and stage 1's tables, no expansion yet; regenerate. **Done**
   (`parser_test`'s `t53`, `t54`; stage 0 refuses it).
3. The expansion and the refusals in `parser.mpl`, with `parser_test`; regenerate. **Done**
   (`t55`–`t64`). The regeneration needed the compiler's walks over program-sized lists made
   tail calls first: the new members pushed self-compilation past an 8 MB stack.
4. The fixture and the `test-reject` cases; SPEC, STDLIB.md and CLAUDE.md. **Done**: the
   compiled test is `tests/std/derive_test.mpl` (11 checks), since a fixture cannot reach `std/`;
   `derive_bad.mpl` and `derive_shadow.mpl` are the `test-reject` cases; SPEC §4.10a. The test
   found that generated sites shared spans, which are identities (an overload's choice is kept by
   call site): a member now sits in its own column of `$derive`, a field's call for it in its own
   column of the field's `$decl`.

## Decisions

| | question | recommended |
|---|---|---|
| D1 | where the members come from | the **parser** expands a keyword, not a §9.2 pass |
| D2 | the spelling | a keyword, `$derive (eq, lt, show)`, not a recognised prop, which would stay in the block's type unless the parser removed it |
| D3 | which blocks | a block named by a `$decl` or `$prop`; constructors next |
| D4 | storage fields | compared and written by what they hold |
| D5 | union and function fields | an error at the field; unions derived by `$match` later |
| D6 | the hidden shadow of `eq`/`lt` | refused when the block calls the name unqualified |
| D7 | `show`'s format | `{x = 1, name = "ada"}`, a `Str` quoted, a nested block by its own `show` |
| D8 | `lt` without `eq` | refused: `ord_proto` needs both, so `lt` alone conforms to nothing |
| D9 | `hash` for `std/hashmap` | the same expansion over a mix of the fields' hashes (since made: `$derive (eq, hash)`, below) |

## Addendum: `hash`

`$derive (hash)` makes `$prop hash $func () Int`, the key `std/hashmap`'s map hashes by
(`ages.new ($func ($decl k pt) $call k.hash (), …)`). Each field's hash comes from
`std/hashmap`'s `hash`, an overload as `equal` is — `int_hash`, `str_hash`, `bool_hash`, and
any `hash` member through `hash_proto` — and they are folded in field order by `hash_mix`
(SplitMix64's finaliser over `h · 31 + x`), from 0 for a block and from the member's index for
a union, so members holding equal fields hash apart. A `Float` field has no candidate: `eq`
calls `0.0` and `-0.0` equal and NaN unequal to itself, which no hash of the bits agrees
with. **`hash` needs `eq` beside it**, as `lt` does: a hash must agree with the equality the
map uses, and only a derived `eq` is known to compare what the hash mixes. Its member sits
six columns into the `$derive`, its calls five and six into each field's `$decl`, and a
union's trait prototype ten into the `$derive`.

## Addendum: unions

Status: **accepted**, both steps in. SPEC §11's first follow-up: `eq`, `lt` and `show` for a union, as a
`$match` on both sides by member.

### Where a union's members are

A union has no props of its own; it gets members through `$impl` (STDLIB.md P15, SPEC
§4.12), which makes a `with` laid out as the union and narrowed as it:

```
$decl shape $union ({ $prop tag "circle"  $decl r 0 }, { $prop tag "rect"  $decl w 0  $decl h 0 })
$decl mk $func ($decl s shape) {
  $decl u $impl s ($traitsof {}) {
    $derive (eq, lt, show)
  }
  $decl ret u
}.ret
```

The expansion is syntactic, and the `$impl`'s base is a value — here a parameter. So the
parser **resolves it through the file's syntax**: a name to its binder in scope (a
parameter, an earlier `$decl` of the enclosing blocks, or a top-level `$decl`), and the
binder to its expression — a parameter's default or a `$decl`'s initializer — following
names until it reaches a `$union`. That union's members are what the members match on. A
base the parser cannot follow to a `$union` written in the file — an imported one, as
`std/result`'s, or one reached through a call — is refused, and says the union must be
written in this file. Making that type-directed would mean synthesising members in the
checker and lowering them to agree, which is what this note avoided for blocks.

Checked by hand first (`eq` and `show` written as the expansion would write them): `C.equal`
and `F.render` take the result. **`other` is the `$impl`'s own type**, `$decl other u`, as a
derived block's is the block's: in a default — a type-only position (§5.7) — the receiver's
name is the whole type, the union with these members. It was first the bare union, the base's
name, because a trait whose member took `u` left it a placeholder the `$impl` did not tie
(`… but the trait wants [v3641] -> …`); SPEC §4.12 ties it now (U7, `impl_fbound.mpl`).

### The members

The expansion needs two things of each member: a pattern to `$match` on, which any name or
block literal is (a type-only position, §5.7), and its fields' names, which only syntax can
give. So a member is:

- a **block literal** — its props are its pattern, its `$decl`s its fields, as a derived
  block's;
- a **name the file's syntax follows to one**, by the base's resolution (U1) — the name is
  the pattern, the literal's `$decl`s the fields: `$union (circle, { … })` beside
  `$decl circle { $prop tag "circle"  $decl r 0 }`;
- or the root's **`none`** or **`err`**, props-only and so without fields, where the file does
  not bind the name itself.

Anything else — an imported name (`C.ok`), a call, a `$specialize`, a name rebound in the
file — is refused: its fields cannot be seen, and comparing it as if it had none would answer
`true` for two values that differ. (A member with an `eq` of its own could be compared
through it instead; that needs the narrowed member to call its own `eq` rather than the
union's, and is left out.)

- **`eq`**: `$match u` by member, and in each arm `$match other`: the same member compares
  its fields as a block's `eq` does; any other member is `false` (a catch-all arm, left out
  when the union has one member, where it would be unreachable).
- **`lt`**: members in the order they are written, then fields. In member `i`'s arm, a
  member before it is `false`, member `i` compares fields lexicographically as a block's
  `lt` does, and a member after it is `true` (a catch-all, left out for the last member).
- **`show`**: a member's `tag` and then its fields, `rect {w = 2, h = 3}`, or the tag alone
  with no fields, `none`. A member without a `Str` tag is refused for `show`.
- **The trait**: written `$traitsof {}`, the expansion adds each derived member's prototype
  to it (`$prop eq $func ($decl other s) $union (true, false)`, `show` taking
  `std/fmt`'s `text`), since `$impl` refuses a member its trait does not name. A trait
  written any other way is the author's, and must name them.

Shadowing (D6), `lt` without `eq` (D8), a member the block has already, and the spans (each
site its own column, as for blocks) are as for a block.

### Decisions

| | question | recommended |
|---|---|---|
| U1 | where the members come from | the `$impl`'s base, followed through the file's syntax to a `$union`; refused otherwise |
| U2 | which members | block literals, names the file follows to one, and the root's `none` and `err`; anything else refused |
| U3 | `other`'s type | the `$impl`'s own type, defaulted to the receiver's name (first the bare union, until U7) |
| U4 | `lt` across members | written order, then fields |
| U5 | `show`'s format | `tag {x = 1}`, `tag` alone with no fields; a member without a `Str` tag refused |
| U6 | the trait | `$traitsof {}` filled in by the expansion; any other trait left as written |
| U7 | F-bounded traits in `$impl` | a separate fix, not needed here (since made: SPEC §4.12, `impl_fbound.mpl`) |

### Plan

1. The resolution and the three members in `parser.mpl`, with `parser_test`'s shapes and
   refusals; regenerate. **Done** (`t65`–`t70`): a pass over the finished tree (`ud_items`),
   run only for a file with a `$derive` token the block expansion left, carries the binders in
   scope by syntax and rewrites each `$decl`/`$prop` whose `$impl` override derives.
2. `tests/std/derive_test.mpl`'s union cases (a union with `none`, `C.equal`, `C.less`, `Q.sort`,
   `F.render`), a `test-reject` case for an imported union, SPEC §4.10a and §11. **Done**
   (`c12`–`c15`; `derive_union.mpl`).
