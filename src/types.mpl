// Stage 1's type language — BOOTSTRAP.md stage 1, step 3 (part one).
//
// This file is the *representation* and the *relations*: what a type is, its
// canonical form, subtyping (§5.1), and the lattice operations of §3.6. The
// inference traversal that computes a type for every expression is the next
// step and lives on top of this.
//
// Types are prop-tagged blocks, like the AST. The rules that shape the design:
//
//   * **Order matters for equality, not for subtyping** (§5.1). A block's
//     `$decl` fields are its layout (§7.2) so their order is part of type
//     identity; props have no layout, so their order is not. Canonical form
//     therefore keeps fields in order and sorts props.
//   * **A prop's value is part of the type** (§4.10) — the only place a value
//     appears in a type, and how tags work. So props carry compile-time
//     constants, compared exactly.
//   * **Recursive types are equirecursive** (§5.5): `μR.B` is interchangeable
//     with `B[R := μR.B]`. Subtyping unrolls and assumes, which is what makes
//     the knot terminate.
//   * **Unions and intersections are sets** (§3.6), so they are normalised at
//     construction — flattened, deduplicated, sorted — which makes the
//     canonical rendering a usable equality.

$decl P $import "prelude"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl array      $primitives.array
// §8's raw memory, for giving a temporary list's cells back (`shty_ins_at`).
$decl box_ptr    $primitives.box_ptr
$decl raw_free   $primitives.raw_free

$decl not P.not

$decl strs $specialize P.list ""

// Integer subtraction, captured *now*.
//
// §2.1 makes an intrinsic an ordinary shadowable name, and `$decl sub` below
// shadows it from its own line onward (§4.1): `$call sub (n, 1)` in any function
// written after it is a subtype check between two Ints, returning a Bool. (Stage
// 0 and lowering once resolved a `$func` body against the finished block, so it
// took the functions written above it too.)
//
// This `$decl` sees only what precedes it, when the block has no `sub` slot yet,
// so it resolves to the root block's intrinsic and keeps it.
$decl isub sub

// ------------------------------------------------------------------ tracing
//
// A failing subtype check is the hardest thing in the checker to reason about:
// the two types render to thousands of characters and the interesting fact is
// which *innermost* goal returned false. So the check is simply re-run with
// tracing on, and only when it has already failed — that keeps the output to
// the one goal tree that matters.
//
// `spaces` needs integer subtraction, which `$decl sub` below shadows for the
// whole file — see `isub`. Declaring these early does *not* protect them.
// §4.2 gives `$new` the type of its operand, so a bare `false` makes storage
// that only `false` fits into. `$union (false, true)` widens the type to Bool
// while keeping `false` as the value — §4.8a: the union *evaluates* to its
// first member, so member order is what picks the initial value.
$decl want_trace $mut $alloc ($union (false, true))
$decl trace_on   $mut $alloc ($union (false, true))
// §5.5's normal form (`canon`) asks whether two spellings are one type, which is equality
// up to unrolling *everywhere* — beneath an invariant reference too, where `sub` otherwise
// asks for the same term, since two spellings of one type can be laid out differently and
// a pointer to one is no pointer to the other. Set only while `canon` compares.
$decl equi_on    $mut $alloc ($union (false, true))
$decl tbudget    $mut $alloc 0
$decl bval       $func ($decl b P.boolean) b

$decl spaces $func ($decl n 0, $decl acc "")
  $if ($call lt (n, 1)) acc ($call spaces ($call isub (n, 1), $call concat (acc, ". ")))

$decl enable_trace $func () $set want_trace true

// ------------------------------------------------------------ string ordering
//
// Needed for canonical form: props and union members are sorted by name and by
// rendering respectively. §8 gives `lt` on Int only, so this is bytewise.

// Written without an enclosing block so the recursion stays in tail position
// (§7.7): a block would cost one stack frame per character, and these compare
// whole rendered types. The price is reading each byte twice.
$decl str_lt_at $func ($decl a "", $decl b "", $decl i 0)
  $if ($call not ($call lt (i, $call len (a)))) ($call lt (i, $call len (b)))
  ($if ($call not ($call lt (i, $call len (b)))) false
  ($if ($call lt ($call byte (a, i), $call byte (b, i))) true
  ($if ($call lt ($call byte (b, i), $call byte (a, i))) false
       ($call str_lt_at (a, b, $call add (i, 1))))))

$decl str_lt $func ($decl a "", $decl b "") $call str_lt_at (a, b, 0)

$decl mem_str $func ($decl xs strs.node, $decl s "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, s)) true ($call mem_str (xs.tail, s)),
  $case xs false
)

// -------------------------------------------------------- compile-time values
//
// What a `$prop` can hold, for the purpose of type identity (§4.10). Functions
// and templates are opaque: they get an identity number from whoever builds the
// type, since two distinct function-valued props are distinct types.

$decl cv_int $func ($decl x 0)    { $prop tag "cint"    $decl v x }
$decl cv_str $func ($decl x "")   { $prop tag "cstr"    $decl v x }
// §3.2: `true` and `false` are distinct types, so a parameter defaulted `true`
// takes only `true`. This one holds either.
$decl cv_bool   $func ($decl x P.boolean) { $prop tag "cbool"   $decl v x }
$decl cv_unit   { $prop tag "cunit" }
$decl cv_opaque $func ($decl i 0)    { $prop tag "copaque" $decl id i }

$decl proto_cv $union (
  $call cv_int (0),
  $call cv_str (""),
  $call cv_bool (true),
  cv_unit,
  $call cv_opaque (0)
)

$decl show_cv $func ($decl c proto_cv) $match c (
  $case {$prop tag "cint"}    $call concat ("i", $call int_to_str (c.v)),
  $case {$prop tag "cstr"}    $call concat ("s\"", $call concat (c.v, "\"")),
  $case {$prop tag "cbool"}   $if c.v "btrue" "bfalse",
  $case {$prop tag "cunit"}   "u",
  $case {$prop tag "copaque"} $call concat ("o", $call int_to_str (c.id)),
  $case c "?"
)

// Compared structurally, not by rendering. This used to be
// `eq_str (show_cv a, show_cv b)`, which built two strings for every answer —
// and `same_props` calls it for every prop of every block comparison, so it
// showed up as 5.6M calls and 11.2M allocations when the whole compiler was
// lowered. Same antipattern as `same`'s old leaf case.
$decl cv_eq $func ($decl a proto_cv, $decl b proto_cv) $match a (
  $case {$prop tag "cint"}
    ($match b ($case {$prop tag "cint"} ($call eq_int (a.v, b.v)), $case b false)),
  $case {$prop tag "cstr"}
    ($match b ($case {$prop tag "cstr"} ($call eq_str (a.v, b.v)), $case b false)),
  $case {$prop tag "cbool"}
    ($match b ($case {$prop tag "cbool"} ($if a.v b.v ($call not (b.v))), $case b false)),
  $case {$prop tag "cunit"}
    ($match b ($case {$prop tag "cunit"} true, $case b false)),
  // §4.10: a function-valued prop is an identity, and the identity is what
  // tells two of them apart.
  $case {$prop tag "copaque"}
    ($match b ($case {$prop tag "copaque"} ($call eq_int (a.id, b.id)), $case b false)),
  $case a false
)

// -------------------------------------------------------------------- types
//
// Leaf types first: the union below needs one of them evaluated.

$decl t_int   { $prop tag "int" }
$decl t_float { $prop tag "float" }
// §3.1's byte, `$primitives.u8`'s type: one byte of storage (§8, TEXT.md T7).
$decl t_u8    { $prop tag "u8" }
$decl t_str   { $prop tag "str" }
$decl t_true  { $prop tag "true" }
$decl t_false { $prop tag "false" }
$decl t_unit  { $prop tag "unit" }

// §3.6: ⊥, the type of `panic`, a subtype of everything.
$decl t_bot   { $prop tag "bottom" }

// §5.5's placeholder `R`: a type not yet solved. Its id comes from a global
// counter and is meaningful only until the knot is tied.
// §9.3's table is scanned with `same` against every entry for every type
// interned — 275,020,404 comparisons over one emit of the compiler, an average
// scan of 229 for 1,199,073 lookups, and 40.3s of a 62.7s run. So every type
// carries a structural hash, and `same` settles the common answer (a mismatch)
// with one integer compare instead of walking two records.
//
// **The hash may depend only on what `same` actually compares, and it is built
// from a deliberate *coarsening* of that.** Including something `same` ignores
// would make two equal types hash differently, intern twice, and hand the
// backend two C structs for one type — so `frame` is excluded (`same`'s `func`
// case does not compare it), a prop contributes its value's *tag* rather than
// its value (`cv_eq` is structural, so equal values share a tag), a field
// contributes its name's *length* (equal names have equal lengths), and a prop's
// `ty` is not used at all (`same_props` does not compare it). Omitting anything
// only costs a fallthrough to the structural comparison; including one thing too
// many is a miscompile.
//
// `mul` panics on overflow (§8), so the mix is modular — and the modulus is as wide
// as that allows, because the hash is also what **names** a C struct. As a filter a
// narrow modulus only costs an occasional fallthrough, but as a name a collision is
// two distinct types sharing one struct name: 30 bits gives a birthday collision
// around 2% over the compiler's 6,348 types, which is far too likely. `hmix` does
// `a * 31 + b` with `a < hmod`, so `hmod` may go up to 2^63/31 ≈ 2.97e17; at 1e17 the
// collision probability is ~1e-10, and a collision that did happen would be two
// conflicting definitions of one struct name, which `cc` rejects rather than
// miscompiles.
$decl hmod 100000000000000003
// **Non-linear, and it has to be.** This used to be `a * 31 + b` alone, which makes a
// type's hash a linear polynomial in its leaves' hashes — so swapping two leaves between
// positions of equal weight cancels exactly. `(Str) -> option Int` and `(Int) -> option
// Str` shared a hash that way (PERF.md, "What recursive interning would save"), in one of
// 320M hash-equal comparisons over a self-emit. Harmless to `same`, which walks on equal
// hashes; not to a struct's C *name*, which is this hash — two distinct blocks colliding
// would be one name for two layouts. The width of `hmod` makes a *random* collision
// negligible; it says nothing about a structured one.
//
// So every combination step is scrambled by a square, which no swap survives. §8 gives the
// bootstrap no bitwise operators and makes `mul` panic on overflow, which rules out the
// usual xor-shift mixers: the value is split at 10⁹ instead, so `lo * lo` stays below 10¹⁸.
// Scrambling at every step, rather than once at the end, is what breaks the cancellation —
// a linear inner sum scrambled afterwards would still collide wherever the sums do.
$decl hsplit 1000000000
$decl hscramble $func ($decl x 0) {
  $decl lo $call mod (x, hsplit)
  $decl hi $call div (x, hsplit)
  $decl ret $call mod ($call add ($call add ($call mul (lo, lo), lo), $call mul (hi, 1000003)),
      hmod)
}.ret

$decl hmix $func ($decl a 0, $decl b 0)
  $call hscramble ($call mod ($call add ($call mul (a, 31), $call mod (b, hmod)), hmod))

// Every byte of a string, because the hash has to be **faithful** and not merely a
// filter. Hashing a name's *length* is enough to settle a comparison — a mismatch
// falls through to the structural walk — but the same hash names the C struct, and
// there a collision is two distinct types sharing one identity. Coarsening by length
// made `{name, ty}` and `{a, bc}` collide, and `cc` reported a redefined struct.
$decl hash_str $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($call lt (i, $call len (s)))
      ($call hash_str (s, $call add (i, 1), $call hmix (acc, $call byte (s, i))))
      acc

// A name's bucket in a lookup table (lowering's environment and member indexes, emit's name
// set): FNV-1a over the bytes, non-negative. Nothing is named from it, so it need only be
// cheap and spread — `hash_str`'s scrambling, there for struct names, was 8% of lowering.
$decl key_go $func ($decl s "", $decl i 0, $decl h 0)
  $if ($call lt (i, $call len (s)))
      ($call key_go (s, $call add (i, 1), $call mul_wrap ($call bxor (h, $call byte (s, i)),
          1099511628211)))
      ($call band (h, 4611686018427387903))
$decl key_hash $func ($decl s "") $call key_go (s, 0, -3750763034362895579)

// `hash_str (a, 0, hash_str (b, 0, tag))`, remembering the last answer: a compile-time
// identity (`infer.mpl`'s `ct_id`, lowering's `ct_hash`) hashes the specialisation context
// and the file's short name at every one, and the context — a rendered memo key — is long
// and the same for every identity in one body. Comparing is far cheaper than hashing again:
// hashing them was 7% of building the language server.
$decl ival_h $func ($decl n 0) n
$decl hc_a $mut $alloc ""
$decl hc_b $mut $alloc ""
$decl hc_t $mut $alloc 0
$decl hc_h $mut $alloc 0
$decl hash_ctx $func ($decl a "", $decl b "", $decl tag 0)
  $if ($and $and $call eq_int (tag, hc_t) $call eq_str (b, hc_b) $call eq_str (a, hc_a))
      ($call ival_h (hc_h)) {
    $decl h   $call hash_str (a, 0, $call hash_str (b, 0, tag))
    $decl w   $do ($set hc_a a) ($do ($set hc_b b) ($do ($set hc_t tag) ($set hc_h h)))
    $decl ret h
  }.ret

$decl t_var $func ($decl i 0) { $prop tag "var" $decl id i  $decl h $call hmix (10, i) }

// A bound recursion variable, as a de Bruijn index: `bnd 0` is the innermost
// enclosing `rec`, `bnd 1` the one outside it. Binders therefore carry no name
// at all, which makes alpha-equivalence *structural identity* — two copies of
// the same recursive type built at two declarations come out equal, and the
// assumption set in `sub` can recognise a goal it has already seen. Naming
// binders by a unique integer, which is what this replaced, cannot do that.
$decl t_bnd $func ($decl k 0) { $prop tag "bnd" $decl idx k  $decl h $call hmix (11, k) }

// The type of types.
//
// The shapes are written out rather than named through the constructors below.
// §5.7 lets a type-only position reference a declaration that is *in progress* —
// which `proto_ty` is, inside its own `$union` — but not one that has not
// started. Naming the constructors here would be the forward reference §4.11
// forbids; it only looked like it worked because a type-only position is never
// evaluated. Field orders must match the constructors exactly, since §5.1 makes
// layout part of the type.
$decl proto_ty $union (
  t_int, t_float, t_u8, t_str, t_true, t_false, t_unit, t_bot,
  $call t_var (0),
  $call t_bnd (0),
 {  // §5.5: every field that reaches a type again goes through storage. A list
   // is boxed as a whole — a cons cell holds its element inline, so its size
   // needs the element's — while a `field`'s own `ty` stays inline, since by
   // then the type it names already has a size.
   $prop tag "block"
   $decl fields $alloc ($specialize P.list { $decl name ""  $decl ty proto_ty }).node
   // `value` is any compile-time value, not just unit: a prop holding a
   // function renders as `copaque`, and writing `cv_unit` here said no block
   // with such a prop was a type at all.
   $decl props $alloc ($specialize P.list {
     $decl name ""  $decl value proto_cv  $decl ty proto_ty
   }).node
   $decl h 0  $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean
   $decl pm P.boolean
 },
  {
    $prop tag "group" $decl items $alloc ($specialize P.list proto_ty).node  $decl h 0
    $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "func"  $decl params $alloc ($specialize P.list proto_ty).node
    $decl result $alloc proto_ty
    // `rmut`: a member that needs its receiver mutable (§4.10). Unlike `frame` it is part
    // of the type's identity, because it changes what can call the function. `esc` is
    // the parameters that escape (§5.3a), sorted — identity too, since it decides what a
    // caller may pass. `marks` is which enclosing parameters a value of this type may be
    // carrying while a body is typed; like `frame`, never identity.
    $decl frame  P.boolean  $decl rmut P.boolean
    $decl esc   $alloc ($specialize P.list 0).node  $decl marks $alloc ($specialize P.list 0).node
    $decl h 0  $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean
    $decl pm P.boolean
  },
 {  // §3.5: storage has a **kind** as well as a qualifier, and the two are
   // orthogonal — `$mut`/`$const` produce views and preserve the kind. Frame is
   // `""` and allocated is `"alloc"`, so a reference built without saying is
   // frame, which is what `$new` makes.
   $prop tag "ref"   $decl qual ""  $decl inner $alloc proto_ty  $decl kind ""  $decl h 0
   $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
 },
  {
    $prop tag "array" $decl elem $alloc proto_ty  $decl h 0  $decl cid -1
    $decl pv P.boolean  $decl pa P.boolean
    // §8: `""` for an array whose elements `at` may write, `"const"` for one it may only
    // read — `args`'s, shared by every call. Last, so a reader of the rest is unchanged.
    $decl qual ""  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "union" $decl members $alloc ($specialize P.list proto_ty).node  $decl h 0
    $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "inter" $decl members $alloc ($specialize P.list proto_ty).node  $decl h 0
    $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "rec"   $decl body $alloc proto_ty  $decl h 0  $decl cid -1
    $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "over"  $decl cands $alloc ($specialize P.list proto_ty).node  $decl h 0
    $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    $prop tag "tmpl"  $decl id 0  $decl h 0  $decl cid -1  $decl pv P.boolean  $decl pa P.boolean
    $decl fb P.boolean  $decl pm P.boolean
  },
  {
    // §6: a trait, the type of a trait object. It binds `Self` the way `rec` binds its
    // variable, so `bnd 0` in a member's type is `Self`; members are sorted by name,
    // since props are unordered and a canonical order makes `same` positional. `frame`
    // is the trait object's kind (§3.5) — set when it refers to frame storage — and
    // is, like a function's, not part of the type's identity (§5.3a). `qual` is the
    // referent's qualifier (§6): "mut" for a trait object made from `$mut` storage, which
    // is what a member needing a mutable receiver (§4.10) is called through; "" otherwise,
    // read-only. Unlike `frame` it is identity, because it changes what may be called.
    $prop tag "trait"
    $decl members $alloc ($specialize P.list { $decl name ""  $decl ty proto_ty }).node
    $decl frame P.boolean  $decl qual ""  $decl h 0  $decl cid -1  $decl pv P.boolean
    $decl pa P.boolean  $decl fb P.boolean  $decl pm P.boolean
  },
  {
    // §4.12: `$impl` over a base that is not a block — its type with props added. Props
    // have no layout (§4.10), so the layout is the base's; a block base takes the props
    // into the block instead, and never reaches here.
    $prop tag "with" $decl base $alloc proto_ty
    $decl props $alloc ($specialize P.list {
      $decl name ""  $decl value proto_cv  $decl ty proto_ty
    }).node
    $decl h 0  $decl cid -1  $decl pv P.boolean  $decl pa P.boolean  $decl fb P.boolean
    $decl pm P.boolean
  }
)

$decl tval $func ($decl t proto_ty) t

$decl field $func ($decl n "", $decl t proto_ty) { $decl name n  $decl ty t }

// The type a compile-time value has. For everything but an opaque value it is
// determined by the value, which is why a prop's *value* alone is enough for
// type identity (§4.10, §5.1).
$decl cv_type $func ($decl c proto_cv) $match c (
  $case {$prop tag "cint"}  t_int,
  $case {$prop tag "cstr"}  t_str,
  $case {$prop tag "cbool"} $if c.v t_true t_false,
  $case {$prop tag "cunit"} t_unit,
  // A function- or template-valued prop: the producer supplies the real type.
  $case c t_bot
)

// A prop carries both its value and its type: §5.1 compares *values* for
// subtyping, while §4.6 projection needs the type. `show` renders only the
// value, since for every non-opaque value the type follows from it.
$decl prop_typed $func ($decl n "", $decl c proto_cv, $decl t proto_ty)
  { $decl name n  $decl value c  $decl ty t }

$decl prop_entry $func ($decl n "", $decl c proto_cv)
  $call prop_typed (n, c, $call cv_type (c))

$decl proto_field $call field ("", proto_ty)
$decl proto_prop  $call prop_entry ("", cv_unit)

$decl tys    $specialize P.list proto_ty
$decl fields $specialize P.list proto_field
$decl props  $specialize P.list proto_prop

// The stored hash, or a per-tag constant for the leaves — which carry nothing, so
// their tag *is* their identity and they need no field.
// Every compound tag is named rather than caught: §4.7 narrows a catch-all to the
// *union* of what is left, and §5.1 can only project a common prefix — `h` sits at
// a different position in each member, so `t.h` on that union does not typecheck.
// Naming each one narrows to a single member, where the field is reachable.
$decl hash_of $func ($decl t proto_ty) $match t (
  $case {$prop tag "int"}    1,
  $case {$prop tag "float"}  2,
  $case {$prop tag "str"}    3,
  $case {$prop tag "true"}   4,
  $case {$prop tag "false"}  5,
  $case {$prop tag "unit"}   6,
  $case {$prop tag "bottom"} 7,
  $case {$prop tag "u8"}     8,
  $case {$prop tag "var"}    t.h,
  $case {$prop tag "bnd"}    t.h,
  $case {$prop tag "block"}  t.h,
  $case {$prop tag "group"}  t.h,
  $case {$prop tag "func"}   t.h,
  $case {$prop tag "ref"}    t.h,
  $case {$prop tag "array"}  t.h,
  $case {$prop tag "union"}  t.h,
  $case {$prop tag "inter"}  t.h,
  $case {$prop tag "rec"}    t.h,
  $case {$prop tag "over"}   t.h,
  $case {$prop tag "tmpl"}   t.h,
  $case {$prop tag "trait"}  t.h,
  $case {$prop tag "with"}   t.h,
  $case t 0
)

// A compile-time value in full. `cv_eq` is structural and compares the payload of
// every kind — the int, the string, the bool, and a `copaque`'s identity — so all of
// it may be hashed, and all of it must be, since §5.1 makes a prop's *value* part of
// the block's type and two blocks differing only in one are distinct types needing
// distinct struct names.
$decl cv_tag_h $func ($decl c proto_cv) $match c (
  $case {$prop tag "cint"}    ($call hmix (1, $call mod (c.v, hmod))),
  $case {$prop tag "cstr"}    ($call hash_str (c.v, 0, 2)),
  $case {$prop tag "cbool"}   ($if c.v 3 4),
  $case {$prop tag "cunit"}   5,
  $case {$prop tag "copaque"} ($call hmix (6, c.id)),
  $case c 7
)

$decl hash_tys $func ($decl xs tys.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"}
    $call hash_tys (xs.tail, $call hmix (acc, $call hash_of ($call tval (xs.head)))),
  $case xs acc
)

// An **intersection** is compared with `same_set`, which is order-insensitive,
// because intersections are deliberately not canonicalised — they carry no
// discriminator, so there is nothing for an order to mean. A positional fold
// would therefore give two *equal* intersections different hashes and split
// them, which is the one way this optimisation could miscompile: one type would
// intern twice and the backend would lay out two C structs for it. So the fold
// for an intersection is commutative. A union needs no such care, since
// `t_union` sorts and `same` compares its members positionally.
$decl hash_tys_comm $func ($decl xs tys.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"}
    $call hash_tys_comm (xs.tail,
        $call mod ($call add (acc, $call hash_of ($call tval (xs.head))), hmod)),
  $case xs acc
)

// A field's name in full — `same_fields` compares names with `eq_str`, so every byte
// of one is something `same` compares and may be hashed.
$decl hash_fields $func ($decl xs fields.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"}
    $call hash_fields (xs.tail,
        $call hmix ($call hash_str (xs.head.name, 0, acc),
                    $call hash_of ($call tval (xs.head.ty)))),
  $case xs acc
)

// A prop's `ty` is deliberately absent: `same_props` compares the name and the
// value and nothing else, so hashing the type would separate two equal types.
$decl hash_props $func ($decl xs props.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"}
    $call hash_props (xs.tail,
        $call hmix ($call hash_str (xs.head.name, 0, acc),
                    $call cv_tag_h (xs.head.value))),
  $case xs acc
)

// Whether *any* placeholder survives in a type. A `$var` that is still here is by
// construction unsolved (§5.5), so such a type is not a layout and nothing at run time
// has it — which is what lets the backend skip it rather than fail on it.
//
// It was a walk of the whole type, and it became the largest cost in the compiler once
// `same` stopped being one (33.7% of a self-emit): lowering asks it of every member type
// it reads (`unsettled`). It is a property of how a type was built, like `h` and `cid`,
// so each constructor records it as `pv` from its children's, and the answer is a field
// read. It mirrors the walk it replaced exactly — a block's *fields* count and its props'
// types do not.
$decl has_var $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "var"}   true,
  $case {$prop tag "block"} t.pv,
  $case {$prop tag "group"} t.pv,
  $case {$prop tag "func"}  t.pv,
  $case {$prop tag "ref"}   t.pv,
  $case {$prop tag "array"} t.pv,
  $case {$prop tag "union"} t.pv,
  $case {$prop tag "inter"} t.pv,
  $case {$prop tag "rec"}   t.pv,
  $case {$prop tag "over"}  t.pv,
  $case {$prop tag "trait"} t.pv,
  $case {$prop tag "with"}  t.pv,
  $case t false
)

$decl has_var_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call has_var ($call tval (xs.head),
      0)) true ($call has_var_tys (xs.tail, 0)),
  $case xs false
)

$decl has_var_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call has_var ($call tval (xs.head.ty),
      0)) true ($call has_var_fields (xs.tail, 0)),
  $case xs false
)

// `pa` is `pv` with the props' types counted too: whether a placeholder occurs *anywhere*
// in the node, which is what a placeholder substitution has to know before it may share a
// subtree unchanged (`remap`). `pv` cannot answer it: `remap` rewrites a prop's `ty` and
// §6's conformance reads it, while `has_var` deliberately leaves it out. Recorded by the
// same constructors, from the same children plus the props.
$decl has_pa $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "var"}   true,
  $case {$prop tag "block"} t.pa,
  $case {$prop tag "group"} t.pa,
  $case {$prop tag "func"}  t.pa,
  $case {$prop tag "ref"}   t.pa,
  $case {$prop tag "array"} t.pa,
  $case {$prop tag "union"} t.pa,
  $case {$prop tag "inter"} t.pa,
  $case {$prop tag "rec"}   t.pa,
  $case {$prop tag "over"}  t.pa,
  $case {$prop tag "trait"} t.pa,
  $case {$prop tag "with"}  t.pa,
  $case t false
)

$decl has_pa_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call has_pa ($call tval (xs.head),
      0)) true ($call has_pa_tys (xs.tail, 0)),
  $case xs false
)

$decl has_pa_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call has_pa ($call tval (xs.head.ty),
      0)) true ($call has_pa_fields (xs.tail, 0)),
  $case xs false
)

// `fb` is §5.3a's frame-boundness (`frame_bound`, below), recorded the same way: asked of
// every call's result and argument (infer.mpl's `note_placed`), it was a walk of each
// type to its references. Unlike the class, it reads a function's and a trait's `frame`.
$decl fb_of $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "block"} t.fb,
  $case {$prop tag "group"} t.fb,
  $case {$prop tag "func"}  t.fb,
  $case {$prop tag "ref"}   t.fb,
  $case {$prop tag "array"} t.fb,
  $case {$prop tag "union"} t.fb,
  $case {$prop tag "inter"} t.fb,
  $case {$prop tag "rec"}   t.fb,
  $case {$prop tag "over"}  t.fb,
  $case {$prop tag "trait"} t.fb,
  $case {$prop tag "with"}  t.fb,
  $case t false
)

$decl fb_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call fb_of ($call tval (xs.head), 0)) true ($call fb_tys (xs.tail, 0)),
  $case xs false
)

$decl fb_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call fb_of ($call tval (xs.head.ty), 0)) true ($call fb_fields (xs.tail, 0)),
  $case xs false
)

// `pm` is whether `marks_of` finds a mark below: a function's own `marks`, or one in what
// `marks_of` walks, recorded the same way. It walked every type it was asked about to the
// end, ~10% of a self-emit and a quarter once the closure held `std/str`'s types (PERF.md,
// 2026-11-29). `marks` is not identity, so this cannot be kept by class as `markable` is.
$decl pm_of $func ($decl t proto_ty) $match t (
  $case {$prop tag "block"} t.pm,
  $case {$prop tag "group"} t.pm,
  $case {$prop tag "func"}  t.pm,
  $case {$prop tag "ref"}   t.pm,
  $case {$prop tag "array"} t.pm,
  $case {$prop tag "union"} t.pm,
  $case {$prop tag "inter"} t.pm,
  $case {$prop tag "rec"}   t.pm,
  $case {$prop tag "over"}  t.pm,
  $case {$prop tag "trait"} t.pm,
  $case {$prop tag "with"}  t.pm,
  $case t false
)

$decl pm_tys $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call pm_of ($call tval (xs.head))) true ($call pm_tys (xs.tail)),
  $case xs false
)

$decl pm_fields $func ($decl xs fields.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call pm_of ($call tval (xs.head.ty))) true ($call pm_fields (xs.tail)),
  $case xs false
)

$decl has_pa_props $func ($decl xs props.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call has_pa ($call tval (xs.head.ty),
      0)) true ($call has_pa_props (xs.tail, 0)),
  $case xs false
)

// ------------------------------------------------------------- identity
//
// INTERNING.md, step 1. Every compound node carries a `cid`: its class under `same`,
// assigned by the constructor from one global, append-only table and never rolled back
// — which is the difference from every cached index this file and lowering have tried,
// all of which named a position in §9.3's table, the table §5.5's rollback rewrites. A
// type value that survives a rollback carries `cid`s that are still exactly right.
// Step 1 only *assigns* them; `same` does not read them yet.
//
// A `cid` is one of four classes by its value mod 4, so the kinds that need no table
// need no field: a compound node's comes from the table (0), a leaf's is fixed (1), a
// `var`'s is its id (2), a `bnd`'s its index (3). -1 is "not interned" — a prototype
// in `proto_ty`, written as a literal, or anything built from one — and a node with a
// -1 child is not interned either, so two unrelated -1s can never make a class.
$decl cid_of $func ($decl t proto_ty) $match t (
  $case {$prop tag "int"}    1,
  $case {$prop tag "float"}  5,
  $case {$prop tag "str"}    9,
  $case {$prop tag "true"}   13,
  $case {$prop tag "false"}  17,
  $case {$prop tag "unit"}   21,
  $case {$prop tag "bottom"} 25,
  $case {$prop tag "u8"}     29,
  $case {$prop tag "var"}    ($call add ($call mul (t.id, 4), 2)),
  $case {$prop tag "bnd"}    ($call add ($call mul (t.idx, 4), 3)),
  $case {$prop tag "block"}  t.cid,
  $case {$prop tag "group"}  t.cid,
  $case {$prop tag "func"}   t.cid,
  $case {$prop tag "ref"}    t.cid,
  $case {$prop tag "array"}  t.cid,
  $case {$prop tag "union"}  t.cid,
  $case {$prop tag "inter"}  t.cid,
  $case {$prop tag "rec"}    t.cid,
  $case {$prop tag "over"}   t.cid,
  $case {$prop tag "tmpl"}   t.cid,
  $case {$prop tag "trait"}  t.cid,
  $case {$prop tag "with"}   t.cid,
  $case t -1
)

// A class's key: what `same_deep` compares for that tag and nothing else. `kids` are the
// children's `cid`s; `names` a block's field names; `pnames` and `pvals` its props' names
// and values — never their `ty`, which `same_props` ignores. A function's `frame` is
// absent for the same reason. INTERNING.md's key table is this, row by row.
$decl cints $specialize P.list 0
$decl cvals $specialize P.list proto_cv
$decl ckey $func ($decl t 0, $decl a "", $decl b "", $decl ks cints.node, $decl ns strs.node,
                  $decl pn strs.node, $decl pv cvals.node, $decl n 0) {
  $decl tag    t  $decl s1 a  $decl s2 b  $decl kids ks  $decl names ns
  $decl pnames pn  $decl pvals pv  $decl num n
}
$decl proto_ckey $call ckey (0, "", "", cints.nil, strs.nil, strs.nil, cvals.nil, 0)
// The key is boxed so that a bucket, a list node held inline in `ctable`'s array, is a word or
// two and not the whole key: 16,381 empty buckets were 1.6 MB.
$decl cent       $func ($decl k proto_ckey, $decl c 0) { $decl key $alloc k  $decl cid c }
$decl proto_cent $call cent (proto_ckey, 0)
$decl cents      $specialize P.list proto_cent

$decl ci_eq $func ($decl xs cints.node, $decl ys cints.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call eq_int (xs.head,
          ys.head)) ($call ci_eq ($call cints.val (xs.tail), $call cints.val (ys.tail))) false,
      $case ys false),
  $case xs ($call cints.is_nil (ys))
)
$decl cs_eq $func ($decl xs strs.node, $decl ys strs.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call eq_str (xs.head,
          ys.head)) ($call cs_eq ($call strs.val (xs.tail), $call strs.val (ys.tail))) false,
      $case ys false),
  $case xs ($call strs.is_nil (ys))
)
$decl cv_list_eq $func ($decl xs cvals.node, $decl ys cvals.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call cv_eq (xs.head,
          ys.head)) ($call cv_list_eq ($call cvals.val (xs.tail), $call cvals.val (ys.tail))) false,
      $case ys false),
  $case xs ($call cvals.is_nil (ys))
)
$decl ckey_eq $func ($decl a proto_ckey, $decl b proto_ckey)
  $if ($or $call not ($call eq_int (a.tag, b.tag))
       $or $call not ($call eq_int (a.num, b.num))
       $or $call not ($call eq_str (a.s1, b.s1))
       $or $call not ($call eq_str (a.s2, b.s2))
       $or $call not ($call ci_eq ($call cints.val (a.kids), $call cints.val (b.kids)))
       $or $call not ($call cs_eq ($call strs.val (a.names), $call strs.val (b.names)))
           $call not ($call cs_eq ($call strs.val (a.pnames), $call strs.val (b.pnames)))) false
      ($call cv_list_eq ($call cvals.val (a.pvals), $call cvals.val (b.pvals)))

// The table: buckets by the key's hash (`cbucket`), 16,381 of them in an array, each a list
// written in place. **It and the other class-keyed tables below are never rolled back** —
// a `cid` is an identity, never reused — so none needs to be persistent, and each was a
// binary trie of depth 14: a lookup was fourteen branches and an addition fourteen blocks.
$decl nbuckets 16381
$decl ct_scan $func ($decl xs cents.node, $decl k proto_ckey) $match xs (
  $case {$prop tag "cons"} $if ($call ckey_eq (xs.head.key,
      k)) xs.head.cid ($call ct_scan ($call cents.val (xs.tail), k)),
  $case xs -1
)
$decl ct_find $func ($decl tr $call array (0, cents.node), $decl b 0, $decl k proto_ckey)
  $call ct_scan ($call cents.val ($call at (tr, b)), k)
$decl ct_put $func ($decl tr $call array (0, cents.node), $decl b 0, $decl e proto_cent)
  $set ($call at (tr, b)) ($call cents.cons (e, $call cents.val ($call at (tr, b))))

// Declared above every constructor on purpose: a module initialises in source order and
// the constructors run during `types`' own initialisation.
$decl ctable $call array (nbuckets, cents.node)
$decl cnext  $mut $alloc 0
$decl cival  $func ($decl x 0) x

// How many classes exist, for measuring (INTERNING.md, step 1).
$decl cid_count $func () $call cival (cnext)

$decl cbucket $func ($decl hv 0) $call mod ($call add ($call mod (hv, 16381), 16381), 16381)

// A key's own hash, and the bucket is chosen by it rather than by the type's `h`. That
// is what makes the key — and only the key — decide a class: bucketing by `h`, which
// also covers everything `same` compares, meant a key with a gap could merge two types
// only when their `h`s collided mod the bucket count, so a broken key almost never
// showed and paranoid mode could not see it. Dropping field names from the key merged
// nothing over a whole self-emit; bucketed by the key, it merges at once.
// Only a bucket is chosen from it, so it is FNV's step (`kmix`, `key_go`) and not `hmix`'s
// scrambling, which is there for struct names: hashing the key was 8% of inference.
$decl kmix $func ($decl a 0, $decl b 0) $call mul_wrap ($call bxor (a, b), 1099511628211)
$decl ci_hash $func ($decl xs cints.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"} $call ci_hash ($call cints.val (xs.tail), $call kmix (acc, xs.head)),
  $case xs acc
)
$decl cs_hash $func ($decl xs strs.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"} $call cs_hash ($call strs.val (xs.tail), $call key_go (xs.head, 0, acc)),
  $case xs acc
)
$decl cv_hash $func ($decl xs cvals.node, $decl acc 0) $match xs (
  $case {$prop tag "cons"} $call cv_hash ($call cvals.val (xs.tail), $call kmix (acc,
      $call cv_tag_h (xs.head))),
  $case xs acc
)
$decl ckey_hash $func ($decl k proto_ckey)
  $call cv_hash ($call cvals.val (k.pvals),
      $call cs_hash ($call strs.val (k.pnames),
          $call cs_hash ($call strs.val (k.names),
              $call ci_hash ($call cints.val (k.kids),
                  $call key_go (k.s2, 0, $call key_go (k.s1, 0, $call kmix (k.tag, k.num)))))))

// A key no class keeps, given back: each constructor builds its lists for the key alone, so
// the cells are the key's (a class hit is most keys). Each list's first cell is the key's
// own, held inline: the key is boxed once, by `cent`, and only when it makes a class.
$decl key_free $func ($decl k proto_ckey) {
  $decl a   $call cints.free ($call cints.val (k.kids))
  $decl b   $call strs.free ($call strs.val (k.names))
  $decl c   $call strs.free ($call strs.val (k.pnames))
  $decl d   $call cvals.free ($call cvals.val (k.pvals))
  $decl ret ()
}.ret
// The class of a key, made if it is new. `ok` false — a child was not interned — gives -1.
// `hv` is unused now; it is kept so each constructor's call stays a one-line change.
$decl cid_for $func ($decl ok P.boolean, $decl hv 0, $decl k proto_ckey)
  $if ($call not (ok)) ($do ($call key_free (k)) -1) {
    $decl b $call cbucket ($call ckey_hash (k))
    $decl f $call ct_find (ctable, b, k)
    $decl ret $if ($call lt (-1, f)) ($do ($call key_free (k)) f) {
      $decl c    $call mul ($call cival (cnext), 4)
      $decl n    $set cnext ($call add ($call cival (cnext), 1))
      $decl a    $call ct_put (ctable, b, $call cent (k, c))
      $decl ret2 c
    }.ret2
  }.ret

$decl kids_of $func ($decl xs tys.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"} $call kids_of ($call tys.val (xs.tail),
      $call cints.cons ($call cid_of ($call tval (xs.head)), acc)),
  $case xs ($call cints.rev_free (acc, cints.nil))
)
$decl kids_ok $func ($decl xs cints.node) $match xs (
  $case {$prop tag "cons"} $if ($call lt (xs.head,
      0)) false ($call kids_ok ($call cints.val (xs.tail))),
  $case xs true
)
$decl fkids_of $func ($decl xs fields.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"} $call fkids_of ($call fields.val (xs.tail),
      $call cints.cons ($call cid_of ($call tval (xs.head.ty)), acc)),
  $case xs ($call cints.rev_free (acc, cints.nil))
)
$decl fnames_of $func ($decl xs fields.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} $call fnames_of ($call fields.val (xs.tail),
      $call strs.cons (xs.head.name, acc)),
  $case xs ($call strs.rev_free (acc, strs.nil))
)
$decl pnames_of $func ($decl xs props.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} $call pnames_of ($call props.val (xs.tail),
      $call strs.cons (xs.head.name, acc)),
  $case xs ($call strs.rev_free (acc, strs.nil))
)
$decl pvals_of $func ($decl xs props.node, $decl acc cvals.node) $match xs (
  $case {$prop tag "cons"} $call pvals_of ($call props.val (xs.tail),
      $call cvals.cons (xs.head.value, acc)),
  $case xs ($call cvals.rev_free (acc, cvals.nil))
)
// An intersection is a set (`same_set`), so its key is its members' `cid`s sorted.
$decl ci_insert $func ($decl x 0, $decl xs cints.node) $match xs (
  $case {$prop tag "cons"} $if ($call lt (x, xs.head)) ($call cints.cons (x, xs))
      ($call cints.cons (xs.head, $call ci_insert (x, $call cints.val (xs.tail)))),
  $case xs ($call cints.cons (x, cints.nil))
)
$decl ci_sort $func ($decl xs cints.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"} $call ci_sort ($call cints.val (xs.tail), $call ci_insert (xs.head, acc)),
  $case xs acc
)

$decl kid1 $func ($decl t proto_ty) $call cints.cons ($call cid_of (t), cints.nil)

$decl ci_mem $func ($decl xs cints.node, $decl x 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head, x)) true ($call ci_mem ($call cints.val (xs.tail), x)),
  $case xs false
)

$decl ci_subset $func ($decl xs cints.node, $decl ys cints.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call ci_mem (ys, xs.head)) ($call ci_subset ($call cints.val (xs.tail), ys)) false,
  $case xs true
)

// One node per class (hash-consing). A constructor whose class exists hands back the node it
// was first built as, when the parts `same` ignores agree too — every child the very node the
// stored one has (`id_eq`), and a function's `frame` and `marks` — and allocates nothing: 86%
// of a self-emit's type constructions rebuilt a class, and 99.9% of those exactly (PERF.md,
// 2026-12-03). A node is never written or freed after it is built, which is what lets two
// owners share it. `hn_arr` is indexed by class number; ⊥ is a class with no node kept — a
// kind not shared, or one whose first node was not stored.
$decl hn_arr  $mut $alloc $call array (0, proto_ty)
$decl hn_n    $mut $alloc 0
$decl hn_a    $func ($decl a $call array (0, proto_ty)) a
$decl hn_ty   $func ($decl t proto_ty) t
$decl hn_get  $func ($decl c 0)
  $if ($and $call lt (-1, c) $call lt ($call div (c, 4), $call cival (hn_n)))
      ($call hn_ty ($call at ($call hn_a (hn_arr), $call div (c, 4)))) t_bot
$decl hn_fill $func ($decl a $call array (0, proto_ty), $decl b $call array (0, proto_ty),
                     $decl i 0, $decl n 0, $decl m 0)
  $if ($call lt (i, m))
      ($do ($set ($call at (b, i)) ($if ($call lt (i, n)) ($call hn_ty ($call at (a, i))) t_bot))
           ($call hn_fill (a, b, $call add (i, 1), n, m)))
      ()
// A new class's first node, kept. The array grows by doubling, the gaps ⊥.
$decl hn_put  $func ($decl c 0, $decl t proto_ty) {
  $decl i   $call div (c, 4)
  $decl n   $call cival (hn_n)
  $decl ret $if ($or $call lt (c, 0) $call lt (i, n)) () {
    $decl a    $call hn_a (hn_arr)
    $decl g    $if ($call lt (i, $call alen (a))) ($call hn_fill (a, a, n, n, i)) {
      $decl b    $call array ($call add ($call mul (i, 2), 1024), proto_ty)
      $decl cp   $call hn_fill (a, b, 0, n, i)
      $decl f    $call raw_free ($call P.array_ptr (a))
      $decl w    $set hn_arr b
      $decl ret3 ()
    }.ret3
    $decl w    $set ($call at ($call hn_a (hn_arr), i)) t
    $decl k    $set hn_n ($call add (i, 1))
    $decl ret2 ()
  }.ret2
}.ret
// Whether two types are the very same node: a compound one by its first box, a leaf (whose
// class is all there is to it) by its class.
$decl nd_box $func ($decl t proto_ty) $match t (
  $case {$prop tag "block"} $call box_ptr (t.fields),
  $case {$prop tag "union"} $call box_ptr (t.members),
  $case {$prop tag "inter"} $call box_ptr (t.members),
  $case {$prop tag "group"} $call box_ptr (t.items),
  $case {$prop tag "func"}  $call box_ptr (t.params),
  $case {$prop tag "ref"}   $call box_ptr (t.inner),
  $case {$prop tag "array"} $call box_ptr (t.elem),
  $case {$prop tag "rec"}   $call box_ptr (t.body),
  $case {$prop tag "trait"} $call box_ptr (t.members),
  $case {$prop tag "over"}  $call box_ptr (t.cands),
  $case {$prop tag "with"}  $call box_ptr (t.base),
  $case t 0
)
$decl id_eq $func ($decl a proto_ty, $decl b proto_ty) {
  $decl x   $call nd_box (a)
  $decl y   $call nd_box (b)
  $decl ret $if ($and $call eq_int (x, 0) $call eq_int (y, 0))
                ($call eq_int ($call cid_of (a), $call cid_of (b))) ($call eq_int (x, y))
}.ret
$decl tys_id $func ($decl xs tys.node, $decl ys tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call id_eq ($call tval (xs.head), $call tval (ys.head)))
          ($call tys_id ($call tys.val (xs.tail), $call tys.val (ys.tail))) false,
      $case ys false),
  $case xs ($call tys.is_nil (ys))
)
$decl flds_id $func ($decl xs fields.node, $decl ys fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call id_eq ($call tval (xs.head.ty), $call tval (ys.head.ty)))
          ($call flds_id ($call fields.val (xs.tail), $call fields.val (ys.tail))) false,
      $case ys false),
  $case xs ($call fields.is_nil (ys))
)
$decl prps_id $func ($decl xs props.node, $decl ys props.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} $if ($call id_eq ($call tval (xs.head.ty), $call tval (ys.head.ty)))
          ($call prps_id ($call props.val (xs.tail), $call props.val (ys.tail))) false,
      $case ys false),
  $case xs ($call props.is_nil (ys))
)
$decl bool_eq $func ($decl a P.boolean, $decl b P.boolean) $if a b ($call not (b))

// Raw constructors. `raw_union`/`raw_inter` are not for general use — build
// unions with `t_union`, which normalises.
$decl block_new $func ($decl fs fields.node, $decl ps props.node, $decl hv 0, $decl c 0) {
  $decl pvv $if ($call has_var_fields (fs, 0)) true false
  $decl pav $if ($call has_pa_fields (fs, 0)) true ($call has_pa_props (ps, 0))
  $decl fbv $if ($call fb_fields (fs, 0)) true false
  $decl n  {
    $prop tag "block" $decl fields $alloc fs  $decl props $alloc ps  $decl h hv  $decl cid c
    $decl pv pvv  $decl pa pav  $decl fb fbv  $decl pm $if ($call pm_fields (fs)) true false
  }
  $decl kp  $call hn_put (c, n)
  $decl ret n
}.ret
// `of`/`op`: the caller built `fs`/`ps` for this call alone, so a construction answering a
// stored node, which keeps neither, gives their cells back.
$decl raw_block_o $func ($decl fs fields.node, $decl ps props.node, $decl of P.boolean,
                         $decl op P.boolean) {
  $decl hv $call hmix ($call hmix (13, $call hash_fields (fs, 0)), $call hash_props (ps, 0))
  $decl ks $call fkids_of (fs, cints.nil)
  $decl c  $call cid_for ($call kids_ok (ks), hv,
               $call ckey (1, "", "", ks, $call fnames_of (fs, strs.nil), $call pnames_of (ps,
                   strs.nil),
                           $call pvals_of (ps, cvals.nil), 0))
  $decl got $call hn_get (c)
  $decl ret $match got (
    $case {$prop tag "block"}
      $if ($and $call flds_id ($call fields.val (got.fields), fs)
                $call prps_id ($call props.val (got.props), ps))
          ($do ($if of ($call fields.free (fs)) fields.nil)
               ($do ($if op ($call props.free (ps)) props.nil) got))
          ($call block_new (fs, ps, hv, c)),
    $case got ($call block_new (fs, ps, hv, c))
  )
}.ret
$decl raw_block $func ($decl fs fields.node, $decl ps props.node)
  $call raw_block_o (fs, ps, false, false)

$decl union_new $func ($decl ms tys.node, $decl hv 0, $decl c 0) {
  $decl pvv $if ($call has_var_tys (ms, 0)) true false
  $decl pav $if ($call has_pa_tys (ms, 0)) true false
  $decl fbv $if ($call fb_tys (ms, 0)) true false
  $decl n   {
    $prop tag "union" $decl members $alloc ms  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl fb fbv  $decl pm $if ($call pm_tys (ms)) true false
  }
  $decl kp  $call hn_put (c, n)
  $decl ret n
}.ret
$decl raw_union_o $func ($decl ms tys.node, $decl own P.boolean) {
  $decl hv  $call hmix (18, $call hash_tys (ms, 0))
  $decl ks  $call kids_of (ms, cints.nil)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (6, "", "", ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl got $call hn_get (c)
  $decl ret $match got (
    $case {$prop tag "union"}
      $if ($call tys_id ($call tys.val (got.members), ms))
          ($do ($if own ($call tys.free (ms)) tys.nil) got) ($call union_new (ms, hv, c)),
    $case got ($call union_new (ms, hv, c))
  )
}.ret
$decl raw_union $func ($decl ms tys.node) $call raw_union_o (ms, false)
$decl raw_inter $func ($decl ms tys.node) {
  $decl hv $call hmix (19, $call hash_tys_comm (ms, 0))
  $decl ks $call kids_of (ms, cints.nil)
  $decl c  $call cid_for ($call kids_ok (ks), hv,
               $call ckey (7, "", "", $call ci_sort (ks, cints.nil), strs.nil, strs.nil, cvals.nil,
                   0))
  $decl pvv $if ($call has_var_tys (ms, 0)) true false
  $decl pav $if ($call has_pa_tys (ms, 0)) true false
  $decl fbv $if ($call fb_tys (ms, 0)) true false
  $decl n   {
    $prop tag "inter" $decl members $alloc ms  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl fb fbv  $decl pm $if ($call pm_tys (ms)) true false
  }
  $decl ret n
}.ret

$decl t_group $func ($decl xs tys.node) {
  $decl hv $call hmix (14, $call hash_tys (xs, 0))
  $decl ks $call kids_of (xs, cints.nil)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (2, "", "", ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl pvv $if ($call has_var_tys (xs, 0)) true false
  $decl pav $if ($call has_pa_tys (xs, 0)) true false
  $decl fbv $if ($call fb_tys (xs, 0)) true false
  $decl n   {
    $prop tag "group" $decl items $alloc xs  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl fb fbv  $decl pm $if ($call pm_tys (xs)) true false
  }
  $decl ret n
}.ret
// `frame` is §5.3a's closure clause. §7.3 keeps a closure's captures out of its
// *type* — that is what makes every function value two words — so a `$func`
// literal that captured a frame reference has to record that it did somewhere,
// and this is it. It is not about the parameters or the result: those are
// frame-bound or not on their own.
$decl ci_str $func ($decl xs cints.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call ci_str ($call cints.val (xs.tail),
        $call concat (acc, $call concat ($if ($call eq_str (acc, "")) "" ",",
            $call int_to_str (xs.head)))),
  $case xs acc
)

// `esc` holds escapes as a parameter's index and borrows as 64 plus it (`infer.mpl`'s
// `with_brw`); this renders one half, the borrows with the 64 taken off.
// `band` 0 is the escapes, 1 the borrows (64 + i), 2 the parameters freed (128 + i, DEFER.md),
// 3 `nonroot` (1000) and 4 `ctor` (2000): the function constructs into its caller (§5.3a).
$decl ci_str_half $func ($decl xs cints.node, $decl band 0, $decl acc "") $match xs (
  $case {$prop tag "cons"} {
    $decl b    $if ($call lt (1999, xs.head)) 4 ($if ($call lt (999, xs.head)) 3
                   ($if ($call lt (127, xs.head)) 2 ($if ($call lt (63, xs.head)) 1 0)))
    $decl keep $call eq_int (b, band)
    $decl ret  $call ci_str_half ($call cints.val (xs.tail), band,
        $if keep ($call concat (acc, $call concat ($if ($call eq_str (acc, "")) "" ",",
                      $call int_to_str ($if ($call lt (2, b)) 0
                          ($call isub (xs.head, $call mul (b, 64)))))))
                 acc)
  }.ret,
  $case xs acc
)

$decl func_new $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean,
    $decl rm P.boolean, $decl es cints.node, $decl mk cints.node, $decl hv 0, $decl c 0) {
  $decl pvv $if ($or $call has_var_tys (ps, 0) $call has_var (r, 0)) true false
  $decl pav $if ($or $call has_pa_tys (ps, 0) $call has_pa (r, 0)) true false
  $decl n  {
    $prop tag "func" $decl params $alloc ps  $decl result $alloc r  $decl frame fr  $decl rmut rm
    $decl esc $alloc es  $decl marks $alloc mk  $decl h hv  $decl cid c  $decl pv pvv
    $decl pa pav  $decl fb $if fr true false
    $decl pm $if ($call cints.is_nil (mk)) ($call pm_of (r)) true
  }
  $decl kp  $call hn_put (c, n)
  $decl ret n
}.ret
// `own`: `ps` was built for this call alone (as `raw_block_o`'s flags).
$decl t_func_o $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean,
    $decl rm P.boolean, $decl es cints.node, $decl mk cints.node, $decl own P.boolean) {
  $decl hv0 $call hmix ($call hmix (15, $call hash_tys (ps, 0)), $call hash_of (r))
  // `rmut` and `esc` join the hash and the key only when set, so every function type
  // that existed before them keeps its hash, its class and its struct name.
  $decl hv1 $if rm ($call hmix (hv0, 7)) hv0
  $decl ess $call ci_str (es, "")
  $decl hv  $if ($call eq_str (ess, "")) hv1 ($call hash_str (ess, 0, $call hmix (hv1, 9)))
  // The result first, then the parameters; `frame` and `marks` are not in the key (see
  // `ckey`), `rmut` is its first string and `esc` its second.
  $decl ks  $call cints.cons ($call cid_of (r), $call kids_of (ps, cints.nil))
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (3, $if rm "m" "", ess, ks, strs.nil,
      strs.nil, cvals.nil, 0))
  $decl got $call hn_get (c)
  $decl ret $match got (
    $case {$prop tag "func"}
      $if ($and $call tys_id ($call tys.val (got.params), ps)
           $and $call id_eq ($call tval (got.result), r)
           $and $call bool_eq (got.frame, fr)
                $call ci_eq ($call cints.val (got.marks), mk))
          ($do ($if own ($call tys.free (ps)) tys.nil) got)
          ($call func_new (ps, r, fr, rm, es, mk, hv, c)),
    $case got ($call func_new (ps, r, fr, rm, es, mk, hv, c))
  )
}.ret
$decl t_func_x $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean,
    $decl rm P.boolean, $decl es cints.node, $decl mk cints.node)
  $call t_func_o (ps, r, fr, rm, es, mk, false)

$decl t_func_rm $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean,
    $decl rm P.boolean)
  $call t_func_x (ps, r, fr, rm, cints.nil, cints.nil)

$decl t_func_fr $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean)
  $call t_func_rm (ps, r, fr, false)

$decl t_func  $func ($decl ps tys.node, $decl r proto_ty) $call t_func_fr (ps, r, false)
// `t_func` of a parameter list built for this call alone (`t_func_o`'s `own`).
$decl t_func_own $func ($decl ps tys.node, $decl r proto_ty)
  $call t_func_o (ps, r, false, false, cints.nil, cints.nil, true)

// The same function type, marked as needing a mutable receiver (§4.10).
$decl with_rmut $func ($decl t proto_ty) $match t (
  $case {$prop tag "func"}
    $call t_func_x ($call tys.val (t.params), $call tval (t.result), t.frame, true,
        $call cints.val (t.esc), $call cints.val (t.marks)),
  $case t t
)

// §4.2a's kind. Named rather than spelled out at each site, so the one string
// that means "allocated" lives in one place.
$decl k_alloc  "alloc"
$decl is_alloc $func ($decl k "") $call eq_str (k, k_alloc)

// §5.3: `qual` is "" for `&T`, "mut" for `&mut T`, "const" for `&const T`.
// Two constructors rather than one with a default, because a *short* call is
// not the same thing as a defaulted one: inference accepts it (§3.4 fixes the
// parameter's type, not its presence) but lowering emits exactly the arguments
// written and `verify` rejects the mismatch. So the common case keeps its
// arity and the kinded case gets a name.
$decl ref_new $func ($decl q "", $decl t proto_ty, $decl k "", $decl hv 0, $decl c 0) {
  $decl pvv $if ($call has_var (t, 0)) true false
  $decl pav $if ($call has_pa (t, 0)) true false
  // Storage holds no place (§5.3a's A0), so the walk stops at a reference: frame storage
  // is one, allocated storage cannot lead to one.
  $decl fbv $if ($call is_alloc (k)) false true
  $decl n  {
    $prop tag "ref" $decl qual q  $decl inner $alloc t  $decl kind k  $decl h hv  $decl cid c
    $decl pv pvv  $decl pa pav  $decl fb fbv  $decl pm $if ($call pm_of (t)) true false
  }
  $decl kp  $call hn_put (c, n)
  $decl ret n
}.ret
$decl t_ref_k $func ($decl q "", $decl t proto_ty, $decl k "") {
  $decl hv $call hmix ($call hash_str (k, 0, $call hash_str (q, 0, 16)), $call hash_of (t))
  $decl ks $call kid1 (t)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (4, q, k, ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl got $call hn_get (c)
  $decl ret $match got (
    $case {$prop tag "ref"}
      $if ($call id_eq ($call tval (got.inner), t)) got ($call ref_new (q, t, k, hv, c)),
    $case got ($call ref_new (q, t, k, hv, c))
  )
}.ret

$decl t_ref   $func ($decl q "", $decl t proto_ty) $call t_ref_k (q, t, "")

$decl t_array_q $func ($decl e proto_ty, $decl q "") {
  // A mutable array hashes and keys as it always did, so no name moved.
  $decl hv $if ($call eq_str (q, "")) ($call hmix (17, $call hash_of (e)))
               ($call hmix ($call hash_str (q, 0, 17), $call hash_of (e)))
  $decl ks $call kid1 (e)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (5, q, "", ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl pvv $if ($call has_var (e, 0)) true false
  $decl pav $if ($call has_pa (e, 0)) true false
  $decl n   {
    $prop tag "array" $decl elem $alloc e  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl qual q  $decl fb $if ($call fb_of (e, 0)) true false
    $decl pm $if ($call pm_of (e)) true false
  }
  $decl ret n
}.ret
$decl t_array $func ($decl e proto_ty) $call t_array_q (e, "")
$decl rec_new $func ($decl b proto_ty, $decl hv 0, $decl c 0) {
  $decl pvv $if ($call has_var (b, 0)) true false
  $decl pav $if ($call has_pa (b, 0)) true false
  $decl n   {
    $prop tag "rec" $decl body $alloc b  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl fb $if ($call fb_of (b, 0)) true false  $decl pm $if ($call pm_of (b)) true false
  }
  $decl kp  $call hn_put (c, n)
  $decl ret n
}.ret
$decl t_rec   $func ($decl b proto_ty) {
  $decl hv $call hmix (20, $call hash_of (b))
  $decl ks $call kid1 (b)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (8, "", "", ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl got $call hn_get (c)
  $decl ret $match got (
    $case {$prop tag "rec"}
      $if ($call id_eq ($call tval (got.body), b)) got ($call rec_new (b, hv, c)),
    $case got ($call rec_new (b, hv, c))
  )
}.ret
// §6. Members are sorted by name: props are unordered (§4.10), and one canonical order
// is what lets `same`, the key and the hash all be positional. Key tag 11: the member
// names and their types — never `frame`, which `same` ignores, exactly as for `func`.
// §6's members by name, for `t_trait_fr`. Insertion sort: a trait has a handful of
// members, and `str_lt` is the order `show` already uses.
$decl insert_field $func ($decl f proto_field, $decl xs fields.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call str_lt (xs.head.name, f.name))
        ($call fields.cons (xs.head, $call insert_field (f, $call fields.val (xs.tail))))
        ($call fields.cons (f, xs)),
  $case xs ($call fields.cons (f, fields.nil))
)

$decl sort_fields_go $func ($decl xs fields.node, $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call sort_fields_go ($call fields.val (xs.tail), $call insert_field (xs.head, acc)),
  $case xs acc
)

$decl sort_fields $func ($decl xs fields.node) $call sort_fields_go (xs, fields.nil)

// The qualifier is keyed and hashed only when set, so a read-only trait keeps the class
// and hash it always had.
$decl t_trait_q $func ($decl ms fields.node, $decl fr P.boolean, $decl q "") {
  $decl sm  $call sort_fields (ms)
  $decl hv0 $call hmix (23, $call hash_fields (sm, 0))
  $decl hv  $if ($call eq_str (q, "")) hv0 ($call hash_str (q, 0, hv0))
  $decl ks  $call fkids_of (sm, cints.nil)
  $decl c   $call cid_for ($call kids_ok (ks), hv,
                $call ckey (11, q, "", ks, $call fnames_of (sm, strs.nil), strs.nil, cvals.nil, 0))
  $decl pvv $if ($call has_var_fields (sm, 0)) true false
  $decl pav $if ($call has_pa_fields (sm, 0)) true false
  $decl n   {
    $prop tag "trait" $decl members $alloc sm  $decl frame fr  $decl qual q  $decl h hv
    $decl cid c  $decl pv pvv  $decl pa pav  $decl fb $if fr true false
    $decl pm $if ($call pm_fields (sm)) true false
  }
  $decl ret n
}.ret
$decl t_trait_fr $func ($decl ms fields.node, $decl fr P.boolean) $call t_trait_q (ms, fr, "")
$decl t_trait    $func ($decl ms fields.node) $call t_trait_fr (ms, false)

$decl t_over  $func ($decl cs tys.node) {
  $decl hv $call hmix (21, $call hash_tys (cs, 0))
  $decl ks $call kids_of (cs, cints.nil)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (9, "", "", ks, strs.nil, strs.nil,
      cvals.nil, 0))
  $decl pvv $if ($call has_var_tys (cs, 0)) true false
  $decl pav $if ($call has_pa_tys (cs, 0)) true false
  $decl n   {
    $prop tag "over" $decl cands $alloc cs  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pav
    $decl fb $if ($call fb_tys (cs, 0)) true false  $decl pm $if ($call pm_tys (cs)) true false
  }
  $decl ret n
}.ret

// A template (§4.9). Its body is *not* type-checked at declaration, so there is
// nothing structural to record here: the type is an identity, and whoever built
// it keeps the body and the environment it was written in. Two templates are
// the same type when they are the same template.
$decl t_tmpl  $func ($decl i 0) {
  $decl hv  $call hmix (12, i)
  $decl c   $call cid_for (true, hv, $call ckey (10, "", "", cints.nil, strs.nil, strs.nil,
      cvals.nil, i))
  $decl pvv $if (false) true false
  $decl n   {
    $prop tag "tmpl" $decl id i  $decl h hv  $decl cid c  $decl pv pvv  $decl pa pvv
    $decl fb pvv  $decl pm pvv
  }
  $decl ret n
}.ret

// Props have no layout (§4.10), so their order is not part of the type.
// Sorting them at construction is what makes the rendering below canonical.
// The sort inserts into a list kept *descending* and turns it round once at the end
// (`rev_free`, which gives its cells back): props nearly always arrive in order already — a
// type's own, rebuilt — and an ascending list made each of those inserts walk to its end and
// copy every cell (RECLAIM.md). A later equal name still lands after the earlier.
$decl props_insert $func ($decl p proto_prop, $decl xs props.node) $match xs (
  $case {$prop tag "cons"} $if ($call str_lt (p.name, xs.head.name))
      ($call props.cons (xs.head, $call props_insert (p, xs.tail)))
      ($call props.cons (p, xs)),
  $case xs ($call props.cons (p, props.nil))
)

$decl props_sort $func ($decl xs props.node, $decl acc props.node) $match xs (
  $case {$prop tag "cons"} $call props_sort (xs.tail, $call props_insert (xs.head, acc)),
  $case xs $call props.rev_free (acc, props.nil)
)

// The sorted props are this call's own (`props_sort` conses them afresh).
$decl t_block $func ($decl fs fields.node, $decl ps props.node)
  $call raw_block_o (fs, $call props_sort (ps, props.nil), false, true)

// Key tag 12: the base and the props' names and values, as for a block's props — never a
// prop's `ty`, which `same_props` ignores.
$decl t_with $func ($decl b proto_ty, $decl ps props.node) {
  $decl sp  $call props_sort (ps, props.nil)
  $decl hv  $call hmix ($call hmix (25, $call hash_of (b)), $call hash_props (sp, 0))
  $decl ks  $call kid1 (b)
  $decl c   $call cid_for ($call kids_ok (ks), hv, $call ckey (12, "", "", ks, strs.nil,
                $call pnames_of (sp, strs.nil), $call pvals_of (sp, cvals.nil), 0))
  $decl pvv $if ($call has_var (b, 0)) true false
  $decl pav $if ($call has_pa (b, 0)) true ($call has_pa_props (sp, 0))
  $decl n   {
    $prop tag "with" $decl base $alloc b  $decl props $alloc sp  $decl h hv  $decl cid c
    $decl pv pvv  $decl pa pav  $decl fb $if ($call fb_of (b, 0)) true false
    $decl pm $if ($call pm_of (b)) true false
  }
  $decl ret n
}.ret

// --------------------------------------------------------- canonical form
//
// A string that determines the type. Used for equality, for deduplicating
// union members, and as the key of the assumption set that makes recursive
// subtyping terminate.

$fwd show

// A rendering is built as chunks, newest first, and joined once (`chunks_text`). It was a
// left fold of `concat` at every level, which copied each child's text again at every level
// above it: a type's rendering cost its length times its depth, and a self-emit allocated
// 107 MB to make the 1.7 MB of union sort keys it keeps (PERF.md, "Rendering a type").
// The join is the prelude's, one `concat_all` (STRINGS.md).
$decl chunks_text $func ($decl cs strs.node) $call P.join_chunks (cs)

$fwd show_to

$decl show_tys_to $func ($decl xs tys.node, $decl acc strs.node, $decl first P.boolean)
    $match xs (
  $case {$prop tag "cons"}
    $call show_tys_to (xs.tail,
        $call show_to (xs.head, $if first acc ($call strs.cons (",", acc))), false),
  $case xs acc
)

// Union and intersection members are a set, so the rendering sorts them — each
// member rendered once, then the strings ordered. That keeps `show` canonical
// (it is used as a cache key) without making construction pay for it.
// Descending, as `props_insert` is and for its reason: a union's members are kept in this
// very order (`t_union`), so each insert is one cell at the front; `strs_up` turns it round.
$decl strs_insert $func ($decl x "", $decl xs strs.node) $match xs (
  $case {$prop tag "cons"} $if ($call str_lt (x, xs.head))
      ($call strs.cons (xs.head, $call strs_insert (x, xs.tail)))
      ($call strs.cons (x, xs)),
  $case xs ($call strs.cons (x, strs.nil))
)
$decl strs_up $func ($decl xs strs.node) $call strs.rev_free (xs, strs.nil)

// A member's rendering is its class's (`sort_key`): every member of a union passed through
// it when the union was built, so a nested union's members come back from the cache rather
// than being rendered again at each level.
$fwd sort_key
$decl show_sorted_add $func ($decl xs tys.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call show_sorted_add (xs.tail, $call strs_insert ($call sort_key (xs.head), acc)),
  $case xs $call strs_up (acc)
)

$decl join_strs $func ($decl xs strs.node, $decl acc "", $decl first P.boolean) $match xs (
  $case {$prop tag "cons"}
    $call join_strs (xs.tail, $call concat (acc, $call concat ($if first "" ",", xs.head)), false),
  $case xs acc
)

$decl push_strs $func ($decl xs strs.node, $decl acc strs.node, $decl first P.boolean)
    $match xs (
  $case {$prop tag "cons"}
    $call push_strs (xs.tail, $call strs.cons (xs.head, $if first acc ($call strs.cons (",", acc))),
        false),
  $case xs acc
)

// The sorted keys are the cache's (`sort_key`); the cells holding them are given back.
$decl show_set_to $func ($decl xs tys.node, $decl acc strs.node) {
  $decl ks  $call show_sorted_add (xs, strs.nil)
  $decl ret $call push_strs (ks, acc, true)
  $decl fr  $call strs.free (ks)
}.ret

$decl show_fields_to $func ($decl xs fields.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} $call show_fields_to (xs.tail,
      $call strs.cons (",", $call show_to (xs.head.ty,
          $call strs.cons (":", $call strs.cons (xs.head.name, acc))))),
  $case xs acc
)

$decl show_props $func ($decl xs props.node, $decl acc "") $match xs (
  $case {$prop tag "cons"} $call show_props (xs.tail,
      $call concat (acc, $call concat (xs.head.name,
      $call concat ("=", $call concat ($call show_cv (xs.head.value), ","))))),
  $case xs acc
)

$decl show_props_to $func ($decl xs props.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} $call show_props_to (xs.tail,
      $call strs.cons (",", $call strs.cons ($call show_cv (xs.head.value),
          $call strs.cons ("=", $call strs.cons (xs.head.name, acc))))),
  $case xs acc
)

// §3.5: "written `&T` for frame and `&^T` for allocated *in diagnostics only*".
$decl show_qual $func ($decl q "", $decl k "") {
  $decl amp $if ($call is_alloc (k)) "&^" "&"
  $decl ret $if ($call eq_str (q, "")) amp
              ($call concat (amp, $if ($call eq_str (q, "mut")) "mut " "const "))
}.ret

// A function's prefix, each part only when it is there.
$decl wrap_to $func ($decl s "", $decl o "", $decl acc strs.node)
  $if ($call eq_str (s, "")) acc ($call strs.cons (")", $call strs.cons (s,
      $call strs.cons (o, acc))))

$decl show_to $func ($decl t proto_ty, $decl acc strs.node) $match t (
  $case {$prop tag "int"}    $call strs.cons ("Int", acc),
  $case {$prop tag "float"}  $call strs.cons ("Float", acc),
  $case {$prop tag "str"}    $call strs.cons ("Str", acc),
  $case {$prop tag "true"}   $call strs.cons ("true", acc),
  $case {$prop tag "false"}  $call strs.cons ("false", acc),
  $case {$prop tag "unit"}   $call strs.cons ("()", acc),
  $case {$prop tag "bottom"} $call strs.cons ("!", acc),
  $case {$prop tag "u8"}     $call strs.cons ("u8", acc),
  $case {$prop tag "var"}    $call strs.cons ($call concat ("v", $call int_to_str (t.id)), acc),
  $case {$prop tag "block"}
    $call strs.cons ("}", $call show_props_to (t.props,
        $call show_fields_to (t.fields, $call strs.cons ("{", acc)))),
  $case {$prop tag "group"}
    $call strs.cons (")", $call show_tys_to (t.items, $call strs.cons ("(", acc), true)),
  $case {$prop tag "func"} {
    $decl es  $call ci_str_half ($call cints.val (t.esc), 0, "")
    $decl bs  $call ci_str_half ($call cints.val (t.esc), 1, "")
    $decl fs  $call ci_str_half ($call cints.val (t.esc), 2, "")
    $decl ns  $call ci_str_half ($call cints.val (t.esc), 3, "")
    $decl cs  $call ci_str_half ($call cints.val (t.esc), 4, "")
    $decl a1  $if t.rmut ($call strs.cons ("mut", acc)) acc
    $decl a2  $call wrap_to (fs, "free(", $call wrap_to (bs, "brw(", $call wrap_to (es, "esc(", a1)))
    $decl a3  $if ($call eq_str (ns, "")) a2 ($call strs.cons ("nonroot", a2))
    $decl a4  $if ($call eq_str (cs, "")) a3 ($call strs.cons ("ctor", a3))
    $decl ret $call show_to (t.result, $call strs.cons ("]->",
                  $call show_tys_to (t.params, $call strs.cons ("[", a4), true)))
  }.ret,
  $case {$prop tag "ref"}
    $call show_to (t.inner, $call strs.cons ($call show_qual (t.qual, t.kind), acc)),
  $case {$prop tag "array"}
    $call show_to (t.elem, $call strs.cons ($if ($call eq_str (t.qual, "")) "[]" "[]const ", acc)),
  $case {$prop tag "union"}
    $call strs.cons (">", $call show_set_to (t.members, $call strs.cons ("<", acc))),
  $case {$prop tag "inter"}
    $call strs.cons ("^", $call show_set_to (t.members, $call strs.cons ("^", acc))),
  $case {$prop tag "bnd"}    $call strs.cons ($call concat ("b", $call int_to_str (t.idx)), acc),
  $case {$prop tag "rec"}    $call show_to (t.body, $call strs.cons ("mu.", acc)),
  $case {$prop tag "trait"}
    $call strs.cons ("}", $call show_fields_to (t.members, $call strs.cons ("trait{",
        $if ($call eq_str (t.qual, "")) acc ($call strs.cons ("mut ", acc))))),
  $case {$prop tag "with"}
    $call strs.cons ("}", $call show_props_to (t.props,
        $call strs.cons ("+{", $call show_to (t.base, acc)))),
  $case {$prop tag "over"}
    $call strs.cons (">", $call show_tys_to (t.cands, $call strs.cons ("O<", acc), true)),
  $case {$prop tag "tmpl"}   $call strs.cons ($call concat ("Tmpl", $call int_to_str (t.id)), acc),
  $case t $call strs.cons ("?", acc)
)

$decl show $func ($decl t proto_ty) $call chunks_text ($call show_to (t, strs.nil))


// ------------------------------------------- the rendering a specialisation is keyed by
//
// Both passes key a specialisation by its argument types rendered (§4.9's memo key, and
// every identity minted in its body), so the two renderings must agree — and on one shape
// they did not. Inference closes a block over §5.5's placeholder when the placeholder
// occurs only in a prop's *type* (`close_rec`: `$traitsof` needs the μ to find `Self`),
// while lowering, which keeps a prop's identity and not its type, has nothing to close. A
// prop's type is outside a block's identity (§5.1) and `show` does not print it, so the
// two differ by nothing but the `mu.`: a list wrapper rendered `mu.{cells:…}` in one and
// `{cells:…}` in the other, and every overload choice recorded inside its instances was
// missed. `show_key` is `show` with such a μ — one whose binder is nowhere it prints —
// rendered as its body, each bound variable's index less the binders skipped inside it.
$fwd shown_bnd
$decl shown_bnd_tys $func ($decl xs tys.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call shown_bnd (xs.head, k)) true ($call shown_bnd_tys (xs.tail, k)),
  $case xs false
)
$decl shown_bnd_fields $func ($decl xs fields.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call shown_bnd (xs.head.ty, k)) true ($call shown_bnd_fields (xs.tail, k)),
  $case xs false
)
// Whether bound variable `k` appears where `show` prints.
$decl shown_bnd $func ($decl t proto_ty, $decl k 0) $match t (
  $case {$prop tag "bnd"}   $call eq_int (t.idx, k),
  $case {$prop tag "block"} $call shown_bnd_fields (t.fields, k),
  $case {$prop tag "group"} $call shown_bnd_tys (t.items, k),
  $case {$prop tag "func"}
    $if ($call shown_bnd_tys (t.params, k)) true ($call shown_bnd (t.result, k)),
  $case {$prop tag "ref"}   $call shown_bnd (t.inner, k),
  $case {$prop tag "array"} $call shown_bnd (t.elem, k),
  $case {$prop tag "union"} $call shown_bnd_tys (t.members, k),
  $case {$prop tag "inter"} $call shown_bnd_tys (t.members, k),
  $case {$prop tag "rec"}   $call shown_bnd (t.body, $call add (k, 1)),
  $case {$prop tag "trait"} $call shown_bnd_fields (t.members, k),
  $case {$prop tag "with"}  $call shown_bnd (t.base, k),
  $case {$prop tag "over"}  $call shown_bnd_tys (t.cands, k),
  $case t false
)

// `vs` says, innermost first, which enclosing binders were skipped (1) or kept (0).
$decl skipped_in $func ($decl vs cints.node, $decl n 0, $decl acc 0)
  $if ($call eq_int (n, 0)) acc ($match vs (
    $case {$prop tag "cons"}
      $call skipped_in ($call cints.val (vs.tail), $call isub (n, 1), $call add (acc, vs.head)),
    $case vs acc))

$fwd kshow
// A child rendered with no binder skipped renders as `show_key` would, so it comes from
// the same cache.
$fwd show_key
$decl kshow_v $func ($decl t proto_ty, $decl vs cints.node)
  $if ($call cints.is_nil (vs)) ($call show_key (t)) ($call kshow (t, vs))
$decl kshow_tys $func ($decl xs tys.node, $decl vs cints.node, $decl acc "",
                       $decl first P.boolean) $match xs (
    $case {$prop tag "cons"} $call kshow_tys (xs.tail, vs,
        $call concat (acc, $call concat ($if first "" ",", $call kshow_v (xs.head, vs))), false),
    $case xs acc
  )
$decl kshow_sorted $func ($decl xs tys.node, $decl vs cints.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call kshow_sorted (xs.tail, vs, $call strs_insert ($call kshow_v (xs.head, vs), acc)),
  $case xs $call strs_up (acc)
)
$decl kshow_fields $func ($decl xs fields.node, $decl vs cints.node, $decl acc "") $match xs (
  $case {$prop tag "cons"} $call kshow_fields (xs.tail, vs,
      $call concat (acc, $call concat (xs.head.name,
      $call concat (":", $call concat ($call kshow_v (xs.head.ty, vs), ","))))),
  $case xs acc
)
$decl kshow $func ($decl t proto_ty, $decl vs cints.node) $match t (
  $case {$prop tag "block"}  $call concat ("{", $call concat ($call kshow_fields (t.fields, vs, ""),
                                 $call concat ($call show_props (t.props, ""), "}"))),
  $case {$prop tag "group"}
    $call concat ("(", $call concat ($call kshow_tys (t.items, vs, "", true), ")")),
  $case {$prop tag "func"} {
    $decl es  $call ci_str_half ($call cints.val (t.esc), 0, "")
    $decl bs  $call ci_str_half ($call cints.val (t.esc), 1, "")
    $decl fs  $call ci_str_half ($call cints.val (t.esc), 2, "")
    $decl ns  $call ci_str_half ($call cints.val (t.esc), 3, "")
    $decl cs  $call ci_str_half ($call cints.val (t.esc), 4, "")
    $decl ret $call concat ($if t.rmut "mut" "",
        $call concat ($if ($call eq_str (es, "")) "" ($call concat ("esc(", $call concat (es, ")"))),
        $call concat ($if ($call eq_str (bs, "")) "" ($call concat ("brw(", $call concat (bs, ")"))),
        $call concat ($if ($call eq_str (fs, "")) "" ($call concat ("free(", $call concat (fs, ")"))),
        $call concat ($if ($call eq_str (ns, "")) "" "nonroot",
        $call concat ($if ($call eq_str (cs, "")) "" "ctor",
        $call concat ("[", $call concat ($call kshow_tys (t.params, vs, "", true),
        $call concat ("]->", $call kshow_v (t.result, vs))))))))))
  }.ret,
  $case {$prop tag "ref"}
    $call concat ($call show_qual (t.qual, t.kind), $call kshow_v (t.inner, vs)),
  $case {$prop tag "array"}
    $call concat ($if ($call eq_str (t.qual, "")) "[]" "[]const ", $call kshow_v (t.elem, vs)),
  $case {$prop tag "union"}
    $call concat ("<", $call concat ($call join_strs ($call kshow_sorted (t.members, vs, strs.nil),
        "", true), ">")),
  $case {$prop tag "inter"}
    $call concat ("^", $call concat ($call join_strs ($call kshow_sorted (t.members, vs, strs.nil),
        "", true), "^")),
  $case {$prop tag "bnd"}
    $call concat ("b", $call int_to_str ($call isub (t.idx, $call skipped_in (vs, t.idx, 0)))),
  $case {$prop tag "rec"}
    $if ($call shown_bnd (t.body, 0))
        ($call concat ("mu.", $call kshow_v (t.body, $call cints.cons (0, vs))))
        ($call kshow_v (t.body, $call cints.cons (1, vs))),
  $case {$prop tag "trait"}
    $call concat ($if ($call eq_str (t.qual, "")) "" "mut ",
        $call concat ("trait{", $call concat ($call kshow_fields (t.members, vs, ""), "}"))),
  $case {$prop tag "with"}
    $call concat ($call kshow_v (t.base, vs),
        $call concat ("+{", $call concat ($call show_props (t.props, ""), "}"))),
  $case {$prop tag "over"}
    $call concat ("O<", $call concat ($call kshow_tys (t.cands, vs, "", true), ">")),
  $case t ($call show (t))
)

// Structural equality, without rendering.
//
// `show` allocates a string proportional to the whole type, and equality is the
// hottest operation in the checker — every subtype check starts with it. This
// walks the two types together instead and stops at the first difference, so a
// mismatch costs almost nothing and nothing is allocated. Props are compared in
// order because `t_block` sorts them at construction.

$fwd same

$decl same_tys $func ($decl xs tys.node, $decl ys tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call same (xs.head, ys.head)) ($call same_tys (xs.tail, ys.tail)) false,
      $case ys false
    ),
  $case xs ($call tys.is_nil (ys))
)

$decl same_fields $func ($decl xs fields.node, $decl ys fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($and $call eq_str (xs.head.name, ys.head.name) $call same (xs.head.ty, ys.head.ty))
            ($call same_fields (xs.tail, ys.tail))
            false,
      $case ys false
    ),
  $case xs ($call fields.is_nil (ys))
)

$decl same_props $func ($decl xs props.node, $decl ys props.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($and $call eq_str (xs.head.name, ys.head.name)
                  $call cv_eq (xs.head.value, ys.head.value)) ($call same_props (xs.tail,
           ys.tail)) false,
      $case ys false
    ),
  $case xs ($call props.is_nil (ys))
)

$decl mem_ty $func ($decl xs tys.node, $decl t proto_ty) $match xs (
  $case {$prop tag "cons"} $if ($call same (xs.head, t)) true ($call mem_ty (xs.tail, t)),
  $case xs false
)

$decl subset_tys $func ($decl xs tys.node, $decl ys tys.node) $match xs (
  $case {$prop tag "cons"} $if ($call mem_ty (ys, xs.head)) ($call subset_tys (xs.tail, ys)) false,
  $case xs true
)

$decl same_set $func ($decl xs tys.node, $decl ys tys.node)
  $if ($call eq_int ($call tys.length (xs, 0), $call tys.length (ys, 0)))
      ($call subset_tys (xs, ys)) false

$decl same_deep $func ($decl a proto_ty, $decl b proto_ty) $match a (
  $case {$prop tag "var"} $match b ($case {$prop tag "var"} $call eq_int (a.id, b.id), $case b false),
  $case {$prop tag "block"} $match b (
      $case {$prop tag "block"}
        $if ($call same_fields (a.fields, b.fields)) ($call same_props (a.props, b.props)) false,
      $case b false
    ),
  $case {$prop tag "group"} $match b (
      $case {$prop tag "group"} $call same_tys (a.items, b.items), $case b false),
  $case {$prop tag "func"} $match b (
      $case {$prop tag "func"}
        $if ($and $call same_tys (a.params, b.params)
             $and $call same (a.result, b.result) $if a.rmut b.rmut ($call not (b.rmut)))
            ($call ci_eq ($call cints.val (a.esc), $call cints.val (b.esc))) false,
      $case b false
    ),
  $case {$prop tag "ref"} $match b (
      $case {$prop tag "ref"}
        $if ($and $call eq_str (a.qual, b.qual) $call eq_str (a.kind, b.kind))
            ($call same (a.inner, b.inner))
            false,
      $case b false
    ),
  $case {$prop tag "array"} $match b (
      $case {$prop tag "array"}
        $if ($call eq_str (a.qual, b.qual)) ($call same (a.elem, b.elem)) false,
      $case b false),
  // §3.6 makes both of these *sets*, so membership and not order is what decides
  // equality — but a **union** is now canonically ordered by construction, and
  // that makes the set comparison unnecessary. `t_union` is the only caller of
  // `raw_union` and it always passes `sort_tys`, so two equal unions arrive with
  // their members in the same order and a positional walk answers the same
  // question `same_set` does. The difference is the cost: `same_set` is a length
  // check plus `subset_tys`, which is one `mem_ty` per member and one `same` per
  // candidate — O(n·m) on the members, each of which may itself be a big union.
  // `same_tys` is O(n). `intern` calls `same` against every table entry for every
  // type it interns, so this is the hot path of the whole compiler: `perf` on an
  // emit of the compiler put `same` at 56.9%, `mem_ty` at 13.1% and `same_set` at
  // 3.3%, against `find_ty_at`'s 2.5% — the cost was never the table scan.
  //
  // An **intersection** keeps the set comparison, because intersections are
  // deliberately not canonicalised: they carry no discriminator, so there is
  // nothing for an order to mean and `inter_addall` does not sort.
  //
  // The check that this is sound is that the emitted C stays byte-identical. If a
  // positional walk answered differently anywhere, `intern` would hand out
  // different indices and every `mpl_tN` after that point would move.
  $case {$prop tag "union"} $match b (
      $case {$prop tag "union"} $call same_tys (a.members, b.members), $case b false),
  $case {$prop tag "inter"} $match b (
      $case {$prop tag "inter"} $call same_set (a.members, b.members), $case b false),
  // No binder name to compare: two recursive types are equal exactly when
  // their bodies are, which is alpha-equivalence with nothing to do.
  $case {$prop tag "rec"} $match b (
      $case {$prop tag "rec"} $call same (a.body, b.body), $case b false),
  $case {$prop tag "bnd"} $match b (
      $case {$prop tag "bnd"} $call eq_int (a.idx, b.idx), $case b false),
  $case {$prop tag "over"} $match b (
      $case {$prop tag "over"} $call same_tys (a.cands, b.cands), $case b false),
  $case {$prop tag "tmpl"} $match b (
      $case {$prop tag "tmpl"} $call eq_int (a.id, b.id), $case b false),
  // Sorted by name at construction, so a positional walk is the set comparison; `frame`
  // is not compared (§5.3a), as for a function.
  $case {$prop tag "trait"} $match b (
      $case {$prop tag "trait"}
        $if ($call eq_str (a.qual, b.qual)) ($call same_fields (a.members, b.members)) false,
      $case b false),
  $case {$prop tag "with"} $match b (
      $case {$prop tag "with"}
        $if ($call same (a.base, b.base)) ($call same_props (a.props, b.props)) false,
      $case b false
    ),
  // The leaf types carry nothing, so equal renderings mean equal types — but
  // only once `b` is known to be one too. Reaching here says nothing about
  // `b`, and `show` of a compound renders the whole type: `same (Int, <big
  // union>)` would build that union's string to answer `false`. `intern`
  // scans its table with `same` for every type it interns, so that was
  // quadratic *and* allocating, and it dominated lowering a large file.
  $case a $match b (
      $case {$prop tag "var"}   false,
      $case {$prop tag "block"} false,
      $case {$prop tag "group"} false,
      $case {$prop tag "func"}  false,
      $case {$prop tag "ref"}   false,
      $case {$prop tag "array"} false,
      $case {$prop tag "union"} false,
      $case {$prop tag "inter"} false,
      $case {$prop tag "rec"}   false,
      $case {$prop tag "bnd"}   false,
      $case {$prop tag "over"}  false,
      $case {$prop tag "tmpl"}  false,
      $case {$prop tag "trait"} false,
      $case {$prop tag "with"}  false,
      // Both sides are leaves by now, and a leaf carries nothing — so equal
      // tags *are* equal types. This used to be `eq_str (show (a), show (b))`,
      // which renders two constants through a fifteen-arm match to compare two
      // tags: 21M calls to `show` on one emit, 10% of every call stage 0 made,
      // allocating nothing and answering a question the tags already settle.
      $case b $match a (
      $case {$prop tag "int"} ($match b ($case {$prop tag "int"} true, $case b false)),
      $case {$prop tag "float"} ($match b ($case {$prop tag "float"} true, $case b false)),
      $case {$prop tag "str"} ($match b ($case {$prop tag "str"} true, $case b false)),
      $case {$prop tag "true"} ($match b ($case {$prop tag "true"} true, $case b false)),
      $case {$prop tag "false"} ($match b ($case {$prop tag "false"} true, $case b false)),
      $case {$prop tag "unit"} ($match b ($case {$prop tag "unit"} true, $case b false)),
      $case {$prop tag "bottom"} ($match b ($case {$prop tag "bottom"} true, $case b false)),
      $case {$prop tag "u8"} ($match b ($case {$prop tag "u8"} true, $case b false)),
          $case a false
        )
    )
)

// The hash decides the common case — a mismatch — with one integer compare, and
// the structural walk runs only when the hashes agree. Since the hash is a
// coarsening of what `same` compares, equal types always agree and the answer is
// unchanged; unequal types that happen to agree simply fall through, which is why
// a weak hash is sound and only a hash that separates equal types is not.
// INTERNING.md, step 2: two interned types are the same exactly when their classes are,
// so the answer is one integer comparison — where it used to confirm an equal pair with
// a full structural walk, 320M times a self-emit. A type without a class (a prototype,
// or anything built from one) falls back to the hash guard and `same_deep`, which stays
// as the reference the class key mirrors. Its children compare through here too, so
// even the fallback is shallow wherever the children are interned.
//
// **Paranoid mode** (`set_paranoid`) is the check that the key still mirrors `same_deep`:
// every comparison computes both answers and counts where they part, and returns the
// *reference* answer, so one disagreement cannot cascade into others and the counts stay
// honest. Off, it costs one read of a cell per comparison. `src/paranoid.mpl` runs a
// whole compile with it on, and `zig build test-paranoid` runs that over the compiler.
// Rerun it after touching a constructor's key or adding a type kind.
$decl paranoid $mut $alloc ($union (false, true))
$decl pz_class $mut $alloc 0
$decl pz_fall  $mut $alloc 0
$decl pz_merge $mut $alloc 0
$decl pz_split $mut $alloc 0
$decl pz_tie   $mut $alloc 0
$decl pz_val   $func ($decl x 0) x
$decl pz_bump  $func ($decl c $mut $alloc 0) $set c ($call add ($call pz_val (c), 1))

$decl set_paranoid $func ($decl on ($union (false, true))) $set paranoid on

// The counts so far: comparisons answered by class, fallbacks (a side had no class),
// class-equal pairs `same_deep` calls different — a **merge**, the direction that would
// miscompile — and `same` pairs in different classes — a **split**, slow but harmless.
// And **ties** (`shty_ins`): two union members of different classes rendering alike.
// `same_deep` compares a union positionally, trusting the sort to be canonical, so a tie
// is the one disagreement neither answer sees — the sort keeps arrival order, and two
// equal unions could come out in two orders, two types and two discriminator layouts.
$decl pz_counts $func () {
  $decl class  $call pz_val (pz_class)  $decl fallbacks $call pz_val (pz_fall)
  $decl merges $call pz_val (pz_merge)  $decl splits $call pz_val (pz_split)
  $decl ties   $call pz_val (pz_tie)
}

$decl same_ref $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call eq_int ($call hash_of (a), $call hash_of (b))) ($call same_deep (a, b)) false

$decl same_checked $func ($decl ca 0, $decl cb 0, $decl a proto_ty, $decl b proto_ty) {
  $decl ref  $call same_ref (a, b)
  $decl both $and $call lt (-1, ca) $call lt (-1, cb)
  $decl k    $if both {
    $decl n    $call pz_bump (pz_class)
    $decl eq   $call eq_int (ca, cb)
    $decl d    $if eq ($if ref 0 ($call pz_bump (pz_merge))) ($if ref ($call pz_bump (pz_split)) 0)
    $decl ret2 0
  }.ret2
      ($call pz_bump (pz_fall))
  $decl ret ref
}.ret

$decl same $func ($decl a proto_ty, $decl b proto_ty) {
  $decl ca $call cid_of (a)
  $decl cb $call cid_of (b)
  $decl ret  $if ($call P.bval (paranoid)) ($call same_checked (ca, cb, a, b))
      ($if ($and $call lt (-1, ca) $call lt (-1, cb)) ($call eq_int (ca, cb))
           ($call same_ref (a, b)))
}.ret

$decl ty_eq $func ($decl a proto_ty, $decl b proto_ty) $call same (a, b)

// ------------------------------------------------- unions and intersections
//
// §3.6 makes these lattice operations, so they are sets: flattened, without
// duplicates, in a fixed order. Normalising here rather than at comparison
// time is what lets `ty_eq` be a string comparison.

// Adding a member deduplicates but does not sort. Sorting here meant rendering
// every member on every insertion — quadratic in the number of members and
// linear in the size of each, which is what made checking a file full of
// recursive types run out of memory. Canonical *order* is only needed when a
// type is rendered, so `show` sorts instead.
$decl tys_insert $func ($decl t proto_ty, $decl xs tys.node)
  $if ($call mem_ty (xs, t)) xs ($call tys.cons (t, xs))

$fwd union_add

$decl union_addall $func ($decl xs tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"} $call union_addall (xs.tail, $call union_add (xs.head, acc)),
  $case xs acc
)

$decl union_add $func ($decl t proto_ty, $decl acc tys.node) $match t (
  $case {$prop tag "union"}  $call union_addall (t.members, acc),
  // ⊥ is the identity for union: `T | ⊥` is `T`.
  $case {$prop tag "bottom"} acc,
  $case t ($call tys_insert (t, acc))
)

// **The member list is sorted**, by the same key `show` uses — so §7.5's
// discriminator is a function of the member *set* alone, and the layout agrees
// with what a diagnostic prints.
//
// Neither was true before. `union_addall` folds left and `union_add` conses, so
// the list came out in *reverse* source order; `show_set` sorts independently, so
// a reader saw `<a,b,c>` while the machine used c=0, b=1, a=2. Worse, nothing was
// canonical: `$union (b, a)` and `$union (a, b)` built different lists and counted
// as one type only because `same` compares sets, so whichever was interned first
// governed the other — the hazard `canon_ty` exists to paper over, and the source
// of a real miscompile where lowering numbered arms one way and the backend laid
// the union out another.
//
// Sorting is not a departure from §3.6, it *implements* it. A union is a join in a
// lattice (SPEC follows Dolan and Parreaux's Simple-sub), so it has no intrinsic
// order; §7.5 needs one to lay out a discriminator, and a canonical one is the
// only kind that makes the discriminator a property of the type. Nor does it cost
// verbatim-ness: the user writes the members and the data, never the tag, and has
// no way to observe it — a compiler choice is only a verbatim concern when it
// contradicts something that was written.
//
// What the fold does that matters is unchanged: a nested union is flattened, `⊥`
// is dropped as the identity, a repeat keeps one copy. Sorting happens after, and
// only when there are two or more members — `t_union` returns early otherwise, so
// the common join of two equal types never sorts at all.
//
// Sorted by *rendering* rather than by a structural comparator. That is one `show`
// per member, which this file warns about in hot paths — and the measurement below
// is why it stands: a structural `ty_cmp` would have to mirror all nineteen kinds
// of `same` exactly, and a single case answering "equal" for types that are not
// would lose canonicity silently. Correct and measured beats fast and subtle;
// swap it for `ty_cmp` if a profile ever asks.
$decl shty       $func ($decl k "", $decl t proto_ty) { $decl key k  $decl ty t }
$decl proto_shty $call shty ("", t_bot)
$decl shtys      $specialize P.list proto_shty

// Paranoid mode's tie count (`pz_counts`); off, one read of the flag.
$decl pz_tie_at $func ($decl p proto_shty, $decl q proto_shty)
  $if ($and $call P.bval (paranoid)
       $and $call eq_str (p.key, q.key)
            $call not ($call eq_int ($call cid_of ($call tval (p.ty)),
               $call cid_of ($call tval (q.ty)))))
      ($do ($call pz_bump (pz_tie)) ()) ()
// `xs` is `shty_addall`'s own, so a cell passed on the way to `p`'s place is rebuilt and the
// storage that held the rest is given back once the rest is read out of it (`shty_ins_at`).
$fwd shty_ins
$decl shty_ins_at $func ($decl p proto_shty, $decl h proto_shty, $decl rest shtys.node,
                         $decl addr 0)
  $do ($call raw_free (addr)) ($call shtys.cons (h, $call shty_ins (p, rest)))
$decl shty_ins $func ($decl p proto_shty, $decl xs shtys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($do ($call pz_tie_at (p, xs.head)) ($call str_lt (p.key, xs.head.key)))
        ($call shtys.cons (p, xs))
        ($call shty_ins_at (p, xs.head, $call shtys.val (xs.tail), $call box_ptr (xs.tail))),
  $case xs ($call shtys.cons (p, shtys.nil))
)

// §7.5's canonical member order is by rendering, and a rendering is a function of the type's
// class — `show` prints exactly what `same` compares (`frame`, `marks` and a prop's `ty`
// are in neither) — so each class is rendered once and kept. Re-rendering every member of
// every union a substitution rebuilt was 785 MB of a self-emit's 2.5 GB (PERF.md).
$decl rent       $func ($decl c 0, $decl k "") { $decl cid c  $decl key k }
$decl proto_rent $call rent (0, "")
$decl rents      $specialize P.list proto_rent
$decl rt_scan $func ($decl xs rents.node, $decl c 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.cid, c)) xs.head.key ($call rt_scan ($call rents.val (xs.tail), c)),
  $case xs ""
)
$decl rt_find $func ($decl tr $call array (0, rents.node), $decl b 0, $decl c 0)
  $call rt_scan ($call rents.val ($call at (tr, b)), c)
$decl rt_put $func ($decl tr $call array (0, rents.node), $decl b 0, $decl e proto_rent)
  $set ($call at (tr, b)) ($call rents.cons (e, $call rents.val ($call at (tr, b))))

$decl rtable $call array (nbuckets, rents.node)

// A class's rendering, made once. No rendering is "", so "" is the miss; a type without a
// class (`cid` -1, a child not interned) is rendered every time, as before.
$decl sort_key $func ($decl t proto_ty) {
  $decl c   $call cid_of (t)
  $decl ret $if ($call lt (c, 0)) ($call show (t)) {
    $decl b    $call mod ($call div (c, 4), 16381)
    $decl f    $call rt_find (rtable, b, c)
    $decl ret2 $if ($call eq_str (f, "")) {
      $decl k    $call show (t)
      $decl put  $call rt_put (rtable, b, $call rent (c, k))
      $decl ret3 k
    }.ret3 f
  }.ret2
}.ret

// `show_key`'s rendering by class, the same way: it prints what `show` prints, but for a μ
// whose binder it never reaches, so it is a function of the class too. Both passes key
// every specialisation use by its argument types rendered this way (`infer.memo_key`,
// `lower.infer_key`), which rendered the same few types again at each use — 33 MB of a
// self-emit (PERF.md, "Rendering a type").
$decl ktable $call array (nbuckets, rents.node)
$decl show_key $func ($decl t proto_ty) {
  $decl c   $call cid_of (t)
  $decl ret $if ($call lt (c, 0)) ($call kshow (t, cints.nil)) {
    $decl b    $call mod ($call div (c, 4), 16381)
    $decl f    $call rt_find (ktable, b, c)
    $decl ret2 $if ($call eq_str (f, "")) {
      $decl k    $call kshow (t, cints.nil)
      $decl put  $call rt_put (ktable, b, $call rent (c, k))
      $decl ret3 k
    }.ret3 f
  }.ret2
}.ret

$decl shty_addall $func ($decl xs tys.node, $decl acc shtys.node) $match xs (
  $case {$prop tag "cons"}
    $call shty_addall (xs.tail,
        $call shty_ins ($call shty ($call sort_key (xs.head), xs.head), acc)),
  $case xs acc
)

$decl shty_tys $func ($decl xs shtys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call shty_tys ($call shtys.val (xs.tail), $call tys.cons ($call tval (xs.head.ty), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)

// The keyed list is this call's own, so it goes once read (`shty_tys` gives its own back too).
$decl sort_tys $func ($decl xs tys.node) {
  $decl ks  $call shty_addall (xs, shtys.nil)
  $decl ret $call shty_tys (ks, tys.nil)
  $decl fr  $call shtys.free (ks)
}.ret

$decl t_union $func ($decl xs tys.node) {
  $decl m0 $call union_addall (xs, tys.nil)
  $decl n  $call tys.length (m0, 0)
  $decl ret $if ($call eq_int (n, 0)) t_bot
           ($if ($call eq_int (n, 1)) ($call tys.nth (m0, 0))
                ($call raw_union_o ($call sort_tys (m0), true)))
  // `m0` is this call's own (`union_addall` conses fresh cells from nil); the union keeps
  // `sort_tys`'s list, not it.
  $decl fr  $call tys.free (m0)
}.ret
// `t_union` of a list built for it alone: it copies the members (`m0`), so the list goes.
$decl t_union_own $func ($decl xs tys.node) {
  $decl ret $call t_union (xs)
  $decl fr  $call tys.free (xs)
}.ret

$decl union2 $func ($decl a proto_ty, $decl b proto_ty)
  $call t_union ($call tys.cons (a, $call tys.cons (b, tys.nil)))

// `t`'s frame reference made allocated: itself, or each of a union's members. SPEC §5.3a's
// `$alloc` of a constructing call answers the call's result so — `<&^T, none>` for one that
// can fail — and both passes build it here, so they agree.
$decl ref_alloc $func ($decl t proto_ty) $match t (
  $case {$prop tag "ref"} $call t_ref_k (t.qual, $call tval (t.inner), k_alloc),
  $case t t
)
$decl refs_alloc $func ($decl xs tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call refs_alloc ($call tys.val (xs.tail), $call tys.cons ($call ref_alloc (xs.head), acc)),
  $case xs acc
)
$decl to_alloc $func ($decl t proto_ty) $match t (
  $case {$prop tag "union"} $call t_union ($call refs_alloc ($call tys.val (t.members), tys.nil)),
  $case t ($call ref_alloc (t))
)
// Allocated storage, or a union a member of which is — that fallible result, `<&^T, none>`:
// what `$free`'s routing asks of a function's result (DEFER.md).
$decl is_alloc_ref $func ($decl t proto_ty) $match t (
  $case {$prop tag "ref"} $call eq_str (t.kind, k_alloc),
  $case t false
)
$decl allocs_in $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_alloc_ref (xs.head)) true ($call allocs_in ($call tys.val (xs.tail))),
  $case xs false
)
$decl alloc_res $func ($decl t proto_ty) $match t (
  $case {$prop tag "union"} $call allocs_in ($call tys.val (t.members)),
  $case t ($call is_alloc_ref (t))
)

$fwd inter_add

$decl inter_addall $func ($decl xs tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"} $call inter_addall (xs.tail, $call inter_add (xs.head, acc)),
  $case xs acc
)

$decl inter_add $func ($decl t proto_ty, $decl acc tys.node) $match t (
  $case {$prop tag "inter"} $call inter_addall (t.members, acc),
  $case t ($call tys_insert (t, acc))
)

$decl has_bottom $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call ty_eq (xs.head, t_bot)) true ($call has_bottom (xs.tail)),
  $case xs false
)

$decl t_inter $func ($decl xs tys.node) {
  $decl m $call inter_addall (xs, tys.nil)
  $decl n $call tys.length (m, 0)
  $decl ret $if ($or $call has_bottom (m) $call eq_int (n, 0)) t_bot
           ($if ($call eq_int (n, 1)) ($call tys.nth (m, 0)) ($call raw_inter (m)))
}.ret

// §3.2: `Bool` is the union `true | false`. It is derived, not primitive.
$decl t_bool $call union2 (t_true, t_false)

// ----------------------------------------------------- recursive unrolling
//
// §5.5: `μR. B(R)`. Unrolling substitutes the whole type for its variable,
// which is what makes `μR.{}|{head:Int,tail:R}` and its one-step expansion the
// same type.

// Does this placeholder occur in the type? Used to keep substitution from
// rebuilding subtrees it would not change — see `subst`.
$fwd occurs

$decl occurs_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call occurs (xs.head, i)) true ($call occurs_tys (xs.tail, i)),
  $case xs false
)

$decl occurs_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call occurs (xs.head.ty, i)) true ($call occurs_fields (xs.tail, i)),
  $case xs false
)

// A type with no placeholder in it at all (`has_var`, a field read since `pv`) cannot
// hold placeholder `i`, so the walk stops there — at the top and, since this recurses
// through its children, at every subtree too. It was ~12% of a self-emit as a full walk.
$decl occurs $func ($decl t proto_ty, $decl i 0)
  $if ($call not ($call has_var (t, 0))) false ($match t (
  $case {$prop tag "var"}   $call eq_int (t.id, i),
  $case {$prop tag "block"} $call occurs_fields (t.fields, i),
  $case {$prop tag "group"} $call occurs_tys (t.items, i),
  $case {$prop tag "func"}  $if ($call occurs_tys (t.params, i)) true ($call occurs (t.result, i)),
  $case {$prop tag "ref"}   $call occurs (t.inner, i),
  $case {$prop tag "array"} $call occurs (t.elem, i),
  $case {$prop tag "union"} $call occurs_tys (t.members, i),
  $case {$prop tag "inter"} $call occurs_tys (t.members, i),
  // A binder binds no *placeholder*, so there is nothing to shadow here.
  $case {$prop tag "rec"}   $call occurs (t.body, i),
  $case {$prop tag "over"}  $call occurs_tys (t.cands, i),
  $case {$prop tag "trait"} $call occurs_fields (t.members, i),
  $case {$prop tag "with"}  $call occurs (t.base, i),
  $case t false
))

// A class-keyed table of types (`cid` to type): `bot_in`, `unroll` and `canon` below. The type
// is boxed, here and in `vnent` and `xent`, for `cent`'s reason: each table is 16,381 buckets
// and few hold anything, and a bucket held a whole type inline (2 MB a table, 3.6 for `vntable`).
$decl cnent       $func ($decl c 0, $decl t proto_ty) { $decl cid c  $decl ty $alloc t }
$decl proto_cnent $call cnent (0, t_bot)
$decl cnents      $specialize P.list proto_cnent
$decl cn_scan $func ($decl xs cnents.node, $decl c 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.cid, c)) xs ($call cn_scan ($call cnents.val (xs.tail), c)),
  $case xs xs
)
$decl cn_find $func ($decl tr $call array (0, cnents.node), $decl b 0, $decl c 0)
  $call cn_scan ($call cnents.val ($call at (tr, b)), c)
$decl cn_put $func ($decl tr $call array (0, cnents.node), $decl b 0, $decl e proto_cnent)
  $set ($call at (tr, b)) ($call cnents.cons (e, $call cnents.val ($call at (tr, b))))

// Whether ⊥ stands anywhere in `t`. Lowering's first pass over a module member leaves it
// where a sibling still in progress was read (`lower_prop_func`). A function of the class
// (`same` compares every node it walks), so a compound with one is answered once and kept in
// `bttable`, ⊥ for yes and unit for no: lowering asks it of every retried member's type,
// which hold the same large records over and over, and walking them was 9% of lowering.
$fwd bot_in
$decl bot_in_tys $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"} $if ($call bot_in (xs.head)) true ($call bot_in_tys (xs.tail)),
  $case xs false
)
$decl bot_in_fields $func ($decl xs fields.node) $match xs (
  $case {$prop tag "cons"} $if ($call bot_in (xs.head.ty)) true ($call bot_in_fields (xs.tail)),
  $case xs false
)
$decl bot_go $func ($decl t proto_ty) $match t (
  $case {$prop tag "bottom"} true,
  $case {$prop tag "block"} $call bot_in_fields (t.fields),
  $case {$prop tag "group"} $call bot_in_tys (t.items),
  $case {$prop tag "func"}  $if ($call bot_in_tys (t.params)) true ($call bot_in (t.result)),
  $case {$prop tag "ref"}   $call bot_in (t.inner),
  $case {$prop tag "array"} $call bot_in (t.elem),
  $case {$prop tag "union"} $call bot_in_tys (t.members),
  $case {$prop tag "inter"} $call bot_in_tys (t.members),
  $case {$prop tag "rec"}   $call bot_in (t.body),
  $case {$prop tag "over"}  $call bot_in_tys (t.cands),
  $case {$prop tag "trait"} $call bot_in_fields (t.members),
  $case {$prop tag "with"}  $call bot_in (t.base),
  $case t false
)
$decl bttable $call array (nbuckets, cnents.node)
$decl bot_in $func ($decl t proto_ty) {
  $decl c   $call cid_of (t)
  $decl ret $if ($call lt (c, 0)) ($call bot_go (t)) {
    $decl b    $call mod ($call div (c, 4), 16381)
    $decl f    $call cn_find (bttable, b, c)
    $decl ret2 $match f (
        $case {$prop tag "cons"} ($call same (f.head.ty, t_bot)),
        $case f {
          $decl r    $call bot_go (t)
          $decl put  $call cn_put (bttable, b, $call cnent (c, $if r t_bot t_unit))
          $decl ret3 r
        }.ret3)
  }.ret2
}.ret

// Whether a `μ` stands anywhere in `t`, a prop's type aside: what `canon` has to look at.
$fwd rec_in
$decl rec_in_tys $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"} $if ($call rec_in (xs.head)) true ($call rec_in_tys (xs.tail)),
  $case xs false
)
$decl rec_in_fields $func ($decl xs fields.node) $match xs (
  $case {$prop tag "cons"} $if ($call rec_in (xs.head.ty)) true ($call rec_in_fields (xs.tail)),
  $case xs false
)
$decl rec_in $func ($decl t proto_ty) $match t (
  $case {$prop tag "rec"}   true,
  $case {$prop tag "block"} $call rec_in_fields (t.fields),
  $case {$prop tag "group"} $call rec_in_tys (t.items),
  $case {$prop tag "func"}  $if ($call rec_in_tys (t.params)) true ($call rec_in (t.result)),
  $case {$prop tag "ref"}   $call rec_in (t.inner),
  $case {$prop tag "array"} $call rec_in (t.elem),
  $case {$prop tag "union"} $call rec_in_tys (t.members),
  $case {$prop tag "inter"} $call rec_in_tys (t.members),
  $case {$prop tag "over"}  $call rec_in_tys (t.cands),
  $case {$prop tag "trait"} true,
  $case {$prop tag "with"}  $call rec_in (t.base),
  $case t false
)
// Every rewriting of a type is the same walk: rebuild each node, count the
// binders passed on the way down, and do something at a leaf. Writing that walk
// four times — once to substitute a placeholder, once to renumber, once to
// substitute a bound variable, once to bind one — costs four 12-arm matches over
// the recursive type, and this file type-checks itself, so each one is paid for
// twice. One walk with the leaf case parameterised does the lot.
//
// `d` is the number of binders enclosing the node being rewritten, which is at
// once the cutoff for renumbering, the index the bound variable being replaced
// now has, and the index a placeholder becomes when the knot is tied.
// Several placeholders replaced at once (`subst_many`), each by its own type.
$decl vsub  $func ($decl i 0, $decl t proto_ty) { $decl id i  $decl ty t }
$decl vsubs $specialize P.list ($call vsub (0, t_bot))
$decl vsub_find $func ($decl xs vsubs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.id, i)) xs
      ($call vsub_find ($call vsubs.val (xs.tail), i)),
  $case xs xs
)

// The answers among `vs` that hold a `μ`: substituting only the others writes nothing
// `canon` would change.
$decl rec_subs $func ($decl vs vsubs.node, $decl acc vsubs.node) $match vs (
  $case {$prop tag "cons"}
    $call rec_subs ($call vsubs.val (vs.tail),
        $if ($call rec_in ($call tval (vs.head.ty))) ($call vsubs.cons (vs.head, acc)) acc),
  $case vs acc
)

$decl rop $func ($decl k "", $decl n 0, $decl r proto_ty, $decl v vsubs.node)
  { $decl kind k  $decl i n  $decl ty r  $decl vs $alloc v }

// Replace the placeholder `i` by `r`. `r` is a solved type and therefore
// closed, so passing under a binder leaves it alone.
$decl rop_var   $func ($decl i 0, $decl r proto_ty) $call rop ("var", i, r)
// Add `n` to every bound variable at index `d` or above.
$decl rop_shift $func ($decl n 0)                   $call rop ("shift", n, t_bot)
// Replace the bound variable now at index `d` by `r`.
$decl rop_bnd   $func ($decl r proto_ty)            $call rop ("bnd", 0, r)
// Turn the placeholder `i` into the bound variable of a binder about to be
// wrapped around the whole type — §5.5's knot, tied.
$decl rop_abs   $func ($decl i 0)                   $call rop ("abs", i, t_bot)

$decl proto_rop $call rop ("", 0, t_bot)

$fwd remap

$decl remap_tys $func ($decl xs tys.node, $decl o proto_rop, $decl d 0,
    $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call remap_tys (xs.tail, o, d, $call tys.cons ($call remap (xs.head, o, d), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)

$decl remap_fields $func ($decl xs fields.node, $decl o proto_rop, $decl d 0,
    $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call remap_fields (xs.tail, o, d,
        $call fields.cons ($call field (xs.head.name, $call remap (xs.head.ty, o, d)), acc)),
  $case xs ($call fields.rev_free (acc, fields.nil))
)

$decl remap_props $func ($decl xs props.node, $decl o proto_rop, $decl d 0,
    $decl acc props.node) $match xs (
  $case {$prop tag "cons"}
    $call remap_props (xs.tail, o, d,
        $call props.cons ($call prop_typed (xs.head.name, xs.head.value,
            $call remap (xs.head.ty, o, d)), acc)),
  $case xs ($call props.rev_free (acc, props.nil))
)

$fwd remap_go

// A placeholder operation (`var`, `many`, `abs`) leaves a subtree with no placeholder
// anywhere in it unchanged, so the subtree is shared rather than rebuilt. "Anywhere" is
// `pa`, not `pv`: `pv` leaves out a prop's `ty`, which this rewrites and §6's conformance
// reads, and skipping on it left a receiver's placeholder there (`recv_param.mpl`;
// PERF.md). A bound-variable operation (`shift`, `bnd`) changes what no placeholder test
// can see, so it always walks.
$decl remap $func ($decl t proto_ty, $decl o proto_rop, $decl d 0)
  $if ($or $call has_pa (t, 0)
       $or $call eq_str (o.kind, "shift")
       $or $call eq_str (o.kind, "bnd") $call eq_str (o.kind, "env")) ($call remap_go (t, o, d)) t

// `env`: every bound variable free in the subtree replaced by the closed type `vs` gives
// its index (`canon`'s context), so an open subterm of a `μ` can be compared as a type.
$decl env_at $func ($decl t proto_ty, $decl k 0, $decl o proto_rop, $decl d 0)
  $if ($call lt (k, d)) t {
    $decl f    $call vsub_find ($call vsubs.val (o.vs), $call isub (k, d))
    $decl ret2 $match f ($case {$prop tag "cons"} ($call tval (f.head.ty)), $case f t)
  }.ret2

$decl remap_go $func ($decl t proto_ty, $decl o proto_rop, $decl d 0) $match t (
  $case {$prop tag "var"}
    $if ($call eq_str (o.kind, "many")) {
      $decl f    $call vsub_find ($call vsubs.val (o.vs), t.id)
      $decl ret2 $match f ($case {$prop tag "cons"} ($call tval (f.head.ty)), $case f t)
    }.ret2
    ($if ($call eq_int (t.id, o.i))
        ($if ($call eq_str (o.kind, "var")) o.ty
        ($if ($call eq_str (o.kind, "abs")) ($call t_bnd (d)) t))
        t),
  $case {$prop tag "bnd"}
    $if ($call eq_str (o.kind, "shift"))
        ($if ($call lt (t.idx, d)) t ($call t_bnd ($call add (t.idx, o.i))))
    ($if ($call eq_str (o.kind, "bnd"))
         // The replacement was written outside the `d` binders it is landing
         // under, so its own free bound variables move up by `d`.
         ($if ($call eq_int (t.idx, d))
              ($if ($call eq_int (d, 0)) o.ty ($call remap (o.ty, $call rop_shift (d), 0)))
              t)
         ($if ($call eq_str (o.kind, "env")) ($call env_at (t, t.idx, o, d)) t)),
  $case {$prop tag "rec"}   $call t_rec ($call remap (t.body, o, $call add (d, 1))),
  // A binder: `Self` is index 0 inside, so everything else moves up by one.
  $case {$prop tag "trait"}
    $call t_trait_q ($call remap_fields (t.members, o, $call add (d, 1), fields.nil), t.frame,
        t.qual),
  // A prop's `ty` is rebuilt too. It is outside the type's identity (§5.1 compares a
  // prop's value), but §6's conformance reads it — so a bound variable left in it by
  // `unroll` would make a recursive block fail to conform to its own trait.
  $case {$prop tag "block"}
    $call raw_block_o ($call remap_fields (t.fields, o, d, fields.nil),
        $call remap_props (t.props, o, d, props.nil), true, true),
  $case {$prop tag "group"} $call t_group ($call remap_tys (t.items, o, d, tys.nil)),
  $case {$prop tag "func"}
    $call t_func_o ($call remap_tys (t.params, o, d, tys.nil), $call remap (t.result, o, d),
        t.frame, t.rmut, $call cints.val (t.esc), $call cints.val (t.marks), true),
  $case {$prop tag "ref"}   $call t_ref_k (t.qual, $call remap (t.inner, o, d), t.kind),
  $case {$prop tag "array"} $call t_array_q ($call remap (t.elem, o, d), t.qual),
  $case {$prop tag "union"} $call t_union_own ($call remap_tys (t.members, o, d, tys.nil)),
  $case {$prop tag "inter"} $call t_inter ($call remap_tys (t.members, o, d, tys.nil)),
  $case {$prop tag "over"}  $call t_over ($call remap_tys (t.cands, o, d, tys.nil)),
  $case {$prop tag "with"}
    $call t_with ($call remap (t.base, o, d), $call remap_props (t.props, o, d, props.nil)),
  $case t t
)

// Substitution rebuilds every node it walks, and rebuilding a union re-runs its
// normalisation — so walking a subtree the placeholder does not even occur in is
// pure waste, and quadratic waste at that. Checking first costs one allocation-
// free traversal and lets the unchanged subtree be shared.
$decl subst $func ($decl t proto_ty, $decl i 0, $decl r proto_ty)
  $if ($call not ($call occurs (t, i))) t ($call remap (t, $call rop_var (i, r), 0))

$decl subst_bnd $func ($decl t proto_ty, $decl k 0, $decl r proto_ty)
  $call remap (t, $call rop_bnd (r), k)

// Every placeholder in `vs` replaced by its type in one walk. Substituting them one after
// another rebuilds the whole type once per placeholder that occurs; one walk rebuilds it
// once. Each replacement is closed and is not walked again, so `vs` must already carry
// what a sequence would have done to it (infer.mpl's `compose_res`).
$decl occurs_go $func ($decl t proto_ty, $decl vs vsubs.node) $match vs (
  $case {$prop tag "cons"}
    $if ($call occurs (t, vs.head.id)) true ($call occurs_go (t, $call vsubs.val (vs.tail))),
  $case vs false
)
// Asked of every entry of an environment (infer.mpl's `env_last`), nearly all of which hold
// no placeholder: answered once for the type rather than once per placeholder.
$decl occurs_some $func ($decl t proto_ty, $decl vs vsubs.node)
  $if ($call has_var (t, 0)) ($call occurs_go (t, vs)) false
$decl subst_many $func ($decl t proto_ty, $decl vs vsubs.node)
  $if ($call occurs_some (t, vs)) ($call remap (t, $call rop ("many", 0, t_bot, vs), 0)) t



// §5.3a: "A type is **frame-bound** if a frame reference occurs anywhere in it
// — directly, in a field, behind another reference, or in a closure's
// captures." A structural check on a type already inferred: no lifetime
// variables, no annotations, nothing to solve.
//
// The check stops at a reference, in both directions, because storage never holds a place
// (§5.3a's A0, STORAGE.md): `$new`, `$alloc`, `$set` and `unbox` all refuse a value
// carrying one. So a frame reference *is* a place, and an allocated one can never lead to
// one. That is what makes this cheap enough to ask at every call — without it, the walk
// went through every list and record behind a `&^`.
// A field read since `fb` (see `fb_of`), which each constructor records by this walk.
$decl frame_bound $func ($decl t proto_ty, $decl i 0) $call fb_of (t, 0)

// §5.3a for parameters. A parameter's type cannot say whether the argument is frame-bound
// — captures are not in a function's type (§7.3) and a trait object's kind is not in its
// trait (§6) — so while a body is typed, every function type a parameter's type holds is
// *marked* with it, and the marks travel wherever the value does. A mark reaching an
// escape point makes that parameter escape. A trait is marked through its members.
$fwd mark_deep

$decl mark_tys $func ($decl xs tys.node, $decl m 0, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call mark_tys ($call tys.val (xs.tail), m, $call tys.cons ($call mark_deep (xs.head, m), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)

$decl mark_fields $func ($decl xs fields.node, $decl m 0, $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call mark_fields ($call fields.val (xs.tail), m,
        $call fields.cons ($call field (xs.head.name, $call mark_deep (xs.head.ty, m)), acc)),
  $case xs ($call fields.rev_free (acc, fields.nil))
)

// A value of a function type can also *return* something frame-bound, so the result is
// marked as well as the function.
$decl mark_deep $func ($decl t proto_ty, $decl m 0) $match t (
  $case {$prop tag "func"}
    $call t_func_x ($call tys.val (t.params), $call mark_deep (t.result, m), t.frame, t.rmut,
        $call cints.val (t.esc), $call cints.cons (m, $call cints.val (t.marks))),
  $case {$prop tag "trait"}
    $call t_trait_q ($call mark_fields ($call fields.val (t.members), m, fields.nil), t.frame,
        t.qual),
  $case {$prop tag "ref"}   $call t_ref_k (t.qual, $call mark_deep (t.inner, m), t.kind),
  $case {$prop tag "block"}
    $call raw_block ($call mark_fields ($call fields.val (t.fields), m, fields.nil),
        $call props.val (t.props)),
  $case {$prop tag "group"} $call t_group ($call mark_tys ($call tys.val (t.items), m, tys.nil)),
  $case {$prop tag "array"} $call t_array_q ($call mark_deep (t.elem, m), t.qual),
  $case {$prop tag "union"} $call t_union ($call mark_tys ($call tys.val (t.members), m, tys.nil)),
  $case {$prop tag "rec"}   $call t_rec ($call mark_deep (t.body, m)),
  $case {$prop tag "with"}  $call t_with ($call mark_deep (t.base, m), $call props.val (t.props)),
  $case t t
)

// A value of this type refers to frame storage: every function and trait type in it is
// flagged as frame-bound. For a call whose result borrows a frame-bound argument (§5.3a):
// the type the callee declared cannot say that, because its parameter's could not.
$fwd make_frame

$decl make_frame_tys $func ($decl xs tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call make_frame_tys ($call tys.val (xs.tail),
        $call tys.cons ($call make_frame (xs.head), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)

$decl make_frame_fields $func ($decl xs fields.node, $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call make_frame_fields ($call fields.val (xs.tail),
        $call fields.cons ($call field (xs.head.name, $call make_frame (xs.head.ty)), acc)),
  $case xs ($call fields.rev_free (acc, fields.nil))
)

$decl make_frame $func ($decl t proto_ty) $match t (
  $case {$prop tag "func"}
    $call t_func_x ($call tys.val (t.params), $call tval (t.result), true, t.rmut,
        $call cints.val (t.esc), $call cints.val (t.marks)),
  $case {$prop tag "trait"} $call t_trait_q ($call fields.val (t.members), true, t.qual),
  $case {$prop tag "block"}
    $call raw_block ($call make_frame_fields ($call fields.val (t.fields), fields.nil),
        $call props.val (t.props)),
  $case {$prop tag "group"} $call t_group ($call make_frame_tys ($call tys.val (t.items), tys.nil)),
  $case {$prop tag "union"} $call t_union ($call make_frame_tys ($call tys.val (t.members), tys.nil)),
  $case {$prop tag "with"}  $call t_with ($call make_frame (t.base), $call props.val (t.props)),
  $case t t
)

// Whether a type holds a function type anywhere marking would reach — so a parameter
// without one is bound as it is and costs nothing. A function of the class, kept like
// `bot_in`'s answers (`mktable`): inference asks it of every parameter of every function,
// and the compiler's are the same large records, walked whole each time (17% of inference).
$fwd markable

$decl markable_tys $func ($decl xs tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call markable ($call tval (xs.head))) true ($call markable_tys (xs.tail)),
  $case xs false
)

$decl markable_fields $func ($decl xs fields.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call markable ($call tval (xs.head.ty))) true ($call markable_fields (xs.tail)),
  $case xs false
)

$decl mk_go $func ($decl t proto_ty) $match t (
  $case {$prop tag "func"}  true,
  $case {$prop tag "trait"} true,
  $case {$prop tag "ref"}   $call markable (t.inner),
  $case {$prop tag "block"} $call markable_fields (t.fields),
  $case {$prop tag "group"} $call markable_tys (t.items),
  $case {$prop tag "array"} $call markable (t.elem),
  $case {$prop tag "union"} $call markable_tys (t.members),
  $case {$prop tag "rec"}   $call markable (t.body),
  $case {$prop tag "with"}  $call markable (t.base),
  $case t false
)
$decl mktable $call array (nbuckets, cnents.node)
$decl markable $func ($decl t proto_ty) {
  $decl c   $call cid_of (t)
  $decl ret $if ($call lt (c, 0)) ($call mk_go (t)) {
    $decl b    $call mod ($call div (c, 4), 16381)
    $decl f    $call cn_find (mktable, b, c)
    $decl ret2 $match f (
        $case {$prop tag "cons"} ($call same (f.head.ty, t_bot)),
        $case f {
          $decl r    $call mk_go (t)
          $decl put  $call cn_put (mktable, b, $call cnent (c, $if r t_bot t_unit))
          $decl ret3 r
        }.ret3)
  }.ret2
}.ret

$fwd marks_of

$decl marks_tys $func ($decl xs tys.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"}
    $call marks_tys ($call tys.val (xs.tail), $call marks_of ($call tval (xs.head), acc)),
  $case xs acc
)

$decl marks_fields $func ($decl xs fields.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"}
    $call marks_fields ($call fields.val (xs.tail), $call marks_of ($call tval (xs.head.ty), acc)),
  $case xs acc
)

$decl ci_union $func ($decl xs cints.node, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"}
    $call ci_union ($call cints.val (xs.tail),
        $if ($call ci_mem (acc, xs.head)) acc ($call cints.cons (xs.head, acc))),
  $case xs acc
)

// Every mark a value of this type may carry. Walks what `frame_bound` walks, plus a
// function's result, which `mark_deep` marked for the reason given there.
$decl marks_of $func ($decl t proto_ty, $decl acc cints.node)
  $if ($call pm_of (t)) ($match t (
  $case {$prop tag "func"}
    $call marks_of ($call tval (t.result), $call ci_union ($call cints.val (t.marks), acc)),
  $case {$prop tag "trait"} $call marks_fields ($call fields.val (t.members), acc),
  $case {$prop tag "ref"}   $call marks_of ($call tval (t.inner), acc),
  $case {$prop tag "block"} $call marks_fields ($call fields.val (t.fields), acc),
  $case {$prop tag "group"} $call marks_tys ($call tys.val (t.items), acc),
  $case {$prop tag "array"} $call marks_of ($call tval (t.elem), acc),
  $case {$prop tag "union"} $call marks_tys ($call tys.val (t.members), acc),
  $case {$prop tag "inter"} $call marks_tys ($call tys.val (t.members), acc),
  $case {$prop tag "rec"}   $call marks_of ($call tval (t.body), acc),
  $case {$prop tag "over"}  $call marks_tys ($call tys.val (t.cands), acc),
  $case {$prop tag "with"}  $call marks_of ($call tval (t.base), acc),
  $case t acc
)) acc

// The marks below a depth, for a function's type once its body is done: its own
// parameters' marks would otherwise outlive it and name whatever is at that depth next.
$decl keep_below $func ($decl xs cints.node, $decl lim 0, $decl acc cints.node) $match xs (
  $case {$prop tag "cons"}
    $call keep_below ($call cints.val (xs.tail), lim,
        $if ($call lt (xs.head, lim)) ($call cints.cons (xs.head, acc)) acc),
  $case xs acc
)

$fwd unmark

$decl unmark_tys $func ($decl xs tys.node, $decl lim 0, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call unmark_tys ($call tys.val (xs.tail), lim,
        $call tys.cons ($call unmark (xs.head, lim), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)

$decl unmark_fields $func ($decl xs fields.node, $decl lim 0, $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call unmark_fields ($call fields.val (xs.tail), lim,
        $call fields.cons ($call field (xs.head.name, $call unmark (xs.head.ty, lim)), acc)),
  $case xs ($call fields.rev_free (acc, fields.nil))
)

$decl unmark $func ($decl t proto_ty, $decl lim 0) $match t (
  $case {$prop tag "func"}
    $call t_func_x ($call tys.val (t.params), $call unmark (t.result, lim), t.frame, t.rmut,
        $call cints.val (t.esc), $call keep_below ($call cints.val (t.marks), lim, cints.nil)),
  $case {$prop tag "trait"}
    $call t_trait_q ($call unmark_fields ($call fields.val (t.members), lim, fields.nil), t.frame,
        t.qual),
  $case {$prop tag "ref"}   $call t_ref_k (t.qual, $call unmark (t.inner, lim), t.kind),
  $case {$prop tag "block"}
    $call raw_block ($call unmark_fields ($call fields.val (t.fields), lim, fields.nil),
        $call props.val (t.props)),
  $case {$prop tag "group"} $call t_group ($call unmark_tys ($call tys.val (t.items), lim, tys.nil)),
  $case {$prop tag "array"} $call t_array_q ($call unmark (t.elem, lim), t.qual),
  $case {$prop tag "union"} $call t_union ($call unmark_tys ($call tys.val (t.members), lim, tys.nil)),
  $case {$prop tag "rec"}   $call t_rec ($call unmark (t.body, lim)),
  $case {$prop tag "with"}  $call t_with ($call unmark (t.base, lim), $call props.val (t.props)),
  $case t t
)

$decl t_func_esc $func ($decl ps tys.node, $decl r proto_ty, $decl fr P.boolean,
    $decl es cints.node, $decl mk cints.node)
  $call t_func_x (ps, r, fr, false, es, mk)

// The frame reference that makes a type frame-bound, for the diagnostic. A
// whole inferred type can be thousands of characters (§10.9: field order is
// the interface, so nothing is elided), and printing one to say "there is a
// `&` in here" helps nobody. This finds the offending reference so the message
// can show that instead.
$fwd first_frame

$decl first_frame_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl f   $call first_frame (xs.head, 0)
    $decl ret $if ($call same (f, t_bot)) ($call first_frame_tys (xs.tail, 0)) f
  }.ret,
  $case xs t_bot
)

$decl first_frame_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl f   $call first_frame (xs.head.ty, 0)
    $decl ret $if ($call same (f, t_bot)) ($call first_frame_fields (xs.tail, 0)) f
  }.ret,
  $case xs t_bot
)

$decl first_frame $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "ref"}
    $if ($call is_alloc (t.kind)) ($call first_frame (t.inner, 0)) t,
  // §7.3 keeps a closure's captures out of its type, so there is no reference
  // in here to point at — the flag is the whole record of it, and the type
  // itself is the most specific thing there is to name.
  $case {$prop tag "func"}  $if t.frame t t_bot,
  $case {$prop tag "block"} ($call first_frame_fields (t.fields, 0)),
  $case {$prop tag "group"} ($call first_frame_tys (t.items, 0)),
  $case {$prop tag "array"} ($call first_frame (t.elem, 0)),
  $case {$prop tag "union"} ($call first_frame_tys (t.members, 0)),
  $case {$prop tag "inter"} ($call first_frame_tys (t.members, 0)),
  $case {$prop tag "rec"}   ($call first_frame (t.body, 0)),
  $case {$prop tag "over"}  ($call first_frame_tys (t.cands, 0)),
  $case {$prop tag "trait"} $if t.frame t t_bot,
  $case {$prop tag "with"}  ($call first_frame (t.base, 0)),
  $case t t_bot
)

$decl close_var $func ($decl t proto_ty, $decl i 0)
  $call t_rec ($call remap (t, $call rop_abs (i), 0))

// §5.5 makes `μR. B(R)` and its one-step unrolling the same type, and every
// structural question about a type has to ask `unroll` first — so it is asked
// constantly. Answering means rebuilding the body with the binder substituted,
// and a big recursive type is a great deal of list: emitting `types.mpl`,
// 5,769 unrollings rebuilt **149 MB**, which was 68% of everything that run
// allocated and 46% of it in `cons` alone.
//
// A `rec` node is immutable, so its unrolling never changes. Keyed by `same`,
// which is what type identity means here anyway (§5.5 makes alpha-equivalence
// structural), so handing back the entry built for a structurally equal `rec`
// is handing back the same type.
//
// Except in its props' types, which `same` ignores and conformance and member calls
// read. So a `rec` still holding a placeholder anywhere — a prop's type included — is
// not stored: it is mid-knot, and a settled `rec` equal to it would be handed its stale
// members. A list wrapper built inside its own constructor is the case: its members
// answered the constructor's placeholder until it closed (STDLIB.md, D9). Only a miss
// pays for the walk, and a miss already rebuilds the whole body.
$fwd occurs_all
$fwd same_full

$decl unroll_ent   $func ($decl k proto_ty, $decl v proto_ty) { $decl key k  $decl val v }
$decl proto_unroll_ent $call unroll_ent (t_bot, t_bot)
$decl unrolls      $specialize P.list proto_unroll_ent
$decl unroll_cache $mut $alloc unrolls.node

$decl unroll_hit $func ($decl ok P.boolean, $decl v proto_ty) { $decl hit ok  $decl val v }

$decl unroll_find $func ($decl xs unrolls.node, $decl k proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($call same (xs.head.key, k))
        ($call unroll_hit (($union (true, false)), $call tval (xs.head.val)))
        ($call unroll_find (xs.tail, k)),
  $case xs ($call unroll_hit (($union (false, true)), t_bot))
)

// A `rec` with a class is found by it (`untable`): `same` is `cid == cid` when both have
// one, so this is the list's answer, and the scan with `same` was 11% of building the
// language server. One without (built outside the constructors) still goes through the list.
$decl untable $call array (nbuckets, cnents.node)
// The same for a `rec` holding a placeholder, which `untable` may not keep: an entry is its
// key's only when `same_full` says so, its props' types included, so a knot mid-way is
// answered for by itself and never by a settled `rec` of its class nor the reverse. Without
// it every unrolling of one was rebuilt, and a library template specialised at a type with
// derived members (`std/derive_test`, a `$derive` over a union in a list) took 4 GB.
$decl vnent       $func ($decl c 0, $decl k proto_ty, $decl t proto_ty) {
  $decl cid c  $decl key $alloc k  $decl ty $alloc t
}
$decl proto_vnent $call vnent (0, t_bot, t_bot)
$decl vnents      $specialize P.list proto_vnent
$decl vn_scan $func ($decl xs vnents.node, $decl c 0, $decl k proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.cid, c) $call same_full ($call tval (xs.head.key), k))
        xs ($call vn_scan ($call vnents.val (xs.tail), c, k)),
  $case xs xs
)
$decl vntable $call array (nbuckets, vnents.node)
$decl unroll_cid $func ($decl t proto_ty, $decl u0 proto_ty, $decl c 0) {
  $decl b   $call mod ($call div (c, 4), 16381)
  $decl f   $call cn_find (untable, b, c)
  $decl ret $match f (
      $case {$prop tag "cons"} ($call tval (f.head.ty)),
      $case f {
        $decl ph   $call occurs_all (t, -1)
        $decl g    $if ph ($call vn_scan ($call vnents.val ($call at (vntable, b)), c, t))
                       vnents.nil
        $decl ret2 $match g (
            $case {$prop tag "cons"} ($call tval (g.head.ty)),
            $case g {
              $decl u    $call subst_bnd (u0, 0, t)
              $decl put  $if ph
                  ($do ($set ($call at (vntable, b)) ($call vnents.cons ($call vnent (c, t, u),
                      $call vnents.val ($call at (vntable, b))))) ())
                  ($do ($call cn_put (untable, b, $call cnent (c, u))) ())
              $decl ret3 u
            }.ret3)
      }.ret2)
}.ret

$decl unroll $func ($decl t proto_ty) $match t (
  $case {$prop tag "rec"} $if ($call lt (-1, $call cid_of (t)))
    ($call unroll_cid (t, $call tval (t.body), $call cid_of (t))) {
    $decl f $call unroll_find (unroll_cache, t)
    $decl ret $if f.hit ($call tval (f.val)) {
      $decl u $call subst_bnd (t.body, 0, t)
      $decl s $set unroll_cache ($if ($call occurs_all (t, -1)) ($call unrolls.val (unroll_cache))
                  ($call unrolls.cons ($call unroll_ent (t, u), $call unrolls.val (unroll_cache))))
      $decl ret2 u
    }.ret2
  }.ret,
  $case t t
)
// `t` unrolled until it is not a `μ`, to be looked inside: ⊥ for a `μ` that never stops being
// one, `μX.X` above all — `$decl a a` in a block, whose field's type is its own placeholder,
// unrolls to itself, and a projection through it looped for ever. A `μ` whose body is a `μ`
// is legitimate (one binder nested in another) and takes a step per binder; 64 bounds them.
$decl unroll_struct $func ($decl t proto_ty, $decl k 0) $match t (
  $case {$prop tag "rec"}
    $if ($call lt (k, 64)) ($call unroll_struct ($call unroll (t), $call add (k, 1))) t_bot,
  $case t t
)

// §5.5: recursion must pass through storage.
//
// `μR.B` has a layout only if every occurrence of `R` is pointer-represented: a
// reference, an array element, or anywhere inside a function type — a function
// is two words whatever its signature, since §7.3 keeps captures out of the
// type. An occurrence held inline by a block field, a group element or a union
// member makes `size(R)` depend on itself, and no layout exists. The fix is
// `$new` at that position, which is the same rule as everywhere else: storage
// exists only where it was written.
$fwd unguarded

$decl unguarded_tys $func ($decl xs tys.node, $decl k 0) $match xs (
  $case {$prop tag "cons"} $if ($call unguarded (xs.head, k)) true ($call unguarded_tys (xs.tail, k)),
  $case xs false
)

$decl unguarded_fields $func ($decl xs fields.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call unguarded (xs.head.ty, k)) true ($call unguarded_fields (xs.tail, k)),
  $case xs false
)

$decl unguarded $func ($decl t proto_ty, $decl k 0) $match t (
  $case {$prop tag "bnd"}   $call eq_int (t.idx, k),
  // Pointer-represented, so the recursion is bounded from here down.
  $case {$prop tag "ref"}   false,
  $case {$prop tag "array"} false,
  $case {$prop tag "func"}  false,
  // A trait object is a reference (§6), so it guards too.
  $case {$prop tag "trait"} false,
  // Props have no layout, so only the base can hold the variable inline.
  $case {$prop tag "with"}  $call unguarded (t.base, k),
  // A nested binder shifts the index of the one being tested.
  $case {$prop tag "rec"}   $call unguarded (t.body, $call add (k, 1)),
  $case {$prop tag "block"} $call unguarded_fields (t.fields, k),
  $case {$prop tag "group"} $call unguarded_tys (t.items, k),
  $case {$prop tag "union"} $call unguarded_tys (t.members, k),
  $case {$prop tag "inter"} $call unguarded_tys (t.members, k),
  $case {$prop tag "over"}  $call unguarded_tys (t.cands, k),
  $case t false
)

// True when `t` is a recursive type reached without passing through storage.
$decl unguarded_rec $func ($decl t proto_ty) $match t (
  $case {$prop tag "rec"} $call unguarded (t.body, 0),
  $case t false
)

// ------------------------------------------------- the comparison state
//
// Amadio–Cardelli: a goal `A <: B` reached again under itself is *assumed*
// rather than re-proved, which is what makes an equirecursive type terminate.
// The assumption set holds goal pairs, and a pair is recognised by `same` —
// which works because binders are de Bruijn indices, so the unrolling of a
// recursive type is literally the same value whichever route reached it.
//
// A pair is only recorded where a goal can recur, which is only under a `rec`.
// Recording on every step was measured as the checker's dominant cost.

$decl goal_ent   $func ($decl x proto_ty, $decl y proto_ty) { $decl l x  $decl r y }
$decl proto_goal $call goal_ent (t_bot, t_bot)

// The assumptions are a stack in one array (RECLAIM.md): a context is where its `sub`'s start
// (`base`) and where its own end (`n`), and assuming a goal writes it at `n` — no cell, where a
// list consed one per goal and nothing freed it. A sibling branch has the same context, so it
// writes over what a finished one left, which the walk being strict makes sound; `sub` takes
// the stack's top (`goal_top`) on entry and puts it back on exit, so a `sub` reached from
// inside another would start above it.
$decl goal_arr $mut $alloc $call array (0, proto_goal)
$decl goal_top $mut $alloc 0
$decl actx $func ($decl b 0, $decl k 0) { $decl base b  $decl n k }

$decl proto_actx $call actx (0, 0)

$decl goal_val $func ($decl a $call array (0, proto_goal)) a
$decl goal_copy $func ($decl a $call array (0, proto_goal), $decl b $call array (0, proto_goal),
                       $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      ($do ($set ($call at (b, i)) ($call at (a, i))) ($call goal_copy (a, b, $call add (i, 1), n)))
      ()
// The array, with room at `n`.
$decl goal_room $func ($decl n 0) {
  $decl a   $call goal_val (goal_arr)
  $decl ret $if ($call lt (n, $call alen (a))) a {
      $decl b    $call array ($call add ($call mul ($call alen (a), 2), 16), proto_goal)
      $decl c    $call goal_copy (a, b, 0, $call alen (a))
      $decl f    $call raw_free ($call P.array_ptr (a))
      $decl w    $set goal_arr b
      $decl ret2 b
    }.ret2
}.ret
$decl with_goal $func ($decl st proto_actx, $decl x proto_ty, $decl y proto_ty) {
  $decl g   $call goal_room (st.n)
  $decl w   $set ($call at (g, st.n)) ($call goal_ent (x, y))
  $decl k   $call add (st.n, 1)
  $decl t   $if ($call lt ($call P.ival (goal_top), k)) ($set goal_top k) k
  $decl ret $call actx (st.base, k)
}.ret

// `and` is strict (§8), and the left components differ far more often than the
// right ones, so the cheap comparison has to be the one that can skip the other.
$decl mem_goal_at $func ($decl g $call array (0, proto_goal), $decl i 0, $decl n 0,
                         $decl x proto_ty, $decl y proto_ty)
  $if ($call lt (i, n))
      ($if ($and $call same (($call at (g, i)).l, x) $call same (($call at (g, i)).r, y))
          true
          ($call mem_goal_at (g, $call add (i, 1), n, x, y)))
      false
$decl mem_goal $func ($decl st proto_actx, $decl x proto_ty, $decl y proto_ty)
  $call mem_goal_at (goal_arr, st.base, st.n, x, y)

// --------------------------------------------------------------- subtyping
//
// §5.1. `sub` is coinductive: before descending it records the goal, and a
// repeated goal is assumed to hold. That is what terminates on recursive types
// — the assumption is discharged by the structure around it.

// Used by projection typing, not by subtyping: §5.1 matches fields by position
// now, but `e.name` still looks a field up by name (§4.6).
$decl find_field $func ($decl xs fields.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) ($call field (n, xs.head.ty)) ($call find_field (xs.tail,
        n)),
  $case xs ($call field ("", t_bot))
)

// Does `t` mention the bound variable at index `k`, counting binders on the way down?
// §6's object safety asks it of a member's type with `k = 0`, which is `Self`.
$fwd mentions_bnd

$decl mentions_tys $func ($decl xs tys.node, $decl k 0) $match xs (
  $case {$prop tag "cons"} $if ($call mentions_bnd ($call tval (xs.head), k)) true
      ($call mentions_tys (xs.tail, k)),
  $case xs false
)

$decl mentions_fields $func ($decl xs fields.node, $decl k 0) $match xs (
  $case {$prop tag "cons"} $if ($call mentions_bnd ($call tval (xs.head.ty), k)) true
      ($call mentions_fields (xs.tail, k)),
  $case xs false
)

$decl mentions_props $func ($decl xs props.node, $decl k 0) $match xs (
  $case {$prop tag "cons"} $if ($call mentions_bnd ($call tval (xs.head.ty), k)) true
      ($call mentions_props (xs.tail, k)),
  $case xs false
)

$decl mentions_bnd $func ($decl t proto_ty, $decl k 0) $match t (
  $case {$prop tag "bnd"}   $call eq_int (t.idx, k),
  $case {$prop tag "block"}
    $if ($call mentions_fields (t.fields, k)) true ($call mentions_props (t.props, k)),
  $case {$prop tag "group"} $call mentions_tys (t.items, k),
  $case {$prop tag "func"}
    $if ($call mentions_tys (t.params, k)) true ($call mentions_bnd (t.result, k)),
  $case {$prop tag "ref"}   $call mentions_bnd (t.inner, k),
  $case {$prop tag "array"} $call mentions_bnd (t.elem, k),
  $case {$prop tag "union"} $call mentions_tys (t.members, k),
  $case {$prop tag "inter"} $call mentions_tys (t.members, k),
  $case {$prop tag "over"}  $call mentions_tys (t.cands, k),
  $case {$prop tag "rec"}   $call mentions_bnd (t.body, $call add (k, 1)),
  $case {$prop tag "trait"} $call mentions_fields (t.members, $call add (k, 1)),
  $case {$prop tag "with"}
    $if ($call mentions_bnd (t.base, k)) true ($call mentions_props (t.props, k)),
  $case t false
)

// Does placeholder `i` occur anywhere in `t`, a prop's type included? `occurs` deliberately
// skips props' types — they are outside a block's identity — but a prototype that names
// itself only in a member's parameter (§4.10's "another value of its own type") has to
// close into a μ too, or `$traitsof` would find a placeholder where `Self` should be.
// `i` of -1 asks about any placeholder at all, which `unroll`'s memo needs; ids are never
// negative.

$decl occurs_all_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call occurs_all ($call tval (xs.head), i)) true
      ($call occurs_all_tys (xs.tail, i)),
  $case xs false
)

$decl occurs_all_fields $func ($decl xs fields.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call occurs_all ($call tval (xs.head.ty), i)) true
      ($call occurs_all_fields (xs.tail, i)),
  $case xs false
)

$decl occurs_all_props $func ($decl xs props.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call occurs_all ($call tval (xs.head.ty), i)) true
      ($call occurs_all_props (xs.tail, i)),
  $case xs false
)

$decl occurs_all $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "var"}   $if ($call eq_int (i, -1)) true ($call eq_int (t.id, i)),
  $case {$prop tag "block"}
    $if ($call occurs_all_fields (t.fields, i)) true ($call occurs_all_props (t.props, i)),
  $case {$prop tag "group"} $call occurs_all_tys (t.items, i),
  $case {$prop tag "func"}
    $if ($call occurs_all_tys (t.params, i)) true ($call occurs_all (t.result, i)),
  $case {$prop tag "ref"}   $call occurs_all (t.inner, i),
  $case {$prop tag "array"} $call occurs_all (t.elem, i),
  $case {$prop tag "union"} $call occurs_all_tys (t.members, i),
  $case {$prop tag "inter"} $call occurs_all_tys (t.members, i),
  $case {$prop tag "over"}  $call occurs_all_tys (t.cands, i),
  $case {$prop tag "rec"}   $call occurs_all (t.body, i),
  $case {$prop tag "trait"} $call occurs_all_fields (t.members, i),
  $case {$prop tag "with"}
    $if ($call occurs_all (t.base, i)) true ($call occurs_all_props (t.props, i)),
  $case t false
)

// Whether `a` and `b` are one term with every prop's type too, which `same` leaves out: what
// `vntable` keys a `rec` holding a placeholder by. Below a node where neither side holds a
// placeholder anywhere (`pa`) it is `same`, as `untable` takes it; an intersection's members
// are compared in place, so two orders of one set are a miss, never a wrong hit.
$decl same_full_tys $func ($decl xs tys.node, $decl ys tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call same_full ($call tval (xs.head), $call tval (ys.head)))
            ($call same_full_tys (xs.tail, ys.tail)) false,
      $case ys false),
  $case xs $match ys ($case {$prop tag "cons"} false, $case ys true)
)
$decl same_full_fields $func ($decl xs fields.node, $decl ys fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call same_full ($call tval (xs.head.ty), $call tval (ys.head.ty)))
            ($call same_full_fields (xs.tail, ys.tail)) false,
      $case ys false),
  $case xs $match ys ($case {$prop tag "cons"} false, $case ys true)
)
$decl same_full_props $func ($decl xs props.node, $decl ys props.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call same_full ($call tval (xs.head.ty), $call tval (ys.head.ty)))
            ($call same_full_props (xs.tail, ys.tail)) false,
      $case ys false),
  $case xs $match ys ($case {$prop tag "cons"} false, $case ys true)
)
// The children of two nodes `same` has called one, compared by `same_full`.
$decl same_kids $func ($decl a proto_ty, $decl b proto_ty) $match a (
  $case {$prop tag "block"} $match b (
      $case {$prop tag "block"}
        $if ($call same_full_fields (a.fields, b.fields)) ($call same_full_props (a.props, b.props))
            false,
      $case b false),
  $case {$prop tag "group"} $match b (
      $case {$prop tag "group"} $call same_full_tys (a.items, b.items), $case b false),
  $case {$prop tag "func"} $match b (
      $case {$prop tag "func"}
        $if ($call same_full_tys (a.params, b.params)) ($call same_full (a.result, b.result)) false,
      $case b false),
  $case {$prop tag "ref"} $match b (
      $case {$prop tag "ref"} $call same_full (a.inner, b.inner), $case b false),
  $case {$prop tag "array"} $match b (
      $case {$prop tag "array"} $call same_full (a.elem, b.elem), $case b false),
  $case {$prop tag "union"} $match b (
      $case {$prop tag "union"} $call same_full_tys (a.members, b.members), $case b false),
  $case {$prop tag "inter"} $match b (
      $case {$prop tag "inter"} $call same_full_tys (a.members, b.members), $case b false),
  $case {$prop tag "over"} $match b (
      $case {$prop tag "over"} $call same_full_tys (a.cands, b.cands), $case b false),
  $case {$prop tag "rec"} $match b (
      $case {$prop tag "rec"} $call same_full (a.body, b.body), $case b false),
  $case {$prop tag "trait"} $match b (
      $case {$prop tag "trait"} $call same_full_fields (a.members, b.members), $case b false),
  $case {$prop tag "with"} $match b (
      $case {$prop tag "with"}
        $if ($call same_full (a.base, b.base)) ($call same_full_props (a.props, b.props)) false,
      $case b false),
  $case a true
)
$decl same_full $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call not ($call same (a, b))) false
      ($if ($or $call has_pa (a, 0) $call has_pa (b, 0)) ($call same_kids (a, b)) true)

// Whether `i` occurs in the props of `t` itself, or of a block member when `t` is a union —
// where a prototype naming itself in a member's parameter puts it (§4.10). `occurs` cannot
// see it, since a prop is not layout; walking every type `close_rec` closes for it costs 5%
// of a self-emit, and nothing deeper is a prototype's own prop.
//
// A `μ` is seen through, because its body's props are still the type's own. A block built
// inside a recursive function — a list wrapper's `of` (STDLIB.md, D9) — closes twice: first
// over itself, when a member's default names it (§4.10), and then over the function's
// placeholder, which its members' results still mention. Without this the second close
// found nothing and the placeholder survived in every member's type.
$decl occurs_own_props_tys $func ($decl xs tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl h   $call tval (xs.head)
    $decl ret $match h (
        $case {$prop tag "block"}
          $if ($call occurs_all_props (h.props, i)) true ($call occurs_own_props_tys (xs.tail, i)),
        $case h ($call occurs_own_props_tys (xs.tail, i))
      )
  }.ret,
  $case xs false
)

$decl occurs_own_props $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "block"} $call occurs_all_props (t.props, i),
  $case {$prop tag "union"} $call occurs_own_props_tys ($call tys.val (t.members), i),
  $case {$prop tag "rec"}   $call occurs_own_props (t.body, i),
  $case t false
)
// A member's type with `self` for `Self` (§6): conformance instantiates it at the
// conforming type, and a projection off a trait object at the trait itself — which is
// §5.5's unrolling, the reason a trait is a binder. Bottom when there is no such member.
$decl trait_member $func ($decl t proto_ty, $decl nm "", $decl self proto_ty) $match t (
  $case {$prop tag "trait"} {
    $decl f   $call find_field ($call fields.val (t.members), nm)
    $decl ret $if ($call eq_str (f.name, "")) t_bot ($call subst_bnd ($call tval (f.ty), 0, self))
  }.ret,
  $case t t_bot
)

$decl find_prop $func ($decl xs props.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs.head ($call find_prop (xs.tail, n)),
  $case xs ($call prop_entry ("", $call cv_opaque (-1)))
)

// §4.12: `$impl`'s type — the base's with the override's props added. A block takes them
// into the block, since a block's props are where §5.1 and §6 look; anything else is a
// `with`, and an `$impl` over one adds to the same set rather than nesting.
$decl impl_ty $func ($decl b proto_ty, $decl ps props.node) {
  $decl u   $call tval ($call unroll (b))
  $decl ret $match u (
      $case {$prop tag "block"}
        ($call tval ($call t_block ($call fields.val (u.fields),
            $call props.reverse (ps, $call props.val (u.props))))),
      $case {$prop tag "with"}
        ($call tval ($call t_with ($call tval (u.base),
            $call props.reverse (ps, $call props.val (u.props))))),
      $case u ($call tval ($call t_with (b, ps)))
    )
}.ret

// §4.12a: `$override`'s type — the base's with each of its props that the override names
// replaced in place, by the override's. Nothing is added and nothing moves.
$decl override_props $func ($decl xs props.node, $decl ps props.node, $decl acc props.node)
  $match xs (
    $case {$prop tag "cons"} {
      $decl p   $call find_prop (ps, xs.head.name)
      $decl ret $call override_props ($call props.val (xs.tail), ps,
                    $call props.cons ($if ($call eq_str (p.name, "")) xs.head p, acc))
    }.ret,
    $case xs ($call props.reverse (acc, props.nil))
  )
$decl override_ty $func ($decl b proto_ty, $decl ps props.node) {
  $decl u   $call tval ($call unroll (b))
  $decl ret $match u (
      $case {$prop tag "block"}
        ($call tval ($call t_block ($call fields.val (u.fields),
            $call override_props ($call props.val (u.props), ps, props.nil)))),
      $case {$prop tag "with"}
        ($call tval ($call t_with ($call tval (u.base),
            $call override_props ($call props.val (u.props), ps, props.nil)))),
      $case u b
    )
}.ret
// The props a type carries, which an `$override` may replace: a block's, or a `with`'s.
$decl props_of $func ($decl b proto_ty) {
  $decl u   $call tval ($call unroll (b))
  $decl ret $match u (
      $case {$prop tag "block"} ($call props.val (u.props)),
      $case {$prop tag "with"}  ($call props.val (u.props)),
      $case u props.nil
    )
}.ret

// Whether a type already binds `nm` — a field or a prop — which an `$impl` adding a prop of
// that name would bind a second time (§4.1).
$decl binds_name $func ($decl b proto_ty, $decl nm "") {
  $decl u   $call tval ($call unroll (b))
  $decl ret $match u (
      $case {$prop tag "block"}
        $if ($call eq_str (($call find_field ($call fields.val (u.fields), nm)).name, ""))
            ($call not ($call eq_str (($call find_prop ($call props.val (u.props), nm)).name,
                "")))
            true,
      $case {$prop tag "with"}
        ($call not ($call eq_str (($call find_prop ($call props.val (u.props), nm)).name, ""))),
      $case u false
    )
}.ret

// The layout under a `with` (§4.12): what indexing and fields see.
$decl with_base $func ($decl t proto_ty) $match t (
  $case {$prop tag "with"} ($call tval (t.base)),
  $case t t
)

// The members a `$match` or a `$try` discriminates over (§4.7, §4.15), in §7.5's order.
// A `with` over a union is laid out as the union, so its discriminator is the union's — and
// each member keeps the props, so an arm's narrowed value still answers them and is still a
// subtype of the whole. Both passes ask this, so a member lowering interns is the one emit
// looks up.
$decl wrap_members $func ($decl xs tys.node, $decl ps props.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call wrap_members (xs.tail, ps, $call tys.cons ($call t_with ($call tval (xs.head), ps), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)
$decl match_members $func ($decl t proto_ty) {
  $decl u   $call tval ($call unroll (t))
  $decl ret $match u (
      $case {$prop tag "union"} ($call tys.val (u.members)),
      $case {$prop tag "with"} {
        $decl b    $call tval ($call unroll ($call tval (u.base)))
        $decl ps   $call props.val (u.props)
        $decl ret2 $match b (
            $case {$prop tag "union"} ($call wrap_members ($call tys.val (b.members), ps, tys.nil)),
            $case b ($call tys.cons (u, tys.nil))
          )
      }.ret2,
      $case u ($call tys.cons (u, tys.nil))
    )
}.ret

$fwd sub_seen

$decl subs_all_left $func ($decl xs tys.node, $decl b proto_ty, $decl st proto_actx) $match xs (
  $case {$prop tag "cons"}
    $if ($call sub_seen (xs.head, b, st)) ($call subs_all_left (xs.tail, b, st)) false,
  $case xs true
)

// §5.1: "for every prop of `T`, `S` has the same prop with the **same value**."
// Two blocks carrying *different* tags can therefore never be related, and that
// is decidable by reading one prop. Without this, matching a block against a
// seventeen-member union descends into all seventeen.
$decl tag_of $func ($decl t proto_ty) $match t (
  $case {$prop tag "block"} {
    $decl p  $call find_prop (t.props, "tag")
    $decl cv p.value
    $decl ret $match cv (
        $case {$prop tag "cstr"} cv.v,
        $case cv ""
      )
  }.ret,
  $case t ""
)

$decl kind_of $func ($decl t proto_ty) $match t (
  $case {$prop tag "rec"}    "rec",
  $case {$prop tag "var"}    "var",
  $case {$prop tag "bnd"}    "bnd",
  $case {$prop tag "union"}  "union",
  $case {$prop tag "inter"}  "inter",
  $case {$prop tag "block"}  "block",
  $case {$prop tag "group"}  "group",
  $case {$prop tag "func"}   "func",
  $case {$prop tag "ref"}    "ref",
  $case {$prop tag "array"}  "array",
  $case {$prop tag "trait"}  "trait",
  $case {$prop tag "with"}   "with",
  $case {$prop tag "bottom"} "!",
  $case t ($call show (t))
)

$decl desc $func ($decl t proto_ty) {
  $decl k  $call kind_of (t)
  $decl tg $call tag_of (t)
  $decl ret $if ($call eq_str (tg, "")) k
                ($call concat (k, $call concat ("[", $call concat (tg, "]"))))
}.ret

// `&` plus a one-word description of what it points at — enough to recognise
// the storage without rendering the whole type.
$decl show_frame $func ($decl t proto_ty) $match t (
  $case {$prop tag "ref"}
    $call concat ($call show_qual (t.qual, t.kind), $call desc (t.inner)),
  $case {$prop tag "func"}  "a reference captured by a closure",
  $case {$prop tag "trait"} "a trait object referring to frame storage",
  $case t ($call desc (t))
)

$decl tags_differ $func ($decl a proto_ty, $decl b proto_ty) {
  $decl ta $call tag_of (a)
  $decl tb $call tag_of (b)
  $decl ret $and $and $call not ($call eq_str (ta, ""))
                      $call not ($call eq_str (tb, ""))
                 $call not ($call eq_str (ta, tb))
}.ret

$decl subst_members $func ($decl xs tys.node, $decl r proto_ty, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call subst_members (xs.tail, r, $call tys.cons ($call subst_bnd (xs.head, 0, r), acc)),
  $case xs acc
)

$decl subs_any_right $func ($decl a proto_ty, $decl ys tys.node, $decl st proto_actx) $match ys (
  $case {$prop tag "cons"}
    $if ($call tags_differ (a, ys.head)) ($call subs_any_right (a, ys.tail, st))
    ($if ($call sub_seen (a, ys.head, st)) true ($call subs_any_right (a, ys.tail, st))),
  $case ys false
)

$decl subs_all_right $func ($decl a proto_ty, $decl ys tys.node, $decl st proto_actx) $match ys (
  $case {$prop tag "cons"}
    $if ($call sub_seen (a, ys.head, st)) ($call subs_all_right (a, ys.tail, st)) false,
  $case ys true
)

$decl subs_any_left $func ($decl xs tys.node, $decl b proto_ty, $decl st proto_actx) $match xs (
  $case {$prop tag "cons"}
    $if ($call sub_seen (xs.head, b, st)) true ($call subs_any_left (xs.tail, b, st)),
  $case xs false
)

// Elementwise, same arity (§5.1 for groups).
// §5.1's group rule: `ys` is a prefix of `xs`, elementwise.
$decl subs_prefix $func ($decl xs tys.node, $decl ys tys.node, $decl st proto_actx) $match ys (
  $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $if ($call sub_seen (xs.head, ys.head, st)) ($call subs_prefix (xs.tail, ys.tail, st))
            false,
      $case xs false
    ),
  $case ys true
)

// §2.3 with §5.1: `(T, …) <: T`.
$decl sub_first $func ($decl xs tys.node, $decl b proto_ty, $decl st proto_actx) $match xs (
  $case {$prop tag "cons"} $call sub_seen (xs.head, b, st),
  $case xs false
)

// Contravariant in parameters (§5.1 for functions): the *argument* side flips.
$decl subs_zip_flipped $func ($decl xs tys.node, $decl ys tys.node, $decl st proto_actx) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call sub_seen (ys.head, xs.head, st)) ($call subs_zip_flipped (xs.tail, ys.tail,
            st)) false,
      $case ys false
    ),
  $case xs ($call tys.is_nil (ys))
)

// Prefix and depth (§5.1): `T`'s fields must be an ordered *prefix* of `S`'s —
// same names at the same positions, each at a subtype. Running out of required
// fields means the prefix is satisfied; running out of `S`'s fields first means
// `T` demands more than `S` has.
$decl sub_fields $func ($decl s fields.node, $decl want fields.node,
    $decl st proto_actx) $match want (
  $case {$prop tag "cons"} $match s (
      $case {$prop tag "cons"}
        $if ($and $call eq_str (s.head.name, want.head.name)
                  $call sub_seen (s.head.ty, want.head.ty, st))
            ($call sub_fields (s.tail, want.tail, st))
            false,
      $case s false
    ),
  $case want true
)

// §5.1: "for every prop of `T`, `S` has the same prop with the **same value**."
// This is the tag test, at the type level.
$decl sub_props $func ($decl s props.node, $decl want props.node) $match want (
  $case {$prop tag "cons"} {
    $decl p $call find_prop (s, want.head.name)
    $decl ret $if ($call eq_str (p.name, ""))
        false
        ($if ($call cv_eq (p.value, want.head.value)) ($call sub_props (s, want.tail)) false)
  }.ret,
  $case want true
)

// §5.3: `&T <: &mut T <: &const T`. `&T` and `&mut T` are invariant in `T`;
// only `&const T` is covariant, which is why structural width subtyping on
// storage is available exclusively through read-only views.
// Parameters are declared at the *ref* shape, not at the whole type union:
// §3.4 makes a default fix its parameter's type, and a `$match` arm's narrowing
// does not cross a call boundary. `$call t_ref …` is the example expression
// whose type is exactly the member this function handles.
$decl proto_ref $call t_ref ("", proto_ty)

// §5.3: "Kind is a second dimension, orthogonal to the qualifier: `&^T <: &T`."
// Allocated storage outlives every scope, so it goes wherever frame storage
// does and never the reverse.
$decl sub_kind $func ($decl a "", $decl b "")
  $if ($call is_alloc (b)) ($call is_alloc (a)) true

// §5.3: `&const` is covariant only where the subtype's value *is* the supertype's — read
// through the same pointer, every field at the same offset — since a coercion through a
// reference changes nothing but the pointer's type (§7.4). So: the same type; `()` and `⊥`;
// a block or group whose prefix does, field by field; `true` or `false` as `Bool`, whose
// value is its discriminator; a `with` as its base; and a reference or an array, one pointer
// whatever it reaches. A member is not its union (a union carries a tag the member lacks),
// nor is a union a wider one (§7.5 numbers its members), nor a function or trait object of
// another type — each of those is a conversion of the value, which a pointer cannot carry.
$fwd repr_up
$decl repr_fields $func ($decl xs fields.node, $decl ys fields.node, $decl d 0) $match ys (
  $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $if ($and $call eq_str (xs.head.name, ys.head.name)
                  $call repr_up ($call tval (xs.head.ty), $call tval (ys.head.ty), d))
            ($call repr_fields ($call fields.val (xs.tail), $call fields.val (ys.tail), d))
            false,
      $case xs false),
  $case ys true
)
$decl repr_items $func ($decl xs tys.node, $decl ys tys.node, $decl d 0) $match ys (
  $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $if ($call repr_up ($call tval (xs.head), $call tval (ys.head), d))
            ($call repr_items ($call tys.val (xs.tail), $call tys.val (ys.tail), d)) false,
      $case xs false),
  $case ys true
)
$decl is_tag_bool $func ($decl t proto_ty)
  $if ($call same (t, t_true)) true ($call same (t, t_false))
$decl repr_up $func ($decl a proto_ty, $decl b proto_ty, $decl d 0)
  $if ($call same (a, b)) true
  ($if ($call lt (16, d)) false {
    $decl au   $call tval ($call unroll (a))
    $decl bu   $call tval ($call unroll (b))
    $decl d2   $call add (d, 1)
    $decl ret2 $match bu (
        $case {$prop tag "unit"} true,
        $case {$prop tag "with"} ($call repr_up (a, $call tval (bu.base), d2)),
        $case bu $match au (
            $case {$prop tag "bottom"} true,
            $case {$prop tag "with"} ($call repr_up ($call tval (au.base), b, d2)),
            $case {$prop tag "block"} $match bu (
                $case {$prop tag "block"}
                  ($call repr_fields ($call fields.val (au.fields),
                                      $call fields.val (bu.fields), d2)),
                $case bu false),
            $case {$prop tag "group"} $match bu (
                $case {$prop tag "group"}
                  ($call repr_items ($call tys.val (au.items), $call tys.val (bu.items), d2)),
                $case bu false),
            $case {$prop tag "ref"} $match bu ($case {$prop tag "ref"} true, $case bu false),
            $case {$prop tag "array"} $match bu ($case {$prop tag "array"} true, $case bu false),
            $case au $if ($call same (bu, t_bool)) ($call is_tag_bool (au)) false))
  }.ret2)

// An invariant position: the same type, which is the same term — or, while `canon` asks
// (`equi_on`), the same up to §5.5.
$decl inv_eq $func ($decl a proto_ty, $decl b proto_ty, $decl st proto_actx)
  $if ($call same (a, b)) true
      ($if ($and equi_on $call sub_seen (a, b, st)) ($call sub_seen (b, a, st)) false)

$decl sub_ref $func ($decl a proto_ref, $decl b proto_ref, $decl st proto_actx)
  $if ($call not ($call sub_kind (a.kind, b.kind))) false
  ($if ($call eq_str (b.qual, "const"))
       ($if ($call sub_seen (a.inner, b.inner, st))
            ($call repr_up ($call tval (a.inner), $call tval (b.inner), 0)) false)
  ($if ($call eq_str (b.qual, "mut"))
       ($if ($call eq_str (a.qual, "const")) false ($call inv_eq (a.inner, b.inner, st)))
       ($if ($call eq_str (a.qual, "")) ($call inv_eq (a.inner, b.inner, st)) false)))

// §6: a trait object's type is a supertype of every type that conforms to it. A member
// is met by a prop of the same name whose *type* — `ty`, which `same_props` ignores — is a
// subtype of the member's with the conforming type for `Self`. Values are never compared:
// a trait says what a value can be used for, not what it is (a tag is `$match`'s concern).
$decl conforms $func ($decl ps props.node, $decl ms fields.node, $decl self proto_ty,
                      $decl b proto_ty, $decl st proto_actx) $match ms (
  $case {$prop tag "cons"} {
    $decl p   $call find_prop (ps, ms.head.name)
    $decl ret $if ($call eq_str (p.name, "")) false
        ($if ($call sub_seen ($call tval (p.ty), $call trait_member (b, ms.head.name, b), st))
             ($call conforms (ps, $call fields.val (ms.tail), self, b, st)) false)
  }.ret,
  $case ms true
)

// A trait against a trait: width, unordered. Index 0 is each trait itself, so a member
// naming its own trait compares as the two traits do (§5.5's assumption, in `sub_seen`).
$decl members_sub $func ($decl xs fields.node, $decl ms fields.node, $decl st proto_actx)
    $match ms (
  $case {$prop tag "cons"} {
    $decl f   $call find_field (xs, ms.head.name)
    $decl ret $if ($call eq_str (f.name, "")) false
        ($if ($call sub_seen ($call tval (f.ty), $call tval (ms.head.ty), st))
             ($call members_sub (xs, $call fields.val (ms.tail), st)) false)
  }.ret,
  $case ms true
)

// A μ around a trait is a trait type too (TRAITS.md, design point 7): one that names itself.
$decl is_trait_node $func ($decl b proto_ty) $match b ($case {$prop tag "trait"} true, $case b false)
$decl is_trait $func ($decl t proto_ty) $match t (
  $case {$prop tag "trait"} true,
  $case {$prop tag "rec"} $call is_trait_node ($call tval (t.body)),
  $case t false
)

// §6: a mutable trait object stands where a read-only one is expected, never the reverse —
// §5.3's `&mut T <: &const T` for the referent it is.
$decl sub_tqual $func ($decl a "", $decl b "") $if ($call eq_str (b, "")) true ($call eq_str (a, b))

// A trait is its props' signatures **as written** (TRAITS.md): nothing is abstracted, so a
// parameter defaulted to the declaring name is that concrete type in the trait, and every
// implementation has one shape. A trait is still a binder — index 0 is the trait itself,
// which a trait naming itself needs (§5.5) — so each member type goes under it shifted.
$decl trait_members_of $func ($decl xs props.node, $decl acc fields.node) $match xs (
  $case {$prop tag "cons"}
    $call trait_members_of ($call props.val (xs.tail), $call fields.cons (
        $call field (xs.head.name, $call remap ($call tval (xs.head.ty), $call rop_shift (1), 0)),
        acc)),
  $case xs acc
)

// §4.13: the trait of a value of type `t` — its props' signatures, as written (TRAITS.md) —
// with the object's kind and qualifier (§6). ⊥ for a type with no props to take: both
// passes ask, and lowering derives what inference solved, so the two must agree.
$decl trait_of $func ($decl t proto_ty, $decl fr P.boolean, $decl q "") $match t (
  // A μ is read as its unrolling, so its props mention the μ itself, closed — the concrete
  // recursive type, as written, rather than a bound variable of the μ.
  $case {$prop tag "rec"} {
    // `tval`: `unroll` is in a group still being solved here, so its result is §5.5's
    // placeholder, which a `$match` would narrow to and nothing could project from.
    $decl b   $call tval ($call unroll (t))
    $decl ret $match b (
        $case {$prop tag "block"}
          ($call t_trait_q ($call trait_members_of ($call props.val (b.props), fields.nil), fr, q)),
        $case b t_bot
      )
  }.ret,
  $case {$prop tag "block"}
    ($call t_trait_q ($call trait_members_of ($call props.val (t.props), fields.nil), fr, q)),
  // §4.12's non-block base with props added: its props are the members too.
  $case {$prop tag "with"}
    ($call t_trait_q ($call trait_members_of ($call props.val (t.props), fields.nil), fr, q)),
  $case t t_bot
)

// The same trait read-only, which is what a value conforming by itself is checked against:
// the value is not storage, so only the read-only object can be made from it.
$decl trait_ro $func ($decl b proto_ty) $match b (
  $case {$prop tag "trait"} ($call tval ($call t_trait_fr ($call fields.val (b.members), b.frame))),
  $case b b
)

$decl sub_trait $func ($decl a proto_ty, $decl b proto_ty, $decl st proto_actx) $match b (
  $case {$prop tag "trait"} $match a (
      $case {$prop tag "trait"}
        $if ($call sub_tqual (a.qual, b.qual))
            ($call members_sub ($call fields.val (a.members), $call fields.val (b.members), st))
            false,
      $case {$prop tag "block"}
        $if ($call eq_str (b.qual, ""))
            ($call conforms ($call props.val (a.props), $call fields.val (b.members), a, b, st))
            false,
      $case {$prop tag "with"}
        $if ($call eq_str (b.qual, ""))
            ($call conforms ($call props.val (a.props), $call fields.val (b.members), a, b, st))
            false,
      // A trait object refers to its value (§6), so a reference to a conforming value
      // conforms — the coercion takes the pointer it already is. Only `$mut` storage
      // makes a mutable one.
      $case {$prop tag "ref"}
        $if ($call sub_tqual (a.qual, b.qual))
            ($call sub_seen ($call tval (a.inner), $call trait_ro (b), st)) false,
      $case {$prop tag "inter"} $call subs_any_left (a.members, b, st),
      $case a false
    ),
  $case b false
)

// §5.1: every type is a subtype of `()`, the empty prefix — asked first, since it holds
// whatever `a` is. `{}` needs no case: the block rule's empty prefix gives it.
$decl sub_step $func ($decl a proto_ty, $decl b proto_ty, $decl st proto_actx) $match b (
  $case {$prop tag "unit"} true,
  $case b $match a (
  // §3.6: ⊥ is a subtype of everything.
  $case {$prop tag "bottom"} true,
  // Assume the goal, then unroll one step (§5.5 is equirecursive, so the
  // unrolled type *is* the folded one). The assumption is what stops the
  // unrolling — a type whose expansion reaches the same goal is proved, not
  // re-entered. A placeholder is left to fall through to `false`: it is
  // unrelated to everything but itself, which `same` decided already.
  $case {$prop tag "rec"}
    $if ($call mem_goal (st, a, b)) true
        ($call sub_seen ($call unroll (a), b, $call with_goal (st, a, b))),
  $case {$prop tag "union"}  $call subs_all_left (a.members, b, st),
  $case a $match b (
      $case {$prop tag "rec"}
        $if ($call mem_goal (st, a, b)) true
            ($call sub_seen (a, $call unroll (b), $call with_goal (st, a, b))),
      // §4.12: a `with` is a subtype of its base, so of a union its base is a subtype of —
      // which no single member need be: `with (<ok, err>, P)` is in no member of `<ok, err>`.
      $case {$prop tag "union"}
        $if ($call subs_any_right (a, b.members, st)) true ($match a (
            $case {$prop tag "with"} $call sub_seen (a.base, b, st),
            $case a false
          )),
      $case {$prop tag "inter"} $call subs_all_right (a, b.members, st),
      $case b $if ($call is_trait (b)) ($call sub_trait (a, b, st)) ($match a (
          $case {$prop tag "inter"} $call subs_any_left (a.members, b, st),
          // §4.12 by §5.1's block rule: the props are an addition, so forgetting some is a
          // subtype — down to the base itself — and the ones kept must keep their values.
          $case {$prop tag "with"} $match b (
              $case {$prop tag "with"}
                $if ($call sub_seen (a.base, b.base, st)) ($call sub_props (a.props, b.props))
                    false,
              $case b ($call sub_seen (a.base, b, st))
            ),
          $case {$prop tag "block"} $match b (
              $case {$prop tag "block"}
                $if ($call sub_fields (a.fields, b.fields, st))
                    ($call sub_props (a.props, b.props)) false,
              $case b false
            ),
          // §5.1: groups subtype by prefix, as blocks do — `(S₁, …, Sₙ) <: (T₁, …, Tₘ)` when
          // `m ≤ n` and each `Sᵢ <: Tᵢ` — and with §2.3's `(T)` being `T`, a group is a
          // subtype of its first element. A parameter list is not a group value and stays
          // exact: the `func` case below compares it with `subs_zip_flipped`.
          $case {$prop tag "group"} $match b (
              $case {$prop tag "group"} $call subs_prefix (a.items, b.items, st),
              $case b $call sub_first ($call tys.val (a.items), b, st)
            ),
          $case {$prop tag "func"} $match b (
              // §4.10: a function that needs a mutable receiver cannot stand where one that
              // does not is expected — it would be called through a read-only one.
              $case {$prop tag "func"}
                $if ($or $and a.rmut $call not (b.rmut)
                     $or $call not ($call ci_subset ($call cints.val (a.esc),
                            $call cints.val (b.esc)))
                         $if ($call ci_mem ($call cints.val (a.esc), 2000))
                             ($call not ($call ci_mem ($call cints.val (b.esc), 2000)))
                             ($call ci_mem ($call cints.val (b.esc), 2000))) false
               ($if ($call subs_zip_flipped (a.params, b.params, st))
                    ($call sub_seen (a.result, b.result, st)) false),
              $case b false
            ),
          $case {$prop tag "ref"} $match b (
              $case {$prop tag "ref"} $call sub_ref (a, b, st),
              $case b false
            ),
          $case {$prop tag "array"} $match b (
              // Element type is invariant: an array's references are `&mut`. Its elements
              // may be written through `[T]` and only read through `const [T]` (§8), so
              // `[T] <: const [T]` and not the other way.
              $case {$prop tag "array"}
                $if ($or $call eq_str (a.qual, b.qual) $call eq_str (b.qual, "const"))
                    ($call inv_eq (a.elem, b.elem, st)) false,
              $case b false
            ),
          // Base types are unrelated (§5.1) and equality was already checked,
          // so anything left over is not a subtype.
          $case a false
        ))
    )
))

// Indented by the number of assumptions in scope, which is how deep into
// recursive types the goal sits — and needs no counter to restore afterwards,
// which is what let the trace keep its tail calls.
$decl trace_line $func ($decl s "", $decl ind 0) {
  $decl n $call P.ival (tbudget)
  $decl ret $if ($call lt (0, n))
      ($do ($set tbudget ($call isub (n, 1)))
           ($do ($call print ($call concat ($call spaces (ind, ""), s)))
                ($call print "\n")))
      ()
}.ret

$decl sub_seen $func ($decl a proto_ty, $decl b proto_ty, $decl st proto_actx)
  // §4.8b: `$do` runs the trace line for effect and leaves the check itself in
  // tail position. A block would not — §7.7 says a call inside a block is never
  // in tail position — and this recursion is eliminated everywhere else, so
  // instrumenting it with a block did not slow the check down, it changed its
  // space complexity: ~170 frames became 23000, deep enough to hit the depth
  // guard and change which checks succeeded. That is the reason `$do` exists.
  //
  // The flag is read directly rather than through a helper: this is the
  // hottest path in the checker.
  $if trace_on
      ($do ($call trace_line ($call concat ($call desc (a), $call concat (" <: ", $call desc (b))),
                              $call isub (st.n, st.base)))
           ($if ($call same (a, b)) true ($call sub_step (a, b, st))))
      ($if ($call same (a, b)) true ($call sub_step (a, b, st)))

$decl sub $func ($decl a proto_ty, $decl b proto_ty) {
  $decl b0  $call P.ival (goal_top)
  $decl ret $call sub_seen (a, b, $call actx (b0, b0))
  $decl w   $set goal_top b0
}.ret

// Why `a <: b` failed, when the answer is §5.3's representation rule and not the types: a
// reference to a subtype that a pointer cannot read as the supertype — at the top, or in the
// first field or item of a block or group that fails, named by its path as a projection would
// name it (`r`, `1.r`). "" otherwise, so a caller can always append it.
$decl why_text "the value would be a subtype, but a pointer to one is not a pointer to the other: pass the value (§5.3)"
$decl why_at $func ($decl path "")
  $if ($call eq_str (path, "")) ($call concat ("; ", why_text))
      ($call concat ("; in '", $call concat (path, $call concat ("', ", why_text))))
$decl why_dot $func ($decl path "", $decl step "")
  $if ($call eq_str (path, "")) step ($call concat (path, $call concat (".", step)))
$fwd why_path
$decl why_fields $func ($decl xs fields.node, $decl ys fields.node, $decl path "") $match ys (
  $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $if ($call not ($call eq_str (xs.head.name, ys.head.name))) ""
        ($if ($call sub ($call tval (xs.head.ty), $call tval (ys.head.ty)))
             ($call why_fields ($call fields.val (xs.tail), $call fields.val (ys.tail), path))
             ($call why_path ($call tval (xs.head.ty), $call tval (ys.head.ty),
                              $call why_dot (path, ys.head.name)))),
      $case xs ""),
  $case ys ""
)
$decl why_items $func ($decl xs tys.node, $decl ys tys.node, $decl path "", $decl k 0) $match ys (
  $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $if ($call sub ($call tval (xs.head), $call tval (ys.head)))
            ($call why_items ($call tys.val (xs.tail), $call tys.val (ys.tail), path,
                              $call add (k, 1)))
            ($call why_path ($call tval (xs.head), $call tval (ys.head),
                             $call why_dot (path, $call int_to_str (k)))),
      $case xs ""),
  $case ys ""
)
$decl why_path $func ($decl a proto_ty, $decl b proto_ty, $decl path "") $match b (
  $case {$prop tag "ref"} $match a (
      $case {$prop tag "ref"}
        $if ($and $and $call eq_str (b.qual, "const") $call sub_kind (a.kind, b.kind)
                  $call sub ($call tval (a.inner), $call tval (b.inner))) ($call why_at (path)) "",
      $case a ""),
  $case {$prop tag "block"} $match a (
      $case {$prop tag "block"}
        $call why_fields ($call fields.val (a.fields), $call fields.val (b.fields), path),
      $case a ""),
  $case {$prop tag "group"} $match a (
      $case {$prop tag "group"}
        $call why_items ($call tys.val (a.items), $call tys.val (b.items), path, 0),
      $case a ""),
  $case b ""
)
$decl why_not $func ($decl a proto_ty, $decl b proto_ty) $call why_path (a, b, "")

// Re-run a check that has already failed, printing the goal tree. A no-op
// unless the driver asked for it.
$decl explain $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call not ($call bval (want_trace))) () {
    // Every level is printed now, under a line budget: with the recursion's
    // tail calls intact the trace costs no stack, so there is no reason to
    // stop at the shallow goals. The innermost failing goal is the deepest
    // indented line the tree reaches.
    $decl hdr $call print "--- why not a subtype:\n"
    $decl b1  $set tbudget 400
    $decl on  $set trace_on true
    $decl r   $call sub (a, b)
    $decl off $set trace_on false
    $decl ret ()
  }.ret

// ------------------------------------------------------ lattice operations
//
// §5.2: widening never occurs, so `join` is used where the language forms a
// union — `$if`, `$match`, `$try`'s error set — and nowhere else.

$decl is_base $func ($decl t proto_ty) $match t (
  $case {$prop tag "int"}   true,
  $case {$prop tag "float"} true,
  $case {$prop tag "u8"}    true,
  $case {$prop tag "str"}   true,
  $case t false
)

// §5.3a: `frame` is not part of a type's identity, so of two equal types the one kept
// need not be the frame-bound one — `$if c ($traitsof loc) ($traitsof tri)` kept the
// second arm's and let a trait object over this call's own `loc` be returned. A join is
// frame-bound if either side is.
//
// §3.6: a union does not absorb a member of another **layout**. A join keeps every type it
// is given whose layout differs — `$if c 5 ()` is `<Int, ()>`, `$if c {a, b} {a}` is
// `<{a, b}, {a}>`, `{tag ok}` and `{tag ok, v}` stay two — so each value keeps the layout it
// was built with and its own discriminator (§7.5). What merges: the same type written
// twice, a union inside a union, and a member that differs from another only in the types
// of its fields or items and is a subtype of it — `{v: false}` into `{v: Bool}` — since
// that coercion changes no stored data and so loses nothing a `$match` could recover. A `μ`
// is read through its unrolling (§5.5), so a list's cons cell joined with the list is the
// list, and a constructor's narrowed record joined with the declared type is that type.
$decl join_set $func ($decl t proto_ty) {
  $decl u   $match t ($case {$prop tag "rec"} ($call tval ($call unroll (t))), $case t t)
  $decl ret $match u ($case {$prop tag "union"} ($call tys.val (u.members)),
                      $case u ($call tys.cons (t, tys.nil)))
}.ret

// One type, up to §5.5: `same` compares terms, and a member written out — `{tag ref, inner
// &^<…>}` — is the μ's own member spelt with its unrolling. Members are never unions (§3.6
// flattens them), and for anything else mutual subtyping is equality (§5.1).
$decl eq_up $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call same (a, b)) true ($if ($call sub (a, b)) ($call sub (b, a)) false)

$decl names_eq $func ($decl xs fields.node, $decl ys fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call eq_str (xs.head.name, ys.head.name))
            ($call names_eq ($call fields.val (xs.tail), $call fields.val (ys.tail))) false,
      $case ys false),
  $case xs ($call fields.is_nil (ys))
)
// §3.6's layout, the outermost level only: what a value of the type occupies and how
// `$match` tells it apart — field names and props for a block, the count for a group or a
// function's parameters; a reference, a trait object or an array is one shape whatever it
// refers to. Anything else is only itself.
$decl same_layout $func ($decl a proto_ty, $decl b proto_ty) $match a (
  $case {$prop tag "block"} $match b (
      $case {$prop tag "block"}
        $if ($call names_eq ($call fields.val (a.fields), $call fields.val (b.fields)))
            ($call same_props ($call props.val (a.props), $call props.val (b.props))) false,
      $case b false),
  $case {$prop tag "group"} $match b (
      $case {$prop tag "group"}
        $call eq_int ($call tys.length ($call tys.val (a.items), 0),
                      $call tys.length ($call tys.val (b.items), 0)),
      $case b false),
  $case {$prop tag "with"} $match b (
      $case {$prop tag "with"}
        $if ($call same_layout ($call tval (a.base), $call tval (b.base)))
            ($call same_props ($call props.val (a.props), $call props.val (b.props))) false,
      $case b false),
  $case {$prop tag "ref"}   $match b ($case {$prop tag "ref"} true, $case b false),
  $case {$prop tag "trait"} $match b ($case {$prop tag "trait"} true, $case b false),
  $case {$prop tag "array"} $match b ($case {$prop tag "array"} true, $case b false),
  $case {$prop tag "func"} $match b (
      $case {$prop tag "func"}
        $call eq_int ($call tys.length ($call tys.val (a.params), 0),
                      $call tys.length ($call tys.val (b.params), 0)),
      $case b false),
  $case a ($call same (a, b))
)

// Whether member `t` adds nothing beside member `m`: it is `m`, or joins into it — reading a
// `μ` member through the members of its unrolling. A union cannot be flattened through a `μ`
// (§3.6), so a member may be a `μ` whose unrolling holds one unrolling back to the first;
// `seen` is the `μ`s already entered, and meeting one again answers no.
$fwd absorbed_in
$decl absorbed_any_in $func ($decl t proto_ty, $decl ms tys.node, $decl seen tys.node) $match ms (
  $case {$prop tag "cons"}
    $if ($call absorbed_in (t, ms.head, seen)) true
        ($call absorbed_any_in (t, $call tys.val (ms.tail), seen)),
  $case ms false
)
$decl absorbed_in $func ($decl t proto_ty, $decl m proto_ty, $decl seen tys.node)
  $if ($call eq_up (t, m)) true
      ($match m (
          $case {$prop tag "rec"}
            $if ($call mem_ty (seen, m)) false
                ($call absorbed_any_in (t, $call join_set (m), $call tys.cons (m, seen))),
          $case m ($if ($call same_layout (t, m)) ($call sub (t, m)) false)))
$decl absorbed $func ($decl t proto_ty, $decl m proto_ty) $call absorbed_in (t, m, tys.nil)
$decl absorbed_any $func ($decl t proto_ty, $decl ms tys.node)
  $call absorbed_any_in (t, ms, tys.nil)

// Member `t` into the members so far: dropped when one of them takes it; taking the place of
// any it would take; otherwise added.
$decl keep_unless $func ($decl h proto_ty, $decl t proto_ty, $decl acc tys.node) $match h (
  $case {$prop tag "rec"} ($call tys.cons (h, acc)),
  $case h ($if ($call absorbed (h, t)) acc ($call tys.cons (h, acc)))
)
// `xs` is the join's own list (`join_union`), and its cells are given back as they are read.
$fwd drop_absorbed
$decl drop_at $func ($decl xs tys.node, $decl a 0, $decl t proto_ty, $decl acc tys.node)
  $do ($call raw_free (a)) ($call drop_absorbed (xs, t, acc))
$decl drop_absorbed $func ($decl xs tys.node, $decl t proto_ty, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_at ($call tys.val (xs.tail), $call box_ptr (xs.tail), t,
        $call keep_unless (xs.head, t, acc)),
  $case xs acc
)
// §3.6's siblings: two members of one layout, neither a subtype of the other — `{v: false}`
// and `{v: true}` — are one member whose fields are joined, `{v: Bool}`, when every joined
// field keeps the representation of both (§5.3's `repr_up`), so the coercion still changes
// no stored data. `{v: Int}` and `{v: Str}` stay two: `<Int,Str>` is stored differently from
// either, and a value's own discriminator is what tells the two apart.
$fwd join
$decl sib_pair $func ($decl x proto_ty, $decl y proto_ty, $decl j proto_ty)
  $if ($call repr_up (x, j, 0)) ($call repr_up (y, j, 0)) false
$decl sib_ok $func ($decl x proto_ty, $decl y proto_ty) $call sib_pair (x, y, $call join (x, y))
$decl sib_fields_ok $func ($decl xs fields.node, $decl ys fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call sib_ok ($call tval (xs.head.ty), $call tval (ys.head.ty)))
            ($call sib_fields_ok ($call fields.val (xs.tail), $call fields.val (ys.tail))) false,
      $case ys true),
  $case xs true
)
$decl sib_items_ok $func ($decl xs tys.node, $decl ys tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call sib_ok ($call tval (xs.head), $call tval (ys.head)))
            ($call sib_items_ok ($call tys.val (xs.tail), $call tys.val (ys.tail))) false,
      $case ys true),
  $case xs true
)
$decl sib_fields $func ($decl xs fields.node, $decl ys fields.node, $decl acc fields.node)
  $match xs (
    $case {$prop tag "cons"} $match ys (
        $case {$prop tag "cons"}
          $call sib_fields ($call fields.val (xs.tail), $call fields.val (ys.tail),
              $call fields.cons ($call field (xs.head.name,
                  $call join ($call tval (xs.head.ty), $call tval (ys.head.ty))), acc)),
        $case ys ($call fields.rev_free (acc, fields.nil))),
    $case xs ($call fields.rev_free (acc, fields.nil)))
$decl sib_items $func ($decl xs tys.node, $decl ys tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $call sib_items ($call tys.val (xs.tail), $call tys.val (ys.tail),
            $call tys.cons ($call join ($call tval (xs.head), $call tval (ys.head)), acc)),
      $case ys ($call tys.rev_free (acc, tys.nil))),
  $case xs ($call tys.rev_free (acc, tys.nil))
)
$decl can_sib $func ($decl t proto_ty, $decl m proto_ty) $match t (
  $case {$prop tag "block"} $match m (
      $case {$prop tag "block"}
        $if ($call same_layout (t, m))
            ($call sib_fields_ok ($call fields.val (t.fields), $call fields.val (m.fields))) false,
      $case m false),
  $case {$prop tag "group"} $match m (
      $case {$prop tag "group"}
        $if ($call same_layout (t, m))
            ($call sib_items_ok ($call tys.val (t.items), $call tys.val (m.items))) false,
      $case m false),
  $case t false
)
$decl sib $func ($decl t proto_ty, $decl m proto_ty) $match t (
  $case {$prop tag "block"} $match m (
      $case {$prop tag "block"}
        $call t_block ($call sib_fields ($call fields.val (t.fields), $call fields.val (m.fields),
                                         fields.nil), $call props.val (t.props)),
      $case m t),
  $case {$prop tag "group"} $match m (
      $case {$prop tag "group"}
        $call t_group ($call sib_items ($call tys.val (t.items), $call tys.val (m.items), tys.nil)),
      $case m t),
  $case t t
)
// Member `t`, absorbed by none of `acc`, merged with its first sibling there — and the result
// added afresh, since it may now take in, or be a sibling of, another — or else added.
$fwd join_add
$decl sib_add $func ($decl t proto_ty, $decl xs tys.node, $decl rest tys.node,
                     $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call can_sib (t, xs.head))
        ($call join_add ($call sib (t, xs.head),
             $call tys.rev_free (rest, $call tys.val (xs.tail))))
        ($call sib_add (t, $call tys.val (xs.tail), $call tys.cons (xs.head, rest), acc)),
  $case xs ($do ($call tys.free (rest)) ($call tys.cons (t, $call drop_absorbed (acc, t, tys.nil))))
)
$decl join_add $func ($decl t proto_ty, $decl acc tys.node)
  $match t (
    $case {$prop tag "bottom"} acc,
    $case t ($if ($call absorbed_any (t, acc)) acc ($call sib_add (t, acc, tys.nil, acc))))
$decl join_all $func ($decl xs tys.node, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"} $call join_all ($call tys.val (xs.tail), $call join_add (xs.head, acc)),
  $case xs acc
)
// A join's atoms are a union's members, or the type itself; a `μ` stays whole as a member —
// its own members are only read, for what it takes in. Asked of a type in place, since a
// list of one cell per join was the commonest `tys` cell in a self-emit (PERF.md).
$decl atom_into $func ($decl x proto_ty, $decl b proto_ty) $match b (
  $case {$prop tag "union"} ($call absorbed_any (x, $call tys.val (b.members))),
  $case b ($call absorbed (x, b))
)
$decl all_into $func ($decl xs tys.node, $decl b proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($call atom_into (xs.head, b)) ($call all_into ($call tys.val (xs.tail), b)) false,
  $case xs true
)
// Whether `a` adds nothing to `b` — most joins — answered without building one.
$decl within $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call same (a, b)) true ($match a (
      $case {$prop tag "union"} ($call all_into ($call tys.val (a.members), b)),
      $case a ($call atom_into (a, b))))
$decl join_in $func ($decl t proto_ty, $decl acc tys.node) $match t (
  $case {$prop tag "union"} ($call join_all ($call tys.val (t.members), acc)),
  $case t ($call join_add (t, acc))
)
// The members, every cell this call's own; `t_union` copies them (`union_addall`).
$decl join_union $func ($decl a proto_ty, $decl b proto_ty) {
  $decl ms  $call join_in (b, $call join_in (a, tys.nil))
  $decl ret $call t_union (ms)
  $decl fr  $call tys.free (ms)
}.ret
$decl join $func ($decl a proto_ty, $decl b proto_ty) {
  $decl r   $if ($call within (a, b)) b ($if ($call within (b, a)) a ($call join_union (a, b)))
  $decl ret $if ($call frame_bound (r, 0)) r
                ($if ($or $call frame_bound (a, 0) $call frame_bound (b, 0))
                     ($call make_frame (r)) r)
}.ret

// ------------------------------------------------- §5.5's normal form
//
// A `μ` and its unrolling are one type (§5.5), and so is every other way of writing the same
// infinite type down — but `same` compares terms, an invariant reference asks for the same
// term, and §9.3 makes each term its own C struct. A group's knot writes the same type
// several ways: `f` returning `{v, k: &^g}` and `g` returning `{v, k: &^f}` close into
// `μX.<{v, k: &^[Int] -> <X, {v, k: &^[Int] -> X}>}, {v, k: &^[Int] -> X}>`, two members
// that are one type, and `f`'s own result came out as that `μ` beside its own first member
// spelt out. Each is a different layout, so no value of one could be read as the other.
//
// `canon` writes such a type once: a union keeps one of the members that are one type —
// or that a `μ` member's unrolling already holds, which is §3.6's set read through §5.5 —
// and a node beneath a constructor that is the type an enclosing `μ` stands for becomes
// that `μ`'s variable. A `μ` left with no use of its variable is its body. Both are asked
// of the subterm closed by the enclosing `μ`s (`ctx`, index 0 the innermost), with
// `equi_on` set, since below an invariant reference two spellings are compared too. This is
// a normal form for what the knots write, not for every regular tree — a type that is the
// unrolling of a `μ` nowhere around it is left as it is, as emit's `rec_tag` already handles.
$decl ctx_up $func ($decl xs vsubs.node, $decl acc vsubs.node) $match xs (
  $case {$prop tag "cons"}
    $call ctx_up ($call vsubs.val (xs.tail),
        $call vsubs.cons ($call vsub ($call add (xs.head.id, 1), $call tval (xs.head.ty)), acc)),
  $case xs ($call vsubs.reverse (acc, vsubs.nil))
)
$decl ctx_push $func ($decl c proto_ty, $decl xs vsubs.node)
  $call vsubs.cons ($call vsub (0, c), $call ctx_up (xs, vsubs.nil))
$decl ctx_inst $func ($decl t proto_ty, $decl xs vsubs.node) $match xs (
  $case {$prop tag "cons"} ($call remap (t, $call rop ("env", 0, t_bot, xs), 0)),
  $case xs t
)

// Whether closed `t` adds nothing to closed `m`: one type, or one a `μ` unrolls to.
$decl canon_in_any $func ($decl t proto_ty, $decl ms tys.node) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_up (t, ms.head)) true ($call canon_in_any (t, $call tys.val (ms.tail))),
  $case ms false
)
$decl canon_in $func ($decl t proto_ty, $decl m proto_ty)
  $if ($call eq_up (t, m)) true ($match m (
      $case {$prop tag "rec"} ($call canon_in_any (t, $call join_set (m))),
      $case m false))
// What can be one type at all, asked of the open terms before closing them: a variable
// or a `μ` may unroll to anything, and otherwise the layouts must agree.
$decl may_eq $func ($decl a proto_ty, $decl b proto_ty) $match a (
  $case {$prop tag "bnd"} true,
  $case {$prop tag "rec"} true,
  $case a $match b (
      $case {$prop tag "bnd"} true,
      $case {$prop tag "rec"} true,
      $case b ($call same_layout (a, b)))
)
$decl canon_into $func ($decl t proto_ty, $decl m proto_ty, $decl ctx vsubs.node)
  $if ($call may_eq (t, m)) ($call canon_in ($call ctx_inst (t, ctx), $call ctx_inst (m, ctx)))
      false
$decl canon_absorbed $func ($decl t proto_ty, $decl ks tys.node, $decl ctx vsubs.node) $match ks (
  $case {$prop tag "cons"}
    $if ($call canon_into (t, ks.head, ctx)) true
        ($call canon_absorbed (t, $call tys.val (ks.tail), ctx)),
  $case ks false
)
$decl canon_keep $func ($decl ks tys.node, $decl t proto_ty, $decl ctx vsubs.node,
                        $decl acc tys.node) $match ks (
  $case {$prop tag "cons"}
    $call canon_keep ($call tys.val (ks.tail), t, ctx,
        $if ($call canon_into (ks.head, t, ctx)) acc ($call tys.cons (ks.head, acc))),
  $case ks acc
)
// Whether `t` absorbs any of `ks`, so that `canon_keep` has anything to drop: it rebuilt the
// whole kept list at every member, nearly always to keep all of it (RECLAIM.md). The list is
// a set here — `canon_go` hands it to `t_union`, which sorts it — so keeping it as it stands
// rather than rebuilt and reversed changes nothing.
$decl canon_drops $func ($decl ks tys.node, $decl t proto_ty, $decl ctx vsubs.node) $match ks (
  $case {$prop tag "cons"}
    $if ($call canon_into (ks.head, t, ctx)) true
        ($call canon_drops ($call tys.val (ks.tail), t, ctx)),
  $case ks false
)
$decl canon_set $func ($decl ms tys.node, $decl ctx vsubs.node, $decl acc tys.node) $match ms (
  $case {$prop tag "cons"}
    $call canon_set ($call tys.val (ms.tail), ctx,
        $if ($call canon_absorbed (ms.head, acc, ctx)) acc
            ($call tys.cons (ms.head, $if ($call canon_drops (acc, ms.head, ctx))
                ($call canon_keep (acc, ms.head, ctx, tys.nil)) acc))),
  $case ms acc
)
// A node beneath a constructor that is the type an enclosing `μ` stands for. Only a `μ`
// whose unrolling is one member is asked: one of a union's is never the whole union.
$decl canon_fold $func ($decl t proto_ty, $decl ctx vsubs.node, $decl xs vsubs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl c    $call tval (xs.head.ty)
    $decl u    $call tval ($call unroll (c))
    $decl hit  $match u (
        $case {$prop tag "union"} false,
        $case u ($if ($call same_layout (t, u)) ($call eq_up ($call ctx_inst (t, ctx), c)) false))
    $decl ret2 $if hit ($call t_bnd (xs.head.id))
                   ($call canon_fold (t, ctx, $call vsubs.val (xs.tail)))
  }.ret2,
  $case xs t
)
$decl canon_at $func ($decl t proto_ty, $decl ctx vsubs.node, $decl g P.boolean)
  $if g ($call canon_fold (t, ctx, ctx)) t

$fwd canon_go
$decl canon_tys $func ($decl xs tys.node, $decl ctx vsubs.node, $decl g P.boolean,
                       $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call canon_tys ($call tys.val (xs.tail), ctx, g,
        $call tys.cons ($call canon_go ($call tval (xs.head), ctx, g), acc)),
  $case xs ($call tys.rev_free (acc, tys.nil))
)
$decl canon_fields $func ($decl xs fields.node, $decl ctx vsubs.node, $decl acc fields.node)
    $match xs (
  $case {$prop tag "cons"}
    $call canon_fields ($call fields.val (xs.tail), ctx, $call fields.cons ($call field (
        xs.head.name, $call canon_go ($call tval (xs.head.ty), ctx, true)), acc)),
  $case xs ($call fields.rev_free (acc, fields.nil))
)
// `g`: beneath a constructor, where a node may become a variable. A union's members are
// where the union is, and a `μ`'s body is not beneath one.
// A closed subterm's normal form is a function of its class, so each is made once and kept,
// in a table like `rtable`: the answers a group's solve substitutes hold the same `μ`s over
// and over — `proto_ty` in `types.mpl` — and rebuilding each was a fifth of a self-emit.
// Only a type with no placeholder anywhere is kept, as `unroll_cache` keeps only those:
// `same` ignores a prop's type, and one still mid-knot must not be handed a settled one's.
$decl cntable $call array (nbuckets, cnents.node)

$fwd canon_node
// Outside every `μ` a subtree holding none is left as it is: there is nothing to fold it
// into, and its unions were joined when they were built.
$decl canon_closed $func ($decl t proto_ty, $decl g P.boolean) {
  $decl c   $call cid_of (t)
  $decl ret $if ($or $call lt (c, 0) $call has_pa (t, 0))
                ($call canon_node (t, vsubs.nil, g)) {
    $decl b    $call mod ($call div (c, 4), 16381)
    $decl f    $call cn_find (cntable, b, c)
    $decl ret2 $match f (
        $case {$prop tag "cons"} ($call tval (f.head.ty)),
        $case f {
          $decl r    $call canon_node (t, vsubs.nil, g)
          $decl put  $call cn_put (cntable, b, $call cnent (c, r))
          $decl ret3 r
        }.ret3)
  }.ret2
}.ret
$decl canon_go $func ($decl t proto_ty, $decl ctx vsubs.node, $decl g P.boolean)
  $if ($call vsubs.is_nil (ctx)) ($if ($call rec_in (t)) ($call canon_closed (t, g)) t)
      ($call canon_node (t, ctx, g))
$decl canon_node $func ($decl t proto_ty, $decl ctx vsubs.node, $decl g P.boolean) $match t (
  $case {$prop tag "rec"} {
    $decl b    $call canon_go ($call tval (t.body), $call ctx_push ($call ctx_inst (t, ctx), ctx),
                   false)
    $decl ret2 $if ($call mentions_bnd (b, 0)) ($call t_rec (b))
                   ($call remap (b, $call rop_shift (-1), 0))
  }.ret2,
  $case {$prop tag "union"} {
    // Both lists are this arm's own: `canon_set` conses what it keeps, and `t_union` copies.
    $decl cs   $call canon_tys ($call tys.val (t.members), ctx, g, tys.nil)
    $decl ms   $call canon_set (cs, ctx, tys.nil)
    $decl ret2 $match ms (
        $case {$prop tag "cons"}
          $if ($call tys.is_nil ($call tys.val (ms.tail))) ($call tval (ms.head))
              ($call t_union (ms)),
        $case ms t)
    $decl fr   $do ($call tys.free (cs)) ($call tys.free (ms))
  }.ret2,
  $case {$prop tag "block"}
    $call canon_at ($call raw_block_o ($call canon_fields ($call fields.val (t.fields), ctx,
        fields.nil), $call props.val (t.props), true, false), ctx, g),
  $case {$prop tag "group"}
    $call canon_at ($call t_group ($call canon_tys ($call tys.val (t.items), ctx, true, tys.nil)),
        ctx, g),
  $case {$prop tag "func"}
    $call canon_at ($call t_func_o ($call canon_tys ($call tys.val (t.params), ctx, true, tys.nil),
        $call canon_go ($call tval (t.result), ctx, true), t.frame, t.rmut,
        $call cints.val (t.esc), $call cints.val (t.marks), true), ctx, g),
  $case {$prop tag "ref"}
    $call canon_at ($call t_ref_k (t.qual, $call canon_go ($call tval (t.inner), ctx, true),
        t.kind), ctx, g),
  $case {$prop tag "array"}
    $call canon_at ($call t_array_q ($call canon_go ($call tval (t.elem), ctx, true), t.qual),
        ctx, g),
  $case {$prop tag "inter"} $call t_inter ($call canon_tys ($call tys.val (t.members), ctx, g,
                                tys.nil)),
  $case {$prop tag "over"}
    $call canon_at ($call t_over ($call canon_tys ($call tys.val (t.cands), ctx, true, tys.nil)),
        ctx, g),
  $case {$prop tag "with"}
    $call canon_at ($call t_with ($call canon_go ($call tval (t.base), ctx, true),
        $call props.val (t.props)), ctx, g),
  // A binder too: index 0 inside is the trait itself.
  $case {$prop tag "trait"}
    $call canon_at ($call t_trait_q ($call canon_fields ($call fields.val (t.members),
        $call ctx_push ($call ctx_inst (t, ctx), ctx), fields.nil), t.frame, t.qual), ctx, g),
  $case t t
)
$decl canon $func ($decl t proto_ty) {
  $decl was $call bval (equi_on)
  $decl on  $set equi_on true
  $decl r   $call canon_go (t, vsubs.nil, false)
  $decl off $set equi_on was
  $decl ret r
}.ret

// §3.6: "A value enters a union as its most specific member" — the member whose type it
// has, if there is one; otherwise the one member it is a subtype of that is itself a
// subtype of every other it is a subtype of. Answers the member's position in `ms`, -1 when
// the value is a subtype of none, and -2 when it is a subtype of several and none of them is
// below the rest: ambiguous, and an error (`inject_why`).
$decl slot_same $func ($decl ms tys.node, $decl t proto_ty, $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call same (ms.head, t)) i
        ($call slot_same ($call tys.val (ms.tail), t, $call add (i, 1))),
  $case ms -1
)
// The positions of the members `t` is a subtype of, last first.
$decl slot_cands $func ($decl ms tys.node, $decl t proto_ty, $decl i 0, $decl acc cints.node)
  $match ms (
    $case {$prop tag "cons"}
      $call slot_cands ($call tys.val (ms.tail), t, $call add (i, 1),
          $if ($call sub (t, ms.head)) ($call cints.cons (i, acc)) acc),
    $case ms acc
  )
$decl below_all $func ($decl ms tys.node, $decl c 0, $decl cs cints.node) $match cs (
  $case {$prop tag "cons"}
    $if ($call sub ($call tys.nth (ms, c), $call tys.nth (ms, cs.head)))
        ($call below_all (ms, c, $call cints.val (cs.tail))) false,
  $case cs true
)
$decl most_specific $func ($decl ms tys.node, $decl cs cints.node, $decl all cints.node) $match cs (
  $case {$prop tag "cons"}
    $if ($call below_all (ms, cs.head, all)) cs.head
        ($call most_specific (ms, $call cints.val (cs.tail), all)),
  $case cs -2
)
$decl inject_slot $func ($decl ms tys.node, $decl t proto_ty) {
  $decl k   $call slot_same (ms, t, 0)
  $decl ret $if ($call lt (-1, k)) k {
    $decl cs   $call slot_cands (ms, t, 0, cints.nil)
    $decl ret2 $match cs (
        $case {$prop tag "cons"}
          $if ($call cints.is_nil ($call cints.val (cs.tail))) cs.head
              ($call most_specific (ms, cs, cs)),
        $case cs -1
      )
  }.ret2
}.ret

// §4.9's application through a union (`Pa.app_src`'s `kind` 3): the type of field `f` in
// the members of `t` — through a `μ` and a `with`, and of `t` itself when it is no union;
// the caller reads a reference through first. `n` is 0 when no member has the field, 1
// when every member that has it agrees, and 2 when two disagree: ambiguous, which the
// passes report rather than choose.
$decl mfield $func ($decl k 0, $decl t proto_ty) { $decl n k  $decl ty t }
$decl proto_mfield $call mfield (0, t_bot)
$decl mfield_of $func ($decl m proto_ty, $decl f "") {
  $decl u   $call tval ($call unroll ($call tval ($call with_base
                ($call tval ($call unroll (m))))))
  $decl ret $match u (
      $case {$prop tag "block"} {
        $decl fd   $call find_field ($call fields.val (u.fields), f)
        $decl ret2 $if ($call eq_str (fd.name, "")) proto_mfield
                       ($call mfield (1, $call tval (fd.ty)))
      }.ret2,
      $case u proto_mfield
    )
}.ret
$decl mfield_all $func ($decl ms tys.node, $decl f "", $decl acc proto_mfield) $match ms (
  $case {$prop tag "cons"} {
    $decl h    $call mfield_of ($call tval (ms.head), f)
    $decl nx   $if ($call eq_int (h.n, 0)) acc
                   ($if ($call eq_int (acc.n, 0)) h
                   ($if ($or $call eq_int (acc.n, 2) $call eq_up (acc.ty, h.ty))
                        acc
                        ($call mfield (2, acc.ty))))
    $decl ret2 $call mfield_all ($call tys.val (ms.tail), f, nx)
  }.ret2,
  $case ms acc
)
$decl member_field $func ($decl t proto_ty, $decl f "") {
  $decl u   $call tval ($call unroll ($call tval ($call with_base
                ($call tval ($call unroll (t))))))
  $decl ret $match u (
      $case {$prop tag "union"} ($call mfield_all ($call tys.val (u.members), f, proto_mfield)),
      $case u ($call mfield_of (u, f))
    )
}.ret

// `T & ¬P`, as far as a union can express it: drop the members `P` covers.
//
// §4.15 narrows the value of a failed `$try` this way, and §4.7 narrows a
// `$match` scrutinee across arms. There is no general complement in the type
// language — and none is needed, because every use is a union of tag shapes,
// where removing the covered members *is* the complement.
$decl remove_covered $func ($decl xs tys.node, $decl pat proto_ty, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call remove_covered (xs.tail, pat,
        $if ($call sub (xs.head, pat)) acc ($call tys.cons (xs.head, acc))),
  $case xs acc
)

// `T & P` as a narrowing, rather than as an opaque intersection.
//
// §4.7 narrows a `$match` scrutinee to `type(e) & P` inside each arm, and §4.15
// does the same for the value `$try` returns. When `T` is a union of tag shapes
// — which is what every scrutinee worth matching on is — the useful answer is
// the members `P` selects, not `T ^ P`: an intersection has no fields to
// project, so `xs.tail` inside a `$case {$prop tag "cons"}` arm would have
// nothing to read. Unrolling first is what makes this work on a recursive type.
$decl meet $func ($decl a proto_ty, $decl b proto_ty)
  $if ($call sub (a, b)) a
  ($if ($call sub (b, a)) b
  // Two distinct base types have no common values (§5.1: they are unrelated),
  // so their intersection is uninhabited rather than merely unsatisfied.
  ($if ($and $call is_base (a) $call is_base (b)) t_bot
       ($call t_inter ($call tys.cons (a, $call tys.cons (b, tys.nil))))))

$decl keep_covered $func ($decl xs tys.node, $decl pat proto_ty, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call keep_covered (xs.tail, pat,
        $if ($call sub (xs.head, pat)) ($call tys.cons (xs.head, acc)) acc),
  $case xs acc
)

$fwd restrict_at

// `restrict` on a `μ` keeps the members a pattern covers and unrolls each — a rebuild of
// every kept member, at every `$match` arm on a recursive type, which was 152 MB of a
// 1,042 MB self-emit (PERF.md). It is a function of the two types' classes, as a rendering
// is (`sort_key`), so each pair is narrowed once and kept, in a table like `rtable`.
$decl xent       $func ($decl a 0, $decl b 0, $decl t proto_ty)
  { $decl ca a  $decl cb b  $decl ty $alloc t }
$decl proto_xent $call xent (0, 0, t_bot)
$decl xents      $specialize P.list proto_xent
$decl xt_scan $func ($decl xs xents.node, $decl a 0, $decl b 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.ca, a) $call eq_int (xs.head.cb, b)) xs
        ($call xt_scan ($call xents.val (xs.tail), a, b)),
  $case xs xs
)
$decl xt_find $func ($decl tr $call array (0, xents.node), $decl b 0, $decl x 0, $decl y 0)
  $call xt_scan ($call xents.val ($call at (tr, b)), x, y)
$decl xt_put $func ($decl tr $call array (0, xents.node), $decl b 0, $decl e proto_xent)
  $set ($call at (tr, b)) ($call xents.cons (e, $call xents.val ($call at (tr, b))))
$decl xtable $call array (nbuckets, xents.node)

$decl restrict_rec $func ($decl t proto_ty, $decl pat proto_ty) {
  $decl a   $call cid_of (t)
  $decl b   $call cid_of (pat)
  $decl ret $if ($or $call lt (a, 0) $call lt (b, 0)) ($call restrict_at (t, pat)) {
    $decl k    $call mod ($call add ($call mul ($call mod (a, 1000003), 31), b), 16381)
    $decl f    $call xt_find (xtable, k, a, b)
    $decl ret2 $match f (
        $case {$prop tag "cons"} ($call tval (f.head.ty)),
        $case f {
          $decl r    $call restrict_at (t, pat)
          $decl put  $call xt_put (xtable, k, $call xent (a, b, r))
          $decl ret3 r
        }.ret3
      )
  }.ret2
}.ret

// `$case ()` narrows to the whole scrutinee (§4.7: `type(e) & ()` is `type(e)`).
$decl is_unit_pat $func ($decl t proto_ty) $match t ($case {$prop tag "unit"} true, $case t false)
$decl restrict $func ($decl t proto_ty, $decl pat proto_ty)
  // §4.7's catch-all arm narrows the scrutinee by its own type, and `T & T` is
  // `T`. Without this the common arm re-checks every member against every
  // member, which is quadratic for no information.
  $if ($or $call same (t, pat) $call is_unit_pat (pat)) t ($match t (
$case {$prop tag "rec"} ($call restrict_rec (t, pat)),
$case t ($call restrict_at (t, pat))
))

// `t` with the props `ps` added back — and nothing, if narrowing left nothing (§3.6's ⊥).
$decl with_kept $func ($decl t proto_ty, $decl ps props.node) $match t (
  $case {$prop tag "bottom"} t,
  $case t $call t_with (t, ps)
)

$decl restrict_at $func ($decl t proto_ty, $decl pat proto_ty) $match t (
  // Selecting does not need the type unrolled. A pattern is a tag block, and
  // §5.1 compares a block's *props* — which every member carries as it stands.
  // Unrolling first would rebuild the whole type on every `$match` arm, which
  // is quadratic in a checker that matches on a recursive type constantly.
  $case {$prop tag "rec"} {
    // Read as a value: `t.body` is storage, and a `$decl` keeps a reference (§5.4), so
    // the catch-all below would test `&T` against `T` and never match.
    $decl bd $call tval (t.body)
    $decl ret $match bd (
        $case {$prop tag "union"} {
          $decl kept $call keep_covered (bd.members, pat, tys.nil)
          $decl ret2 $if ($call tys.is_nil (kept)) ($call meet ($call unroll (t), pat))
                      ($call t_union ($call subst_members (kept, t, tys.nil)))
        }.ret2,
        $case bd ($call meet ($call unroll (t), pat))
      )
  }.ret,
  $case {$prop tag "union"} {
    $decl kept $call keep_covered (t.members, pat, tys.nil)
    $decl ret  $if ($call tys.is_nil (kept)) ($call meet (t, pat)) ($call t_union (kept))
  }.ret,
  // §4.12: a `with` is its base with props added, so it narrows as its base does and keeps
  // them — an arm on `with (<ok, err>, P)` selecting `ok` sees `with (ok, P)`, whose members
  // still answer, and which is still a subtype of the whole. A `with` pattern selects by its
  // base, since props have no discriminator (§7.5).
  $case {$prop tag "with"} $call with_kept ($call restrict ($call tval (t.base),
                               $call with_base (pat)), $call props.val (t.props)),
  $case t ($call meet (t, pat))
)

// `μR. A | R` is `A`.
//
// A recursion variable that occurs as a *direct member* of the union it binds
// adds nothing: unrolling it yields `A | (A | (A | …))`, which is `A`. This
// happens to every tail-recursive accumulator — the recursive call contributes
// `R` and the base case contributes the real answer — so without this the
// inferred return type would be a recursive union instead of the base type.
$decl drop_var_members $func ($decl xs tys.node, $decl i 0, $decl acc tys.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_var_members (xs.tail, i,
        $if ($call ty_eq (xs.head, $call t_var (i))) acc ($call tys.cons (xs.head, acc))),
  $case xs acc
)

$decl drop_var $func ($decl t proto_ty, $decl i 0) $match t (
  $case {$prop tag "union"} $call t_union ($call drop_var_members (t.members, i, tys.nil)),
  $case t t
)

$decl minus $func ($decl t proto_ty, $decl pat proto_ty) $match t (
  $case {$prop tag "union"} $call t_union ($call remove_covered (t.members, pat, tys.nil)),
  // As `restrict_at` does: what survives a `$try` on a `with` keeps its props (§4.12).
  $case {$prop tag "with"} $call with_kept ($call minus ($call tval (t.base), $call with_base (pat)),
                               $call props.val (t.props)),
  $case t ($if ($call sub (t, pat)) t_bot t)
)

// -------------------------------------------------------------- convenience

$decl f1 $func ($decl n "", $decl t proto_ty) $call fields.cons ($call field (n, t), fields.nil)
$decl p1 $func ($decl n "", $decl c proto_cv) $call props.cons ($call prop_entry (n, c), props.nil)

// A prop-only block: the shape of every tag (§4.15, §12).
$decl tag_block $func ($decl n "", $decl v "")
  $call t_block (fields.nil, $call p1 (n, $call cv_str (v)))

// §8's `box_ptr` and `unbox` are polymorphic — over the pointee of the storage, and
// over the example's type — which a root block made of types cannot say. Each is
// bound at one of these markers instead, and inference and lowering type a call to
// it there. Both passes share them, so they recognise the same binding.
$decl ffi_box   $call tag_block ("intrinsic", "box_ptr")

// §7.6's root `allocator`, which `$alloc` draws from unless a block rebinds the name. Its
// members are §8's `raw_alloc` and `raw_free`; a marker like `ffi_box` lets both passes
// recognise the root's own binding, which a rebinding never has.
// It carries its members as typed props, so it conforms to a trait of them as any block does
// (§6) — `std/mem`'s `M.any`, `alloc (size)` and `free (addr, size)` — and the root's
// `allocator` passes where an allocator value is wanted. The values are names, never read:
// both passes answer a projection off the marker before its props.
$decl ffi_alloc_props $func ()
  $call props.cons ($call prop_typed ("intrinsic", $call cv_str ("allocator"), t_str),
  $call props.cons ($call prop_typed ("alloc", $call cv_str ("raw_alloc"),
      $call t_func ($call tys.cons (t_int, tys.nil), t_int)),
  $call props.cons ($call prop_typed ("free", $call cv_str ("raw_free_n"),
      $call t_func ($call tys.cons (t_int, $call tys.cons (t_int, tys.nil)), t_unit)),
  $call props.cons ($call prop_typed ("defer_at", $call cv_str ("raw_defer_at"),
      $call t_func ($call tys.cons (t_int, $call tys.cons (
          $call t_func (tys.nil, t_unit), tys.nil)), t_unit)),
  props.nil))))
$decl ffi_alloc $call t_block (fields.nil, $call ffi_alloc_props ())
$decl ffi_unbox $call tag_block ("intrinsic", "unbox")

// §8's arrays are polymorphic too — "`$call array (n, example)` → `&mut [T]`" — and were
// bound monomorphic at `Str` while only the bootstrap used them (BOOTSTRAP §2). `args`
// and `run` stay at `[Str]`, since what the host hands over is strings.
$decl ffi_array $call tag_block ("intrinsic", "array")
$decl ffi_at    $call tag_block ("intrinsic", "at")
$decl ffi_alen  $call tag_block ("intrinsic", "alen")
$decl ffi_aptr  $call tag_block ("intrinsic", "array_ptr")
// TEXT.md step 7: `$primitives.size_of (example)`, the bytes a value of the example's type
// occupies as an array element, and `array_view (addr, n, example)`, the `[T]` of `n`
// elements at an address — what an owning sequence in the library is made from.
$decl ffi_size  $call tag_block ("intrinsic", "size_of")
$decl ffi_aview $call tag_block ("intrinsic", "array_view")

// §8's `$primitives` members the root block does not bind (TEXT.md T2, T7): the byte —
// `u8`, a value of it as `0` is of `Int` — with `to_u8 (n)` and `of_u8 (b)`, and
// `view (addr, n)`, the bytes at an address as a `Str`. Both passes look a member up here
// when the root has no binding of its name, so they type it alike.
$decl prim_hit $func ($decl k P.boolean, $decl t proto_ty) { $decl ok k  $decl ty t }
$decl prim_extra $func ($decl n "")
  $if ($call eq_str (n, "u8")) ($call prim_hit (true, t_u8))
  ($if ($call eq_str (n, "to_u8"))
      ($call prim_hit (true, $call t_func ($call tys.cons (t_int, tys.nil), t_u8)))
  ($if ($call eq_str (n, "of_u8"))
      ($call prim_hit (true, $call t_func ($call tys.cons (t_u8, tys.nil), t_int)))
  ($if ($call eq_str (n, "view"))
      ($call prim_hit (true, $call t_func ($call tys.cons (t_int, $call tys.cons (t_int,
           tys.nil)), t_str)))
       ($call prim_hit (false, t_bot)))))

// ------------------------------------------------------- a type for a reader
//
// `pretty` is `show` for a person — the language server's hovers and completion details —
// where `show` is for the compiler, which keys interfaces and caches on it and so must not
// change. A function is `(A, B) -> R`; a union of `true` and `false` is `Bool`, §4.15's
// option union `option T`, and the prelude's list (a `μ` of `nil` and a `cons` with a `head`)
// `list T`; a block is its tag, then its fields and its props, a function-valued prop as
// `name()`, a scalar one as `name = 5`; a placeholder still unsolved is `?`. Bounded — ten
// members a block, three levels deep — so a module's record costs no more than a field's
// type, and it needs no cache.
$decl pretty_cap   10
$decl pretty_depth 3
$fwd pretty_to
$decl cstr_of $func ($decl c proto_cv) $match c ($case {$prop tag "cstr"} c.v, $case c "")
$decl prop_str $func ($decl ps props.node, $decl nm "") $match ps (
  $case {$prop tag "cons"}
    $if ($call eq_str (ps.head.name, nm)) ($call cstr_of (ps.head.value))
        ($call prop_str (ps.tail, nm)),
  $case ps ""
)
$decl is_fun $func ($decl t proto_ty) $match t ($case {$prop tag "func"} true, $case t false)
// What follows a prop's name: `()` for a function, ` = v` for a scalar, nothing for the rest.
$decl pretty_cv $func ($decl c proto_cv, $decl t proto_ty) $match c (
  $case {$prop tag "copaque"} $if ($call is_fun (t)) "()" "",
  $case {$prop tag "cint"}    $call concat (" = ", $call int_to_str (c.v)),
  $case {$prop tag "cstr"}    $call concat (" = \"", $call concat (c.v, "\"")),
  $case {$prop tag "cbool"}   $if c.v " = true" " = false",
  $case c ""
)
$decl pretty_tys $func ($decl xs tys.node, $decl sep "", $decl d 0, $decl acc strs.node,
                        $decl first P.boolean) $match xs (
  $case {$prop tag "cons"}
    $call pretty_tys (xs.tail, sep, d,
        $call pretty_to (xs.head, d, $if first acc ($call strs.cons (sep, acc))), false),
  $case xs acc
)
// A block's entries, `k` written so far: its fields, then its props but the tag.
$decl pretty_more $func ($decl k 0, $decl acc strs.node)
  $if ($call eq_int (k, 0)) acc ($call strs.cons (", ", acc))
$decl pretty_props $func ($decl ps props.node, $decl d 0, $decl k 0, $decl acc strs.node)
    $match ps (
  $case {$prop tag "cons"}
    $if ($call eq_str (ps.head.name, "tag")) ($call pretty_props (ps.tail, d, k, acc))
    ($if ($call eq_int (k, pretty_cap)) ($call strs.cons ("…", $call pretty_more (k, acc)))
         ($call pretty_props (ps.tail, d, $call add (k, 1), $call strs.cons (
             $call pretty_cv (ps.head.value, $call tval (ps.head.ty)),
             $call strs.cons (ps.head.name, $call pretty_more (k, acc)))))),
  $case ps acc
)
$decl pretty_fields $func ($decl fs fields.node, $decl ps props.node, $decl d 0, $decl k 0,
                           $decl acc strs.node) $match fs (
  $case {$prop tag "cons"}
    $if ($call eq_int (k, pretty_cap)) ($call strs.cons ("…", $call pretty_more (k, acc)))
        ($call pretty_fields (fs.tail, ps, d, $call add (k, 1),
            $call pretty_to (fs.head.ty, d, $call strs.cons (": ", $call strs.cons (fs.head.name,
                $call pretty_more (k, acc)))))),
  $case fs ($call pretty_props (ps, d, k, acc))
)
// Whether a union is `Bool`, an option (its `some`'s payload) or a list cell's.
$decl only_tag $func ($decl t proto_ty, $decl tg "") $match t (
  $case {$prop tag "block"}
    $if ($call fields.is_nil ($call fields.val (t.fields)))
        ($call eq_str ($call prop_str ($call props.val (t.props), "tag"), tg)) false,
  $case t false
)
$decl field_ty $func ($decl t proto_ty, $decl tg "", $decl f "") $match t (
  $case {$prop tag "block"}
    $if ($call eq_str ($call prop_str ($call props.val (t.props), "tag"), tg))
        ($call find_field ($call fields.val (t.fields), f)) proto_field,
  $case t proto_field
)
$decl pair_of $func ($decl ms tys.node, $decl i 0) $call tval ($call tys.nth (ms, i))
$decl union_shape $func ($decl ms tys.node, $decl d 0, $decl acc strs.node) {
  $decl two $call eq_int ($call tys.length (ms, 0), 2)
  $decl a   $if two ($call pair_of (ms, 0)) t_bot
  $decl b   $if two ($call pair_of (ms, 1)) t_bot
  $decl isb $if two
                ($or $and $call same (a, t_true) $call same (b, t_false)
                     $and $call same (a, t_false) $call same (b, t_true))
                false
  $decl sa  $call field_ty (a, "some", "v")
  $decl sb  $call field_ty (b, "some", "v")
  $decl opt $if ($and $call only_tag (a, "none") $call eq_str (sb.name, "v")) sb
              ($if ($and $call only_tag (b, "none") $call eq_str (sa.name, "v")) sa
                   proto_field)
  $decl ret $if isb ($call strs.cons ("Bool", acc))
      ($if ($call eq_str (opt.name, "v"))
           ($call pretty_to ($call tval (opt.ty), d, $call strs.cons ("option ", acc)))
           ($call pretty_tys (ms, " | ", d, acc, true)))
}.ret
// The prelude's list: a `μ` whose body is `nil` and a `cons` with a `head`.
$decl list_head $func ($decl t proto_ty) $match t (
  $case {$prop tag "union"} {
    $decl ms   $call tys.val (t.members)
    $decl two  $call eq_int ($call tys.length (ms, 0), 2)
    $decl a    $if two ($call pair_of (ms, 0)) t_bot
    $decl b    $if two ($call pair_of (ms, 1)) t_bot
    $decl ha   $call field_ty (a, "cons", "head")
    $decl hb   $call field_ty (b, "cons", "head")
    $decl ret2 $if ($and $call only_tag (a, "nil") $call eq_str (hb.name, "head")) hb
                   ($if ($and $call only_tag (b, "nil") $call eq_str (ha.name, "head"))
                        ha proto_field)
  }.ret2,
  $case t proto_field
)
$decl pretty_to $func ($decl t proto_ty, $decl d 0, $decl acc strs.node) $match t (
  $case {$prop tag "int"}    $call strs.cons ("Int", acc),
  $case {$prop tag "float"}  $call strs.cons ("Float", acc),
  $case {$prop tag "str"}    $call strs.cons ("Str", acc),
  $case {$prop tag "true"}   $call strs.cons ("true", acc),
  $case {$prop tag "false"}  $call strs.cons ("false", acc),
  $case {$prop tag "unit"}   $call strs.cons ("()", acc),
  $case {$prop tag "bottom"} $call strs.cons ("⊥", acc),
  $case {$prop tag "u8"}     $call strs.cons ("u8", acc),
  $case {$prop tag "var"}    $call strs.cons ("?", acc),
  $case {$prop tag "bnd"}    $call strs.cons ("…", acc),
  $case {$prop tag "tmpl"}   $call strs.cons ("template", acc),
  $case {$prop tag "block"} {
    $decl ps   $call props.val (t.props)
    $decl fs   $call fields.val (t.fields)
    $decl tg   $call prop_str (ps, "tag")
    $decl ix   $call prop_str (ps, "intrinsic")
    // A generic as the language server's index types a template's body (`infer.mpl`'s
    // `dry_tmpls`), by its name.
    $decl gn   $call prop_str (ps, "generic")
    $decl bare $and $call fields.is_nil (fs) $call eq_int ($call props.length (ps, 0), 1)
    $decl ret2 $if ($call not ($call eq_str (ix, ""))) ($call strs.cons (ix, acc))
        ($if ($and bare $call not ($call eq_str (gn, ""))) ($call strs.cons (gn, acc))
        ($if ($and bare $call not ($call eq_str (tg, ""))) ($call strs.cons (tg, acc))
        ($if ($call lt (pretty_depth, d)) ($call strs.cons ("{…}", acc))
             ($call strs.cons ("}", $call pretty_fields (fs, ps, $call add (d, 1), 0,
                 $call strs.cons ("{", $if ($call eq_str (tg, "")) acc
                     ($call strs.cons (" ", $call strs.cons (tg, acc))))))))))
  }.ret2,
  $case {$prop tag "group"}
    $call strs.cons (")", $call pretty_tys (t.items, ", ", d, $call strs.cons ("(", acc), true)),
  $case {$prop tag "func"} {
    $decl cs   $call ci_str_half ($call cints.val (t.esc), 4, "")
    $decl a1   $if ($call eq_str (cs, "")) acc ($call strs.cons ("ctor ", acc))
    $decl ret2 $call pretty_to (t.result, d, $call strs.cons (") -> ",
                   $call pretty_tys (t.params, ", ", d, $call strs.cons ("(", a1), true)))
  }.ret2,
  $case {$prop tag "ref"}
    $call pretty_to (t.inner, d, $call strs.cons ($call show_qual (t.qual, t.kind), acc)),
  $case {$prop tag "array"}
    $call strs.cons ("]", $call pretty_to (t.elem, d,
        $call strs.cons ($if ($call eq_str (t.qual, "")) "[" "const [", acc))),
  $case {$prop tag "union"} $call union_shape ($call tys.val (t.members), d, acc),
  $case {$prop tag "inter"} $call pretty_tys (t.members, " & ", d, acc, true),
  $case {$prop tag "rec"} {
    $decl h    $call list_head ($call tval (t.body))
    $decl ret2 $if ($call eq_str (h.name, "head"))
                   ($call pretty_to ($call tval (h.ty), d, $call strs.cons ("list ", acc)))
                   ($call pretty_to (t.body, d, acc))
  }.ret2,
  $case {$prop tag "trait"}
    $if ($call lt (pretty_depth, d)) ($call strs.cons ("trait {…}", acc))
        ($call strs.cons ("}", $call pretty_fields (t.members, props.nil, $call add (d, 1), 0,
            $call strs.cons ("trait {", acc)))),
  $case {$prop tag "with"}
    $call strs.cons ("}", $call pretty_props (t.props, d, 0,
        $call strs.cons (" + {", $call pretty_to (t.base, d, acc)))),
  $case {$prop tag "over"} $call pretty_tys (t.cands, " or ", d, acc, true),
  $case t $call strs.cons ("?", acc)
)
$decl pretty $func ($decl t proto_ty) $call chunks_text ($call pretty_to (t, 0, strs.nil))
