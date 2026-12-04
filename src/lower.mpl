// AST → typed tree (BOOTSTRAP.md stage 1): the pass between `check` and `emit`.
//
// **Where the types come from.** Inference already solved every top-level name:
// §3.3 makes a file a block, so `check_file`'s result type *is* the environment
// — each `$decl`'s name and its final type. Lowering starts from that and
// derives the rest bottom-up, which is cheap because nothing is left to solve.
// A call's result is its callee's result, a projection's is the field's, `$new`
// gives `&T`, `$if` and `$match` join their arms. There is no unification here
// and no knot to tie; that work is done.
//
// This is why `infer.mpl` did not have to be rewritten to thread a tree through
// every branch. The cost is that the two passes must agree about those derived
// types — they are re-derived, not carried — so anything subtle enough that
// re-deriving it is wrong (templates, `$try`'s error set) is not lowered here.
// §11's coverage note at the bottom says what is and is not handled.
//
// **What lowering decides**, and the AST does not say (see `ir.mpl`):
//
//   * which slot a name is, counting parameters then `$decl`s in source order;
//   * where §5.4's implicit read of storage happened, as an explicit `deref`;
//   * which calls are in tail position (§7.7), for §6a;
//   * which type each node has, as an index into the program's interned table.

$decl P  $import "prelude"
$decl T  $import "types"
$decl Pa $import "parser"
$decl IR $import "ir"
$decl Y  $import "tyio"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl concat_all $primitives.concat_all
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file
$decl array      $primitives.array

$decl not P.not

// Integer subtraction, captured before anything in this file could shadow it
// — a `$decl sub` below would take every `$call sub` written after it (§4.1).
$decl isub sub

$decl strs $specialize P.list ""

// Everything this file `$alloc`s is from the scratch arena (RECLAIM.md step 3): the lowering
// state, its tries, module entries and records. Nothing lowering hands on holds any of it —
// the program is the IR's, the types' and the parser's constructors', and its lists are
// theirs — so `compiler.lower_ok` releases it all once the program is lowered.
$decl allocator P.scratch

// INCREMENTAL.md step 3b, the checking build's read log (`lcheck` sets `lc_on`): each hit
// of a table finder as (table, the entry's position from the list's oldest end, the load
// reading it), newest first, and each rank drawn as `module\trank\tload`. A load is its
// ordinal among `load_items` calls, -1 the entry file (`lc_cur`, kept by `lc_enter`).
// Module entries are not logged: every `M.f` reads one, and a hit rebuilds them whole.
// The tables: 0 mods (unlogged), 1 opaqs, 2 ctors, 3 fdefs, 4 wraps, 5 fnmemo, 6 tmpls, 7 specs,
// 8 ldefs, 9 recvs, 10 recvfns (`lc_lens` measures them in this order).
$decl lc_on   $mut $alloc $union (false, true)
$decl lc_cur  $mut $alloc -1
$decl lc_log  $mut $alloc IR.ints.node
$decl lc_rlog $mut $alloc strs.node
// A read repeating the one before it is not logged again: what is asked is who reads what.
$decl lc_last $mut $alloc ""
$decl lc_hit  $func ($decl t 0, $decl n 0) {
  $decl k   $call concat ($call int_to_str (t), $call concat (":", $call concat (
                $call int_to_str (n), $call concat (":", $call int_to_str ($call P.ival (lc_cur))))))
  $decl ret $if ($call eq_str (k, $call P.sval (lc_last))) 0
      ($do ($set lc_last k)
           ($do ($set lc_log ($call IR.ints.cons (t, $call IR.ints.cons ($call isub (n, 1),
                    $call IR.ints.cons ($call P.ival (lc_cur), $call IR.ints.val (lc_log))))))
                0))
}.ret

$decl mem_strs $func ($decl xs strs.node, $decl s "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, s)) true ($call mem_strs (xs.tail, s)),
  $case xs false
)

$decl mem_str $func ($decl xs strs.node, $decl x "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, x)) true ($call mem_str (xs.tail, x)),
  $case xs false
)

// ------------------------------------------------------------- environment
//
// A name resolves to a frame slot, a closure capture, a top-level function, or
// a root-block intrinsic (§2.1: an intrinsic is an ordinary shadowable name, so
// this is a lookup, not a special case).

// A binding, as `lookup` answers it.
$decl pbind $func ($decl n "", $decl k "", $decl s 0, $decl t T.proto_ty,
                   $decl m 0, $decl tm 0) {
  $decl name n  $decl kind k  $decl slot s  $decl ty t
  // The module this name's value is, if it is one — see the compile-time
  // environment below. -1 for everything that is not a block with props.
  $decl mod m
  // The template it is, likewise. §4.9 makes a template compile-time and
  // `$specialize` its only consumer, so this is how that consumer finds the
  // body: the type says *that* a name is a template, this says which one
  // lowering registered.
  $decl tmpl tm
}
$decl proto_pbind $call pbind ("", "", 0, T.t_bot, 0, 0)
$decl pbinds      $specialize P.slist proto_pbind

// **An environment index.** `lookup` scanned the environment from the front, and a
// module's environment is its members — hundreds — consed onto the root block's
// intrinsics, so every reference to `add` or `concat` walked past every member: 19.5% of
// a self-emit. Environments stay lists, because they are extended one binding at a time
// and shadowing is "the first match"; but a long-lived one gets an *index entry* on top
// (`with_index`), which answers for everything below it. A lookup that reaches one stops
// there. A bucket is newest first, so its first match is the list's.
// An index entry holds a bucket array of its own segment, by the name's hash, and the index
// below it (`next`), which answers for the rest. It was one binary trie ten levels deep holding
// the segment and everything below, built by path copies on top of the one below, every copy
// kept in the scratch arena until lowering ends: 8 MB of a self-emit's 34 MB arena. An array is
// the root's, so each one made is noted (`tab_live`) and given back when lowering ends
// (`tab_release`). The list is newest first and `tab_mark` answers its length, so a release
// gives back what was made after its mark and nothing a lowering kept for its records
// (`lcheck.mpl`, `lower_rec`) made before it.
$decl tab_live $mut $alloc IR.ints.node
$decl tab_n    $mut $alloc 0
$decl tab_note $func ($decl a 0) $do ($set tab_n ($call add ($call P.ival (tab_n), 1)))
  ($set tab_live ($call IR.ints.cons (a, $call IR.ints.val (tab_live))))
$decl tab_mark $func () $call P.ival (tab_n)
$fwd tab_drop_at
$decl tab_drop $func ($decl xs IR.ints.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (k, 0)) xs
        ($do ($call P.raw_free (xs.head))
             ($call tab_drop_at ($call IR.ints.val (xs.tail), $call P.box_ptr (xs.tail), k))),
  $case xs xs
)
$decl tab_drop_at $func ($decl xs IR.ints.node, $decl a 0, $decl k 0)
  $do ($call P.raw_free (a)) ($call tab_drop (xs, $call isub (k, 1)))
$decl tab_release $func ($decl m 0) {
  $decl k   $call isub ($call P.ival (tab_n), m)
  $decl ret $set tab_live ($call tab_drop ($call IR.ints.val (tab_live), k))
  $decl n   $set tab_n m
}.n
$decl pt_none $call array (0, pbinds.node)
$decl ptrie $union (
  { $prop tag "none" },
  { $prop tag "ix" $decl tbl pt_none  $decl next $alloc ptrie }
)
$decl pt_empty { $prop tag "none" }
$decl pt_ix  $func ($decl a pt_none, $decl n ptrie) {
  $prop tag "ix" $decl tbl a  $decl next $alloc n
}
$decl pt_val $func ($decl x ptrie) x
$decl pt_bucket $func ($decl a pt_none, $decl n "") $call mod ($call T.key_hash (n), $call alen (a))
// The slot an index entry carries, and the name: a slot no binding has, so telling one
// apart is an integer test, and a name no identifier can be (§2: none starts with `$`),
// since `lower_name` looks up "" for a node that is not a name.
$decl ix_slot -7

$decl bind_ent7 $func ($decl n "", $decl k "", $decl s 0, $decl t T.proto_ty,
                       $decl m 0, $decl tm 0, $decl x ptrie) {
  $decl name n  $decl kind k  $decl slot s  $decl ty t  $decl mod m  $decl tmpl tm
  $decl ix   $alloc x
}

$decl bind_ent6 $func ($decl n "", $decl k "", $decl s 0, $decl t T.proto_ty,
                       $decl m 0, $decl tm 0)
  $call bind_ent7 (n, k, s, t, m, tm, pt_empty)

$decl bind_ent5 $func ($decl n "", $decl k "", $decl s 0, $decl t T.proto_ty, $decl m 0)
  $call bind_ent6 (n, k, s, t, m, -1)

// The four-argument form every ordinary binding uses: nothing but a block with
// props is a module and nothing but a `$template` is a template, so -1 twice
// is the answer almost everywhere.
$decl bind_ent $func ($decl n "", $decl k "", $decl s 0, $decl t T.proto_ty)
  $call bind_ent6 (n, k, s, t, -1, -1)

$decl proto_bind $call bind_ent6 ("", "", 0, T.t_bot, 0, 0)
$decl benv       $specialize P.slist proto_bind

$decl found $func ($decl ok P.boolean, $decl b proto_pbind) { $decl hit ok  $decl bnd b }

$decl pt_scan $func ($decl xs pbinds.node, $decl n "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.name, n)) ($call found (true,
      xs.head)) ($call pt_scan ($call pbinds.val (xs.tail), n)),
  $case xs ($call found (false, proto_pbind))
)
// Through the entries below on a miss: a segment's own bucket first, as the list is newest
// first.
$decl pt_find $func ($decl tr ptrie, $decl n "") $match tr (
  $case {$prop tag "ix"} {
    $decl f   $if ($call eq_int ($call alen (tr.tbl), 0)) ($call found (false, proto_pbind))
                  ($call pt_scan ($call at (tr.tbl, $call pt_bucket (tr.tbl, n)), n))
    $decl ret $if f.hit f ($call pt_find ($call pt_val (tr.next), n))
  }.ret,
  $case tr ($call found (false, proto_pbind))
)

$decl as_pbind $func ($decl b proto_bind)
  $call pbind (b.name, b.kind, b.slot, b.ty, b.mod, b.tmpl)

$decl lookup $func ($decl e benv.node, $decl n "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_int (e.head.slot, ix_slot))
        ($call pt_find ($call pt_val (e.head.ix), n))
        ($if ($call eq_str (e.head.name, n)) ($call found (true,
            $call as_pbind (e.head))) ($call lookup (e.tail, n))),
  $case e ($call found (false, proto_pbind))
)

// Everything in `e` from its head down to the first index entry, which is where `with_index`
// can stop: that entry already answers for the rest.
$decl ix_segment $func ($decl e benv.node, $decl acc pbinds.node) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_int (e.head.slot, ix_slot)) acc
        ($call ix_segment (e.tail, $call pbinds.cons ($call as_pbind (e.head), acc))),
  $case e acc
)
$decl ix_base $func ($decl e benv.node) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_int (e.head.slot, ix_slot)) ($call pt_val (e.head.ix)) ($call ix_base (e.tail)),
  $case e pt_empty
)
// `ix_segment` hands the segment back oldest first, so consing each onto its bucket leaves
// the newest at the front — the binding the list would have found.
$decl ix_fill $func ($decl a pt_none, $decl xs pbinds.node) $match xs (
  $case {$prop tag "cons"} {
    $decl b   $call pt_bucket (a, xs.head.name)
    $decl w   $set ($call at (a, b)) ($call pbinds.cons (xs.head, $call at (a, b)))
    $decl ret $call ix_fill (a, $call pbinds.val (xs.tail))
  }.ret,
  $case xs ()
)
// The segment's own table, none when the segment is empty.
$decl ix_table $func ($decl xs pbinds.node) {
  $decl n   $call pbinds.length (xs, 0)
  $decl ret $if ($call eq_int (n, 0)) pt_none {
    $decl a    $call array (n, pbinds.node)
    $decl lv   $call tab_note ($call P.array_ptr (a))
    $decl f    $call ix_fill (a, xs)
    $decl ret2 a
  }.ret2
}.ret
$decl with_index $func ($decl e benv.node)
  $call benv.cons ($call bind_ent7 ("$index", "index", ix_slot, T.t_bot, -1, -1,
                       $call pt_ix ($call ix_table ($call ix_segment (e, pbinds.nil)),
                           $call ix_base (e))), e)

// ------------------------------------------------- the compile-time environment
//
// §4.10 makes `$decl` and `$prop` the one compile-time/runtime split: a prop
// has no layout slot, and its *value* is part of the block's type. So a block
// with props is two things at once — a runtime value with a layout, and a
// namespace the compiler resolves without emitting anything (§4.5: "a block is
// scope, record, module, namespace and (props-only) trait at once").
//
// The type carries a prop's value only when it is a scalar. A function-valued
// prop is `cv_opaque` — an identity, not code — so a projection onto one
// cannot be answered from the type, and lowering keeps the prop's *source*
// instead. That is what a module is here: the prop initializers, the
// environment they were written in, and where each has been lowered to.

// `kind` is "prop" or "decl". §4.10's split survives into the compile-time
// half: a `$prop` has no runtime entity at all and is lowered afresh wherever
// it is named, while a `$decl` — which is what a file's top level is made of
// (§3.3) — has one cell, initialised once in source order.
$decl mprop $func ($decl nm "", $decl n Pa.proto_node, $decl k "")
  { $decl name nm  $decl node n  $decl kind k }
$decl proto_mprop $call mprop ("", Pa.proto_node, "")
$decl mprops      $specialize P.slist proto_mprop

// A module's members by name (`mod_ent_g`'s `mix`): the first member of each name, its
// position among them, and the member list from it on — what `find_mprop` and `prop_rank`
// scanned the list for at every member lowered.
$decl mpent  $func ($decl n "", $decl p 0, $decl r mprops.node)
  { $decl name n  $decl pos p  $decl rest $alloc r }
$decl proto_mpent $call mpent ("", -1, mprops.nil)
$decl mpents $specialize P.slist proto_mpent
// The index is a bucket array sized to the members, by the name's hash. It was a binary
// trie ten levels deep built by path copies, every copy kept in the scratch arena until
// lowering ends: 5 MB of a self-emit's 34 MB arena. An array is the root's, so each one made
// is noted (`tab_live`) and given back when lowering ends (`tab_release`).
$decl mp_none $call array (0, mpents.node)
$decl mp_val  $func ($decl x mp_none) x
$decl mp_scan $func ($decl xs mpents.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs.head ($call mp_scan ($call mpents.val (xs.tail), n)),
  $case xs proto_mpent
)
$decl mp_bucket $func ($decl tr mp_none, $decl n "")
  $call mod ($call T.key_hash (n), $call alen (tr))
$decl mp_find $func ($decl tr mp_none, $decl n "")
  $if ($call eq_int ($call alen (tr), 0)) proto_mpent
      ($call mp_scan ($call at (tr, $call mp_bucket (tr, n)), n))
$decl mp_add $func ($decl tr mp_none, $decl e proto_mpent) {
  $decl b   $call mp_bucket (tr, e.name)
  $decl ret $set ($call at (tr, b)) ($call mpents.cons (e, $call at (tr, b)))
}.ret
// Only a name's first member is entered, so a bucket's match is the list's.
$decl mix_add $func ($decl tr mp_none, $decl xs mprops.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($or $call eq_str (xs.head.name, "") $call lt (-1, ($call mp_find (tr, xs.head.name)).pos))
        () ($do ($call mp_add (tr, $call mpent (xs.head.name, i, xs))) ()),
  $case xs ()
)
$decl mix_go $func ($decl tr mp_none, $decl xs mprops.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($call mix_add (tr, xs, i))
        ($call mix_go (tr, $call mprops.val (xs.tail), $call add (i, 1))),
  $case xs tr
)
// No members, no array: a prototype entry made while the module initialises has none, and
// so holds nothing `lf_free` gives back.
$decl mix_of $func ($decl ps mprops.node) {
  $decl n   $call mprops.length (ps, 0)
  $decl ret $if ($call eq_int (n, 0)) mp_none {
    $decl a    $call array (n, mpents.node)
    $decl lv   $call tab_note ($call P.array_ptr (a))
    $decl ret2 $call mix_go (a, ps, 0)
  }.ret2
}.ret

// A prop already lowered. `kind` is "global" for a function — lifted once, and
// every projection onto it is a fresh reference to the same index — or "pend"
// while its body is being lowered, which is what makes a prop that calls
// itself terminate (§4.9 memoises "before the body is typed" for the same
// reason).
$decl mdone $func ($decl nm "", $decl k "", $decl i 0, $decl t T.proto_ty,
                   $decl md 0, $decl tm 0, $decl sq 0) {
  $decl name nm  $decl kind k  $decl idx i  $decl ty t
  // What the value *is*, compile-time — a module of its own, or a template.
  // `$decl P $import "prelude"` inside a module is both a global and a
  // namespace, and the namespace is the half that matters.
  $decl mod md  $decl tmpl tm
  // Its number in `lstate.ndone`'s sequence, given by `note_prop`: what a rollback takes
  // back from the module's `done` and `dix` by (`md_undo`).
  $decl seq sq
}
$decl proto_mdone $call mdone ("", "", 0, T.t_bot, 0, 0)
$decl mdones      $specialize P.slist proto_mdone

// `base` is the directory this module's own `$import`s resolve from, and
// `path` the resolved file it was loaded from — empty for a block written in
// place. §4.14 makes the path the identity: "all imports of the same resolved
// file yield the same module".
// `file` is the source module whose text produced this one, which is the output its
// members are emitted in. For a real `$import` it is the module itself; for a
// `$specialize` it is where the **template** is written; for a props-bearing block
// literal it is the file the literal sits in. `path` is the naming identity and may
// be none of those — see `IR.fn`'s `mod` against `nmod`.
// The module's record once built (§4.14, see `mod_value`): its type, that type's
// interned index, and each `$decl` member's type index in layout order. Kept on the
// entry rather than beside it because §5.5's `put_snap` restores the module list and
// the type table together — so an index here can never outlive the table entry it
// names, which is the hazard every other cached index in this file ran into.
$decl mrec $func ($decl ok P.boolean, $decl t T.proto_ty, $decl i 0, $decl fs IR.ints.node)
  { $decl has ok  $decl ty t  $decl id i  $decl fids fs }
$decl no_mrec  $call mrec (false, T.t_unit, 0, IR.ints.nil)
$decl mrec_val $func ($decl r no_mrec) r

// `isctx` is the specialisation context the module's code was written in, in
// inference's spelling (see `opaque_at`): empty for a file, which §4.14 types at its
// own top level, and the enclosing `$specialize`'s key for a block literal in a
// template body — whose prop bodies inference typed inside that specialisation, and
// which lowering only reaches later, from wherever the first projection happens.
// `done` by name. `find_mdone` scanned the list — 13% of a self-emit, since every
// projection onto a module member asks it — so the entry carries a trie keyed by the
// name's hash as well. On the entry rather than beside it, so a rollback restores the two
// together. A bucket is newest first like the list, so the first match is the same one.
// Written in place, as `done` is (`note_prop`): a branch's children are cells.
$decl dxtrie $union (
  { $prop tag "leaf"   $decl items $alloc mdones.node },
  { $prop tag "branch" $decl lo $mut $alloc dxtrie  $decl hi $mut $alloc dxtrie }
)
$decl dx_leaf $func ($decl xs mdones.node) { $prop tag "leaf" $decl items $alloc xs }
$decl dx_branch $func ($decl l dxtrie, $decl h dxtrie) {
  $prop tag "branch" $decl lo $mut $alloc l  $decl hi $mut $alloc h
}
$decl dx_val   $func ($decl x dxtrie) x
$decl dx_items $func ($decl tr dxtrie)
    $match tr ($case {$prop tag "leaf"} ($call mdones.val (tr.items)), $case tr mdones.nil)
// The one empty leaf every absent child shares: a write replaces a child, never a leaf, so
// it is never written, and a fresh one per child was an allocation per level (PERF.md).
$decl dx_nil $call dx_leaf (mdones.nil)
$decl dx_kid $func ($decl tr dxtrie, $decl hi P.boolean) $match tr (
  $case {$prop tag "branch"} ($call dx_val ($if hi tr.hi tr.lo)),
  $case tr dx_nil
)
$decl dx_depth 10
$decl dx_key   $func ($decl nm "") $call mod ($call T.key_hash (nm), 1021)
$decl dx_scan $func ($decl xs mdones.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, nm)) xs
        ($call dx_scan ($call mdones.val (xs.tail), nm)),
  $case xs mdones.nil
)
$decl dx_find $func ($decl tr dxtrie, $decl k 0, $decl nm "") $match tr (
  $case {$prop tag "branch"}
    $if ($call eq_int ($call mod (k, 2), 0)) ($call dx_find ($call dx_val (tr.lo), $call div (k, 2),
        nm))
        ($call dx_find ($call dx_val (tr.hi), $call div (k, 2), nm)),
  $case tr ($call dx_scan ($call dx_items (tr), nm))
)
$decl dx_add $func ($decl tr dxtrie, $decl k 0, $decl d 0, $decl m proto_mdone)
  $if ($call not ($call lt (d, dx_depth))) ($call dx_leaf ($call mdones.cons (m,
      $call dx_items (tr)))) {
    $decl lo $call dx_kid (tr, false)
    $decl hi $call dx_kid (tr, true)
    $decl up $call eq_int ($call mod (k, 2), 0)
    $decl ret  $if up ($call dx_branch ($call dx_add (lo, $call div (k, 2), $call add (d, 1), m),
        hi))
                    ($call dx_branch (lo, $call dx_add (hi, $call div (k, 2), $call add (d, 1), m)))
  }.ret
$decl dx_empty $call dx_leaf (mdones.nil)
// `m` added to the bucket for key `k` below the branch `tr` (at depth `d`), in place; a path
// through an empty subtree is built new (`dx_add`).
$decl dx_write $func ($decl tr dxtrie, $decl k 0, $decl d 0, $decl m proto_mdone) $match tr (
  $case {$prop tag "branch"} {
    $decl up   $call eq_int ($call mod (k, 2), 0)
    $decl kid  $call dx_val ($if up tr.lo tr.hi)
    $decl k2   $call div (k, 2)
    $decl d2   $call add (d, 1)
    $decl ret2 $match kid (
        $case {$prop tag "branch"} $call dx_write (kid, k2, d2, m),
        $case kid {
          $decl nw   $if ($call eq_int (d2, dx_depth))
                         ($call dx_leaf ($call mdones.cons (m, $call dx_items (kid))))
                         ($call dx_add (kid, k2, d2, m))
          $decl ret3 $do ($if up ($set tr.lo nw) ($set tr.hi nw)) ()
        }.ret3)
  }.ret2,
  $case tr ()
)
// The entries of `xs` numbered below `n`: a bucket and `done` are newest first, so the ones
// from `n` on are their head.
$decl done_below $func ($decl xs mdones.node, $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head.seq, n)) xs ($call done_below ($call mdones.val (xs.tail), n)),
  $case xs xs
)
// The bucket for key `k` below the branch `tr` (at depth `d`) put back to its entries
// numbered below `n`.
$decl dx_drop $func ($decl tr dxtrie, $decl k 0, $decl d 0, $decl n 0) $match tr (
  $case {$prop tag "branch"} {
    $decl up   $call eq_int ($call mod (k, 2), 0)
    $decl kid  $call dx_val ($if up tr.lo tr.hi)
    $decl d2   $call add (d, 1)
    $decl ret2 $if ($call eq_int (d2, dx_depth)) {
        $decl xs   $call dx_items (kid)
        $decl ret3 $match xs (
            $case {$prop tag "cons"}
              $if ($call lt (xs.head.seq, n)) ()
                  ($do ($if up ($set tr.lo ($call dx_leaf ($call done_below (xs, n))))
                               ($set tr.hi ($call dx_leaf ($call done_below (xs, n)))))
                       ()),
            $case xs ())
      }.ret3 ($call dx_drop (kid, $call div (k, 2), d2, n))
  }.ret2,
  $case tr ()
)

$decl mod_ent_g $func ($decl i 0, $decl ps mprops.node, $decl ds mdones.node,
                       $decl en benv.node, $decl bs "", $decl pt "", $decl pe benv.node,
                       $decl fl "", $decl rc no_mrec, $decl ic "", $decl dx dxtrie,
                       $decl bf "", $decl sh pbinds.node, $decl mp mp_none) {
  // `done`, `rec` and `dix` change as the module's members are lowered, in place
  // (`note_prop`, `rec_set`), and every copy of the entry shares them. A rollback takes back
  // what was added since its snapshot by number (`md_undo`); `recseq` is `rec`'s.
  $decl id   i  $decl props $alloc ps  $decl done $mut $alloc ds  $decl env $alloc en
  $decl base bs  $decl path pt  $decl file fl  $decl isctx ic
  // Where a spliced template's base was written (`lstate`'s `bfile`), so a prop of the
  // module lowered later still reports a far line against that file.
  $decl bfile bf
  // `with_props (en, ps, i)`, built once at registration. See `with_props`.
  $decl penv $alloc pe
  $decl rec  $mut $alloc rc  $decl recseq $mut $alloc -1
  $decl dix  $mut $alloc dx
  // The `$decl` members whose names the root also binds (`shadows_of`), each with its
  // position among the members as its `slot`, which are all `later_members` has to look at
  // (`"$all"` when the root was not known yet); and its members by name (`mix_of`).
  $decl shadow $alloc sh
  $decl mix    $alloc mp
}


$decl mod_ent_f $func ($decl i 0, $decl ps mprops.node, $decl ds mdones.node,
                       $decl en benv.node, $decl bs "", $decl pt "", $decl pe benv.node,
                       $decl fl "")
  $call mod_ent_g (i, ps, ds, en, bs, pt, pe, fl, no_mrec, "", dx_empty, "", pbinds.nil,
      $call mix_of (ps))

$decl mod_ent $func ($decl i 0, $decl ps mprops.node, $decl ds mdones.node,
                     $decl en benv.node, $decl bs "", $decl pt "", $decl pe benv.node)
  $call mod_ent_f (i, ps, ds, en, bs, pt, pe, "")
$decl proto_mod $call mod_ent (0, mprops.nil, mdones.nil, benv.nil, "", "", benv.nil)

// A module's lowered member by name: `find_mdone`'s answer, the list from that entry on.
$decl find_mdone_m $func ($decl m proto_mod, $decl nm "")
  $call dx_find ($call dx_val (m.dix), $call dx_key (nm), nm)
$decl mods_list $specialize P.slist proto_mod

// Every member of a module bound at once, which is what a `$prop` body and a
// `$func` member's body both resolve against (§4.10).
//
// Declared up here because it is computed **once per module**, in
// `fresh_mod_at`, and kept on the entry as `penv`. Its five callers all passed
// the same three things — `(m.env, m.props, m.id)` — so the answer never
// differed between them, and `note_prop` only ever rewrites the `done` list, so
// it never goes stale. Rebuilding it per prop lowered, and again on every
// `replay_union` (which is every `xs.node` in the program), measured **41.08 MB
// across 5,140 calls** on the front end: 8.2% of the run, and all but one call
// per module of it redundant.
$decl with_props $func ($decl e benv.node, $decl xs mprops.node, $decl mid 0) $match xs (
  $case {$prop tag "cons"}
    $call with_props ($if ($call eq_str (xs.head.kind, "effect")) e
                         ($call benv.cons ($call bind_ent5 (xs.head.name, "prop", 0, T.t_bot, mid), e)),
        $call mprops.val (xs.tail), mid),
  $case xs e
)

// §4.9's other half. A template is compile-time and has no runtime value at
// all, so what lowering keeps is the same three things a module keeps: the
// generic names, the body, and the environment it was written in.
// `key` is the template's **stable** identity — the module it was written in and its
// member name, e.g. `prelude_list`. `id` is a counter, so it is handed out in load
// order and cannot name anything: two programs that import the same template in a
// different order give it different ids. The key is what a specialisation is named
// from, and §4.14 plus §4.1 are what make it unique — one binding per name in the
// block that is the module's file.
// `file` is where the template is **written**, which is where its specialisations are
// emitted: §4.9 makes an instantiation the template's code, so putting it in whichever
// module happened to reach it first would make that file's text depend on the program.
// `iid` is the id *inference* gave the same template (`infer.mpl`'s `ct_id`, tag 7),
// which is the head of its memo key and so of every identity minted in a
// specialisation's body — see `opaque_at` and `spec_build`.
// `ctg` is §4.9's compile-time generics, the same set inference computes, found on
// first use (`tmpl_ctg`) — `ctok` says it has been, and an entry being computed is
// `ctok` with an empty set, which errs permissive for a template reaching itself
// through another. `vk` is the value part of one specialisation's memo key: a copy of
// the record made per `$specialize` carries it, with the literals substituted into
// `body`, so the build paths read both off `r` like everything else.
$decl tmpl_rec_x $func ($decl i 0, $decl gs strs.node, $decl bd Pa.proto_node,
                        $decl en benv.node, $decl ky "", $decl fl "", $decl ii 0,
                        $decl cg Pa.ctgs.node, $decl ck P.boolean, $decl v "", $decl bf "") {
  $decl id   i  $decl generics gs  $decl body bd  $decl env en  $decl key ky
  $decl file fl  $decl iid ii  $decl ctg cg  $decl ctok ck  $decl vk v
  $decl bfile bf
}
$decl tmpl_rec_k $func ($decl i 0, $decl gs strs.node, $decl bd Pa.proto_node,
                        $decl en benv.node, $decl ky "", $decl fl "", $decl ii 0)
  $call tmpl_rec_x (i, gs, bd, en, ky, fl, ii, Pa.ctgs.nil, false, "")
$decl tmpl_rec $func ($decl i 0, $decl gs strs.node, $decl bd Pa.proto_node, $decl en benv.node)
  $call tmpl_rec_k (i, gs, bd, en, "", "", 0)
$decl proto_tmpl $call tmpl_rec (0, strs.nil, Pa.proto_node, benv.nil)
$decl tmpls_list $specialize P.slist proto_tmpl

// §4.9: "Typing is memoized per **argument type**." Lowering memoises the same
// way and for a stronger reason — two uses of one specialisation must share
// its lifted functions, or every `$specialize P.list Int` in a program would
// emit its own `cons`. The key is the interned index of each argument's type,
// which is exact: interning is by `T.same`, and de Bruijn binders make
// alpha-equivalent types identical (§5.5).
//
// `mod` -2 is a first build in progress and -3 a self-reaching one's builder being lowered
// (`spec_knot`): `depth` is how many `$func` literals enclosed the build, and `fn` the
// builder's index.
$decl spec_ent_x $func ($decl t 0, $decl ks IR.ints.node, $decl m 0, $decl bt T.proto_ty,
    $decl v "", $decl d 0, $decl f 0)
  { $decl tmpl t  $decl keys ks  $decl mod m  $decl bty bt  $decl vk v  $decl depth d  $decl fn f }
$decl spec_ent_v $func ($decl t 0, $decl ks IR.ints.node, $decl m 0, $decl bt T.proto_ty,
    $decl v "")
  $call spec_ent_x (t, ks, m, bt, v, 0, -1)
$decl spec_ent $func ($decl t 0, $decl ks IR.ints.node, $decl m 0, $decl bt T.proto_ty)
  $call spec_ent_v (t, ks, m, bt, "")
$decl proto_spec $call spec_ent (0, IR.ints.nil, 0, T.t_bot)
$decl specs_list $specialize P.slist proto_spec

$decl same_keys $func ($decl a IR.ints.node, $decl b IR.ints.node) $match a (
  $case {$prop tag "cons"} $match b (
    $case {$prop tag "cons"}
      $if ($call eq_int (a.head, b.head))
          ($call same_keys ($call IR.ints.val (a.tail), $call IR.ints.val (b.tail))) false,
    $case b false),
  $case a ($call IR.ints.is_nil (b))
)

// The finders below answer the list **from the entry on**, or nil — never a fresh
// one-element list. Every caller reads only `.head` and tests for `cons`, so the suffix
// is the same answer without an allocation; building the one-element list made
// `dx_scan` alone 415k cons cells of a self-emit (PERF.md).
$decl find_tmpl $func ($decl xs tmpls_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (6, $call tmpls_list.length (xs, 0))) 0)
             xs)
        ($call find_tmpl (xs.tail, i)),
  $case xs tmpls_list.nil
)

// By inference's identity (`iid`), which a template argument's memo key carries.
$decl find_tmpl_iid $func ($decl xs tmpls_list.node, $decl ii 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.iid, ii))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (6, $call tmpls_list.length (xs, 0))) 0)
             xs)
        ($call find_tmpl_iid (xs.tail, ii)),
  $case xs tmpls_list.nil
)

$decl find_spec $func ($decl xs specs_list.node, $decl i 0, $decl ks IR.ints.node,
    $decl v "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $and $call eq_int (xs.head.tmpl, i) $call eq_str (xs.head.vk, v)
              $call same_keys ($call IR.ints.val (xs.head.keys), ks))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (7, $call specs_list.length (xs, 0))) 0)
             xs)
        ($call find_spec (xs.tail, i, ks, v)),
  $case xs specs_list.nil
)

$decl find_mod_path $func ($decl xs mods_list.node, $decl p "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call not ($call eq_str (p, "")) $call eq_str (xs.head.path, p))
        xs
        ($call find_mod_path (xs.tail, p)),
  $case xs mods_list.nil
)

$decl find_mprop $func ($decl xs mprops.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs
        ($call find_mprop (xs.tail, n)),
  $case xs mprops.nil
)

$decl find_mdone $func ($decl xs mdones.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs
        ($call find_mdone (xs.tail, n)),
  $case xs mdones.nil
)

// ------------------------------------------------------------------ state
//
// The interned type table, the frame counter for the function being lowered,
// and the diagnostics. Storage is widened to what gets written into it (§4.2:
// `$new` takes the type of its operand, so `$new xs.nil` would be storage only
// the empty list fits).

$decl mrank       $func ($decl m "", $decl n 0) { $decl mod m  $decl next n }
$decl proto_mrank $call mrank ("", 0)
$decl mranks_list $specialize P.slist proto_mrank

// §4.10: a function-valued prop's identity — the `cv_opaque` id its block's *type*
// carries — and the module whose source holds it. See `prop_by_id`.
$decl opq_ent   $func ($decl i 0, $decl m 0, $decl nm "") { $decl id i  $decl mod m  $decl name nm }
$decl proto_opq $call opq_ent (0, 0, "")
$decl opq_list  $specialize P.slist proto_opq

// The module list by id. `find_mod` used to scan `st.mods` comparing ids — 7.4% of a
// self-emit once types compared in O(1) — so the entries are indexed by a trie on the id's
// bits, which holds the *current* version of each. The list beside it holds each module
// as registered and answers only `find_mod_path`, by fields that never change; both are
// restored together by `put_snap`. A leaf holds the one entry for its id.
//
// Written in place (`mx_set`): a branch's children are cells, and a registration fills the
// leaf for its id; `put_snap` clears the ids registered since its snapshot (`mx_clear`). An
// entry is never replaced: what changes in one is written in its own cells (`note_prop`). It
// was persistent, and each write copied the sixteen branches above its leaf so a snapshot
// could keep the old version: 35 MB of a self-emit's garbage (PERF.md, 2026-12-01).
$decl mxtrie $union (
  { $prop tag "leaf"   $decl items $alloc mods_list.node },
  { $prop tag "branch" $decl lo $mut $alloc mxtrie  $decl hi $mut $alloc mxtrie }
)
$decl mx_leaf $func ($decl xs mods_list.node) { $prop tag "leaf" $decl items $alloc xs }
$decl mx_branch $func ($decl l mxtrie, $decl h mxtrie) {
  $prop tag "branch" $decl lo $mut $alloc l  $decl hi $mut $alloc h
}
$decl mx_val   $func ($decl x mxtrie) x
$decl mx_items $func ($decl tr mxtrie)
    $match tr ($case {$prop tag "leaf"} ($call mods_list.val (tr.items)), $case tr mods_list.nil)
// The one empty leaf every absent child shares: a write replaces a child, never a leaf, so
// it is never written, and a fresh one per child was an allocation per level (PERF.md).
$decl mx_nil $call mx_leaf (mods_list.nil)
// Sixteen levels: 65,536 modules, against a dozen in the compiler.
$decl mx_depth 16
$decl mx_find $func ($decl tr mxtrie, $decl k 0, $decl d 0) $match tr (
  $case {$prop tag "branch"}
    $if ($call eq_int ($call mod (k, 2), 0)) ($call mx_find ($call mx_val (tr.lo), $call div (k, 2),
        $call add (d, 1)))
        ($call mx_find ($call mx_val (tr.hi), $call div (k, 2), $call add (d, 1))),
  $case tr ($call mx_items (tr))
)
// A path from depth `d` down to the leaf `lf` at key `k`, every other child empty.
$decl mx_path $func ($decl lf mxtrie, $decl k 0, $decl d 0)
  $if ($call not ($call lt (d, mx_depth))) lf
      ($if ($call eq_int ($call mod (k, 2), 0))
           ($call mx_branch ($call mx_path (lf, $call div (k, 2), $call add (d, 1)), mx_nil))
           ($call mx_branch (mx_nil, $call mx_path (lf, $call div (k, 2), $call add (d, 1)))))
// The leaf for key `k` below the branch `tr` (at depth `d`) replaced by `lf`, in place,
// answering the leaf it replaced (empty where there was no path, which is built).
$decl mx_write $func ($decl tr mxtrie, $decl k 0, $decl d 0, $decl lf mxtrie) $match tr (
  $case {$prop tag "branch"} {
    $decl up  $call eq_int ($call mod (k, 2), 0)
    $decl kid $call mx_val ($if up tr.lo tr.hi)
    $decl k2  $call div (k, 2)
    $decl d2  $call add (d, 1)
    $decl ret2 $if ($call eq_int (d2, mx_depth))
        ($do ($if up ($set tr.lo lf) ($set tr.hi lf)) kid)
        ($match kid (
          $case {$prop tag "branch"} $call mx_write (kid, k2, d2, lf),
          $case kid $do ($if up ($set tr.lo ($call mx_path (lf, k2, d2)))
                                ($set tr.hi ($call mx_path (lf, k2, d2))))
                        mx_nil))
  }.ret2,
  $case tr mx_nil
)
// Ids `i` to `hi - 1`, registered since a snapshot, taken out again.
$decl mx_clear $func ($decl tr mxtrie, $decl i 0, $decl hi 0)
  $if ($call lt (i, hi)) ($do ($call mx_write (tr, i, 0, mx_nil)) ($call mx_clear (tr,
      $call add (i, 1), hi))) ()

// A read of a function-valued prop whose source had not been lowered yet when the read
// was, kept until the end of the file. See `prop_pending`.
$decl pend_ent $func ($decl i 0, $decl nm "", $decl k 0, $decl t T.proto_ty, $decl n Pa.proto_node)
  { $decl id i  $decl name nm  $decl idx k  $decl ty t  $decl node n }
$decl proto_pend $call pend_ent (0, "", 0, T.t_bot, Pa.proto_node)
$decl pend_list  $specialize P.slist proto_pend

// §4.15a: a `$defer` registered and not yet run — its expression and the environment where
// it stands, so it is lowered against the names it was written among however many blocks
// nest between it and an exit. Newest first, for the current function only: `lower_func`
// starts each body with none, since `$try` returns from the nearest `$func`.
//
// `key` is empty for a block's own `$defer`, and the position of a `$new` literal for one
// of its storage's (DEFER.md step 3): those belong to the storage's owner, not the block.
// `flag` is the frame slot saying whether that literal ran, or -1 when it always does: one
// in an `$if` or `$match` arm may not have (example 10), and its deferrals run only if so.
$decl dfr_ent   $func ($decl n Pa.proto_node, $decl e benv.node, $decl k "", $decl f -1)
  { $decl node n  $decl env $alloc e  $decl key k  $decl flag f }
$decl proto_dfr $call dfr_ent (Pa.proto_node, benv.nil, "")
$decl dfr_list  $specialize P.slist proto_dfr

// §5.3a's constructor (STORAGE.md R3): a function whose body is a `$new`, or a tail call to
// one. It answers its block by value and its caller makes the storage, so the call is a
// `$new` written where it stands; the block's deferrals are lifted into `drop`, a function
// of the block's fields (`build_drop`), which the caller's owner calls. `key` is the
// constructor's global index, or a local function's `ldef_ent` id (-2 and below); `vty`
// is the block's value type, `rty` the reference the call makes, `dty` `drop`'s type, and
// `drop` -1 when the block has no deferrals. A `$try` among the block's items can leave it
// unbuilt (§4.15): `res` is what the constructor answers, `vty` joined with what each `$try`
// returns, and `out` what the call is, `rty` joined with the same — both `vty` and `rty`
// when there is no `$try`.
//
// A call through a constructor's value is **dynamic** (SPEC §5.3a, STORAGE.md "A constructor
// as a value"): it answers `{b, d}`, `res` and the block's `drop` together, so `dyn` says so
// and `drop` is then the caller's slot holding `d`. `fn` is the function a call by name
// makes, when it is not `key` itself: a constructor's shim and a thunk naming the shim are
// registered under their own indices and call the constructor. `name` and `file` are the
// constructor's, for naming its shim, and `at` its position.
$decl ctor_ent $func ($decl k 0, $decl d 0, $decl dt T.proto_ty, $decl vt T.proto_ty,
                      $decl rt T.proto_ty, $decl rs T.proto_ty, $decl ot T.proto_ty,
                      $decl f -1, $decl dn $union (false, true), $decl nm "", $decl fl "",
                      $decl sp 0, $decl rgt $call T.tval (T.t_bot)) {
  $decl key k  $decl drop d  $decl dty dt  $decl vty vt  $decl rty rt  $decl res rs  $decl out ot
  $decl fn f  $decl dyn dn  $decl name nm  $decl file fl  $decl at sp  $decl rg rgt
}
$decl proto_ctor $call ctor_ent (-1, -1, T.t_bot, T.t_bot, T.t_bot, T.t_bot, T.t_bot)
// SPEC §5.3a: `$alloc` of a constructing call allocates the block the call constructs. While
// the operand is lowered, `ctalloc` holds the call's site (`keep_key`) and what the `$alloc`
// allocates with — the root's, or (`user` 1) the `alloc` member `mir` of the `allocator` in
// `env` — and the `$alloc` form itself (`at`). `ctor_site`, at that site, allocates the block
// there instead of in the frame and hands its `drop` to the allocator (`alloc_fin`), then sets
// `done`, so that the `$alloc` answers the call's own result rather than allocating again.
$decl cta_ent $func ($decl k "", $decl u 0, $decl en benv.node, $decl m IR.exprs.node,
                    $decl mt T.proto_ty, $decl an Pa.proto_node, $decl dn 0) {
  $decl key k  $decl user u  $decl env en  $decl mir m  $decl mty mt  $decl at an  $decl done dn
}
$decl proto_cta $call cta_ent ("", 0, benv.nil, IR.exprs.nil, T.t_bot, $call Pa.n_unit (0, 0), 0)
$decl cta_val $func ($decl c proto_cta) c
// `c` under another key.
$decl ctor_as $func ($decl c proto_ctor, $decl k 0)
  $call ctor_ent (k, c.drop, c.dty, c.vty, c.rty, c.res, c.out, c.fn, c.dyn, c.name, c.file,
      c.at, c.rg)
// `c` with `drop` replaced.
$decl ctor_drop $func ($decl c proto_ctor, $decl d 0)
  $call ctor_ent (c.key, d, c.dty, c.vty, c.rty, c.res, c.out, c.fn, c.dyn, c.name, c.file,
      c.at, c.rg)
$decl ctor_list  $specialize P.slist proto_ctor
// SPEC §5.3a, composition: the storage a constructor's own call makes — a frame `$new`, or the
// block of a constructing call — is built in place in its caller's frame, in a region the
// caller provides and passes as a hidden last parameter. While a constructor's body is
// lowered, `slot` is that parameter's frame slot and `tys` the storage placed in it so far,
// newest first; the region is a block of them in order (`rg_type`). A function forwarding to
// such a constructor passes its own region on: `fs` is that parameter's slot. `rd` is the
// slot a field of the region is read through (`rg_at`): the constructor's own parameter, or
// in its `drop`, which reads what the body kept there, the `drop`'s. -1 is none.
$decl rg_ent $func ($decl s -1, $decl ts T.tys.node, $decl f -1, $decl r -1) {
  $decl slot s  $decl tys ts  $decl fs f  $decl rd r
}
$decl proto_rg $call rg_ent (-1, T.tys.nil, -1, -1)
$decl rg_val $func ($decl r proto_rg) r

// §3.4's defaults, which a short call needs. A known function's definition context —
// its parameters' source and the scope they are evaluated in — and the wrappers built
// from it. See `short_callee`.
$decl fdef_ent $func ($decl i 0, $decl ps Pa.nodes.node, $decl en benv.node,
                      $decl md "", $decl fl "", $decl ic "", $decl nm "", $decl bf "") {
  $decl idx   i  $decl params $alloc ps  $decl env $alloc en  $decl mod md  $decl file fl
  $decl isctx ic
  $decl name  nm
  $decl bfile bf
}
$decl proto_fdef $call fdef_ent (0, Pa.nodes.nil, benv.nil, "", "", "", "", "")
$decl fdef_list  $specialize P.slist proto_fdef

// A wrapper `w` for calls to `g` that supply `k` arguments; `ty` and `node` are kept
// while it is pending, for building it and for reporting.
$decl wrap_ent $func ($decl g 0, $decl k 0, $decl w 0, $decl t T.proto_ty, $decl n Pa.proto_node)
  { $decl fn g  $decl nargs k  $decl idx w  $decl ty t  $decl node n }
$decl proto_wrap $call wrap_ent (0, 0, 0, T.t_bot, Pa.proto_node)
$decl wrap_list  $specialize P.slist proto_wrap

// §4.9: "Two specializations whose arguments have the same types … share the same
// code." A `$func` literal inside a specialisation is lifted once per memo key, and
// every later evaluation builds only its closure — the same code, this frame's
// captures. Keyed on the specialisation's key (`isctx`) and where the literal is
// written; outside a specialisation `isctx` is empty and nothing is memoised.
$decl fnm_ent   $func ($decl k "", $decl i 0,
    $decl t T.proto_ty) { $decl key k  $decl idx i  $decl ty t }
$decl proto_fnm $call fnm_ent ("", 0, T.t_bot)
$decl fnm_list  $specialize P.slist proto_fnm

// §4.10's receivers. A module whose props have one records its name and the type the
// receiver is captured at: the block's own type for a value, a reference to it for `$mut`
// storage, so a member writes what the declaration can.
$decl rcv_ent $func ($decl m 0, $decl n "", $decl t T.proto_ty)
  { $decl mid m  $decl name n  $decl ty t }
$decl proto_rcv $call rcv_ent (0, "", T.t_bot)
$decl rcv_list $specialize P.slist proto_rcv

// §4.9's template written in a frame reads that frame where it is *written*, and its
// environment names that frame's slots — right where it was written, and wrong in a `$func`
// nested there, or in a builder, which have frames of their own. A view is the environment
// a template's body is lowered against from here: its frame's bindings rebound to the
// `$func`'s captures, or to the builder's parameters (`frame_caps`). Also the shape of one
// template's frame bindings, which is what `frame_caps` answers.
$decl tview_ent $func ($decl i 0, $decl en benv.node) { $decl id i  $decl env en }
$decl proto_tview $call tview_ent (0, benv.nil)
$decl tviews $specialize P.slist proto_tview
// A value-bodied specialisation being lowered (`spec_expr`), by its key, with what a use of it
// inside its own body types as: §5.5's placeholder on the first pass, the closed type after.
$decl sx_ent   $func ($decl k "", $decl t T.proto_ty) { $decl key k  $decl ty t }
$decl proto_sx $call sx_ent ("", T.t_bot)
$decl sxs      $specialize P.slist proto_sx
// The body a value-bodied `$specialize` expanded, by its site (`spec_site`). SPEC §4.9 makes
// a `$new` in it frame storage of the scope the `$specialize` stands in, so DEFER.md's flow
// rule follows a place through it to the `$decl` that owns it (`flows_form`), as it does
// through `$do`; without this the instance's deferrals ran as soon as it was built.
$decl sb_ent   $func ($decl k "", $decl b Pa.proto_node) { $decl key k  $decl body $alloc b }
$decl proto_sb $call sb_ent ("", Pa.proto_node)
$decl sbs      $specialize P.slist proto_sb
// A member in progress whose trait its own body takes (`ltrait_of`), with the placeholder
// that trait is on the first pass.
$decl ts_ent   $func ($decl i 0, $decl v 0, $decl b T.proto_ty, $decl q "")
  { $decl idx i  $decl var v  $decl blk b  $decl qual q }
$decl proto_ts $call ts_ent (0, 0, T.t_bot, "")
$decl tsl      $specialize P.slist proto_ts

// §3.4's defaults of a `$func` a block's `$decl` binds — a *local* function, which has no
// definition context of the `fdef_ent` kind, since it is a closure and no wrapper could hold
// its captures. A short call lowers the omitted defaults where it stands, in the callee's
// scope: so like a template's body they are source lowered at each use, and they reach
// through views the same way (`frame_caps`). Identified by `id`, -2 and below, which the
// binding carries where a template's id would go: every test of that field asks for a
// template as `lt (-1, tmpl)`, so a negative one is no template to any of them.
$decl ldef_ent $func ($decl i 0, $decl ps Pa.nodes.node, $decl en benv.node)
  { $decl id i  $decl params ps  $decl env en }
$decl proto_ldef $call ldef_ent (0, Pa.nodes.nil, benv.nil)
$decl ldef_list $specialize P.slist proto_ldef

$decl find_rcv $func ($decl xs rcv_list.node, $decl m 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.mid, m)) xs
        ($call find_rcv (xs.tail, m)),
  $case xs rcv_list.nil
)
// `find_rcv`'s answer `r`, logged as a read of table `t` (`lc_hit`): both receiver lists use it.
$decl lc_rcv $func ($decl t 0, $decl r rcv_list.node)
  $do ($if ($call P.bval (lc_on)) ($match r (
           $case {$prop tag "cons"} ($call lc_hit (t, $call rcv_list.length (r, 0))),
           $case r 0)) 0)
      r

$decl find_fnm $func ($decl xs fnm_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (5, $call fnm_list.length (xs, 0))) 0)
             xs)
        ($call find_fnm (xs.tail, k)),
  $case xs fnm_list.nil
)

// INCREMENTAL.md 3c: what one load asked of code that is not its own, in order — what a load
// read from its record must ask for again, since nothing else would (`lc_replay`). `kind` is
// `L` a nested load (`a` its key), `S` a specialisation made (`a` the template's key, `b` its
// value key, `tys` the argument types), `M` a member of another file's module lowered (`a` its
// module's path, `b` the member), `W` a short call's wrapper (the
// arguments as `b`, `k` the callee's index until the record names it by key, `tys` its type)
// and `P` a deferred prop read (`k` the identity, `b` the name,
// `tys` its type). Only what the load's own code asked: what a request asks in turn, asking
// it again asks too.
$decl rq_ent $func ($decl kd "", $decl x "", $decl y "", $decl n 0, $decl ts T.tys.node)
  { $decl kind kd  $decl a x  $decl b y  $decl k n  $decl tys ts }
$decl proto_rq $call rq_ent ("", "", "", 0, T.tys.nil)
$decl rqs      $specialize P.slist proto_rq

// INCREMENTAL.md step 3's checking build (`lcheck`): each module's record as it was when
// the module was loaded (`text`), and what its loading added to each whole-program table,
// less what the modules it loaded added (`delta`). See `lc_leave`.
// `ord` is the load's ordinal (`lc_cur`), and `blens`/`alens` what `lc_lens` measured when it
// began and ended, so an entry at a position between them was written by it or a load inside it.
// `mid` is the module rendered. A load also makes modules of its own besides its file's — a
// specialisation's, a block literal's — and each of those it made itself, not in a load inside
// it, gets a record too, `sub` true, with the load's `ord` and no lengths.
// `rqs` is what the load asked (`rq_ent`, oldest first) and `ranks` the counters its own code
// drew from with their values when it ended (`K` lines), both in `text`.
// `facts` is what emit found of the load's functions (§6a's `Y` and `G` lines, `lc_facts`),
// which a driver adds once the program is emitted.
$decl lcrec       $func ($decl k "", $decl t "", $decl d "", $decl o 0, $decl b IR.ints.node,
                         $decl a IR.ints.node, $decl m 0, $decl sb $union (false, true),
                         $decl rq "", $decl fc "")
  { $decl key k  $decl text t  $decl delta d  $decl ord o  $decl blens b  $decl alens a
    $decl mid m  $decl sub sb  $decl reqs rq  $decl facts fc }
$decl proto_lcrec $call lcrec ("", "", "", 0, IR.ints.nil, IR.ints.nil, 0, false, "", "")
$decl lcrec_list  $specialize P.list proto_lcrec
// INCREMENTAL.md 3c's second lowering (`lcheck`): the first one's records, oldest first, and
// whether to read a load from its record (`lc_replay`) instead of lowering it.
$decl lc_rep   $mut $alloc $union (false, true)
$decl lc_rrecs $mut $alloc lcrec_list.node
// `mplc -g`: whether lowering notes the source line of each item and function body for emit's
// `#line` (`IR.lnote`, `note_line`). Off, nothing is noted and the C is as it was.
$decl lines_on $mut $alloc $union (false, true)
$decl lc_rfind $func ($decl xs lcrec_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($if xs.head.sub false ($call eq_str (xs.head.key, k))) xs.head
        ($call lc_rfind ($call lcrec_list.val (xs.tail), k)),
  $case xs proto_lcrec
)
$decl lcvs        $specialize P.list IR.ints.node
// The open loads' ordinals and `lc_lens` at their start, innermost first, and the next ordinal.
$decl lc_ords $mut $alloc IR.ints.node
$decl lc_bstk $mut $alloc lcvs.node
$decl lc_n    $mut $alloc 0

$decl lstate $func () {
  // §9.3's table, pending half: **newest first**, so an append is one cell.
  $decl tpend  $mut $alloc T.tys.node
  $decl ntypes $mut $alloc 0
  $decl nslots $mut $alloc 0
  // How many §5.7 type-only positions enclose what is being lowered (`type_only`). A
  // generic inferred by application has a type and no value (`tyhole`), so reading one
  // anywhere else is reported.
  $decl tonly  $mut $alloc 0
  // How many of §8's examples enclose what is being lowered (`example_ty`): read for their
  // type, so a generic may stand there (`gen_value`).
  $decl exonly $mut $alloc 0
  // A `$func` literal a block's `$decl` binds (`lower_item`): its name, handed to the
  // literal's lowering, and then, while that body is lowered, the function it names —
  // its lifted index, its type, and its captures' types — so naming it inside its own
  // body is a closure over itself (STDLIB.md, P10).
  $decl recname $mut $alloc ""
  // `spec_fn_frame`'s literal, by its specialisation (`$tf:<key>`): lowered with itself as
  // `self`, so a use of that specialisation directly in its body is the closure itself.
  $decl tfself  $mut $alloc ""
  $decl scname  $mut $alloc ""
  $decl scidx   $mut $alloc -1
  $decl scty    $mut $alloc T.proto_ty
  $decl scets   $mut $alloc IR.ints.node
  // Its defaults' identity (`ldef_ent`), so a short call to itself in its body takes them.
  $decl sclid   $mut $alloc -1
  // The items after the one being lowered: a `$fwd` reads its completing `$decl` there.
  $decl fwdrest $mut $alloc Pa.nodes.node
  // The type of each slot allocated so far (§7.2): the current function's are `slarr`'s
  // `nslots` entries from `slbase` on, and the functions it is nested in have theirs
  // below (`slots_push`, `restore_slots`).
  $decl slarr  $mut $alloc $call array (0, 0)
  $decl slbase $mut $alloc 0
  // Identities for opaque prop values; §4.10 makes two distinct
  // function-valued props distinct types, so they must not share one.
  // §4.10's compile-time half: every block with props that lowering has
  // seen, so a projection onto a prop can be answered from its source.
  // §9.3's table, settled half: **oldest first**, so a position *is* an
  // index and a scan meets the oldest entries first. See `add_ty`.
  $decl tsettled $mut $alloc T.tys.node
  $decl nsettled $mut $alloc 0
  // §9.3's table indexed by hash. The queue above still answers `ty_at` and
  // `all_types`, because an index *is* a type's identity; this answers "which index
  // is this type", which the linear scan was doing at ~74% of a compiled build.
  $decl tytrie   $mut $alloc IR.proto_trie
  // The same table by **index**, for `ty_at` (see `IR.ix_put`).
  $decl tyix  $mut $alloc IR.proto_trie
  $decl mods  $mut $alloc mods_list.node
  $decl nmods $mut $alloc 0
  $decl modix $mut $alloc mxtrie
  // The sequence a module's `done` entries and `rec` are numbered by, and the ids of the
  // modules each was written to, newest first, with their count (`note_prop`, `md_undo`).
  $decl ndone  $mut $alloc 0
  $decl mdlog  $mut $alloc IR.ints.node
  $decl nmdlog $mut $alloc 0
  // Which module's code is being lowered right now, or -1 for the entry file.
  // §4.14 lets two modules bind one name, so this is what lets a function be
  // *named* by something stable rather than by its table index. Saved and restored
  // at the three `lower_prop_*` entries, because loading a module can load another
  // partway through one of its members — so a module's functions are **not** a
  // contiguous range of the table, which is why this is per function and not a
  // span. Those three are the same three places this file has twice been caught
  // patching only some of.
  $decl curmod $mut $alloc ""
  // The **file** being lowered, which is where a function is emitted — as against
  // `curmod`, which is what it is *named* from. They part company inside a
  // `$specialize` and inside a props-bearing block literal: those get names of their
  // own, because that is their stable identity, but their code belongs in the file
  // whose source produced it. One field serving both put a block literal in an
  // output nothing compiled.
  $decl curfile $mut $alloc ""
  // §4.12a: the file an `$override`'s base template was written in, while a body it
  // spliced is lowered — the base's items sit `Pa.ov_shift` lines down, so a diagnostic
  // on such a line belongs to this file (`err`). `""` is the entry file, as `curfile`.
  $decl bfile   $mut $alloc ""
  // The entry file's short name, and which `$specialize` body is being lowered in
  // *inference's* spelling — both only so `opaque_at` can mint the identity inference
  // minted for the same prop. See `opaque_at`.
  $decl entry $mut $alloc ""
  $decl isctx $mut $alloc ""
  // Every function-valued prop lowering has seen, by identity. See `prop_by_id`.
  $decl opaqs  $mut $alloc opq_list.node
  $decl pends  $mut $alloc pend_list.node
  $decl defers $mut $alloc dfr_list.node
  // DEFER.md step 3: the span of a `$new` literal whose deferrals its declaring block
  // adopts — `lower_block` leaves them on the stack instead of running them.
  $decl keepat $mut $alloc ""
  // How many `$if`/`$match` arms of the current function enclose what is being lowered: a
  // `$new` literal kept with deferrals there takes a flag (`dfr_ent`, example 10).
  $decl armdepth $mut $alloc 0
  // §4.15: what each `$try` in the current function returns. A function inference typed
  // has the widened result already; a lifted literal's is derived from its body, which
  // does not know about the exits inside it, so they are joined in (`lower_func`).
  $decl tryx $mut $alloc T.tys.node
  // DEFER.md example 7: where each `$new` literal kept with deferrals saved its address,
  // "key|slot|type": a call may hand that place back, and the item decides at run time.
  $decl newptrs $mut $alloc strs.node
  // §5.3a's constructors lowered so far (`ctor_ent`), and the one `lower_func` just lowered
  // (`key` -1 when it was not one), which its three callers register under its index. A
  // forwarding body's calls — one, or one per arm — are recognised by `ctorfwd`, their files
  // and spans, and the constructor they reached is left in `ctorhit`.
  $decl ctors    $mut $alloc ctor_list.node
  $decl ctorlast $mut $alloc proto_ctor
  $decl ctorfwd  $mut $alloc strs.node
  $decl ctorhit  $mut $alloc proto_ctor
  // DEFER.md step 4's routing: for each slot of this function bound from an `$alloc`, the
  // `allocator` binding it was drawn from, as "slot|identity". `$free` checks it.
  $decl aprov  $mut $alloc strs.node
  // The root allocator's binding identity, from §2's root block (`lower_file`).
  $decl rootid $mut $alloc ""
  // DEFER.md: the parameters the module member about to be lowered frees, from inference's
  // facts (`member_facts`); `lower_func` takes them, as it takes `free(i)` from a type.
  $decl mfree  $mut $alloc strs.node
  // Whether the next block lowered is a scope — projected on the spot, or written as an
  // item — rather than a value (DEFER.md): a value passes its storage's deferrals out.
  $decl nextscope $mut $alloc $union (false, true)
  $decl fdefs  $mut $alloc fdef_list.node
  $decl wraps  $mut $alloc wrap_list.node
  $decl wpends $mut $alloc wrap_list.node
  // Lifted `$func` literals by specialisation and position. See `fnm_ent`.
  $decl fnmemo  $mut $alloc fnm_list.node
  // §4.10's receiver as lowering meets it: the `$decl` whose initializer is the block
  // about to be lowered, as in inference; every module whose props have one; and every
  // lifted member that captures it, which a projection makes a closure over the target.
  $decl rname   $mut $alloc ""
  $decl rqual   $mut $alloc ""
  $decl rkind   $mut $alloc ""
  $decl rline   $mut $alloc -1
  $decl rcol    $mut $alloc -1
  $decl recvs   $mut $alloc rcv_list.node
  $decl recvfns $mut $alloc rcv_list.node
  // An `$overload` member's receiver (§4.10), from the projection lowering it to the
  // prop's value: `prcv` 1 when a projection asks with its target in `pr_*`, 2 when a bare
  // name does, 3 once the value took the target, 4 when a trait object's table asks;
// `prx` is what `lower_prop_in` was asked.
  $decl prcv     $mut $alloc 0
  // While an `$overload` member's value is lowered: its `$func` literals are lifted once by
  // where they are written and named so (`ov_name`), and called from other outputs.
  $decl ovfn     $mut $alloc $union (false, true)
  $decl prx      $mut $alloc 0
  $decl pr_raw   $mut $alloc IR.proto_expr
  $decl pr_rawty $mut $alloc T.proto_ty
  $decl pr_tgt   $mut $alloc IR.proto_expr
  $decl pr_tgtty $mut $alloc T.proto_ty
  $decl pr_x     $mut $alloc Pa.proto_node
  // §4.12: an `$impl`'s base and its override block's span, as in inference — that
  // block's receiver is the `$impl`'s result, so `lower_block` types it from these.
  $decl rbase   $mut $alloc T.proto_ty
  $decl rbline  $mut $alloc -1
  $decl rbcol   $mut $alloc -1
  // §4.12a: whether that form is an `$override`, whose result replaces props.
  $decl rbov    $mut $alloc $union (false, true)
  // One rank counter per module, so a function's identity is (module, rank) and an
  // edit to one module renumbers only its own. An assoc list because there are a
  // handful of modules, not thousands.
  $decl mranks $mut $alloc mranks_list.node
  // §4.9's templates, and the specialisations already built from them.
  $decl tmpls  $mut $alloc tmpls_list.node
  $decl ntmpls $mut $alloc 0
  $decl specs  $mut $alloc specs_list.node
  // §5.5's placeholders. Inference solves knots and hands the answers over,
  // so lowering needs none — except for a specialised template, whose types
  // it derives itself (§4.9), and a prop's value may reach its own type.
  $decl nvars  $mut $alloc 0
  // How many `$func` literals enclose what is being lowered, and the specialisations whose
  // first build reached itself from inside one (`spec_args`, `spec_knot`).
  $decl lamdepth $mut $alloc 0
  // Whether the `$specialize` being lowered is in tail position (`lower_specialize`).
  $decl sptail   $mut $alloc $union (false, true)
  $decl sreach   $mut $alloc strs.node
  // The templates whose body is lowered against a view here, innermost first (`tview_ent`).
  $decl tview    $mut $alloc tviews.node
  // The value-bodied specialisations being lowered, innermost first (`sx_ent`).
  $decl sxpend   $mut $alloc sxs.node
  // Each value-bodied `$specialize` site's body, newest first (`sb_ent`).
  $decl sbodies  $mut $alloc sbs.node
  // Local functions' defaults (`ldef_ent`), newest first, and how many there have been.
  $decl ldefs    $mut $alloc ldef_list.node
  $decl nldef    $mut $alloc 0
  // How many times a member has been *read* while its own type was still a
  // §5.5 placeholder. A body lowered across one of those has nodes carrying
  // the placeholder, and a node's type is an interned index, so they cannot
  // be revised — the body has to be lowered again once the knot is closed.
  // Counting is what tells a member that needs it from one that does not:
  // naming itself is only the commonest case, not the only one.
  $decl nplace $mut $alloc 0
  // The `$func` members being lowered right now, innermost first (by global index), and the
  // shallowest depth among them read unsettled since the innermost began (`lp_find`). A
  // body that read an *ancestor* still in progress is not lowered again on its own: the
  // ancestor's retry rolls it back and lowers it afresh, so its own would be wasted — and
  // with nesting every wasted retry doubles what is under it (PERF.md, "Retries nested").
  $decl lpstack $mut $alloc strs.node
  // `ltrait_of`'s placeholders, by member; outside the snapshot, since the retry reads the
  // first pass's.
  $decl tself   $mut $alloc tsl.node
  $decl minread $mut $alloc 1000000000
  // Reads of unsettled members that are not in progress: the reader answers for those.
  $decl nunk    $mut $alloc 0
  // §3.3's top-level expressions, in the order they were lowered. A file and
  // a module both produce them and both reach this one list, which is why it
  // lives here rather than being threaded through either walk.
  $decl effs   $mut $alloc IR.effects.node
  // §4.14: a logical `$import` resolves from the entry file's directory first, and a
  // module sees "the root block plus what it imports, nothing else" — so both have
  // to be reachable from wherever an import is lowered.
  $decl base    $mut $alloc ""
  // The resolver `$import` reads (`Pa.resolve_from`): roots, and map entries, from `compiler`.
  $decl roots   $mut $alloc strs.node
  $decl rootenv $mut $alloc benv.node
  // Functions lifted out of `$func` literals, by index from `fnbase`, the index the
  // first of them gets: the top-level `$decl`s take the indices below it, in source
  // order, so that a global's index is its position. An array written in place and
  // doubled as it fills, `nlifted` of it in use, and `lfull` 1 where an entry holds a
  // function rather than `reserve_lifted`'s placeholder. What a write replaced is logged
  // for a rollback to put back (`lf_undo`), `nlflog` long: its index on `lfks`, and the old
  // function on `lfold` — or, when it was the placeholder, `-1 - index` and nothing.
  $decl lifted  $mut $alloc $call array (0, IR.proto_fn)
  $decl lfull   $mut $alloc $call array (0, 0)
  $decl nlifted $mut $alloc 0
  $decl lfks    $mut $alloc IR.ints.node
  $decl lfold   $mut $alloc IR.fns.node
  $decl nlflog  $mut $alloc 0
  $decl fnbase  $mut $alloc 0
  // Inference's type of each module it loaded, by resolved path (`I.mod_types`): what a
  // member's first pass is lowered against (`seed_ty`).
  $decl imods   $mut $alloc T.fields.node
  $decl errs    $mut $alloc Pa.diags.node
  // §7.6: the `$alloc` sites inference found drawing from an allocator other than the
  // root's (`infer.mpl`'s `ualloc`). Empty unless a caller supplies it, so a direct
  // lowering keeps the root's everywhere.
  $decl ualloc  $mut $alloc strs.node
  // SPEC §5.3a: the `$alloc` of a constructing call being lowered (`cta_ent`).
  $decl ctalloc $mut $alloc proto_cta
  // SPEC §5.3a, composition (`rg_ent`): the region of the constructor being lowered, and the
  // slot holding the object an `$alloc` of a constructing call allocates for the block and its
  // region together (`ctor_rg_arg`), or -1.
  $decl rgn     $mut $alloc proto_rg
  $decl rgas    $mut $alloc -1
  // Where the region handed to the constructing call being lowered is kept (`enc_bind`), for
  // its `drop`, which takes it last: -1 for none.
  $decl rgcr    $mut $alloc -1
  // Every module inference loaded, as parsed (`Pa.src_ent`): `load_module` takes a module's
  // items from here rather than reading and parsing the file again. Empty for a direct
  // `lower_file`, which then reads each one.
  $decl srcs    $mut $alloc Pa.srcs.node
  // The file of the module whose `$import` is being lowered (`load_items`), "" for the entry
  // file's own lowering: a function made while it is not the file the function's source is
  // in was asked for from outside, and goes to `req_file` (`placed`).
  $decl loading $mut $alloc ""
  // The checking build (`lc_leave`), off unless a driver sets it.
  $decl lcheck  $mut $alloc $union (false, true)
  $decl lcrecs  $mut $alloc lcrec_list.node
  $decl lcstack $mut $alloc lcvs.node
  // INCREMENTAL.md 3c: the load's requests so far, newest first (`rq_ent`), and how many
  // requests deep lowering is — a request's own requests are not the load's — and the
  // counters its own code drew from.
  $decl rqlog   $mut $alloc rqs.node
  $decl rqdep   $mut $alloc 0
  $decl rqctr   $mut $alloc strs.node
  // §6a facts of stubs, from their records: `IR.program`'s `xreps` and `xsigs`.
  $decl xreps   $mut $alloc IR.ints.node
  $decl xsigs   $mut $alloc IR.ints.node
  // `IR.program`'s `lines`, newest first, while `lines_on`; `curfile`'s spelling of the file.
  $decl lnotes  $mut $alloc IR.lnotes.node
  // The entry file's path, which a note names as `""` (`lnote_paths`); the driver's to give.
  $decl epath   $mut $alloc ""
  // The line of the node being lowered, while `lines_on` (`lower_noted`).
  $decl lline   $mut $alloc 0
}

$decl proto_lst $call lstate ()

// DEFER.md: a file's top level, whose scope is the program (`top_item`, `exit_reg`, after
// `lower_item`, whose walk they reuse).
$fwd top_item
$fwd exit_reg

// The module with id `i`: the leaf's list from that entry on, or nil (see `find_tmpl`).
$decl find_mod_st $func ($decl st proto_lst, $decl i 0) $call mx_find ($call mx_val (st.modix), i,
    0)

// Enter a module for the duration of lowering one of its members, answering the
// previous value so the caller can put it back. A module's members can load another
// module, so these nest.
// A file's basename without the extension: the entry file's name (`st.entry`). A module's
// is `mod_name`'s, from its path under the entry's directory and the roots.
$decl mod_short $func ($decl path "") {
  $decl sl $call P.last_slash (path, 0, -1)
  $decl b  $if ($call lt (sl, 0)) path
               ($call slice (path, $call add (sl, 1), $call len (path)))
  $decl n $call len (b)
  $decl ret $if ($and $call lt (4, n) $call eq_str ($call slice (b, $call sub (n, 4), n), ".mpl"))
                ($call slice (b, 0, $call sub (n, 4))) b
}.ret

// A module's name (`Pa.mod_name`): a real `$import`'s path, ending `.mpl`, is named from
// where it lies under the entry's directory and the roots; anything else is a key a
// specialisation or a block literal was given, which is a name already.
$decl mod_name $func ($decl st proto_lst, $decl path "") {
  $decl n   $call len (path)
  $decl src $if ($call lt (4, n)) ($call eq_str ($call slice (path, $call sub (n, 4), n), ".mpl"))
                false
  $decl ret $if src ($call Pa.mod_name (path, $call P.sval (st.base), $call strs.val (st.roots)))
                path
}.ret

// A compile-time identity as inference mints it (`infer.mpl`'s `ct_id`): the
// specialisation context, the short name of the file it is written in, a per-kind
// tag, and the span. See `opaque_at`.
$decl fshort $func ($decl st proto_lst, $decl fl "")
  $if ($call eq_str (fl, "")) ($call P.sval (st.entry)) ($call mod_name (st, fl))

$decl ct_hash $func ($decl ic "", $decl fs "", $decl tag 0, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl h0  $call T.hash_ctx (ic, fs, tag)
  $decl ret $call T.hmix ($call T.hmix (h0, sp.line), sp.col)
}.ret

// What `enter_mod` saves: the naming module **and** the file. Two fields because the
// two part company — a `$specialize` body and a props-bearing block literal are named
// from themselves and emitted in the file that produced them.
//
// And the specialisation context: entering a module restores the one it was written in
// (`mod_ent_g`'s `isctx`), and `spec_build` enters its own.
$decl msave_rec   $func ($decl nm "", $decl fl "",
    $decl ic "", $decl bf "") { $decl name nm  $decl file fl  $decl isctx ic  $decl bfile bf }
$decl proto_msave $call msave_rec ("", "", "", "")

$decl cur_msave $func ($decl st proto_lst)
  $call msave_rec ($call P.sval (st.curmod), $call P.sval (st.curfile), $call P.sval (st.isctx),
                   $call P.sval (st.bfile))

// A real source module: it is both the name and the file.
$decl enter_mod $func ($decl st proto_lst, $decl mid "") {
  $decl prev $call cur_msave (st)
  $decl s0   $set st.curmod mid
  $decl s1   $set st.curfile mid
  $decl s2   $set st.bfile ""
  $decl ret  prev
}.ret

// A module whose code belongs to a *different* file than its name: `fl` is where it is
// emitted, `mid` is what it is named from.
$decl enter_mod_in $func ($decl st proto_lst, $decl mid "", $decl fl "", $decl ic "",
                          $decl bf "") {
  $decl prev $call cur_msave (st)
  $decl s0   $set st.curmod mid
  $decl s1   $set st.curfile fl
  $decl s2   $set st.isctx ic
  $decl s3   $set st.bfile bf
  $decl ret  prev
}.ret

$decl leave_mod $func ($decl st proto_lst, $decl prev proto_msave) {
  $decl s0  $set st.curmod prev.name
  $decl s1  $set st.curfile prev.file
  $decl s2  $set st.isctx prev.isctx
  $decl s3  $set st.bfile prev.bfile
  $decl ret 0
}.ret

$decl find_mrank $func ($decl xs mranks_list.node, $decl m "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.mod, m)) xs.head.next
        ($call find_mrank ($call mranks_list.val (xs.tail), m)),
  $case xs 0
)

// The entry is moved to the front: lowering works through one module at a time, so the
// module asked for is nearly always the head and an update is one cell, where rebuilding the
// list up to the entry in place was a copy of it per lowered function (PERF.md). Order means
// nothing here — `find_mrank` looks a module up by name.
$decl put_mrank $func ($decl xs mranks_list.node, $decl m "", $decl n 0, $decl acc mranks_list.node)
  $match xs (
    $case {$prop tag "cons"}
      $if ($call eq_str (xs.head.mod, m))
          ($call mranks_list.cons ($call mrank (m, n),
               $call mranks_list.reverse (acc, $call mranks_list.val (xs.tail))))
          ($call put_mrank ($call mranks_list.val (xs.tail), m, n,
               $call mranks_list.cons (xs.head, acc))),
    $case xs ($call mranks_list.cons ($call mrank (m, n), $call mranks_list.reverse (acc,
                  mranks_list.nil)))
  )

// INCREMENTAL.md 3c: a request a load's own code makes (`rq_ent`), logged while a load is
// being recorded and lowering is not inside another request (`rqdep` 0); `rq_in` and `rq_out`
// bracket one, so what it asks in turn is not the load's.
$decl rq_on $func ($decl st proto_lst)
  $if ($call P.bval (st.lcheck)) ($call not ($call eq_str ($call P.sval (st.loading), ""))) false
$decl rq_top $func ($decl st proto_lst)
  $if ($call rq_on (st)) ($call eq_int ($call P.ival (st.rqdep), 0)) false
$decl rq_note $func ($decl st proto_lst, $decl r proto_rq)
  $if ($call rq_top (st)) ($do ($set st.rqlog ($call rqs.cons (r, $call rqs.val (st.rqlog)))) 0)
      0
// A request that found what it asks for made already: logged too, once, since in another
// program nothing may have made it by then and a load read from its record must ask.
$decl rq_tys $func ($decl xs T.tys.node, $decl ys T.tys.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call T.same (xs.head, ys.head))
            ($call rq_tys ($call T.tys.val (xs.tail), $call T.tys.val (ys.tail))) false,
      $case ys false),
  $case xs ($call T.tys.is_nil (ys))
)
$decl rq_has $func ($decl xs rqs.node, $decl r proto_rq) $match xs (
  $case {$prop tag "cons"}
    $if ($and $and $and $call eq_str (xs.head.kind, r.kind)
                   $and $call eq_str (xs.head.a, r.a) $call eq_str (xs.head.b, r.b)
                   $call eq_int (xs.head.k, r.k)
              $call rq_tys ($call T.tys.val (xs.head.tys), $call T.tys.val (r.tys))) true
        ($call rq_has (xs.tail, r)),
  $case xs false
)
$decl rq_again $func ($decl st proto_lst, $decl r proto_rq)
  $if ($call rq_top (st))
      ($if ($call rq_has ($call rqs.val (st.rqlog), r)) 0
           ($do ($set st.rqlog ($call rqs.cons (r, $call rqs.val (st.rqlog)))) 0))
      0
$decl rq_in  $func ($decl st proto_lst)
  $do ($set st.rqdep ($call add ($call P.ival (st.rqdep), 1))) 0
$decl rq_out $func ($decl st proto_lst)
  $do ($set st.rqdep ($call isub ($call P.ival (st.rqdep), 1))) 0
// Whether code of file `fl` is another file's than the load's: asking for it is a request.
$decl rq_cross $func ($decl st proto_lst, $decl fl "")
  $if ($call rq_on (st)) ($call not ($call eq_str (fl, $call P.sval (st.loading)))) false

// The next rank for the module being lowered, bumping it.
$decl next_rank $func ($decl st proto_lst) {
  $decl m $call P.sval (st.curmod)
  // A counter the load's own code drew from: its value when the load ends goes in the record.
  $decl rc $if ($and $call rq_top (st) $call not ($call mem_str ($call strs.val (st.rqctr), m)))
               ($set st.rqctr ($call strs.cons (m, $call strs.val (st.rqctr))))
               ($call strs.val (st.rqctr))
  $decl i $call find_mrank ($call mranks_list.val (st.mranks), m)
  $decl lg $if ($call P.bval (lc_on))
               ($set lc_rlog ($call strs.cons ($call concat (m, $call concat ("\t", $call concat (
                   $call int_to_str (i), $call concat ("\t", $call int_to_str ($call P.ival (
                   lc_cur)))))), $call strs.val (lc_rlog))))
               ($call strs.val (lc_rlog))
  $decl p $set st.mranks ($call put_mrank ($call mranks_list.val (st.mranks), m,
               $call add (i, 1), mranks_list.nil))
  $decl ret i
}.ret


$decl eval_tys   $func ($decl x T.tys.node) x
$decl eval_diags $func ($decl x Pa.diags.node) x

// The path of the module whose short name is `fl` (`curfile`'s spelling), or `""` — the
// entry file, which a driver names itself. Only an `$import`'s module has a path ending
// in `.mpl`; a specialisation's or a block literal's is a key.
$decl path_of $func ($decl xs mods_list.node, $decl fl "") $match xs (
  $case {$prop tag "cons"} {
    $decl pt  xs.head.path
    $decl n   $call len (pt)
    $decl src $if ($call lt (4, n)) ($call eq_str ($call slice (pt, $call sub (n, 4), n), ".mpl"))
                  false
    $decl ret $if ($and src $call eq_str (xs.head.file, fl)) pt
                  ($call path_of ($call mods_list.val (xs.tail), fl))
  }.ret,
  $case xs ""
)

// An item's line, or a function's, noted against the node it lowered to, while `lines_on`.
// A line `Pa.ov_shift` down is an `$override`'s base, spliced (§4.12a), and is not noted: the
// line before it stands.
$decl note_line $func ($decl st proto_lst, $decl x IR.proto_expr, $decl n Pa.proto_node)
  $if ($call P.bval (lines_on)) {
    $decl sp   $call P.span_of (n)
    $decl ret2 $if ($call lt (sp.line, Pa.ov_shift))
        ($do ($set st.lnotes ($call IR.lnotes.cons ($call IR.lnote ($call IR.id_of (x), sp.line,
                  $call P.sval (st.curfile)), $call IR.lnotes.val (st.lnotes)))) ())
        ()
  }.ret2 ()
// The notes with each file's short name made its path (`path_of`; `""` is the entry file's,
// `epath`), the last one looked up kept, since notes come in runs; `sh` starts as a tab, which
// no short name holds.
// The path a note names, and its file's: `pt` again while the file is `sh`.
$decl lnote_path $func ($decl st proto_lst, $decl f "", $decl sh "", $decl pt "")
  $if ($call eq_str (f, sh)) pt
      ($if ($call eq_str (f, "")) ($call P.sval (st.epath))
           ($call path_of ($call mods_list.val (st.mods), f)))
$fwd lnote_paths
// One note moved onto `acc` with its path, then the rest: every call a tail call, since a
// program has a note per item it lowered, hundreds of thousands for the compiler (§7.7).
$decl lnote_next $func ($decl st proto_lst, $decl x IR.proto_lnote, $decl xs IR.lnotes.node,
                        $decl p "", $decl acc IR.lnotes.node)
  $call lnote_paths (st, xs, x.file, p,
      $call IR.lnotes.cons ($call IR.lnote (x.id, x.line, p), acc))
$decl lnote_paths $func ($decl st proto_lst, $decl xs IR.lnotes.node, $decl sh "", $decl pt "",
                         $decl acc IR.lnotes.node) $match xs (
  $case {$prop tag "cons"}
    $call lnote_next (st, xs.head, $call IR.lnotes.val (xs.tail),
        $call lnote_path (st, xs.head.file, sh, pt), acc),
  $case xs acc
)

// A diagnostic names the file it is in. A line `Pa.ov_shift` down is an `$override`'s
// base, spliced (§4.12a): it is mapped back and named by `bfile`, as inference's `err`
// does with `cx.bfile`.
$decl err $func ($decl st proto_lst, $decl m "", $decl x P.proto_span) {
  $decl fl    $call Pa.ov_file ($call P.sval (st.bfile), $call P.sval (st.curfile), x.line)
  $decl pt    $if ($call eq_str (fl, "")) "" ($call path_of ($call mods_list.val (st.mods), fl))
  $decl noted $set st.errs ($call Pa.diags.cons ($call Pa.diag (m, $call Pa.ov_line (x.line),
                                                 x.col, pt), $call eval_diags (st.errs)))
  $decl ret   0
}.ret

// Append, so that an index into the table stays the index it was handed out
// as. The table holds one entry per *distinct* type, and both of the obvious
// ways to speed this up have been tried and measured; neither helped. Read the
// note in CLAUDE.md before trying a third.
// §9.3's table is append-only and indexed, and appending used to be
// `reverse (cons (t, reverse (xs)))` — two full rebuilds per *new* type, so
// `sum 2k` over a program with T types is T² cons cells. At the front end's
// 1,382 types that measured 1.9M `cons` calls, about a fifth of everything the
// run allocated; the table is the one structure that grows with the *whole*
// program rather than with the file being lowered, which is why it showed up
// as superlinear the moment another module joined the closure.
//
// The obvious repair — hold it newest first, so an append is one cell, and
// read index `i` of `n` entries at position `n-1-i` — takes the memory back
// and costs 30% in *time*, which is worth writing down because the reason is
// not obvious. `find_ty` scans, and the types asked for constantly are `Int`,
// `Str`, unit and the booleans, which are interned *first* and so have the
// smallest indices. Newest-first moves exactly those from the head of the scan
// to its tail: on the front end, 145,860 of 147,242 lookups are hits, and they
// went from position ~10 to position ~1,372. That is 200M extra comparisons,
// against the 248M extra calls actually measured.
//
// So the table is a **banker's queue**. `tsettled` is oldest-first and holds
// indices 0..nsettled-1; `tpend` is newest-first and holds the rest, which
// makes an append one cell. When the pending half outgrows the settled one the
// two are merged, which doubles `nsettled` and so costs O(T) over the whole
// run rather than O(T²). `find_ty` scans settled first, so the hot types are
// back at the head where they were.
$decl join_tys $func ($decl settled T.tys.node, $decl pend T.tys.node)
  $call T.tys.rev_free ($call T.tys.reverse (settled, T.tys.nil),
      $call T.tys.reverse (pend, T.tys.nil))

$decl npend $func ($decl st proto_lst)
  $call isub ($call P.ival (st.ntypes), $call P.ival (st.nsettled))

// The whole table in index order. Everything downstream — `emit`, `verify`, a
// §9.2 pass — indexes it, and an index is a position.
$decl all_types $func ($decl st proto_lst)
  $call join_tys ($call T.tys.val (st.tsettled), $call T.tys.val (st.tpend))

// Merging when the pending half outgrows the settled one is what makes the
// append amortised: `nsettled` doubles each time, so the merges cost 1 + 3 + 7
// + … + T ≈ 2T cells in total.
$decl merge_tys $func ($decl st proto_lst)
  $if ($call lt ($call P.ival (st.nsettled), $call npend (st))) {
    $decl j   $set st.tsettled ($call all_types (st))
    $decl c   $set st.tpend T.tys.nil
    $decl n   $set st.nsettled ($call P.ival (st.ntypes))
    $decl ret 0
  }.ret
      0

$decl add_ty $func ($decl st proto_lst, $decl t T.proto_ty) {
  $decl i $call P.ival (st.ntypes)
  $decl p $set st.tpend ($call T.tys.cons (t, $call T.tys.val (st.tpend)))
  // Indexed under the same key `ty_find` will ask with, and with the index this
  // type is being given — which is `ntypes` *before* the bump. Both tries are written in
  // place: a rollback takes back what was added since by number (`put_snap`'s
  // `drop_tys`), so no snapshot needs an old version kept.
  $decl x $set st.tytrie ($call IR.trie_put ($call IR.tval_trie (st.tytrie),
              $call IR.bucket_of ($call T.hash_of (t)), 0, $call IR.tyent (i, t)))
  $decl xi  $set st.tyix ($call IR.ix_own ($call IR.tval_trie (st.tyix), i, t))
  $decl n   $set st.ntypes ($call add (i, 1))
  $decl m   $call merge_tys (st)
  $decl ret 0
}.ret

// One descent and a short bucket scan, where this used to walk the settled half and
// then the pending one — oldest-first so `Int` and friends were met immediately, which
// helped and was still 229 entries on average. The trie carries each type's index with
// it, so the two-half arithmetic that mapped a position in `tpend` back to an index is
// gone as well.
$decl ty_find $func ($decl st proto_lst, $decl t T.proto_ty)
  $call IR.trie_find ($call IR.tval_trie (st.tytrie),
      $call IR.bucket_of ($call T.hash_of (t)), t)

// Interning is exact because de Bruijn binders make alpha-equivalent types
// identical (§5.5), so `T.same` is the right key and one index names one C
// struct however the type was spelled.
$fwd intern

// A `μ` reaches the table as one entry, but the backend has to *lay it out*,
// and its layout is its unrolling — whose parts were never interned, because
// they were never lowered as expressions: what lowering saw was the body with
// a placeholder in it (§5.5), not the body with the `μ` substituted back.
//
// So interning a `μ` also interns its unrolling's components, which is what
// gives each of them a C struct name. It terminates because the `μ` is in the
// table before this runs, so the `&μ` inside its own members finds it and
// stops — and §5.5's guardedness is what guarantees that inner reference is a
// reference and not another level of unrolling.
$decl seal_tys $func ($decl st proto_lst, $decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call intern (st, xs.head)) ($call seal_tys (st, $call T.tys.val (xs.tail))),
  $case xs 0
)

$decl seal_flds $func ($decl st proto_lst, $decl xs T.fields.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call intern (st, xs.head.ty)) ($call seal_flds (st, $call T.fields.val (xs.tail))),
  $case xs 0
)

$decl seal_rec $func ($decl st proto_lst, $decl t T.proto_ty) {
  $decl u $call T.unroll (t)
  $decl ret $match u (
      $case {$prop tag "union"}
        $do ($call seal_tys (st, $call T.tys.val (u.members))) ($call intern (st, u)),
      $case {$prop tag "block"}
        $do ($call seal_flds (st, $call T.fields.val (u.fields))) ($call intern (st, u)),
      $case u 0
    )
}.ret

// What a new entry is laid out from — a union's members, a block's fields, a group's
// items, an array's element, a reference's pointee, a `with`'s base — interned with it,
// because the backend spells a layout from its parts' entries and a part only a type
// derived here contains was never lowered as an expression. An intrinsic's result comes
// from the root block, so `read_file`'s option reached the table without its members and
// was laid out as two `int64_t`s that `emit_opt_prim` wrote a `Str` into
// (`opt_unread.mpl`); `ir.mpl` compiled alone has a reference field the same way. Only on
// a miss, and a `μ` is `seal_rec`'s, so this walks each type once.
$decl seal_kids $func ($decl st proto_lst, $decl t T.proto_ty) $match t (
  $case {$prop tag "union"} ($call seal_tys (st, $call T.tys.val (t.members))),
  $case {$prop tag "block"} ($call seal_flds (st, $call T.fields.val (t.fields))),
  $case {$prop tag "group"} ($call seal_tys (st, $call T.tys.val (t.items))),
  // A `const [T]` is laid out as `[T]`, under its name (emit's `c_type`), so that is
  // interned beside it.
  $case {$prop tag "array"}
    $do ($call intern (st, $call T.tval (t.elem)))
        ($if ($call eq_str (t.qual, "")) 0
             ($call intern (st, $call T.t_array ($call T.tval (t.elem))))),
  $case {$prop tag "ref"}   ($call intern (st, $call T.tval (t.inner))),
  $case {$prop tag "with"}  ($call intern (st, $call T.tval (t.base))),
  $case t 0
)

// A function type's parameters and result, which `intern` does not reach.
$decl seal_fn $func ($decl st proto_lst, $decl t T.proto_ty) $match t (
  $case {$prop tag "func"}
    $do ($call seal_tys (st, $call T.tys.val (t.params)))
        ($call intern (st, $call T.tval (t.result))),
  $case t 0
)

$decl is_rec $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "rec"} true,
  $case t false
)

$fwd intern_msigs
$decl fn_shaped $func ($decl t T.proto_ty) $match t ($case {$prop tag "func"} true, $case t false)
$decl intern $func ($decl st proto_lst, $decl t T.proto_ty) {
  // The count before anything is added: on a miss that *is* the new entry's
  // index, and `seal_rec` below may add more without changing it.
  $decl cnt $call P.ival (st.ntypes)
  $decl f   $call ty_find (st, t)
  $decl ret $if f.hit f.id {
    $decl added $call add_ty (st, t)
    // After the entry exists, never before: the unrolling names this
    // very type, and finding it is what ends the recursion.
    $decl sealed $if ($call is_rec (t)) ($call seal_rec (st, t)) ($call seal_kids (st, t))
    // A trait's members as a call through an object of it is typed (`T.trait_member`, a
    // scalar member as `() -> T`), so the backend can give a coercion between two traits
    // the C signatures of both sides' members (`emit_rethunk`). After the entry, for the
    // reason above: a member naming the trait finds it.
    $decl msigs  $match t ($case {$prop tag "trait"} ($call intern_msigs (st, t,
                     $call T.fields.val (t.members))), $case t 0)
    $decl ret2   cnt
  }.ret2
}.ret

$decl intern_msigs $func ($decl st proto_lst, $decl t T.proto_ty, $decl ms T.fields.node)
    $match ms (
  $case {$prop tag "cons"} {
    $decl mt   $call T.trait_member (t, ms.head.name, t)
    $decl ft   $if ($call fn_shaped ($call T.unroll (mt))) mt ($call T.t_func (T.tys.nil, mt))
    $decl k    $if ($call T.same (mt, T.t_bot)) 0 ($call intern (st, ft))
    // Its parts too: an adapter spells both sides' signatures from them, and a member's
    // result need not be interned otherwise — `trait_wrap_util.mpl` compiled alone called
    // `make`, which answers `{a, b}`, as returning `int64_t`, and answered a zero.
    $decl kp   $if ($call T.same (mt, T.t_bot)) 0 ($call seal_fn (st, ft))
    $decl ret2 $call intern_msigs (st, t, $call T.fields.val (ms.tail))
  }.ret2,
  $case ms 0
)

// The index of a module-valued name's type. A module's value is its record
// (`mod_value`), whose type is enormous — and *naming* a module is the commonest thing
// a program does, since `T.foo` lowers `T` first. Interning that type at every
// projection was a full structural comparison per member access, which is what made
// the compiler emit itself in 4m11s rather than 26s even with the record memoised.
// The memo already holds the index, so a module with a record answers from it; the
// type of a module-valued global is that record by construction. Anything without one
// — a props-bearing block literal, a specialisation, a record not yet settled — is
// interned as before.
$decl mod_rec_of $func ($decl st proto_lst, $decl mid 0)
  $if ($call lt (mid, 0)) no_mrec {
    $decl ms $call find_mod_st (st, mid)
    $decl ret  $match ms (
        $case {$prop tag "cons"} ($call mrec_val (ms.head.rec)),
        $case ms no_mrec
      )
  }.ret

$decl mod_ty_id $func ($decl st proto_lst, $decl mid 0, $decl t T.proto_ty) {
  $decl mr  $call mod_rec_of (st, mid)
  $decl ret $if mr.has mr.id ($call intern (st, t))
}.ret

// Seeding the top-level environment.
//
// §3.3 makes a file a block, so inference's result type *is* the list of
// top-level names with their solved types — `globals_from` turns it into an
// environment directly. The root block's intrinsics (§8) are added the same
// way, as ordinary names (§2.1), because that is what they are.

$decl with_prim $func ($decl e benv.node, $decl n "", $decl t T.proto_ty)
  $call benv.cons ($call bind_ent (n, "prim", 0, t), e)

$decl with_global $func ($decl e benv.node, $decl n "", $decl i 0, $decl t T.proto_ty)
  $call benv.cons ($call bind_ent (n, "global", i, t), e)

// The root block's names, as `prim` bindings. Inference builds that block
// already (§2: the bootstrap root block), so this reuses it rather than
// restating every intrinsic's type — one list, not two.
$decl prims_from $func ($decl xs T.fields.node, $decl acc benv.node) $match xs (
  $case {$prop tag "cons"}
    $call prims_from (xs.tail, $call with_prim (acc, xs.head.name, xs.head.ty)),
  $case xs acc
)

$decl globals_from $func ($decl fs T.fields.node, $decl i 0, $decl acc benv.node) $match fs (
  $case {$prop tag "cons"}
    $call globals_from (fs.tail, $call add (i, 1),
        $call with_global (acc, fs.head.name, i, fs.head.ty)),
  $case fs acc
)

$decl int_arr $func ($decl a $call array (0, 0)) a
$decl ia_copy $func ($decl a $call array (0, 0), $decl b $call array (0, 0), $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      ($do ($set ($call at (b, i)) ($call at (a, i))) ($call ia_copy (a, b, $call add (i, 1), n)))
      b

// A fresh frame slot, of a known type — the type is what the backend needs to
// declare it (§7.2). Written in place, the array doubled, the old one freed, when full.
$decl sl_grow $func ($decl st proto_lst, $decl k 0) {
  $decl a   $call int_arr (st.slarr)
  $decl s   $set st.slarr ($call ia_copy (a, $call array ($call add ($call mul (k, 2), 256), 0),
                0, k))
  $decl ret $call P.raw_free ($call P.array_ptr (a))
}.ret
$decl fresh_slot $func ($decl st proto_lst, $decl ty 0) {
  $decl i   $call P.ival (st.nslots)
  $decl k   $call add (st.slbase, i)
  $decl g   $if ($call lt (k, $call alen (st.slarr))) () $call sl_grow (st, k)
  $decl w   $set ($call at (st.slarr, k)) ty
  $decl n   $set st.nslots ($call add (i, 1))
  $decl ret i
}.ret

// Set the current function's slots aside, for lowering a nested `$func` literal: the next
// function's start above them. Answers how many there were, for `restore_slots`.
$decl slots_push $func ($decl st proto_lst) {
  $decl ret $call P.ival (st.nslots)
  $decl b   $set st.slbase ($call add (st.slbase, ret))
  $decl c   $set st.nslots 0
}.ret
// Put the slots `slots_push` set aside back.
$decl restore_slots $func ($decl st proto_lst, $decl n 0) {
  $decl b   $set st.slbase ($call isub (st.slbase, n))
  $decl c   $set st.nslots n
  $decl ret ()
}.ret

// The current function's slot types in order, and the counter reset for the next function.
$decl sl_list $func ($decl a $call array (0, 0), $decl lo 0, $decl i 0, $decl acc IR.ints.node)
  $if ($call lt (i, lo)) acc
      ($call sl_list (a, lo, $call isub (i, 1), $call IR.ints.cons ($call at (a, i), acc)))
$decl take_slots $func ($decl st proto_lst) {
  $decl b   $call P.ival (st.slbase)
  $decl ret $call sl_list (st.slarr, b, $call isub ($call add (b, $call P.ival (st.nslots)), 1),
                IR.ints.nil)
  $decl c0  $set st.nslots 0
}.ret

// INCREMENTAL.md's step 1: code a module's own lowering did not make — a template instance,
// a block literal's member lowered on first projection, a short call's wrapper, asked for
// from elsewhere — is emitted in an output of its own, so each module's output is a function
// of its own closure, as `test-stable` checks of a small program. Its names are content's,
// so it is spelt the same in any output. A thunk stays where it is written, since its
// module's initialiser (`mpl_init_<mod>`) is what assigns it.
$decl req_file "mpl_req"
$decl placed $func ($decl st proto_lst, $decl f IR.proto_fn)
  $if ($or f.thunk $call eq_str (f.mod, $call P.sval (st.loading))) f
      ($call IR.fn_p (f.name, f.params, f.result, f.slots, $call IR.eval (f.body), f.self_tail,
           f.thunk, f.env, req_file, f.rank, f.pub, f.nmod))

// The lifted table (`lstate.lifted`). An entry is read out by value (`fn_v`); a new one
// goes at `nlifted`, the array doubled first if it is full; a replaced one is logged.
$decl fn_v $func ($decl f IR.proto_fn) f
$decl fn_arr $func ($decl a $call array (0, IR.proto_fn)) a
$decl lf_get $func ($decl st proto_lst, $decl k 0) $call fn_v ($call at (st.lifted, k))
$decl lf_copy $func ($decl a $call array (0, IR.proto_fn), $decl b $call array (0, IR.proto_fn),
                     $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      ($do ($set ($call at (b, i)) ($call fn_v ($call at (a, i))))
           ($call lf_copy (a, b, $call add (i, 1), n)))
      b
// Both arrays doubled, the old ones freed: nothing holds an array but `lstate`.
$decl lf_grow $func ($decl st proto_lst, $decl i 0) {
  $decl m   $call add ($call mul (i, 2), 64)
  $decl a   $call fn_arr (st.lifted)
  $decl b   $call int_arr (st.lfull)
  $decl s1  $set st.lifted ($call lf_copy (a, $call array (m, IR.proto_fn), 0, i))
  $decl s2  $set st.lfull ($call ia_copy (b, $call array (m, 0), 0, i))
  $decl f1  $call P.raw_free ($call P.array_ptr (a))
  $decl ret $call P.raw_free ($call P.array_ptr (b))
}.ret
// The table's arrays given back where `lstate` is (`compiler.lower_ok`): they are the root's,
// and `lstate` goes with the scratch arena. A record's rendering reads the table after
// `lower_file` (`lcheck.mpl`, `lower_rec`), so not before.
$decl lf_free $func ($decl st proto_lst) {
  $decl f1  $call P.raw_free ($call P.array_ptr ($call fn_arr (st.lifted)))
  $decl ret $call P.raw_free ($call P.array_ptr ($call int_arr (st.lfull)))
}.ret
$decl lf_push $func ($decl st proto_lst, $decl f IR.proto_fn, $decl full 0) {
  $decl i   $call P.ival (st.nlifted)
  $decl g   $if ($call lt (i, $call alen (st.lifted))) () $call lf_grow (st, i)
  $decl w   $set ($call at (st.lifted, i)) f
  $decl w2  $set ($call at (st.lfull, i)) full
  $decl n   $set st.nlifted ($call add (i, 1))
  $decl ret $call add (st.fnbase, i)
}.ret
$decl lf_log $func ($decl st proto_lst, $decl k 0) {
  $decl ful $call lt (0, $call at (st.lfull, k))
  $decl lk  $set st.lfks ($call IR.ints.cons ($if ful k ($call isub (-1, k)),
                $call IR.ints.val (st.lfks)))
  $decl lo  $set st.lfold ($if ful ($call IR.fns.cons ($call lf_get (st, k),
                                        $call IR.fns.val (st.lfold)))
                               ($call IR.fns.val (st.lfold)))
  $decl ret $set st.nlflog ($call add ($call P.ival (st.nlflog), 1))
}.ret
$decl lf_set $func ($decl st proto_lst, $decl k 0, $decl f IR.proto_fn) {
  $decl lg  $call lf_log (st, k)
  $decl w   $set ($call at (st.lifted, k)) f
  $decl w2  $set ($call at (st.lfull, k)) 1
  $decl ret 0
}.ret
// A rollback's: the `k` newest writes put back, newest first, and the log left at the rest.
// An entry at or past the snapshot's `nlifted` is put back too, harmlessly: it is not in use.
$decl lf_rest $func ($decl st proto_lst, $decl ks IR.ints.node, $decl os IR.fns.node)
  $do ($set st.lfks ks) ($do ($set st.lfold os) 0)
$decl lf_undo $func ($decl st proto_lst, $decl ks IR.ints.node, $decl os IR.fns.node, $decl k 0)
  $if ($call lt (0, k))
      ($match ks (
         $case {$prop tag "cons"}
           $if ($call lt (ks.head, 0))
               ($do ($set ($call at (st.lifted, $call isub (-1, ks.head))) IR.proto_fn)
                    ($do ($set ($call at (st.lfull, $call isub (-1, ks.head))) 0)
                         ($call lf_undo (st, $call IR.ints.val (ks.tail), os,
                              $call isub (k, 1)))))
               ($match os (
                  $case {$prop tag "cons"}
                    $do ($set ($call at (st.lifted, ks.head)) os.head)
                        ($call lf_undo (st, $call IR.ints.val (ks.tail),
                             $call IR.fns.val (os.tail), $call isub (k, 1))),
                  $case os ($call lf_rest (st, ks, os)))),
         $case ks ($call lf_rest (st, ks, os))))
      ($call lf_rest (st, ks, os))
// The entries in use, in index order.
$decl lf_list $func ($decl st proto_lst, $decl i 0, $decl acc IR.fns.node)
  $if ($call lt (i, 0)) acc
      ($call lf_list (st, $call isub (i, 1), $call IR.fns.cons ($call lf_get (st, i), acc)))

// Lift a function out of an expression and hand back the index it will have.
$decl add_lifted $func ($decl st proto_lst, $decl f0 IR.proto_fn)
  $call lf_push (st, $call placed (st, f0), 1)

$decl eval_mods $func ($decl x mods_list.node) x

// Replace a module's entry, keyed by id.
//
// The comment here used to say "the table is small — one per block with props —
// so a rebuild costs less than the indirection a mutable cell would need". It
// is not small: **865 modules** on the front end alone, every `$specialize` and
// every prop-bearing literal among them. Rebuilding all of them to change one
// entry's `done` field measured **81.94 MB across 7,175 calls, 17.8% of the
// run** and 22.5% of everything `cons` allocated.
//
// So the walk stops at the entry it came for and **shares the tail**, which is
// untouched by construction: cost is 2p for position p instead of 2M. It can
// never be worse than the old version, since p <= M, and it is usually far
// better — `fresh_mod_at` prepends, and `note_prop` fires on the module being
// lowered right now, which is at or near the head.
//
// Still copy-on-write, and that is deliberate. The tempting fix is a `$mut`
// cell for `done` so nothing is rebuilt at all — but `take_snap`/`put_snap`
// roll the module table back for a recursive member's first pass (§5.5), and
// restoring a list of entries that hold *pointers* would restore the pointers
// and keep the mutations. Copying the prefix has no such hazard.
// An updated entry goes to the index only. The list answers exactly one question —
// which module a resolved path is (`find_mod_path`, for §4.14's load-once) — and an
// entry's `id` and `path` never change after registration, so the list never needs the
// new version. It used to get one anyway: `put_mod` rebuilt the list up to the entry on
// every save, which was 912 MB of a self-emit's 3.4 GB — 27% of everything the compiled
// compiler allocated, in 7.0M cons cells of 136 bytes.
// Module `i`'s entry in `modix` made `m`, in place, answering the leaf it replaced: only a
// registration, so the leaf is empty.
$decl mx_set $func ($decl st proto_lst, $decl i 0, $decl m proto_mod) {
  $decl lf  $call mx_leaf ($call mods_list.cons (m, mods_list.nil))
  $decl tr  $call mx_val (st.modix)
  $decl ret $match tr (
      $case {$prop tag "branch"} $call mx_write (tr, i, 0, lf),
      $case tr $do ($set st.modix ($call mx_path (lf, i, 0))) mx_nil)
}.ret
// A write to module `mid`'s cells, numbered: the number it takes, and the module logged.
$decl md_seq $func ($decl st proto_lst, $decl mid 0) {
  $decl ret $call P.ival (st.ndone)
  $decl n   $set st.ndone ($call add (ret, 1))
  $decl lg  $set st.mdlog ($call IR.ints.cons (mid, $call IR.ints.val (st.mdlog)))
  $decl k   $set st.nmdlog ($call add ($call P.ival (st.nmdlog), 1))
}.ret
// A module's record, set once it is settled (`mod_rec_of`).
$decl rec_set $func ($decl st proto_lst, $decl m proto_mod, $decl r no_mrec)
  $do ($set m.recseq ($call md_seq (st, m.id))) ($do ($set m.rec r) 0)
// What the modules logged since a rollback's snapshot (the `k` newest of `xs`) were written,
// numbered from `n` on, taken back: a module's `done` entries and their `dix` buckets, and a
// record set since. Answers the rest of the log. A module registered since has nothing to
// take back that matters, since `mx_clear` drops it after.
$decl md_drops $func ($decl tr dxtrie, $decl xs mdones.node, $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head.seq, n)) ()
        ($do ($call dx_drop (tr, $call dx_key (xs.head.name), 0, n))
             ($call md_drops (tr, $call mdones.val (xs.tail), n))),
  $case xs ()
)
$decl md_one $func ($decl st proto_lst, $decl mid 0, $decl n 0) {
  $decl ms  $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        $decl m    ms.head
        $decl ds   $call mdones.val (m.done)
        $decl dd   $call md_drops ($call dx_val (m.dix), ds, n)
        $decl dn   $set m.done ($call done_below (ds, n))
        $decl ret2 $if ($call lt ($call P.ival (m.recseq), n)) ()
                       ($do ($set m.rec no_mrec) ($do ($set m.recseq -1) ()))
      }.ret2,
      $case ms ())
}.ret
$decl md_undo $func ($decl st proto_lst, $decl xs IR.ints.node, $decl k 0, $decl n 0)
  $if ($call lt (0, k)) ($match xs (
      $case {$prop tag "cons"}
        $do ($call md_one (st, xs.head, n))
            ($call md_undo (st, $call IR.ints.val (xs.tail), $call isub (k, 1), n)),
      $case xs xs))
      xs

$decl fresh_var $func ($decl st proto_lst) {
  $decl i   $call P.ival (st.nvars)
  $decl n   $set st.nvars ($call add (i, 1))
  $decl ret i
}.ret

// Everything a pass can add that outlives it. The first pass of a recursive
// member exists *only* to find its type — §5.5's knot has to be closed before
// the body can be lowered for real — so nothing it built may survive: the
// specialisations it memoised are keyed on the placeholder, and the functions
// it lifted for them would be dead code carrying a type that is not a layout.
$decl lsnap $func ($decl lf 0, $decl nl 0, $decl md mods_list.node, $decl nm 0,
                   $decl sp specs_list.node, $decl tm tmpls_list.node, $decl nt 0,
                   $decl ts T.tys.node, $decl tp T.tys.node, $decl ns 0, $decl ny 0,
                   $decl tr IR.proto_trie, $decl oq opq_list.node, $decl pq pend_list.node,
                   $decl fd fdef_list.node, $decl wr wrap_list.node, $decl wp wrap_list.node,
                   $decl mx mxtrie, $decl ti IR.proto_trie, $decl fm fnm_list.node,
                   $decl rv rcv_list.node, $decl rf rcv_list.node, $decl cl ctor_list.node,
                   $decl rq rqs.node, $decl nd 0, $decl ml 0) {
  $decl nlflog lf  $decl nlifted nl  $decl mods md  $decl nmods nm
  // A request a discarded pass made was not made.
  $decl rqlog rq
  // A constructor's record names its lifted `drop`, which a rollback hands out again.
  $decl ctors cl
  // The receivers name modules by id and members by lifted index; a rollback hands both
  // out again.
  $decl recvs rv  $decl recvfns rf
  // The shared `$func` literals name lifted indices, which a rollback hands out again.
  $decl fnmemo fm
  // The prop registry names modules by id, and a rollback hands ids out again; a
  // pending read names a lifted index, which a rollback hands out again too.
  $decl opaqs oq  $decl pends pq
  // Function definitions and wrappers name lifted indices too.
  $decl fdefs fd  $decl wraps wr  $decl wpends wp
  // The module index, which a rollback has to restore with the list it indexes: its root,
  // and the ids registered since cleared (`mx_clear`). What was written to modules' cells
  // since, by `ndone` and the log's length (`md_undo`).
  $decl modix mx  $decl ndone nd  $decl nmdlog ml
  // The type table by index, likewise: a rollback truncates the table.
  $decl tyix  ti
  $decl specs sp   $decl tmpls tm    $decl ntmpls nt
  // §9.3's table, both halves of the banker's queue and both counters. Every
  // type the discarded pass interned is garbage by construction: it was
  // derived against a placeholder, the tree that named it is thrown away, and
  // nothing outside the pass holds its index. Leaving them behind is what made
  // the table track the *number of derivations* rather than the program.
  $decl tsettled ts  $decl tpend tp  $decl nsettled ns  $decl ntypes ny
  // The trie is written in place, so rolling it back is its root and the entries
  // numbered from `ntypes` on taken out (`drop_tys`). Leaving it out would leave
  // the index naming types the rollback discarded, and `ty_find` would hand back an
  // index past the end of the table.
  $decl tytrie tr
}

$decl proto_lsnap $call lsnap (0, 0, mods_list.nil, 0, specs_list.nil,
    tmpls_list.nil, 0, T.tys.nil, T.tys.nil, 0, 0, IR.proto_trie, opq_list.nil,
    pend_list.nil, fdef_list.nil, wrap_list.nil, wrap_list.nil, mxtrie, IR.proto_trie,
    fnm_list.nil, rcv_list.nil, rcv_list.nil, ctor_list.nil, rqs.nil)

$decl eval_tmpls $func ($decl x tmpls_list.node) x
$decl eval_specs $func ($decl x specs_list.node) x

$decl take_snap $func ($decl st proto_lst)
  $call lsnap ($call P.ival (st.nlflog), $call P.ival (st.nlifted),
      $call eval_mods (st.mods), $call P.ival (st.nmods),
      $call eval_specs (st.specs), $call eval_tmpls (st.tmpls), $call P.ival (st.ntmpls),
      $call T.tys.val (st.tsettled), $call T.tys.val (st.tpend),
      $call P.ival (st.nsettled), $call P.ival (st.ntypes),
      $call IR.tval_trie (st.tytrie), $call opq_list.val (st.opaqs),
      $call pend_list.val (st.pends), $call fdef_list.val (st.fdefs),
      $call wrap_list.val (st.wraps), $call wrap_list.val (st.wpends),
      $call mx_val (st.modix), $call IR.tval_trie (st.tyix), $call fnm_list.val (st.fnmemo),
      $call rcv_list.val (st.recvs), $call rcv_list.val (st.recvfns),
      $call ctor_list.val (st.ctors), $call rqs.val (st.rqlog), $call P.ival (st.ndone),
      $call P.ival (st.nmdlog))

// The type tries' entries numbered `i` to `hi - 1` taken out, which a rollback to `n` discards:
// `tytrie`'s first, each found through `tyix` by its type's bucket, then `tyix`'s, since
// emptying one of `tyix`'s buckets takes the later entries it holds too.
$decl drop_tys $func ($decl tt IR.proto_trie, $decl ti IR.proto_trie, $decl i 0, $decl hi 0,
                      $decl n 0)
  $if ($call lt (i, hi))
      ($do ($call IR.trie_drop (tt, $call IR.bucket_of ($call T.hash_of ($call IR.ix_get (ti,
               i))), n))
           ($call drop_tys (tt, ti, $call add (i, 1), hi, n)))
      ()
$decl drop_ixs $func ($decl ti IR.proto_trie, $decl i 0, $decl hi 0, $decl n 0)
  $if ($call lt (i, hi))
      ($do ($call IR.trie_drop (ti, $call IR.ix_bucket (i), n))
           ($call drop_ixs (ti, $call add (i, 1), hi, n)))
      ()

$decl put_snap $func ($decl st proto_lst, $decl sn proto_lsnap) {
  // The type tries are written in place (`add_ty`): the snapshot's are the same nodes, which
  // lose every entry numbered from its `ntypes` on.
  $decl hi  $call P.ival (st.ntypes)
  $decl dt  $call drop_tys ($call IR.tval_trie (sn.tytrie), $call IR.tval_trie (st.tyix),
                sn.ntypes, hi, sn.ntypes)
  $decl di  $call drop_ixs ($call IR.tval_trie (sn.tyix), sn.ntypes, hi, sn.ntypes)
  // The lifted table is written in place: what was written since is put back from the log.
  $decl a   $call lf_undo (st, $call IR.ints.val (st.lfks), $call IR.fns.val (st.lfold),
                $call isub ($call P.ival (st.nlflog), sn.nlflog))
  $decl a2  $set st.nlflog  sn.nlflog
  $decl b   $set st.nlifted sn.nlifted
  $decl c   $set st.mods    ($call mods_list.val (sn.mods))
  $decl d   $set st.nmods   sn.nmods
  $decl e   $set st.specs   ($call specs_list.val (sn.specs))
  $decl f   $set st.tmpls   ($call tmpls_list.val (sn.tmpls))
  $decl g   $set st.ntmpls  sn.ntmpls
  $decl h   $set st.tsettled ($call T.tys.val (sn.tsettled))
  $decl i   $set st.tpend    ($call T.tys.val (sn.tpend))
  $decl j   $set st.nsettled sn.nsettled
  $decl k   $set st.ntypes   sn.ntypes
  $decl l   $set st.tytrie   ($call IR.tval_trie (sn.tytrie))
  $decl o   $set st.opaqs    ($call opq_list.val (sn.opaqs))
  $decl q   $set st.pends    ($call pend_list.val (sn.pends))
  $decl u   $set st.fdefs    ($call fdef_list.val (sn.fdefs))
  $decl v   $set st.wraps    ($call wrap_list.val (sn.wraps))
  $decl w   $set st.wpends   ($call wrap_list.val (sn.wpends))
  $decl xu  $set st.mdlog    ($call md_undo (st, $call IR.ints.val (st.mdlog),
                $call isub ($call P.ival (st.nmdlog), sn.nmdlog), sn.ndone))
  $decl xn  $do ($set st.nmdlog sn.nmdlog) ($set st.ndone sn.ndone)
  $decl xc  $call mx_clear ($call mx_val (st.modix), sn.nmods, $call P.ival (st.nmods))
  $decl x   $set st.modix    ($call mx_val (sn.modix))
  $decl y   $set st.tyix     ($call IR.tval_trie (sn.tyix))
  $decl z   $set st.fnmemo   ($call fnm_list.val (sn.fnmemo))
  $decl z2  $set st.recvs    ($call rcv_list.val (sn.recvs))
  $decl z3  $set st.recvfns  ($call rcv_list.val (sn.recvfns))
  $decl z4  $set st.ctors    ($call ctor_list.val (sn.ctors))
  $decl z5  $set st.rqlog    ($call rqs.val (sn.rqlog))
  $decl ret 0
}.ret

// `bf` is the base's file when `bd` was spliced by an `$override` (§4.12a), and otherwise
// whatever spliced body this template is written in, if any.
$decl fresh_tmpl_b $func ($decl st proto_lst, $decl gs strs.node, $decl bd Pa.proto_node,
                          $decl en benv.node, $decl ky "", $decl fl "", $decl ic "",
                          $decl fm Pa.proto_node, $decl bf "") {
  $decl i  $call P.ival (st.ntmpls)
  $decl n  $set st.ntmpls ($call add (i, 1))
  $decl ii $call ct_hash (ic, $call fshort (st, fl), 7, fm)
  $decl t $set st.tmpls ($call tmpls_list.cons ($call tmpl_rec_x (i, gs, bd, en, ky, fl, ii,
                             Pa.ctgs.nil, false, "", bf),
                             $call eval_tmpls (st.tmpls)))
  $decl ret i
}.ret
$decl fresh_tmpl $func ($decl st proto_lst, $decl gs strs.node, $decl bd Pa.proto_node,
                        $decl en benv.node, $decl ky "", $decl fl "", $decl ic "",
                        $decl fm Pa.proto_node)
  $call fresh_tmpl_b (st, gs, bd, en, ky, fl, ic, fm, $call P.sval (st.bfile))

// §4.9's self-specialisation, lowering's half of what `infer.mpl`'s `self_tmpl_env`
// does. A template records the environment it was *written* in, and its own name was
// not bound there yet — the `$decl` naming it is lowered after its initializer — so
// `$specialize list T` inside `list` found a plain global and said "expects a
// template". Once the `$decl` is known to be a template, its name is bound in that
// environment too. `find_tmpl` takes the first record with the id, so the rebuilt one
// goes in front.
$decl tmpl_self $func ($decl st proto_lst, $decl tid 0, $decl nm "", $decl kind "",
                       $decl idx 0, $decl ty T.proto_ty) {
  $decl hit $call find_tmpl ($call eval_tmpls (st.tmpls), tid)
  $decl ret $match hit (
      $case {$prop tag "cons"} {
        $decl t  hit.head
        $decl nr $call tmpl_rec_x (t.id, t.generics, t.body,
                     $call benv.cons ($call bind_ent6 (nm, kind, idx, ty, -1, tid),
                         $call benv.val (t.env)),
                     t.key, t.file, t.iid, t.ctg, t.ctok, t.vk, t.bfile)
        $decl w    $set st.tmpls ($call tmpls_list.cons (nr, $call eval_tmpls (st.tmpls)))
        $decl ret2 0
      }.ret2,
      $case hit 0
    )
}.ret

$decl add_spec $func ($decl st proto_lst, $decl sp proto_spec) {
  $decl s   $set st.specs ($call specs_list.cons (sp, st.specs))
  $decl ret 0
}.ret

$decl eval_benv $func ($decl x benv.node) x

// The members of `ps` that are neither a `$prop` nor an effect and whose names the root
// also binds — the only ones `later_members` changes anything for — found once per module,
// each with its position among the members as its `slot`, in source order. Before the root
// is recorded (`lower_file`), every member might be, which a lone `"$all"` says.
$decl shadow_add $func ($decl st proto_lst, $decl m proto_mprop, $decl i 0, $decl acc pbinds.node)
  $if ($and $if ($call eq_str (m.kind, "prop")) false ($call not ($call eq_str (m.kind, "effect")))
            ($call lookup ($call benv.val (st.rootenv), m.name)).hit)
      ($call pbinds.cons ($call pbind (m.name, m.kind, i, T.t_bot, -1, -1), acc)) acc
$decl shadows_go $func ($decl st proto_lst, $decl xs mprops.node, $decl i 0,
                        $decl acc pbinds.node) $match xs (
  $case {$prop tag "cons"}
    $call shadows_go (st, $call mprops.val (xs.tail), $call add (i, 1),
        $call shadow_add (st, xs.head, i, acc)),
  $case xs ($call pbinds.reverse (acc, pbinds.nil))
)
$decl shadows_of $func ($decl st proto_lst, $decl ps mprops.node)
  $if ($call benv.is_nil ($call benv.val (st.rootenv)))
      ($call pbinds.cons ($call pbind ("$all", "", 0, T.t_bot, -1, -1), pbinds.nil))
      ($call shadows_go (st, ps, 0, pbinds.nil))
$decl fresh_mod_ic $func ($decl st proto_lst, $decl ps mprops.node, $decl en benv.node,
                          $decl bs "", $decl pt "", $decl fl "", $decl ic "", $decl bf "") {
  $decl i $call P.ival (st.nmods)
  $decl n $set st.nmods ($call add (i, 1))
  // The prop environment is a function of the module alone, so it is built
  // here and never again.
  $decl pe  $call with_index ($call with_props (en, ps, i))
  $decl sh  $call shadows_of (st, ps)
  $decl me  $call mod_ent_g (i, ps, mdones.nil, en, bs, pt, pe, fl, no_mrec, ic, dx_empty, bf,
                sh, $call mix_of (ps))
  $decl m   $set st.mods ($call mods_list.cons (me, $call eval_mods (st.mods)))
  $decl x   $call mx_set (st, i, me)
  $decl ret i
}.ret

// A specialisation's **generics module**: each prop is a generic, its source the
// argument written at the `$specialize`. §4.9 evaluates an argument where the
// `$specialize` stands, so its source resolves in the site's scope alone and never
// sees the generics — with them in scope, `$specialize P.list T` written inside a
// template whose own generic is also `T` lowered the argument `T` as the very prop
// it is the source of, and derived a μ with no layout.
//
// `bs` is "$gen" for a body whose instances share one value (props only, or a `$func`), whose
// generics may be read only as types (`gen_value`); an instance's is "".
$decl fresh_mod_gen $func ($decl st proto_lst, $decl ps mprops.node, $decl en benv.node,
                           $decl pt "", $decl fl "", $decl bs "") {
  $decl i $call P.ival (st.nmods)
  $decl n $set st.nmods ($call add (i, 1))
  $decl me $call mod_ent_g (i, ps, mdones.nil, en, bs, pt, $call with_index (en), fl, no_mrec,
               $call P.sval (st.isctx), dx_empty, $call P.sval (st.bfile),
               $call shadows_of (st, ps), $call mix_of (ps))
  $decl m   $set st.mods ($call mods_list.cons (me, $call eval_mods (st.mods)))
  $decl x   $call mx_set (st, i, me)
  $decl ret i
}.ret

// Written where it stands, so in whatever specialisation is being lowered.
$decl fresh_mod_in $func ($decl st proto_lst, $decl ps mprops.node, $decl en benv.node,
                          $decl bs "", $decl pt "", $decl fl "")
  $call fresh_mod_ic (st, ps, en, bs, pt, fl, $call P.sval (st.isctx), $call P.sval (st.bfile))

// A real `$import`: the module is its own file, so `mod_name (st, pt)` is both. Never in a
// specialisation, even when the first `$import` of it is reached from inside one.
$decl fresh_mod_at $func ($decl st proto_lst, $decl ps mprops.node, $decl en benv.node,
                          $decl bs "", $decl pt "")
  $call fresh_mod_ic (st, ps, en, bs, pt, $call mod_name (st, pt), "")

$decl fresh_mod $func ($decl st proto_lst, $decl ps mprops.node, $decl en benv.node)
  $call fresh_mod_at (st, ps, en, "", "")

$decl mod_props $func ($decl st proto_lst, $decl mid 0) {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} ($call mprops.val (ms.head.props)),
      $case ms mprops.nil
    )
}.ret

// A global index reserved before the function that fills it exists. A prop
// whose body calls itself needs its own name bound while that body is lowered,
// and a name is bound to an index — so the index has to come first.
$decl reserve_lifted $func ($decl st proto_lst) $call lf_push (st, IR.proto_fn, 0)

// Fill an index `reserve_lifted` handed out. It used to be a list, newest first, which a
// fill copied down to the entry: a member's index is reserved before its body is lowered,
// and the body lifts functions of its own, so 6.3 MB of a self-emit (PERF.md, 2026-12-01).
$decl put_lifted $func ($decl st proto_lst, $decl idx 0, $decl f0 IR.proto_fn)
  $call lf_set (st, $call isub (idx, st.fnbase), $call placed (st, f0))

// An `$overload` member's candidate, once lifted: closed over wherever its member is
// projected, which may be another output, so exported (`pub`), and named by where it is
// written rather than by a counter, so every program spells it alike (INCREMENTAL.md 3c).
// `_ov` keeps it out of the members' rank space, as `scalar_fn`'s `_tmem` does.
$decl ov_name $func ($decl st proto_lst, $decl idx 0, $decl n Pa.proto_node) {
  $decl f   $call lf_get (st, $call isub (idx, st.fnbase))
  $decl sp  $call P.span_of (n)
  $decl g   $call IR.fn_p (f.name, $call IR.ints.val (f.params), f.result,
                $call IR.ints.val (f.slots), $call IR.eval (f.body), f.self_tail, f.thunk,
                $call IR.ints.val (f.env), f.mod, $call add ($call mul (sp.line, 1000), sp.col),
                true, $call concat ($call P.sval (st.curmod), "_ov"))
  $decl ret $call put_lifted (st, idx, g)
}.ret

// ------------------------------------------------------------------ results
//
// Lowering returns the node *and* its type: the node carries an interned index,
// which is what `emit` wants, while the type itself is what the next step of
// the derivation wants.

// `mod` is the compile-time half of the answer: which module this value's
// props live in, or -1 when it has none. §4.10 makes a block both at once, so
// a lowered block carries both — the layout in `ir`, the namespace in `mod`.
$decl lres4 $func ($decl e IR.proto_expr, $decl t T.proto_ty, $decl m 0, $decl tm 0)
  { $decl ir e  $decl ty t  $decl mod m  $decl tmpl tm }

$decl lres3 $func ($decl e IR.proto_expr, $decl t T.proto_ty, $decl m 0)
  $call lres4 (e, t, m, -1)

// The two-argument form, for every value that is neither a block with props
// nor a template.
$decl lres $func ($decl e IR.proto_expr, $decl t T.proto_ty) $call lres4 (e, t, -1, -1)

$decl proto_lres $call lres4 ({ $prop tag "unit" $decl ty 0  $decl id 0 }, T.t_bot, 0, 0)

// The identity at `proto_lres`. `lower` is completed through a `$fwd`, so above
// that completion its result is still §5.5's placeholder and projecting `.ir`
// off it fails; passing it through here states the type and defers the check to
// where the knot is tied.
$decl lval $func ($decl r proto_lres) r
// What a lowered expression is, off a result whose type is not known yet (a `$fwd`'s).
$decl lres_ir $func ($decl r proto_lres) r.ir


$decl args_res $func ($decl xs IR.exprs.node, $decl ts T.tys.node) { $decl irs xs  $decl tys ts }
$decl arms_res $func ($decl xs IR.arms.node, $decl d IR.proto_expr, $decl t T.proto_ty)
  { $decl arms xs  $decl default d  $decl ty t }
$decl binding_done $func ($decl e benv.node, $decl ts IR.ints.node) { $decl env e  $decl tys ts }

// §4.6/§5.4 applied to a function type: what a call to this yields.
$decl result_of $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "func"} ($call T.tval (t.result)),
      $case t t
    )
}.ret

// §3.5's kind, read off a reference type. Empty for anything that is not one,
// which is the same answer as "frame" and is what a malformed `$mut` would
// get anyway — the error for that is raised where it belongs.
$decl ref_kind $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "ref"} t.kind, $case t "")
}.ret

$decl rm_any $func ($decl ms T.tys.node) $match ms (
  $case {$prop tag "cons"} {
    $decl m   $call T.unroll (ms.head)
    $decl ret $match m (
        $case {$prop tag "ref"} true,
        $case m ($call rm_any ($call T.tys.val (ms.tail)))
      )
  }.ret,
  $case ms false
)
$decl rd_join $func ($decl ms T.tys.node, $decl acc T.proto_ty) $match ms (
  $case {$prop tag "cons"} {
    $decl m   $call T.unroll (ms.head)
    $decl one $match m ($case {$prop tag "ref"} ($call T.tval (m.inner)), $case m ms.head)
    $decl ret $call rd_join ($call T.tys.val (ms.tail), $call T.join (acc, one))
  }.ret,
  $case ms acc
)
// A union with reference members reads through each, as `as_value` emits it.
$decl deref_ty $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "ref"} ($call T.tval (t.inner)),
      $case {$prop tag "union"}
        $if ($call rm_any ($call T.tys.val (t.members)))
            ($call rd_join ($call T.tys.val (t.members), T.t_bot)) t,
      $case t t
    )
}.ret

// §5.4: a reference behaves as its pointee wherever a value is expected, and
// there is no way to write that in source — so it is written here.
//
// The type is bound to a name before matching on it: §4.7 narrows a scrutinee
// *by its name*, so `$match r.ty` would leave `r.ty.inner` on the whole union.
// A union some of whose members are references is read through member by member, as a
// `switch` whose arm for a reference member reads its pointee and whose arm for any other
// passes the member on (`uproj_arms` is the same for a projection). The result is the
// members' values joined, which is inference's `deref_ty`; the arms are coerced into it.
$decl uval_arms $func ($decl st proto_lst, $decl ms T.tys.node, $decl i 0,
                       $decl acc IR.arms.node, $decl ty T.proto_ty) $match ms (
  $case {$prop tag "cons"} {
    $decl m    $call T.unroll (ms.head)
    $decl mid  $call intern (st, ms.head)
    $decl sl   $call fresh_slot (st, mid)
    $decl ld   $call IR.e_local (mid, sl)
    $decl rd   $match m (
        $case {$prop tag "ref"}
          ($call lres ($call IR.e_deref ($call intern (st, $call T.tval (m.inner)), ld),
              $call T.tval (m.inner))),
        $case m ($call lres (ld, ms.head))
      )
    $decl ret  $call uval_arms (st, $call T.tys.val (ms.tail), $call add (i, 1),
        $call IR.arms.cons ($call IR.arm ($call IR.ints.cons (i, IR.ints.nil), sl, rd.ir), acc),
        $call T.join (ty, rd.ty))
  }.ret,
  $case ms ($call arms_res ($call IR.arms.reverse (acc, IR.arms.nil),
                $call IR.e_unit ($call intern (st, T.t_unit)), ty))
)
$decl deref_one $func ($decl st proto_lst, $decl r proto_lres) {
  $decl t   $call T.unroll (r.ty)
  $decl ret $match t (
      $case {$prop tag "ref"} {
        $decl inner $call T.tval (t.inner)
        // Reading through storage does not change which module the value
        // is, so the compile-time half survives the deref.
        $decl ret2 $call lres4 ($call IR.e_deref ($call intern (st, inner), r.ir), inner,
                    r.mod, r.tmpl)
      }.ret2,
      $case t r
    )
}.ret
// A projection reads `deref_one` and not this: it reads a union of references member by
// member itself (`lower_uproj`), field and all, rather than copying each value out first.
$decl as_value $func ($decl st proto_lst, $decl r proto_lres) {
  $decl t   $call T.unroll (r.ty)
  $decl ret $match t (
      $case {$prop tag "ref"} ($call deref_one (st, r)),
      $case {$prop tag "union"}
        $if ($call rm_any ($call T.tys.val (t.members))) {
          // The discriminators are the interned union's (`canon_ty`): §7.5's order.
          $decl ms   $call T.match_members ($call IR.ix_get ($call IR.tval_trie (st.tyix),
                         $call intern (st, r.ty)))
          $decl a    $call uval_arms (st, ms, 0, IR.arms.nil, T.t_bot)
          $decl ret2 $call lres ($call IR.e_switch ($call intern (st, a.ty), r.ir, a.arms,
                         a.default), a.ty)
        }.ret2 r,
      $case t r
    )
}.ret

// A field's layout position and type (§7.2: `$decl` order is the layout).
$decl fld_found $func ($decl ok P.boolean, $decl i 0, $decl t T.proto_ty)
  { $decl hit ok  $decl idx i  $decl ty t }

$decl fld_found_proto $call fld_found (false, 0, T.t_bot)

$decl find_fld $func ($decl xs T.fields.node, $decl n "", $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) ($call fld_found (true, i, xs.head.ty))
        ($call find_fld (xs.tail, n, $call add (i, 1))),
  $case xs ($call fld_found (false, 0, T.t_bot))
)

$decl has_fields $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call not ($call T.fields.is_nil ($call T.fields.val (t.fields)))),
      $case t false
    )
}.ret

// Does a value of this type occupy nothing at run time? Only a block with no
// `$decl` fields does — §7.2 gives it an empty layout, so the value *is* its
// own type and rebuilding it is free. Everything else has content: a union
// carries §7.5's discriminator, and a leaf carries a word. This is the test
// `prop_const` needs, and asking `has_fields` instead was a miscompile — a
// union is not a block, so it answered "no fields" and the prop was emitted as
// a zeroed struct with tag 0 rather than §4.8a's first member injected.
$decl empty_val $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call T.fields.is_nil ($call T.fields.val (t.fields))),
      $case t false
    )
}.ret

// ------------------------------------------------------------------ lowering

// What an unlowered node *was*, for a diagnostic that says so. Worth the
// dozen lines: "this expression is not lowered yet" leaves the reader to find
// which expression, and the answer is usually one construct repeated.
$decl kind_of $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}        "an integer literal",
  $case {$prop tag "float"}      "a float literal",
  $case {$prop tag "str"}        "a string literal",
  $case {$prop tag "bool"}       "a boolean literal",
  $case {$prop tag "name"}       "a name",
  $case {$prop tag "unit"}       "()",
  $case {$prop tag "error"}      "a parse error",
  $case {$prop tag "group"}      "a group (§2.3)",
  $case {$prop tag "block"}      "a block",
  $case {$prop tag "proj_name"}  "a projection",
  $case {$prop tag "proj_index"} "a positional projection (.n)",
  $case n "a form"
)

$decl proto_form  $call Pa.n_form ("", Pa.nodes.nil, 0, 0)
$decl proto_projn $call Pa.n_projn (Pa.proto_node, "", 0, 0)

// The receiver a module's member is lifted with, if the member names it.
$decl rcv_name $func ($decl rv rcv_list.node, $decl pn Pa.proto_node) $match rv (
  $case {$prop tag "cons"} $if ($call Pa.names_recv (pn, rv.head.name)) rv.head.name "",
  $case rv ""
)

$decl rcv_ty $func ($decl rv rcv_list.node) $match rv (
  $case {$prop tag "cons"} rv.head.ty,
  $case rv T.t_bot
)

$decl is_ref_ty $func ($decl t T.proto_ty) $match t ($case {$prop tag "ref"} true, $case t false)
$decl is_union_ty $func ($decl t T.proto_ty) $match t ($case {$prop tag "union"} true, $case t false)

// Whether a lifted index is a member that captures its receiver.
$decl has_recvfn $func ($decl st proto_lst, $decl i 0)
  $call P.not ($call rcv_list.is_nil ($call lc_rcv (10,
      $call find_rcv ($call rcv_list.val (st.recvfns), i))))

$decl is_name_at $func ($decl n Pa.proto_node) $match n ($case {$prop tag "name"} true, $case n false)

// Whether a name's own storage can be taken (§4.13): a slot, a capture or a global's static,
// as `verify` asks. A name bound to a prop lowers to the prop's value, which has none, so a
// trait object of it refers to fresh frame storage as for any other value.
$decl addr_at $func ($decl n Pa.proto_node, $decl r IR.proto_expr)
  $if ($call is_name_at (n)) ($match r (
      $case {$prop tag "local"}   true,
      $case {$prop tag "capture"} true,
      $case {$prop tag "global"}  true,
      $case r false)) false

// Whether evaluating `x` can be skipped: it reads a name or is a literal, and a block of
// such things. Anything else may have an effect, which §7.1 runs.
$fwd ir_pure
$decl slots_pure $func ($decl xs IR.bslots.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call ir_pure (xs.head.init)) ($call slots_pure ($call IR.bslots.val (xs.tail))) false,
  $case xs true
)
$decl ir_pure $func ($decl x IR.proto_expr) $match x (
  $case {$prop tag "local"}   true,
  $case {$prop tag "capture"} true,
  $case {$prop tag "global"}  true,
  $case {$prop tag "prim"}    true,
  $case {$prop tag "extern"}  true,
  $case {$prop tag "int"}     true,
  $case {$prop tag "float"}   true,
  $case {$prop tag "str"}     true,
  $case {$prop tag "bool"}    true,
  $case {$prop tag "unit"}    true,
  $case {$prop tag "block"}   $call slots_pure ($call IR.bslots.val (x.slots)),
  $case x false
)
// A prop's value is the type's (§4.10), so a projection onto one needs nothing from the
// target at run time — but the target is still an expression, and `($call mk ()).k` ran
// `mk` in stage 0 and not compiled. Kept for its effect when it may have one.
$decl keep_target $func ($decl st proto_lst, $decl raw proto_lres, $decl r proto_lres)
  $if ($call ir_pure (raw.ir)) r
      ($call lres4 ($call IR.e_do ($call intern (st, r.ty), raw.ir, r.ir), r.ty, r.mod, r.tmpl))

// §4.10: a member that names its receiver is a closure over it, so a projection onto one
// builds the closure from the target it was projected from. "The receiver is a
// reference", so the capture is the target's **own storage**, read-only or not: the
// target if it is a reference already, a name's storage (`addr`), and only a temporary
// through fresh frame storage — exactly how `$traitsof` makes its referent (`tobj_of`).
// A copy of the value used to stand in for a read-only receiver, so `$traitsof a` inside a
// member referred to the copy: on the heap here, which hid it, and in a trait object's
// shim's frame, which did not (stack-use-after-return).
// The receiver a member captures, at `rt` (§4.10): the target's own storage, a reference
// already or a name's (`addr`), and a temporary through fresh frame storage otherwise.
$decl recv_cap $func ($decl st proto_lst, $decl raw proto_lres, $decl tgt proto_lres,
    $decl x Pa.proto_node, $decl rt T.proto_ty) {
  $decl rk   $call intern (st, rt)
  // §4.12a: a base member reached through an `$override`'s result receives the
  // result, which has the base's layout and not its type, so the capture is made
  // at the target's own type and coerced — a cast in C (`same_layout_refs`).
  $decl ru   $call T.unroll (rt)
  $decl same $match ru (
      $case {$prop tag "ref"} ($call T.same ($call T.tval (ru.inner), tgt.ty)),
      $case ru true)
  $decl own  $match ru (
      $case {$prop tag "ref"} ($call T.t_ref_k (ru.qual, tgt.ty, ru.kind)),
      $case ru rt)
  $decl ok   $if same rk ($call intern (st, own))
  $decl isr  $call is_ref_ty ($call T.unroll (raw.ty))
  // §4.12 over a union: a member narrowed out of a `with` (an arm's value, what a
  // `$try` returned) has the member's layout, and the receiver the union's, with a
  // discriminator — so no cast reaches it. The capture is a copy injected into the
  // union, which a read-only receiver cannot tell from the original, and an arm's
  // narrowed value is a copy already.
  $decl pt   $match ru ($case {$prop tag "ref"} ($call T.tval (ru.inner)), $case ru rt)
  $decl inj  $if same false
                 ($if ($call is_union_ty ($call T.unroll ($call T.with_base (pt))))
                      ($call P.not ($call is_union_ty ($call T.unroll
                          ($call T.with_base (tgt.ty)))))
                      false)
  $decl cap0 $if inj ($call IR.e_new (rk, $call IR.e_copy ($call intern (st, pt), tgt.ir)))
             ($if isr raw.ir
                 ($if ($call addr_at (x, $call IR.eval (raw.ir)))
                      ($call IR.e_addr (ok, raw.ir))
                      ($call IR.e_new (ok, tgt.ir))))
  $decl ret  $if ($or same inj) cap0 ($call IR.e_copy (rk, cap0))
}.ret

$decl recv_wrap $func ($decl st proto_lst, $decl raw proto_lres, $decl tgt proto_lres,
    $decl x Pa.proto_node, $decl r proto_lres) {
  $decl ir  r.ir
  // An overload member's value took the target as its receiver already (`ov_rbind`).
  $decl pr  $call P.ival (st.prcv)
  $decl prc $set st.prcv 0
  $decl ret $if ($call eq_int (pr, 3)) r ($match ir (
      $case {$prop tag "global"}
        $if ($call has_recvfn (st, ir.fn)) {
          // Keyed by the member's lifted index, not by the target's module: a projection
          // off a parameter of block type reaches the member through its type's props
          // and has no module, and the receiver is still what it was reached through.
          $decl rv   $call lc_rcv (10, $call find_rcv ($call rcv_list.val (st.recvfns),
                         ir.fn))
          $decl cap  $call recv_cap (st, raw, tgt, x, $call rcv_ty (rv))
          $decl ret2 $call lres ($call IR.e_closure (ir.ty, ir.fn,
                         $call IR.exprs.cons (cap, IR.exprs.nil)), r.ty)
        }.ret2 ($call keep_target (st, raw, r)),
      $case ir ($call keep_target (st, raw, r))
    ))
}.ret

// A member that names its receiver has nothing to capture when it is reached by its bare
// name from a sibling, so it is reached through its receiver or not at all.
$decl bare_recv $func ($decl st proto_lst, $decl r proto_lres, $decl nm "", $decl n Pa.proto_node) {
  $decl ir  r.ir
  $decl ret $match ir (
      $case {$prop tag "global"}
        $if ($call has_recvfn (st, ir.fn))
            ($call lres ($call IR.e_unit ($call err (st, $call concat ("'",
                $call concat (nm, "' names its receiver, so it is reached through it (§4.10)")), n)),
                T.t_bot))
            r,
      $case ir r
    )
}.ret

$fwd lower
$fwd lower_block
// §4.15a: `$try` runs the pending deferrals, which are lowered with the block machinery.
$fwd lower_dfrs
// DEFER.md step 4: `$free`, which needs `$decl`'s provenance record, below.
$fwd lower_free
$fwd check_freed
$fwd freed_provs
$fwd mfree_provs
$fwd alloc_ident
$fwd alloc_fin
// §5.3a's constructors (STORAGE.md R3); they need the deferral machinery further down.
$fwd ctor_body
$fwd ctor_site
$fwd ctor_rg_arg
$fwd save_in
$fwd fn_ty_c
$fwd ctor_in
// ...and a constructor as a value (SPEC §5.3a): its shim, a call through one, and its types.
$fwd ctor_value
$fwd ctor_dyn_site
$fwd ctor_of_ty
$fwd dyn_ty
$fwd at_dyn
// DEFER.md step 5: an ephemeral place released where it is consumed.
$fwd consume_at
// A projection onto a prop, answered from the prop's source. It needs
// `lower_func` (a function-valued prop is lifted like any other `$func`),
// which is far below, and `lower_name` needs it — §4.10 makes a prop visible
// throughout its block, so a prop's body can name its siblings and itself.
$fwd lower_prop

// A prop reached by its bare name, which gives an `$overload` member no receiver.
$decl prop_bare $func ($decl st proto_lst, $decl mid 0, $decl nm "", $decl n Pa.proto_node) {
  $decl a   $set st.prcv 2
  $decl ret $call lower_prop (st, mid, nm, n)
  $decl z   $set st.prcv 0
}.ret

// §5.7's type-only positions are never evaluated, but lowering still has to
// *derive* their types — so it lowers them and throws the tree away. What it
// must not throw away by accident is the enclosing frame: a block in such a
// position would otherwise take slots in it, and §7.2 puts the parameters in
// the first slots, so the signature and the frame would stop agreeing. Nor its deferrals:
// a `$new { … $defer … }` in a parameter default — written there, or as a template instance —
// left its deferral on the enclosing frame's stack, lowered there against captures that frame
// does not have ("capture index 0 names nothing").
$decl type_only $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) {
  $decl keep $call slots_push (st)
  $decl odf  $call dfr_list.val (st.defers)
  $decl tin  $set st.tonly ($call add ($call P.ival (st.tonly), 1))
  $decl v    $call lval ($call lower (st, e, n, false))
  $decl tout $set st.tonly ($call sub ($call P.ival (st.tonly), 1))
  $decl back $call restore_slots (st, keep)
  $decl rdf  $set st.defers odf
  $decl ret  v
}.ret
// The same for §8's example (`ex_arg`), lowered as the value it used to be — a block literal's
// props eagerly, as `lower_block` does outside a type-only position, which a module's lowering
// record relies on (under `tonly` a list cell reached through `std/vec`'s `size_of (T)` was a
// module no record held) — and its code thrown away with the frame and deferrals it touched.
$decl example_ty $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) {
  $decl keep $call slots_push (st)
  $decl odf  $call dfr_list.val (st.defers)
  $decl xin  $set st.exonly ($call add ($call P.ival (st.exonly), 1))
  $decl v    $call lval ($call lower (st, e, n, false))
  $decl xout $set st.exonly ($call sub ($call P.ival (st.exonly), 1))
  $decl back $call restore_slots (st, keep)
  $decl rdf  $set st.defers odf
  $decl ret  v
}.ret

// A `$func` literal is lowered by the same code as a top-level one, and needs
// its type back to build the closure — both sit below, in the same knot (§5.5).
$fwd lower_func
$fwd fn_ty

// Arguments are a value position (§5.4), so each is read through.
// The callee's parameter types, walked alongside the arguments. Both accessors
// tolerate running out, because §3.4 fixes a parameter's *type* and not its
// presence — a short call is accepted by inference — and because a callee whose
// type is not a `$func` gives no list at all.
$decl params_of $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "func"} ($call T.tys.val (t.params)),
      $case t T.tys.nil
    )
}.ret

$decl ps_head $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} ($call T.tval (xs.head)),
  $case xs T.t_bot
)

$decl ps_tail $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} ($call T.tys.val (xs.tail)),
  $case xs T.tys.nil
)

// §5.4 makes a reference behave as its pointee "wherever a value is expected",
// and a parameter typed `&T` does **not** expect one — the section says so in as
// many words: "A value is never implicitly converted to storage. Passing `0` to a
// `&Int` parameter is an error; write `$new 0`." So transparency is a permission
// at a value position, not an obligation at every argument.
$decl wants_ref0 $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "ref"} true, $case t false)
}.ret
$decl ref_member $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call wants_ref0 ($call T.tval (xs.head))) true
        ($call ref_member ($call T.tys.val (xs.tail))),
  $case xs false
)
// Storage, or a union with a storage member (`infer.mpl`'s `takes_ref`), which is not a
// value position either.
$decl wants_ref $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "ref"} true,
                      $case {$prop tag "union"} ($call ref_member ($call T.tys.val (t.members))),
                      $case t false)
}.ret

// Arguments are a value position (§5.4) — *unless* the parameter is storage,
// which is what makes a `&T` parameter reachable at all and is exactly what
// §4.16's ABI mapping needs for `&T` to arrive as a `T*`. Lowering used to
// dereference every argument, so a reference could never reach a reference
// parameter: inference accepted the call and emit then reported "cannot coerce
// Int to &Int". The two passes have to agree, and §5.4 says which way.
// ---------------------------------------------------------- §4.8 overloads, lowered
//
// Resolution is first fit over lowering's own types, the rule inference applied: an
// argument fits a parameter if it is a subtype, still holds a placeholder (§5.5), or is
// an overload one of whose candidates is. A resolved overload is projection `x.i` (§4.8),
// and an intrinsic's candidate is the intrinsic at that candidate's type.
$decl is_over_l $func ($decl t T.proto_ty) $match t ($case {$prop tag "over"} true, $case t false)

// Read off the type as it stands, never through `T.unroll`: an overload set is not a `μ`,
// and asking `unroll` of every argument's type — a list type is a `μ` — made every call in
// the compiler pay a cache scan for a question whose answer was always "no".
$decl over_cands $func ($decl t T.proto_ty)
  $match t ($case {$prop tag "over"} ($call T.tys.val (t.cands)), $case t T.tys.nil)

// The position of the first candidate `p` accepts, or -1.
$decl cand_ix $func ($decl cs T.tys.node, $decl p T.proto_ty, $decl i 0) $match cs (
  $case {$prop tag "cons"}
    $if ($call T.sub ($call T.tval (cs.head), p)) i
        ($call cand_ix ($call T.tys.val (cs.tail), p, $call add (i, 1))),
  $case cs -1
)

// Candidate `i` of an overload value, at type `c`.
// A candidate out of an overload's group: the group literal's own item when every item is a
// closure, a function or an intrinsic — building one has no effect (§7.1), so the others
// may go unbuilt — and `$do`'s second operand once its first has run. An overload member
// is that shape (`ov_bound`), and its candidate is then a closure called where it stands.
$decl pure_items $func ($decl xs IR.exprs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl x   xs.head
    $decl ok  $match x ($case {$prop tag "closure"} true, $case {$prop tag "global"} true,
                        $case {$prop tag "prim"} true, $case x false)
    $decl ret $if ok ($call pure_items ($call IR.exprs.val (xs.tail))) false
  }.ret,
  $case xs true
)
$decl pick_ir $func ($decl st proto_lst, $decl x IR.proto_expr, $decl i 0, $decl c T.proto_ty)
  $match x (
  $case {$prop tag "prim"} $call IR.e_prim ($call intern (st, c), x.name),
  $case {$prop tag "do"}
    $call IR.e_do ($call intern (st, c), $call IR.eval (x.first),
        $call pick_ir (st, $call IR.eval (x.then), i, c)),
  $case {$prop tag "group"}
    $if ($call pure_items ($call IR.exprs.val (x.items)))
        ($call IR.exprs.nth ($call IR.exprs.val (x.items), i))
        ($call IR.e_field ($call intern (st, c), x, i)),
  $case x $call IR.e_field ($call intern (st, c), x, i)
)
$decl pick_at $func ($decl st proto_lst, $decl r proto_lres, $decl i 0, $decl c T.proto_ty)
  $call lres ($call pick_ir (st, r.ir, i, c), c)

$fwd tobj_of

// §6: a trait object is wanted and a value of a conforming type given.
$decl to_trait $func ($decl want T.proto_ty, $decl got T.proto_ty)
  $if ($call T.is_trait (want)) ($call not ($call T.is_trait ($call deref_ty (got)))) false

// An argument, lowered, made what its parameter wants: storage kept for a storage
// parameter, a trait object for a trait one (§6), a value otherwise (§5.4) — and an
// overload resolved against a parameter that wants one type (§4.8). `lval` is the identity
// at `lres`: while a knot is being solved `lower`'s own result is a placeholder, so the
// `$if`'s arms have nothing to join on until it is passed through one.
$decl finish_arg $func ($decl st proto_lst, $decl raw proto_lres, $decl x Pa.proto_node,
                        $decl pw T.proto_ty) {
  $decl rl  $call lval (raw)
  $decl r0  $if ($call to_trait (pw, rl.ty))
                ($call lval ($call tobj_of (st, raw, x, pw, x)))
            ($if ($call wants_ref (pw)) ($call lval (raw))
                ($call as_value (st, raw)))
  $decl cs  $call over_cands (r0.ty)
  $decl ix  $if ($call is_over_l (pw)) -1 ($call cand_ix (cs, pw, 0))
  $decl ret $if ($call lt (ix, 0)) r0
                ($call pick_at (st, r0, ix, $call T.tval ($call T.tys.nth (cs, ix))))
}.ret

$decl lres_list $specialize P.slist proto_lres

$decl lower_raws $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                        $decl acc lres_list.node) $match xs (
  $case {$prop tag "cons"}
    $call lower_raws (st, e, xs.tail,
        $call lres_list.cons ($call lval ($call lower (st, e, xs.head, false)), acc)),
  $case xs ($call lres_list.reverse (acc, lres_list.nil))
)

// The rest of a node list, total over it: `finish_raws` walks two lists in step and can
// narrow only one of them.
$decl nodes_rest $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} ($call Pa.nodes.val (xs.tail)),
  $case xs xs
)

$decl finish_raws $func ($decl st proto_lst, $decl rs lres_list.node, $decl xs Pa.nodes.node,
                         $decl ps T.tys.node, $decl acc IR.exprs.node, $decl tys T.tys.node)
    $match rs (
  $case {$prop tag "cons"} {
    $decl r   $call finish_arg (st, rs.head, $call Pa.nodes.nth (xs, 0), $call ps_head (ps))
    $decl ret $call finish_raws (st, $call lres_list.val (rs.tail), $call nodes_rest (xs),
                  $call ps_tail (ps), $call IR.exprs.cons (r.ir, acc), $call T.tys.cons (r.ty, tys))
  }.ret,
  // Both accumulators are this walk's own, from `nil` at each caller, so the backwards
  // copies are given back as they are read (`rev_free`).
  $case rs ($call args_res ($call IR.exprs.rev_free (acc, IR.exprs.nil),
                            $call T.tys.rev_free (tys, T.tys.nil)))
)

$decl over_vals $func ($decl st proto_lst, $decl rs lres_list.node, $decl acc IR.exprs.node,
                       $decl tys T.tys.node) $match rs (
  $case {$prop tag "cons"} {
    $decl v   $call as_value (st, rs.head)
    $decl ret $call over_vals (st, $call lres_list.val (rs.tail), $call IR.exprs.cons (v.ir, acc),
                  $call T.tys.cons (v.ty, tys))
  }.ret,
  $case rs ($call args_res ($call IR.exprs.reverse (acc, IR.exprs.nil),
                            $call T.tys.reverse (tys, T.tys.nil)))
)

$decl fits_l $func ($decl p T.proto_ty, $decl raw T.proto_ty) {
  $decl a   $if ($or $call wants_ref (p) $call T.is_trait (p)) raw ($call deref_ty (raw))
  $decl ret $if ($or $call T.has_var (a, 0) $call T.sub (a, p)) true
           ($if ($and $call is_over_l (a) $call not ($call is_over_l (p)))
                ($call lt (-1, $call cand_ix ($call over_cands (a), p, 0))) false)
}.ret

$decl all_fit_l $func ($decl ps T.tys.node, $decl rs lres_list.node) $match rs (
  $case {$prop tag "cons"} $match ps (
      $case {$prop tag "cons"}
        $if ($call fits_l ($call T.tval (ps.head), rs.head.ty))
            ($call all_fit_l ($call T.tys.val (ps.tail), $call lres_list.val (rs.tail))) false,
      $case ps false),
  $case rs true
)

// The callee an overloaded call resolves to: first fit, a nested overload looked into.
$decl resolve_call $func ($decl st proto_lst, $decl f proto_lres, $decl cs T.tys.node,
                          $decl rs lres_list.node, $decl i 0) $match cs (
  $case {$prop tag "cons"} {
    $decl c   $call T.unroll ($call deref_ty ($call T.tval (cs.head)))
    $decl ret $match c (
        $case {$prop tag "func"}
          $if ($call all_fit_l ($call T.tys.val (c.params), rs)) ($call pick_at (st, f, i, c))
              ($call resolve_call (st, f, $call T.tys.val (cs.tail), rs, $call add (i, 1))),
        $case {$prop tag "over"} {
          $decl inner $call pick_at (st, f, i, c)
          $decl got   $call lval ($call resolve_call (st, inner, $call T.tys.val (c.cands), rs, 0))
          $decl ret2  $if ($call is_over_l ($call T.unroll (got.ty)))
                          ($call resolve_call (st, f, $call T.tys.val (cs.tail), rs,
                              $call add (i, 1)))
                          got
        }.ret2,
        $case c ($call resolve_call (st, f, $call T.tys.val (cs.tail), rs, $call add (i, 1)))
      )
  }.ret,
  // None fits: inference reported it, so the call is left on the overload itself.
  $case cs f
)

// Built in order rather than reversed at the end: an argument list is short, so a frame
// per argument costs nothing, and the head is lowered before the rest, left to right.
// `args_val` is the identity at the result's type, which is §5.5's placeholder inside.
$decl args_none $call args_res (IR.exprs.nil, T.tys.nil)
$decl args_val  $func ($decl x args_none) x
$decl lower_args $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                        $decl ps T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl r   $call finish_arg (st, $call lower (st, e, xs.head, false), xs.head,
                  $call ps_head (ps))
    $decl rs  $call args_val ($call lower_args (st, e, xs.tail, $call ps_tail (ps)))
    $decl ret $call args_res ($call IR.exprs.cons (r.ir, rs.irs), $call T.tys.cons (r.ty, rs.tys))
  }.ret,
  $case xs args_none
)

$decl op $func ($decl n Pa.proto_node, $decl i 0) $match n (
  $case {$prop tag "form"} $call Pa.nodes.nth (n.operands, i),
  $case n ($call Pa.n_err ("not a form", 0, 0))
)

$decl group_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "unit"}  Pa.nodes.nil,
  $case {$prop tag "group"} ($call Pa.nodes.val (n.items)),
  $case n ($call Pa.nodes.cons (n, Pa.nodes.nil))
)

$decl is_form $func ($decl n Pa.proto_node, $decl k "") $match n (
  $case {$prop tag "form"} ($call eq_str (n.keyword, k)),
  $case n false
)

$decl name_of $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "name"} n.text,
  $case n ""
)

// DEFER.md step 3: a `$new` literal with deferrals keeps them past its own end — they are
// its storage's, and belong to its owner. `keepat` names it by position for `lower_block`,
// and the entries it leaves are tagged with the same key (`dfr_ent`).
$decl has_defer $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "defer")) true ($call has_defer ($call Pa.nodes.val (xs.tail))),
  $case xs false
)
// `<line>:<col>`, one allocation (`Pa.pos_key`); a key only compared is matched in place
// (`Pa.pos_is`), never made.
$decl keep_key $func ($decl line 0, $decl col 0) $call Pa.pos_key (line, col)
// SPEC §5.3a's `ctalloc` (`cta_ent`): the site it names, the allocator member it allocates
// with, and that member read back, which the record holds only when it is not the root's.
$decl cta_key $func ($decl x Pa.proto_node) {
  $decl sp  $call P.span_of (x)
  $decl ret $call keep_key (sp.line, sp.col)
}.ret
$decl alloc_member $func ($decl x Pa.proto_node) {
  $decl sp  $call P.span_of (x)
  $decl ret $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "alloc", sp.line,
                sp.col)
}.ret
$decl cta_m $func ($decl c proto_cta) {
  $decl ms  c.mir
  $decl ret $match ms ($case {$prop tag "cons"} ($call lres (ms.head, c.mty)),
                       $case ms ($call lres ($call IR.e_unit (0), T.t_bot)))
}.ret
$decl newlit_key $func ($decl b Pa.proto_node) {
  $decl ok  $match b ($case {$prop tag "block"} ($call has_defer ($call Pa.nodes.val (b.items))),
                      $case b false)
  $decl sp  $call P.span_of (b)
  $decl ret $if ok ($call keep_key (sp.line, sp.col)) ""
}.ret
// §5.3a's constructors (STORAGE.md R3, and the section above `ctor_body`): the record a
// call reads, and the shape a body has.
$decl ctor_val $func ($decl c proto_ctor) c
$decl find_ctor $func ($decl xs ctor_list.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.key, k))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (2, $call ctor_list.length (xs, 0))) 0)
             xs.head)
        ($call find_ctor ($call ctor_list.val (xs.tail), k)),
  $case xs proto_ctor
)
// The constructor `f` is, if it is one: a global by its index, a block's local function by
// its `ldef_ent` id.
$decl ctor_of $func ($decl st proto_lst, $decl f proto_lres) {
  $decl fi  f.ir
  $decl k   $match fi ($case {$prop tag "global"} fi.fn,
                       $case fi ($if ($call lt (f.tmpl, -1)) f.tmpl -1))
  $decl ret $if ($call eq_int (k, -1)) proto_ctor
                ($call find_ctor ($call ctor_list.val (st.ctors), k))
}.ret
// A module's member `nm`, lowered already, by the module's id: its index, or -1.
$decl member_idx $func ($decl st proto_lst, $decl mid 0, $decl nm "") {
  $decl ms  $if ($call lt (-1, mid)) ($call find_mod_st (st, mid)) mods_list.nil
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        $decl d    $call find_mdone_m (ms.head, nm)
        $decl ret2 $match d ($case {$prop tag "cons"} d.head.idx, $case d -1)
      }.ret2,
      $case ms -1)
}.ret
// The global or module member a callee names, or -1.
$decl callee_idx $func ($decl st proto_lst, $decl e benv.node, $decl c Pa.proto_node) $match c (
  // A global, or — in a module's own body — a sibling member.
  $case {$prop tag "name"} {
    $decl b    $call lookup (e, c.text)
    $decl ret2 $if ($call not (b.hit)) -1
        ($if ($call eq_str (b.bnd.kind, "global")) b.bnd.slot
        ($if ($call eq_str (b.bnd.kind, "prop")) ($call member_idx (st, b.bnd.mod, c.text))
             -1))
  }.ret2,
  $case {$prop tag "proj_name"} {
    $decl t    c.target
    $decl tn   $match t ($case {$prop tag "name"} t.text, $case t "")
    $decl b    $call lookup (e, tn)
    $decl ret2 $if b.hit ($call member_idx (st, b.bnd.mod, c.field)) -1
  }.ret2,
  $case c -1)

// ------------------------------------------------------ composition (SPEC §5.3a)
//
// A constructor's own storage is built in place in its caller's frame: the region, a block
// with a field per frame `$new` and per constructing call's block (and that call's own
// region) its call makes, in the order they are made. The caller passes the region's address
// as a hidden last argument; inside, each `$new` stores at its field's address (`rg_place`).

// The region's type: a field per storage, oldest first. A region nothing was placed in still
// has one, since the parameter was reserved before the body said so (`rg_need`) and a C
// struct needs a member.
$decl rg_fields $func ($decl ts T.tys.node, $decl i 0, $decl acc T.fields.node) $match ts (
  $case {$prop tag "cons"}
    $call rg_fields ($call T.tys.val (ts.tail), $call add (i, 1), $call T.fields.cons (
        $call T.field ($call concat ("r", $call int_to_str (i)), ts.head), acc)),
  $case ts $call T.fields.reverse (acc, T.fields.nil)
)
$decl rg_type $func ($decl ts T.tys.node) {
  $decl xs  $call T.tys.reverse (ts, T.tys.nil)
  $decl ret $call T.t_block ($call rg_fields ($if ($call T.tys.is_nil (xs))
                ($call T.tys.cons (T.t_int, T.tys.nil)) xs, 0, T.fields.nil), T.props.nil)
}.ret
$decl has_rg $func ($decl c proto_ctor) $call not ($call T.same (c.rg, T.t_bot))
// The region put aside, for a function lowered inside a constructor's body: that is another
// activation, whose storage is its own.
$decl rg_off $func ($decl st proto_lst) {
  $decl o   $call rg_val (st.rgn)
  $decl s   $set st.rgn proto_rg
  $decl ret o
}.ret
// A field for storage of type `t` in the region: its position.
$decl rg_take $func ($decl st proto_lst, $decl t T.proto_ty) {
  $decl r   $call rg_val (st.rgn)
  $decl k   $call T.tys.length (r.tys, 0)
  $decl s   $set st.rgn ($call rg_ent (r.slot, $call T.tys.cons (t, r.tys), r.fs, r.rd))
  $decl ret k
}.ret
// The address of the region's field `k`, of type `rt`: `&region->f<k>`.
$decl rg_at $func ($decl st proto_lst, $decl k 0, $decl rt T.proto_ty) {
  $decl r   $call rg_val (st.rgn)
  $decl rid $call intern (st, rt)
  $decl ft  $call T.t_func (T.tys.nil, rt)
  $decl ret $call IR.e_call (rid, $call IR.e_prim ($call intern (st, ft),
                $call concat ("rgat:", $call concat ($call int_to_str (r.rd), $call concat (":",
                $call int_to_str (k))))), IR.exprs.nil, false)
}.ret
// The address of field `k` of the block reference `x` points at, as type `rt`.
$decl field_at $func ($decl st proto_lst, $decl x IR.proto_expr, $decl xt T.proto_ty, $decl k 0,
                      $decl rt T.proto_ty)
  $call IR.e_call ($call intern (st, rt), $call IR.e_prim ($call intern (st, $call T.t_func (
      $call T.tys.cons (xt, T.tys.nil), rt)), $call concat ("faddr:", $call int_to_str (k))),
      $call IR.exprs.cons (x, IR.exprs.nil), false)
// A zero of type `t` (`fwd_hole`): what storage holds before it is built in place.
$decl hole_of $func ($decl st proto_lst, $decl t T.proto_ty)
  $call IR.e_call ($call intern (st, t), $call IR.e_prim ($call intern (st, $call T.t_func (
      T.tys.nil, t)), "fwd_hole"), IR.exprs.nil, false)
// Storage holding `v` of type `vt`, its reference typed `rt`: in the region while a
// constructor's body is lowered, and otherwise the frame's `$new`.
$decl rg_place $func ($decl st proto_lst, $decl rt T.proto_ty, $decl vt T.proto_ty,
                      $decl v IR.proto_expr) {
  $decl rid $call intern (st, rt)
  $decl ret $if ($call lt (($call rg_val (st.rgn)).slot, 0)) ($call IR.e_new (rid, v)) {
    $decl k    $call rg_take (st, vt)
    $decl ret2 $call IR.e_do (rid, $call IR.e_set ($call intern (st, vt), $call rg_at (st, k, rt),
                   v), $call rg_at (st, k, rt))
  }.ret2
}.ret

// A value of type `t` kept in the region rather than a frame slot, so that the constructor's
// `drop` can read it (`build_drop`): its field, and the store, which answers `x`.
$decl rg_saved $func ($decl k0 0, $decl x IR.proto_expr) { $decl k k0  $decl ir x }
$decl rg_save $func ($decl st proto_lst, $decl t T.proto_ty, $decl x IR.proto_expr) {
  $decl k   $call rg_take (st, t)
  $decl rt  $call T.t_ref ("", t)
  $decl tid $call intern (st, t)
  $decl ret $call rg_saved (k, $call IR.e_do (tid, $call IR.e_set (tid, $call rg_at (st, k, rt),
                x), $call IR.e_deref (tid, $call rg_at (st, k, rt))))
}.ret
// Where a deferral reads a saved value: a frame slot `e` when `e` is 0 or more, otherwise the
// region's field `-2 - e`, reached through `rd` as a reference (`rgcell`).
$decl enc_bind $func ($decl nm "", $decl e 0, $decl t T.proto_ty)
  $if ($call lt (-1, e)) ($call bind_ent (nm, "local", e, t))
      ($call bind_ent (nm, "rgcell", $call sub (-2, e), t))

// Whether a constructor's block makes storage of its own, so that its region parameter is
// reserved before the body is lowered: a frame `$new`, a constructing call (inference's
// `note_ctor` keys), or a `$specialize`, whose body may hold either. Not inside a `$func` or a
// `$template`, which are not evaluated there. Too many is a region with nothing in it.
$fwd rg_need
$decl rg_need_list $func ($decl st proto_lst, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call rg_need (st, xs.head)) true ($call rg_need_list (st, $call Pa.nodes.val (xs.tail))),
  $case xs false
)
$decl rg_need $func ($decl st proto_lst, $decl n Pa.proto_node) $match n (
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "func") $call eq_str (n.keyword, "template"))
        false
    ($if ($or $call eq_str (n.keyword, "new")
         $or $call eq_str (n.keyword, "specialize")
             $and $call eq_str (n.keyword, "call") {
               $decl sp   $call P.span_of (n)
               $decl key  $call concat ("c:", $call concat ($call P.sval (st.isctx),
                              $call concat ("|", $call concat ($call fshort (st,
                              $call P.sval (st.curfile)), $call concat (":",
                              $call keep_key (sp.line, sp.col))))))
               $decl ret2 $call mem_strs ($call strs.val (st.ualloc), key)
             }.ret2)
        true ($call rg_need_list (st, $call Pa.nodes.val (n.operands)))),
  $case {$prop tag "block"}      ($call rg_need_list (st, $call Pa.nodes.val (n.items))),
  $case {$prop tag "group"}      ($call rg_need_list (st, $call Pa.nodes.val (n.items))),
  $case {$prop tag "proj_name"}  ($call rg_need (st, n.target)),
  $case {$prop tag "proj_index"} ($call rg_need (st, n.target)),
  $case n false
)

// The region of the constructor a body forwards to (`fwd_sites`' shapes), or ⊥: its record,
// found by the callee as written, since the call is not lowered yet.
$fwd fwd_rg
$decl fwd_rg_arms $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl r    $call fwd_rg (st, e, $call op (xs.head, 1))
    $decl ret2 $if ($call T.same (r, T.t_bot)) ($call fwd_rg_arms (st, e,
                   $call Pa.nodes.val (xs.tail))) r
  }.ret2,
  $case xs T.t_bot
)
$decl fwd_rg $func ($decl st proto_lst, $decl e benv.node, $decl b Pa.proto_node)
  $if ($call is_form (b, "call")) {
    $decl c    $call op (b, 0)
    $decl k0   $call callee_idx (st, e, c)
    $decl lt0  $match c (
        $case {$prop tag "name"} {
          $decl f    $call lookup (e, c.text)
          $decl ret3 $if ($and f.hit $call lt (f.bnd.tmpl, -1)) f.bnd.tmpl -1
        }.ret3,
        $case c -1)
    $decl k    $if ($call lt (-1, k0)) k0 lt0
    $decl cr   $if ($call eq_int (k, -1)) proto_ctor
                   ($call find_ctor ($call ctor_list.val (st.ctors), k))
    $decl ret2 cr.rg
  }.ret2
  ($if ($call is_form (b, "if")) {
    $decl r    $call fwd_rg (st, e, $call op (b, 1))
    $decl ret2 $if ($call T.same (r, T.t_bot)) ($call fwd_rg (st, e, $call op (b, 2))) r
  }.ret2
  ($if ($call is_form (b, "match")) ($call fwd_rg_arms (st, e, $call group_items ($call op (b, 1))))
       T.t_bot))
$decl ctor_ty $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "func"} ($call T.ci_mem ($call T.cints.val (t.esc), 2000)),
                      $case t false)
}.ret
// What `lower_func` just lowered, registered under the index its caller gave it.
$decl ctor_reg $func ($decl st proto_lst, $decl k 0) {
  $decl c   $call ctor_val (st.ctorlast)
  $decl ret $if ($and $call not ($call eq_int (c.key, -1)) $call not ($call eq_int (k, -1)))
      ($do ($set st.ctors ($call ctor_list.cons ($call ctor_as (c, k), st.ctors))) 0) 0
}.ret
// A thunk `k` whose value is a constructor named again — `$decl h mk` — is that constructor
// to a call through it, as `collect_aliases` makes it the same function to emit. Any other
// thunk of constructing type `t` — `$decl pick $if c mk mk2` — holds a value, so a call naming
// it is dynamic (`ctor_of_ty`), as a call through any value is.
$decl ctor_alias $func ($decl st proto_lst, $decl k 0, $decl x IR.proto_expr, $decl t T.proto_ty) {
  $decl g   $match x ($case {$prop tag "global"} x.fn, $case x -1)
  $decl c0  $if ($call lt (g, 0)) proto_ctor ($call find_ctor ($call ctor_list.val (st.ctors), g))
  $decl c   $call ctor_val ($if ($and $call eq_int (c0.key, -1) $call ctor_ty (t))
                                ($call ctor_of_ty (t))
                                c0)
  $decl ret $if ($call not ($call eq_int (c.key, -1)))
      ($do ($set st.ctors ($call ctor_list.cons ($call ctor_as (c, k), st.ctors))) 0) 0
}.ret
// A call's identity for `ctorfwd`: its file and span.
$decl site_key $func ($decl st proto_lst, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ($call P.sval (st.curfile), $call concat ("@",
                $call keep_key (sp.line, sp.col)))
}.ret
// The calls a body may forward through: itself, or each arm of an `$if` or `$match`, which
// inference allowed only when every arm calls one constructor (`same_ctor`).
$fwd fwd_sites
$decl fwd_arm_sites $func ($decl st proto_lst, $decl xs Pa.nodes.node, $decl acc strs.node)
    $match xs (
  $case {$prop tag "cons"}
    $call fwd_arm_sites (st, $call Pa.nodes.val (xs.tail),
        $call fwd_sites (st, $call op (xs.head, 1), acc)),
  $case xs acc
)
$decl fwd_sites $func ($decl st proto_lst, $decl b Pa.proto_node, $decl acc strs.node)
  $if ($call is_form (b, "call")) ($call strs.cons ($call site_key (st, b), acc))
  ($if ($call is_form (b, "if"))
       ($call fwd_sites (st, $call op (b, 2), $call fwd_sites (st, $call op (b, 1), acc)))
  ($if ($call is_form (b, "match"))
       ($call fwd_arm_sites (st, $call group_items ($call op (b, 1)), acc)) acc))
$decl ctor_shape $func ($decl b Pa.proto_node)
  $if ($call is_form (b, "new")) true
      ($if ($or $call is_form (b, "mut") $call is_form (b, "const"))
           ($call is_form ($call op (b, 0), "new")) false)

$decl is_block_ast $func ($decl n Pa.proto_node) $match n ($case {$prop tag "block"} true, $case n false)

// A name: §2.1 makes intrinsics ordinary names, so the only question is which
// kind of binding it found.
//
// An overloaded intrinsic named as a value is the group of its candidates (§4.8), and
// the backend lays that out from the candidates' own entries — which nothing else
// interns, since no expression of a candidate's type was lowered.
$decl intern_cands $func ($decl st proto_lst, $decl cs T.tys.node, $decl id 0) $match cs (
  $case {$prop tag "cons"}
    $do ($call intern (st, $call T.tval (cs.head)))
        ($do ($call seal_fn (st, $call T.tval (cs.head)))
             ($call intern_cands (st, $call T.tys.val (cs.tail), id))),
  $case cs id
)

// A local `$func` named inside its own body: the closure over itself — its lifted index,
// with its own captures read back in order, which is the closure the enclosing frame holds.
$decl self_caps $func ($decl xs IR.ints.node, $decl i 0, $decl acc IR.exprs.node) $match xs (
  $case {$prop tag "cons"}
    $call self_caps ($call IR.ints.val (xs.tail), $call add (i, 1),
        $call IR.exprs.cons ($call IR.e_capture (xs.head, i), acc)),
  $case xs ($call IR.exprs.reverse (acc, IR.exprs.nil))
)
$decl self_closure $func ($decl st proto_lst) {
  $decl t   $call T.tval (st.scty)
  $decl ret $call lres4 ($call IR.e_closure ($call intern (st, t), $call P.ival (st.scidx),
                $call self_caps ($call IR.ints.val (st.scets), 0, IR.exprs.nil)), t, -1,
                $call P.ival (st.sclid))
}.ret

// A block's `$fwd` name (`lower_fwd_item`) until its `$decl` completes it: bound to the cell it is
// read through, in this frame (`fwdl`) or captured (`fwdc`). Its `ty` is the value's; what
// is held, and captured, is the cell — §7.3 copies a binding, and the cell is the binding
// that does not change while the name is empty.
$decl is_fwd_kind $func ($decl k "") $if ($call eq_str (k, "fwdl")) true ($call eq_str (k, "fwdc"))
$decl fwd_cell_ty $func ($decl t T.proto_ty) $call T.t_ref_k ("", t, T.k_alloc)
$decl cap_ty $func ($decl b proto_pbind)
  $if ($call is_fwd_kind (b.kind)) ($call fwd_cell_ty ($call T.tval (b.ty))) ($call T.tval (b.ty))

// The intrinsic a `prim` binding names: a root one's own name (an `$override`'s hidden name
// is the plain one, `Pa.ov_plain`), or the one a local alias recorded (`prim:<name>`).
$decl prim_name $func ($decl k "", $decl nm "")
  $if ($and $call lt (5, $call len (k)) $call eq_str ($call slice (k, 0, 5), "prim:"))
      ($call slice (k, 5, $call len (k))) ($call Pa.ov_plain (nm))
// §4.9: a body whose instances share one value — props only, or a `$func` — cannot read a
// generic's value, which is a site's argument: lowered there it was the argument's source
// again at every use, its effects repeated and a call in it named from the template's output.
// A type-only position (`tonly`) and §8's example (`exonly`) read only its type, and a
// generic whose argument is a template (`r.tmpl`) is compile-time, keyed by its identity
// (`spec_gen_prop.mpl`'s `$specialize B …`). `r` is the read, lowered.
$decl gen_value $func ($decl st proto_lst, $decl mid 0, $decl nm "", $decl n Pa.proto_node,
                       $decl r proto_lres) {
  $decl ms  $if ($call lt (-1, mid)) ($call find_mod_st (st, mid)) mods_list.nil
  $decl gen $match ms (
      $case {$prop tag "cons"}
        $and $call eq_int (ms.head.id, mid) $call eq_str (ms.head.base, "$gen"),
      $case ms false)
  $decl ok  $or $or $call lt (0, $call P.ival (st.tonly))
                    $call lt (0, $call P.ival (st.exonly))
                 $call lt (-1, r.tmpl)
  $decl ret $if ($and gen $call not (ok))
      ($do ($call err (st, $call concat ("'", $call concat (nm,
           "' is a generic of a template whose instances share one value (a body of props, or a $func), so it is read only as a type — a parameter's default, a bound, an example (§4.9)")),
           n)) r)
      r
}.ret

$decl lower_name $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) {
  $decl nm $call name_of (n)
  $decl f  $call lookup (e, nm)
  // A literal's own name (`self_closure`) wins over anything bound outside the literal — the
  // root block's, a global, a captured outer binding — as the `$decl` naming it does from its
  // own line on (§4.1); only a binding in the literal's frame hides it. Asked only on a miss,
  // a block-local recursive `len` called the intrinsic.
  $decl own $if f.hit ($if ($call eq_str (f.bnd.kind, "local")) true
                           ($call eq_str (f.bnd.kind, "fwdl"))) false
  $decl me  $if ($or own $call eq_str ($call P.sval (st.scname), "")) false
                ($call eq_str (nm, $call P.sval (st.scname)))
  $decl ret $if me ($call self_closure (st)) ($if ($call not (f.hit))
      ($call lres ($call IR.e_unit ($call err (st, $call concat ("unknown name '",
                $call concat (nm, "'")), n)), T.t_bot))
    // A value a constructor's call kept in its region for its `drop` (`enc_bind`): the
    // field's address, read through where a value is wanted.
    ($if ($call eq_str (f.bnd.kind, "rgcell")) {
        $decl bt   $call T.tval (f.bnd.ty)
        $decl rt   $call T.t_ref ("", bt)
        $decl ret2 $call lres ($call rg_at (st, f.bnd.slot, rt), rt)
      }.ret2
    ($if ($call is_fwd_kind (f.bnd.kind)) {
        $decl bt   $call T.tval (f.bnd.ty)
        $decl rid  $call intern (st, $call fwd_cell_ty (bt))
        $decl cell $if ($call eq_str (f.bnd.kind, "fwdl")) ($call IR.e_local (rid, f.bnd.slot))
                       ($call IR.e_capture (rid, f.bnd.slot))
        $decl ret2 $call lres4 ($call IR.e_deref ($call intern (st, bt), cell), bt, -1,
                       f.bnd.tmpl)
      }.ret2
    ($if ($call eq_str (f.bnd.kind, "prop"))
      // §4.10: a prop is compile-time, so naming one is not reading a slot —
      // it is asking the module what that prop's value lowered to.
      // A name an `$override` renamed (`Pa.ov_rename`) is the prop's own name there.
      ($call gen_value (st, f.bnd.mod, nm, n,
           $call bare_recv (st, $call prop_bare (st, f.bnd.mod, $call Pa.ov_plain (nm), n),
               $call Pa.ov_plain (nm), n))) {
        $decl bt $call T.tval (f.bnd.ty)
        $decl id $call mod_ty_id (st, f.bnd.mod, bt)
        $decl ir $if ($call eq_str (f.bnd.kind, "local"))   ($call IR.e_local (id, f.bnd.slot))
            ($if ($call eq_str (f.bnd.kind, "capture")) ($call IR.e_capture (id, f.bnd.slot))
            ($if ($call eq_str (f.bnd.kind, "global"))  ($call IR.e_global (id, f.bnd.slot))
                 // Named as a value, an intrinsic with no wrapper in the runtime gets one
                 // spelled from its parameters and result (emit's `emit_pw`), which need
                 // not occur anywhere else in the program.
                 ($call IR.e_prim ($if ($call is_over_l (bt))
                     ($call intern_cands (st, $call over_cands (bt), id))
                     ($do ($call seal_fn (st, bt)) id),
                     $call prim_name (f.bnd.kind, nm)))))
        $decl ret2  $call lres4 (ir, bt, f.bnd.mod, f.bnd.tmpl)
      }.ret2))))
}.ret

// §4.6 as a layout position. The target is a value position, so a reference
// target is read through first.
// A prop's value read off the type. §4.10 puts it there — "its value is part
// of the block's type" — but only a scalar survives the trip: §1.1's other
// prop initializers become `cv_opaque`, an identity rather than code, so a
// block whose source lowering never saw cannot answer for those.
$decl find_prop $func ($decl xs T.props.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, nm)) ($call T.props.cons (xs.head, T.props.nil))
        ($call find_prop ($call T.props.val (xs.tail), nm)),
  $case xs T.props.nil
)

// A prop whose value is not a scalar is `cv_opaque` — an identity, not code (§4.10)
// — and that identity is **where it is written**: the module in scope and the
// initializer's own span. `P.span_of` reaches both off any node, since §5.1 makes
// `{line, col}` a prefix of every one.
//
// It used to be a counter (`st.nopaque`), which made it an artifact of the order
// things were reached: `cv_eq` compares opaque ids and §9.3's hash is *faithful* to
// them, so a prop's type — and therefore its C struct's name — moved when anything
// ahead of it in the program changed. That is the same defect a struct's name and a
// function's name each had, in the one place that still derived an identity from
// arrival order.
//
// It distinguishes exactly what it must. Two props in one module differ by span. Two
// instantiations of one template body share a span and differ by module, because
// `spec_build` enters the specialisation's own key before lowering it — which is why
// that `enter_mod` is load-bearing and not tidying. And a member lowered **twice**
// (§5.5's knot, where the first pass only finds the type) now gets the *same* id both
// times, where a counter gave it two.
//
// **And it is inference's identity exactly, which is what lets a prop be found from a
// type.** A parameter's type comes from inference and a block literal's from here, so
// the two met with different numbers for the same prop: `hash (curmod, line, col)`
// here against `infer.mpl`'s `ct_id` — the specialisation context, the file's short
// name, a per-kind tag (3 for a prop) and the span. Different numbers meant two types
// for one block, and no way to get from a parameter's prop back to its source, so
// `$call m.pf (…)` on a parameter was refused (`prop_by_id`). Same formula now, from
// the same inputs: the file the prop is written in (`curfile`, or the entry's own name),
// and `isctx`, which `spec_build` sets to inference's memo key.
$decl opaque_at $func ($decl st proto_lst, $decl n Pa.proto_node)
  $call ct_hash ($call P.sval (st.isctx), $call fshort (st, $call P.sval (st.curfile)), 3, n)

$decl const_of $func ($decl st proto_lst, $decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}  ($call T.cv_int (n.value)),
  $case {$prop tag "str"}  ($call T.cv_str (n.text)),
  $case {$prop tag "bool"} ($call T.cv_bool (n.value)),
  $case {$prop tag "unit"} T.cv_unit,
  $case n ($call T.cv_opaque ($call opaque_at (st, n)))
)

// Record where each function-valued prop of a module lives, by the identity its type
// carries. Called wherever a block's props are given their identities, in the same
// context, so the number recorded is the number in the type.
$decl note_opaqs $func ($decl st proto_lst, $decl mid 0, $decl xs mprops.node) $match xs (
  $case {$prop tag "cons"} {
    $decl c  $if ($call eq_str (xs.head.kind, "prop")) ($call const_of (st, xs.head.node)) T.cv_unit
    $decl d  $match c (
        $case {$prop tag "copaque"}
          ($set st.opaqs ($call opq_list.cons ($call opq_ent (c.id, mid, xs.head.name), st.opaqs))),
        $case c ($call opq_list.val (st.opaqs))
      )
    $decl ret  $call note_opaqs (st, mid, $call mprops.val (xs.tail))
  }.ret,
  $case xs 0
)

// §4.10 puts a prop's value in its block's **type**, so every value of a type agrees on
// it — which is what makes reading a function-valued prop off a *parameter* sound: the
// parameter's type names the one definition, and nothing at run time can change which.
// The type carries only the identity (`cv_opaque`), so this maps it back to the module
// holding the source, and `lower_prop` lowers it as for any other projection. The name
// must match too: an identity is per prop, and asking for another name is a miss.
$decl prop_by_id $func ($decl xs opq_list.node, $decl id 0, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.id, id) $call eq_str (xs.head.name, nm))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (1, $call opq_list.length (xs, 0))) 0)
             xs.head.mod)
        ($call prop_by_id ($call opq_list.val (xs.tail), id, nm)),
  $case xs -1
)

// A function-valued prop whose block has not been lowered *yet*. Lowering reaches code
// on demand, so a reader written above the code that builds the block — `use` before
// `main`, or a member above its sibling, or anything inside a prop body that only a
// later projection lowers — finds nothing registered. But a value of the type exists
// at run time, so the code building it is lowered by the end of the file. So the read
// reserves a lifted index now, at the prop's type (inference's, which a parameter
// carries), and `resolve_pends` fills it once everything is lowered: a thunk whose body
// is the prop's value, which for a function is one `global` — an alias, so emit calls
// the real function directly.
$decl find_pend $func ($decl xs pend_list.node, $decl c 0, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.id, c) $call eq_str (xs.head.name, nm)) xs.head.idx
        ($call find_pend ($call pend_list.val (xs.tail), c, nm)),
  $case xs -1
)

// One thunk per prop, however many reads are deferred: it is named from the identity,
// so two would be one name twice.
$decl prop_pending $func ($decl st proto_lst, $decl c 0, $decl nm "", $decl t T.proto_ty,
                          $decl n Pa.proto_node) {
  $decl had $call find_pend ($call pend_list.val (st.pends), c, nm)
  $decl k   $if ($call lt (had, 0)) {
    $decl rq   $call rq_note (st, $call rq_ent ("P", "", nm, c, $call T.tys.cons (t, T.tys.nil)))
    $decl k0   $call reserve_lifted (st)
    $decl p    $set st.pends ($call pend_list.cons ($call pend_ent (c, nm, k0, t, n), st.pends))
    $decl ret2 k0
  }.ret2
      ($do ($call rq_again (st, $call rq_ent ("P", "", nm, c, $call T.tys.cons (t, T.tys.nil))))
           had)
  $decl ret $call lres ($call IR.e_global ($call intern (st, t), k), t)
}.ret

$decl cv_lower $func ($decl st proto_lst, $decl c T.proto_cv, $decl nm "",
                      $decl n Pa.proto_node, $decl pty T.proto_ty) $match c (
  $case {$prop tag "cint"}  ($call lres ($call IR.e_int ($call intern (st, T.t_int), c.v), T.t_int)),
  $case {$prop tag "cstr"}  ($call lres ($call IR.e_str ($call intern (st, T.t_str), c.v), T.t_str)),
  $case {$prop tag "cbool"}
    ($call lres ($call IR.e_bool ($call intern (st, $if c.v T.t_true T.t_false), c.v),
                 $if c.v T.t_true T.t_false)),
  $case {$prop tag "cunit"} ($call lres ($call IR.e_unit ($call intern (st, T.t_unit)), T.t_unit)),
  $case {$prop tag "copaque"} {
    $decl mid $call prop_by_id ($call opq_list.val (st.opaqs), c.id, nm)
    // A type that is not settled has no layout to reserve at; that is a type-only
    // position, never evaluated, and reported rather than guessed.
    $decl ret   $if ($call lt (mid, 0))
        ($if ($call T.has_var (pty, 0))
             ($call lres ($call IR.e_unit ($call err (st, $call concat ("the value of prop '",
                 $call concat (nm, "' is not reachable from here: its type is not settled")), n)), T.t_bot))
             ($call prop_pending (st, c.id, nm, pty, n)))
        ($call lval ($call lower_prop (st, mid, nm, n)))
  }.ret,
  $case c ($call lres ($call IR.e_unit ($call err (st, $call concat ("the value of prop '",
      $call concat (nm, "' is not reachable from here: it is not a scalar, and this block's source was not lowered in this file")), n)), T.t_bot))
)

// The props, not the type: §4.7 narrows by the scrutinee's name and narrowing
// does not cross a call, so the caller — which is inside the `$match` that
// proved this is a block — passes the list out.
// The depth of member `k` among those in progress (0 the outermost), or a depth no member
// has when it is not one — a read the reader must answer for itself.
$decl lp_find $func ($decl xs strs.node, $decl k "", $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head, k)) ($call isub ($call strs.length (xs, 0), 1))
        ($call lp_find ($call strs.val (xs.tail), k, n)),
  $case xs n
)
$decl prop_from_ty $func ($decl st proto_lst, $decl ps T.props.node, $decl nm "",
                          $decl n Pa.proto_node) {
  $decl f $call find_prop (ps, nm)
  $decl ret $match f (
      $case {$prop tag "cons"} ($call cv_lower (st, f.head.value, nm, n, $call T.tval (f.head.ty))),
      $case f ($call lres ($call IR.e_unit ($call err (st, $call concat ("no field '",
          $call concat (nm, "'")), n)), T.t_bot))
    )
}.ret

// The props a value carries in its type: a block's, or §4.12's `with`'s.
$decl own_props $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call T.props.val (t.props)),
      $case {$prop tag "with"}  ($call T.props.val (t.props)),
      $case t T.props.nil
    )
}.ret

$decl global_of $func ($decl x IR.proto_expr) $match x ($case {$prop tag "global"} x.fn, $case x -1)
$decl prim_of   $func ($decl x IR.proto_expr) $match x ($case {$prop tag "prim"} x.name, $case x "")

$decl is_name_node $func ($decl n Pa.proto_node) $match n ($case {$prop tag "name"} true, $case n false)

// A trait member that is not a function — `$prop name ""`, §9's test interface — has no
// lifted function for the table to name, and a trait object erases the type that holds
// its value (§6). So it gets one: a zero-argument function answering the value, which is
// compile-time (§4.10) and so a constant. A read through the object calls it (`lower_proj`).
//
// Exported, because a table lives in the shared header (`emit_tables`) and every module's
// output may call it. Named in a space of its own — `<module>_tmem`, ranked off the
// module's counter — since `pub` puts a name in `fn_key`'s member space, where a member's
// rank would collide with the counter's (the same collision default wrappers had).
$decl scalar_fn $func ($decl st proto_lst, $decl v proto_lres) {
  $decl o   $call slots_push (st)
  $decl idx $call reserve_lifted (st)
  $decl f   $call IR.fn_p ("(trait member)", IR.ints.nil, $call intern (st, v.ty),
                $call take_slots (st), v.ir, false, false, IR.ints.nil,
                $call P.sval (st.curfile), $call next_rank (st), true,
                $call concat ($call P.sval (st.curmod), "_tmem"))
  $decl put $call put_lifted (st, idx, f)
  $decl b   $call restore_slots (st, o)
  $decl ret idx
}.ret

$decl is_func_ty $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "func"} true, $case t false)
}.ret

// §6: the implementation a value of a conforming type has — each member, in the trait's
// order, as the lifted function its prop's identity names (§4.10), or `scalar_fn`'s.
$decl tobj_fns $func ($decl st proto_lst, $decl ps T.props.node, $decl ms T.fields.node,
    $decl n Pa.proto_node, $decl acc IR.ints.node) $match ms (
  $case {$prop tag "cons"} {
    $decl pa  $set st.prcv 4
    $decl r   $call lval ($call prop_from_ty (st, ps, ms.head.name, n))
    $decl pz  $set st.prcv 0
    $decl g   $call global_of (r.ir)
    $decl fi  $if ($and $call lt (g, 0) $call not ($call is_func_ty (r.ty)))
                  ($call scalar_fn (st, r)) g
    $decl ret $call tobj_fns (st, ps, $call T.fields.val (ms.tail), n,
                  $call IR.ints.cons (fi, acc))
  }.ret,
  $case ms ($call IR.ints.reverse (acc, IR.ints.nil))
)

// Lowering's block types carry a function-valued prop's *identity* and not its type —
// `T.cv_type` answers ⊥ for an opaque value, since the type exists only once the prop is
// lowered — so a trait derived here takes each member's type from the prop itself, by
// the same route the table does (`prop_from_ty`). Inference's types are already right.
$decl typed_props $func ($decl st proto_lst, $decl ps T.props.node, $decl all T.props.node,
    $decl n Pa.proto_node, $decl acc T.props.node) $match ps (
  $case {$prop tag "cons"} {
    $decl t0  $call T.tval (ps.head.ty)
    $decl t   $if ($call T.same (t0, T.t_bot))
                  ($call lval ($call prop_from_ty (st, all, ps.head.name, n))).ty t0
    $decl ret $call typed_props (st, $call T.props.val (ps.tail), all, n,
                  $call T.props.cons ($call T.prop_typed (ps.head.name, ps.head.value, t), acc))
  }.ret,
  $case ps acc
)

// A trait taken inside one of the block's own members — `$traitsof s2` in a prop of `s2` — is
// recursive: `μR. trait{bigger: (R) -> Bool}`, which inference ties as §5.5's knot. Lowering
// derives the member's type while lowering it, so on the first pass that member is ⊥, and
// the trait came out `trait{bigger: !}`; the retry was lowered against it, every caller saw
// it, and an implementation needing an adapter for that member was refused ("cannot coerce
// … to !"). So the first pass takes the trait as a placeholder, the member derives `B(R)`,
// and the retry closes it: `μR. trait{…B(R)…}`.
$decl self_member $func ($decl st proto_lst, $decl all T.props.node, $decl ps T.props.node,
    $decl n Pa.proto_node) $match ps (
  $case {$prop tag "cons"} {
    $decl r   $call lval ($call prop_from_ty (st, all, ps.head.name, n))
    // A member naming its receiver comes back a closure over it (`recv_wrap`).
    $decl x   r.ir
    $decl g   $match x ($case {$prop tag "global"} x.fn, $case {$prop tag "closure"} x.fn,
                        $case x -1)
    $decl on  $if ($call lt (g, 0)) false
                  ($call lt ($call lp_find ($call strs.val (st.lpstack), $call int_to_str (g),
                      1000000000), 1000000000))
    $decl ret $if on ($call lres3 (r.ir, r.ty, g))
                  ($call self_member (st, all, $call T.props.val (ps.tail), n))
  }.ret,
  $case ps ($call lres3 ($call IR.e_unit (0), T.t_bot, -1))
)
$decl find_ts $func ($decl xs tsl.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.idx, i)) xs ($call find_ts (xs.tail, i)),
  $case xs xs
)
// The block and qualifier are kept so `lower_prop_func` can take the trait again, closed,
// before its second pass: that pass reads its parameter types off the first pass's result.
$decl ts_var $func ($decl st proto_lst, $decl i 0, $decl b T.proto_ty, $decl q "") {
  $decl hit $call find_ts ($call tsl.val (st.tself), i)
  $decl ret $match hit (
      $case {$prop tag "cons"} hit.head.var,
      $case hit {
        $decl v    $call fresh_var (st)
        $decl put  $set st.tself ($call tsl.cons ($call ts_ent (i, v, b, q), st.tself))
        $decl ret2 v
      }.ret2)
}.ret
$decl self_knot $func ($decl st proto_lst, $decl ps T.props.node, $decl tr T.proto_ty,
    $decl b T.proto_ty, $decl q "", $decl n Pa.proto_node) {
  $decl sm  $call self_member (st, ps, ps, n)
  $decl ret $if ($call lt (sm.mod, 0)) tr {
    $decl v    $call ts_var (st, sm.mod, b, q)
    // A read of the member unsettled, as `note_read` records one, so it is lowered again.
    $decl dp   $call lp_find ($call strs.val (st.lpstack), $call int_to_str (sm.mod), 1000000000)
    $decl rd   $if ($call lt (dp, $call P.ival (st.minread))) ($do ($set st.minread dp) 0) 0
    $decl ret2 $if ($call T.same ($call T.tval (sm.ty), T.t_bot)) ($call T.t_var (v))
                   ($if ($call T.occurs (tr, v)) ($call T.close_var (tr, v)) tr)
  }.ret2
}.ret
$decl ltrait_of $func ($decl st proto_lst, $decl v0 T.proto_ty, $decl q "", $decl n Pa.proto_node) {
  $decl v   $call T.unroll (v0)
  $decl ret $match v (
      $case {$prop tag "block"} {
        $decl ps   $call T.props.val (v.props)
        $decl ret2 $call self_knot (st, ps, $call T.trait_of ($call T.t_block (
                       $call T.fields.val (v.fields), $call typed_props (st, ps, ps, n,
                       T.props.nil)), false, q), v0, q, n)
      }.ret2,
      $case {$prop tag "with"} {
        $decl ps   $call T.props.val (v.props)
        $decl ret2 $call self_knot (st, ps, $call T.trait_of ($call T.t_with (
                       $call T.tval (v.base), $call typed_props (st, ps, ps, n, T.props.nil)),
                       false, q), v0, q, n)
      }.ret2,
      $case v ($call T.trait_of (v, false, q))
    )
}.ret

// §7.6's root `allocator`: each member is a §8 intrinsic — `free (addr, size)` the one that
// ignores the size, since `raw_free` needs none — at the type the marker's props give it,
// which inference reads too (`T.ffi_alloc`).
$decl root_prim $func ($decl nm "")
  $if ($call eq_str (nm, "free")) "raw_free_n"
      ($if ($call eq_str (nm, "defer_at")) "raw_defer_at" "raw_alloc")
$decl root_member_ty $func ($decl nm "")
  $call T.tval (($call T.find_prop ($call T.props.val (T.ffi_alloc.props), nm)).ty)
// A trait object of the root allocator (§6): its table names a lifted function per member,
// and the root has none, so each is one call of its intrinsic on the parameters.
$decl root_args $func ($decl st proto_lst, $decl ps IR.ints.node, $decl acc IR.exprs.node)
    $match ps (
  $case {$prop tag "cons"}
    $call root_args (st, ps.tail, $call IR.exprs.cons ($call IR.e_local (ps.head,
        $call fresh_slot (st, ps.head)), acc)),
  $case ps ($call IR.exprs.reverse (acc, IR.exprs.nil))
)
$decl root_ids $func ($decl st proto_lst, $decl ts T.tys.node, $decl acc IR.ints.node) $match ts (
  $case {$prop tag "cons"}
    $call root_ids (st, $call T.tys.val (ts.tail), $call IR.ints.cons ($call intern (st, ts.head),
        acc)),
  $case ts ($call IR.ints.reverse (acc, IR.ints.nil))
)
$decl root_fn $func ($decl st proto_lst, $decl nm "") {
  $decl ft  $call root_member_ty (nm)
  $decl fu  $match ft ($case {$prop tag "func"} ft,
                       $case ft ($call T.t_func (T.tys.nil, T.t_unit)))
  $decl o   $call slots_push (st)
  $decl idx $call reserve_lifted (st)
  $decl ps  $call root_ids (st, $call T.tys.val (fu.params), IR.ints.nil)
  $decl as  $call root_args (st, ps, IR.exprs.nil)
  $decl rid $call intern (st, $call T.tval (fu.result))
  $decl bd  $call IR.e_call (rid, $call IR.e_prim ($call intern (st, ft), $call root_prim (nm)),
                as, true)
  $decl f   $call IR.fn_p ("(root allocator)", ps, rid, $call take_slots (st), bd, false, false,
                IR.ints.nil, $call P.sval (st.curfile), $call next_rank (st), true,
                $call concat ($call P.sval (st.curmod), "_ralloc"))
  $decl put $call put_lifted (st, idx, f)
  $decl b   $call restore_slots (st, o)
  $decl ret idx
}.ret
$decl root_fns $func ($decl st proto_lst, $decl ms T.fields.node, $decl acc IR.ints.node)
    $match ms (
  $case {$prop tag "cons"}
    $call root_fns (st, $call T.fields.val (ms.tail),
        $call IR.ints.cons ($call root_fn (st, ms.head.name), acc)),
  $case ms ($call IR.ints.reverse (acc, IR.ints.nil))
)

// §6's coercion, and §4.13's `$traitsof`: a trait object referring to the value — a
// reference as itself, a name through its own storage, anything else through fresh
// frame storage as `$new` would make (§4.13). A value already a trait object is itself.
$decl tobj_of $func ($decl st proto_lst, $decl raw proto_lres, $decl x Pa.proto_node,
                     $decl want T.proto_ty, $decl n Pa.proto_node) {
  $decl v   $call deref_ty (raw.ty)
  $decl ret $if ($call T.is_trait (v)) ($call as_value (st, raw)) {
    $decl rft  $call T.t_ref ("", v)
    $decl rir  $if ($call is_ref_ty ($call T.unroll (raw.ty))) raw.ir
                   ($if ($call addr_at (x, $call IR.eval (raw.ir)))
                        ($call IR.e_addr ($call intern (st, rft), raw.ir))
                        ($call IR.e_new ($call intern (st, rft), raw.ir)))
    // Through a `μ`: a trait taken inside its own block is one (`self_knot`).
    $decl wu   $call T.unroll (want)
    $decl ms   $match wu ($case {$prop tag "trait"} ($call T.fields.val (wu.members)),
                          $case wu T.fields.nil)
    // The root allocator's members are intrinsics (`root_fns`), and it has no fields, so
    // what the object refers to is an empty block of its type, as `$new` would make one.
    $decl rta  $call T.same (v, T.ffi_alloc)
    $decl rir2 $if rta ($call IR.e_new ($call intern (st, rft),
                   $call IR.e_block ($call intern (st, v), IR.bslots.nil))) rir
    $decl fs   $if rta ($call root_fns (st, ms, IR.ints.nil))
                   ($call tobj_fns (st, $call own_props (v), ms, n, IR.ints.nil))
    $decl ret2 $call lres ($call IR.e_tobj ($call intern (st, want), rir2, fs), want)
  }.ret2
}.ret

// §4.6 as a layout position — for a `$decl`. A `$prop` has no layout position
// at all (§4.10), so the two halves of a block are searched in turn: the
// fields, then the props.
// Whether lowering has this name's *source*. A module is asked first, because
// an imported module's members are compile-time here (§4.14) while its type —
// which inference gives in full, §3.3 — still lists them as fields; taking the
// field would emit a read of a layout the module does not have.
$decl mod_has $func ($decl st proto_lst, $decl mid 0, $decl nm "") {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"}
        ($if ($call mprops.is_nil ($call mprops.val (($call mp_find (ms.head.mix, nm)).rest)))
             ($call not ($call mdones.is_nil ($call find_mdone_m (ms.head, nm))))
             true),
      $case ms false
    )
}.ret

// §5.1 makes a block's fields an *ordered prefix*, so a union whose members
// all begin the same way has that prefix in common — `Pa.proto_node`'s members
// all start `line`, `col`, and `n.line` is how the parser reads a span off any
// node. Every member agrees on the name, the position and the type, which is
// exactly what C guarantees is readable through any member of a union of
// structs with a common initial sequence.
$decl ty_at $func ($decl st proto_lst, $decl i 0) $call IR.ix_get ($call IR.tval_trie (st.tyix), i)

$decl canon_ty $func ($decl st proto_lst, $decl t T.proto_ty)
  $call ty_at (st, $call intern (st, t))

// §4.12: a `with` over a union discriminates as the union, its members keeping the props.
$decl members_of $func ($decl t0 T.proto_ty) $call T.match_members (t0)

// §5.4 reads a reference as its pointee, so a union some of whose members are references
// is projected through each: a `switch` on the discriminator, every arm reading its own
// member's field at that member's position. Its pointees share no layout the way a union
// of blocks shares its members' — each is its own object — so the prefix read below does
// not apply, and the arms need not agree on where the field is. Inference joins the field
// types (`proj_one`), as this does.
// `ix` above 0 reads the `ix`th item of a group instead of a field by name: §5.1 projects a
// union's common prefix for a position as for a name.
$decl item_of $func ($decl pt T.proto_ty, $decl ix 0) $match pt (
  $case {$prop tag "group"} {
    $decl its  $call T.tys.val (pt.items)
    $decl ret2 $if ($call not ($call lt ($call T.tys.length (its, 0), ix)))
        ($call fld_found (true, $call isub (ix, 1), $call T.tval ($call T.tys.nth (its,
             $call isub (ix, 1)))))
        ($call fld_found (false, 0, T.t_bot))
  }.ret2,
  $case pt ($call fld_found (false, 0, T.t_bot))
)
$decl uproj_arms $func ($decl st proto_lst, $decl ms T.tys.node, $decl i 0, $decl nm "",
                        $decl n Pa.proto_node, $decl acc IR.arms.node, $decl ty T.proto_ty,
                        $decl ix 0)
  $match ms (
    $case {$prop tag "cons"} {
      $decl m    $call T.unroll (ms.head)
      $decl mid  $call intern (st, ms.head)
      $decl sl   $call fresh_slot (st, mid)
      $decl ld   $call IR.e_local (mid, sl)
      $decl rd   $match m (
          $case {$prop tag "ref"}
            ($call lres ($call IR.e_deref ($call intern (st, $call T.tval (m.inner)), ld),
                $call T.tval (m.inner))),
          $case m ($call lres (ld, ms.head))
        )
      $decl pt   $call T.unroll (rd.ty)
      $decl f    $if ($call lt (0, ix)) ($call item_of (pt, ix)) ($match pt (
          $case {$prop tag "block"} ($call find_fld ($call T.fields.val (pt.fields), nm, 0)),
          $case pt ($call fld_found (false, 0, T.t_bot))
        ))
      $decl body $if f.hit ($call IR.e_field ($call intern (st, f.ty), rd.ir, f.idx))
          ($call IR.e_unit ($call err (st, $if ($call lt (0, ix))
              "group index is out of range for a member of this union (§5.1)"
              ($call concat ("no field '",
                  $call concat (nm, "' in every member of this union (§5.1)"))), n)))
      $decl ret  $call uproj_arms (st, $call T.tys.val (ms.tail), $call add (i, 1), nm, n,
          $call IR.arms.cons ($call IR.arm ($call IR.ints.cons (i, IR.ints.nil), sl, body), acc),
          $if f.hit ($call T.join (ty, f.ty)) ty, ix)
    }.ret,
    $case ms ($call arms_res ($call IR.arms.reverse (acc, IR.arms.nil),
                  $call IR.e_unit ($call intern (st, T.t_unit)), ty))
  )

$decl any_ref $func ($decl ms T.tys.node) $match ms (
  $case {$prop tag "cons"} {
    $decl m   $call T.unroll (ms.head)
    $decl ret $match m (
        $case {$prop tag "ref"} true,
        $case m ($call any_ref ($call T.tys.val (ms.tail)))
      )
  }.ret,
  $case ms false
)

// Whether the members of a union of blocks agree on every field up to and including the
// first `n + 1` — same names, same types — which is what makes the C union's common
// initial sequence the prefix §5.1 means. A field at the same position after fields that
// differ sits at a different offset (`{a Int, k Int}` against `{a Str, k Int}`), and one
// whose own type differs is read at the wrong type: both go through the switch.
$decl same_flds $func ($decl xs T.fields.node, $decl ys T.fields.node, $decl n 0)
  $if ($call lt (n, 0)) true
  ($match xs (
      $case {$prop tag "cons"} $match ys (
          $case {$prop tag "cons"}
            $if ($and $call eq_str (xs.head.name, ys.head.name)
                      $call T.same ($call T.tval (xs.head.ty), $call T.tval (ys.head.ty)))
                ($call same_flds ($call T.fields.val (xs.tail), $call T.fields.val (ys.tail),
                    $call sub (n, 1)))
                false,
          $case ys false),
      $case xs false
    ))
$decl blk_flds $func ($decl t T.proto_ty) {
  $decl m   $call T.unroll (t)
  $decl ret $match m ($case {$prop tag "block"} ($call T.fields.val (m.fields)),
                      $case m T.fields.nil)
}.ret
$decl prefix_ok $func ($decl ms T.tys.node, $decl first T.fields.node, $decl n 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call same_flds ($call blk_flds (ms.head), first, n))
        ($call prefix_ok ($call T.tys.val (ms.tail), first, n)) false,
  $case ms true
)

$decl lower_uproj $func ($decl st proto_lst, $decl tgt proto_lres, $decl nm "",
                         $decl n Pa.proto_node) {
  $decl ms  $call members_of ($call canon_ty (st, tgt.ty))
  $decl a   $call uproj_arms (st, ms, 0, nm, n, IR.arms.nil, T.t_bot)
  $decl ret $call lres ($call IR.e_switch ($call intern (st, a.ty), tgt.ir, a.arms, a.default),
                a.ty)
}.ret
$decl lower_uiproj $func ($decl st proto_lst, $decl tgt proto_lres, $decl ix 0,
                          $decl n Pa.proto_node) {
  $decl ms  $call members_of ($call canon_ty (st, tgt.ty))
  $decl a   $call uproj_arms (st, ms, 0, "", n, IR.arms.nil, T.t_bot, ix)
  $decl ret $call lres ($call IR.e_switch ($call intern (st, a.ty), tgt.ir, a.arms, a.default),
                a.ty)
}.ret

$decl common_fld $func ($decl ms T.tys.node, $decl nm "", $decl best fld_found_proto)
  $match ms (
    $case {$prop tag "cons"} {
      $decl m $call T.unroll (ms.head)
      $decl f $match m (
          $case {$prop tag "block"} ($call find_fld ($call T.fields.val (m.fields), nm, 0)),
          $case m ($call fld_found (false, 0, T.t_bot))
        )
      // Every member must have it, at the same position.
      $decl ok $if f.hit
          ($if best.hit ($call eq_int (f.idx, best.idx)) true)
          false
      $decl ret $if ok ($call common_fld ($call T.tys.val (ms.tail), nm, f))
                     ($call fld_found (false, 0, T.t_bot))
    }.ret,
    $case ms best
  )

// Read out of storage. `as_value` keeps the module across the deref, which is
// right for a `$prop` — §4.10 puts its value in the type, so every value of the
// type agrees — and wrong for a `$decl`: storage holding a module can be `$set` to
// another block of the same type, so which member a field holds is a run-time fact.
// Reading the field is possible because a module's value has its layout (`mod_value`).
$decl is_deref $func ($decl x IR.proto_expr) $match x (
  $case {$prop tag "deref"} true,
  $case x false
)

$decl member_ix $func ($decl ms T.fields.node, $decl nm "", $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_str (ms.head.name, nm)) i ($call member_ix ($call T.fields.val (ms.tail), nm,
        $call add (i, 1))),
  $case ms -1
)

// A member projected off `tgt`, its value told the target first: an `$overload` member
// takes it as the receiver its candidates capture (`ov_rbind`). Read from `st.prcv` as
// `lower_prop_in` is entered, before anything else is lowered.
$decl prcv_ask $func ($decl st proto_lst, $decl raw proto_lres, $decl tgt proto_lres,
                      $decl x Pa.proto_node) {
  $decl a   $set st.pr_raw raw.ir
  $decl b   $set st.pr_rawty raw.ty
  $decl c   $set st.pr_tgt tgt.ir
  $decl d   $set st.pr_tgtty tgt.ty
  $decl f   $set st.pr_x x
  $decl ret $set st.prcv 1
}.ret
$decl recv_lp $func ($decl st proto_lst, $decl raw proto_lres, $decl tgt proto_lres,
                     $decl x Pa.proto_node, $decl mid 0, $decl nm "", $decl n Pa.proto_node)
  $do ($call prcv_ask (st, raw, tgt, x))
      ($call recv_wrap (st, raw, tgt, x, $call lower_prop (st, mid, nm, n)))
$decl recv_pt $func ($decl st proto_lst, $decl raw proto_lres, $decl tgt proto_lres,
                     $decl x Pa.proto_node, $decl ps T.props.node, $decl nm "",
                     $decl n Pa.proto_node)
  $do ($call prcv_ask (st, raw, tgt, x))
      ($call recv_wrap (st, raw, tgt, x, $call prop_from_ty (st, ps, nm, n)))

// `tgt` projected by `n.field` at its unrolled type `tt` — `own` when its module holds the
// field — which `lower_proj` asks once and a `with` asks again of its base.
$decl proj_at $func ($decl st proto_lst, $decl n proto_projn, $decl raw proto_lres,
                     $decl tgt proto_lres, $decl tt T.proto_ty, $decl own P.boolean) $match tt (
      // §7.6: the root `allocator`'s members are §8's `raw_alloc` and `raw_free`.
      // DEFER.md: and `defer_at`, the runtime's table that `raw_free` consults.
      $case {$prop tag "block"} $if ($call T.same (tt, T.ffi_alloc)) {
        $decl dat  $call eq_str (n.field, "defer_at")
        $decl nm   $call root_prim (n.field)
        $decl ft   $call root_member_ty (n.field)
        $decl ret3 $call lres ($call IR.e_prim ($call intern (st, ft), nm), ft)
      }.ret3 {
        $decl f   $call find_fld ($call T.fields.val (tt.fields), n.field, 0)
        $decl ask $if own ($call not ($and f.hit $call is_deref (tgt.ir))) false
        $decl ret2 $if ask
            ($call recv_lp (st, raw, tgt, n.target, tgt.mod, n.field, n))
            ($if f.hit
            ($call lres ($call IR.e_field ($call intern (st, f.ty), tgt.ir, f.idx), f.ty))
            // A prop the target's module does not hold is read off the type too: §4.12's and
            // §4.12a's results carry the base's props there, with the base's identities.
            ($if ($or $call lt (tgt.mod, 0)
                      $call not ($call T.props.is_nil
                         ($call find_prop ($call T.props.val (tt.props), n.field))))
                 ($call recv_pt (st, raw, tgt, n.target, $call T.props.val (tt.props),
                     n.field, n))
                 ($call recv_lp (st, raw, tgt, n.target, tgt.mod, n.field, n))))
      }.ret2,
      // §6: a member through a trait object, by its place in the trait's sorted members,
      // with the object for `Self`.
      $case {$prop tag "trait"} {
        $decl ms   $call T.fields.val (tt.members)
        $decl ix   $call member_ix (ms, n.field, 0)
        $decl mt   $call T.trait_member (tt, n.field, tt)
        $decl ret2 $if ($call lt (ix, 0))
            ($call lres ($call IR.e_unit ($call err (st, $call concat ("no member '",
                $call concat (n.field, "' in this trait")), n)), T.t_bot))
            ($if ($call is_func_ty (mt))
                 ($call lres ($call IR.e_tmem ($call intern (st, mt), tgt.ir, ix), mt))
                 // A scalar member: its table entry answers it (`scalar_fn`).
                 {
                   $decl ft   $call T.t_func (T.tys.nil, mt)
                   $decl ret3 $call lres ($call IR.e_call ($call intern (st, mt),
                                  $call IR.e_tmem ($call intern (st, ft), tgt.ir, ix),
                                  IR.exprs.nil, false), mt)
                 }.ret3)
      }.ret2,
      // §4.12: an added prop, from the `$impl`'s override where its source is known and by
      // its identity in the type otherwise — exactly a block's props.
      // A field is the base's: a `with` is laid out as it, so a block's field or a union's
      // common one is read where the base has it — `r.v` on a narrowed result.
      $case {$prop tag "with"}
        $if own ($call recv_lp (st, raw, tgt, n.target, tgt.mod, n.field, n))
        ($if ($call T.props.is_nil ($call find_prop ($call T.props.val (tt.props), n.field)))
             ($call proj_at (st, n, raw, $call lres (tgt.ir, $call T.tval (tt.base)),
                  $call T.unroll ($call T.tval (tt.base)), false))
             ($call recv_pt (st, raw, tgt, n.target, $call T.props.val (tt.props),
                 n.field, n))),
      $case {$prop tag "union"} {
        $decl ums  $call T.tys.val (tt.members)
        $decl f    $call common_fld (ums, n.field, fld_found_proto)
        $decl pre  $if f.hit ($match ums (
                       $case {$prop tag "cons"}
                         ($call prefix_ok (ums, $call blk_flds (ums.head), f.idx)),
                       $case ums false)) false
        $decl ret2 $if ($or $call any_ref (ums) $call not (pre))
            ($call lower_uproj (st, tgt, n.field, n))
            ($if f.hit
            ($call lres ($call IR.e_field ($call intern (st, f.ty), tgt.ir, f.idx), f.ty))
            ($call lres ($call IR.e_unit ($call err (st, $call concat ("no field '",
                $call concat (n.field, "' common to every member of this union (§5.1)")), n)),
                T.t_bot)))
      }.ret2,
      $case tt ($call lres ($call IR.e_unit ($call err (st,
          $call concat ("projection needs a block, found ", $call T.show (tt)), n)), T.t_bot))
    )

$decl lower_proj $func ($decl st proto_lst, $decl e benv.node, $decl n proto_projn) {
  $decl raw $call lval ($call lower (st, e, n.target, false))
  $decl tgt $call deref_one (st, raw)
  $decl own $if ($call lt (tgt.mod, 0)) false ($call mod_has (st, tgt.mod, n.field))
  $decl ret $call proj_at (st, n, raw, tgt, $call T.unroll (tgt.ty), own)
}.ret

// §4.6's `.n`. §2.3 makes a group the only thing it applies to — a block's
// members have names — and inference reads it one-based, so this does too.
$decl lower_projidx $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                           $decl tgtn Pa.proto_node, $decl idx 0) {
  $decl tgt $call deref_one (st, $call lower (st, e, tgtn, false))
  $decl tt  $call T.unroll (tgt.ty)
  $decl ret $match tt (
      $case {$prop tag "group"} {
        $decl its $call T.tys.val (tt.items)
        $decl nf  $call T.tys.length (its, 0)
        $decl ret2 $if ($and $call lt (0, idx) $call not ($call lt (nf, idx))) {
          $decl k    $call isub (idx, 1)
          $decl fty  $call T.tval ($call T.tys.nth (its, k))
          $decl ret3 $call lres ($call IR.e_field ($call intern (st, fty), tgt.ir, k), fty)
        }.ret3
            ($call lres ($call IR.e_unit ($call err (st, "group index is out of range", n)),
                T.t_bot))
      }.ret2,
      // §4.8: an overload is its group of candidates, and `x.i` names one.
      $case {$prop tag "over"} {
        $decl cs   $call T.tys.val (tt.cands)
        $decl nc   $call T.tys.length (cs, 0)
        $decl ret2 $if ($and $call lt (0, idx) $call not ($call lt (nc, idx)))
            ($call pick_at (st, tgt, $call isub (idx, 1),
                $call T.tval ($call T.tys.nth (cs, $call isub (idx, 1)))))
            ($call lres ($call IR.e_unit ($call err (st, "overload index is out of range", n)),
                T.t_bot))
      }.ret2,
      // §5.1: every member's prefix — a group into a shorter one joins as two (§3.6).
      $case {$prop tag "union"} ($call lower_uiproj (st, tgt, idx, n)),
      $case tt ($call lres ($call IR.e_unit ($call err (st,
          $call concat ("cannot index into ", $call T.show (tt)), n)), T.t_bot))
    )
}.ret

// §2.3's group as a value: laid out elementwise (§7.2), so it is a block whose
// members have positions instead of names.
$decl lower_items_g $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                           $decl irs IR.exprs.node, $decl tys T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl v $call lval ($call lower (st, e, xs.head, false))
    $decl ret $call lower_items_g (st, e, $call Pa.nodes.val (xs.tail),
                $call IR.exprs.cons (v.ir, irs), $call T.tys.cons (v.ty, tys))
  }.ret,
  $case xs ($call args_res ($call IR.exprs.reverse (irs, IR.exprs.nil),
                $call T.tys.reverse (tys, T.tys.nil)))
)

$decl lower_group $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node) {
  $decl a   $call lower_items_g (st, e, xs, IR.exprs.nil, T.tys.nil)
  $decl ty  $call T.t_group ($call T.tys.val (a.tys))
  $decl ret $call lres ($call IR.e_group ($call intern (st, ty), $call IR.exprs.val (a.irs)), ty)
}.ret

$decl mem_int $func ($decl xs IR.ints.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head, i)) true ($call mem_int (xs.tail, i)),
  $case xs false
)

$decl append_ints $func ($decl xs IR.ints.node, $decl ys IR.ints.node) $match xs (
  $case {$prop tag "cons"} ($call append_ints ($call IR.ints.val (xs.tail),
                                $call IR.ints.cons (xs.head, ys))),
  $case xs ys
)

// A pattern is a type-only position (§5.7) — never evaluated, only its type
// used. BOOTSTRAP §1.3 keeps stage 1's own to a prop-only block, a name, or a
// literal, whose types are read straight off the syntax; anything else is typed.
$decl pat_props $func ($decl st proto_lst, $decl xs Pa.nodes.node,
    $decl acc T.props.node) $match xs (
  $case {$prop tag "cons"}
    $call pat_props (st, $call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop"))
            ($call T.props.cons ($call T.prop_entry ($call name_of ($call op (xs.head, 0)),
                 $call const_of (st, $call op (xs.head, 1))), acc))
            acc),
  $case xs acc
)

// A block pattern read off its syntax holds props alone: a `$decl` in one is a field the
// pattern requires, and dropping it made `{$decl v 0}` the pattern `{}`, which claims every
// block member — the arm took `none` as well and `.v` was refused, where inference had typed
// the whole pattern. Such a block is typed like any other pattern below.
$decl props_only $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "prop")) ($call props_only ($call Pa.nodes.val (xs.tail))) false,
  $case xs true
)

$decl pattern_ty $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}   T.t_int,
  $case {$prop tag "str"}   T.t_str,
  $case {$prop tag "float"} T.t_float,
  // §4.7 makes a literal pattern its base type, but §3.2 makes `true` and
  // `false` two distinct nullary tag *types* — so a boolean pattern selects
  // one of them, not both. Typing it as `Bool` made the first arm claim every
  // member and the second unreachable.
  $case {$prop tag "bool"}  ($if n.value T.t_true T.t_false),
  $case {$prop tag "unit"}  T.t_unit,
  $case {$prop tag "block"}
    $if ($call props_only ($call Pa.nodes.val (n.items)))
        ($call T.t_block (T.fields.nil, $call pat_props (st, $call Pa.nodes.val (n.items),
            T.props.nil)))
        ($call deref_ty (($call type_only (st, e, n)).ty)),
  // §4.7's catch-all names the scrutinee, so its type is whatever that is —
  // read through, because §5.4 makes a reference transparent in a `$match`
  // scrutinee and the pattern is compared against the *value*.
  $case {$prop tag "name"} {
    $decl f   $call lookup (e, $call name_of (n))
    $decl ret $if f.hit ($call deref_ty (f.bnd.ty)) T.t_bot
  }.ret,
  // §4.7: "a pattern is any expression, never evaluated" — a projection onto a module's
  // member (`C.ok`), a call, anything else is typed as `$union`'s later members are, and
  // read through as a name is. Without this it was ⊥, which no member is a subtype of.
  $case n ($call deref_ty (($call type_only (st, e, n)).ty))
)

// Which member of a union a pattern selects. §1.3 keeps a pattern to a tag
// block, so this is the member the pattern is a supertype of — and §4.7 is
// first fit, so the first such member an earlier arm has not claimed.
$decl disc_of $func ($decl ms T.tys.node, $decl pat T.proto_ty, $decl i 0,
                     $decl taken IR.ints.node, $decl acc IR.ints.node) $match ms (
  $case {$prop tag "cons"}
    $call disc_of (ms.tail, pat, $call add (i, 1), taken,
        $if ($call mem_int (taken, i)) acc
            ($if ($call T.sub (ms.head, pat)) ($call IR.ints.cons (i, acc)) acc)),
  $case ms ($call IR.ints.rev_free (acc, IR.ints.nil))
)

// §5.5 makes a recursive type a `μ`, and every structural question about one
// is a question about its unrolling. `T.unroll` is the identity on everything
// else, so it costs nothing to ask first — and asking is not optional now that
// a specialised template derives its own recursive types (§4.9) rather than
// reading inference's already-unrolled answers.
// The interned table's own copy of a type.
//
// §3.6 makes a union a *set*, so `T.same` answers yes for two orderings of the
// same members and interning returns whichever ordering got there first. But
// §7.5's discriminator is a **position**, and the backend reads positions off
// the table entry. So anything that computes a discriminator has to ask the
// table, not the copy it happens to be holding, or the two disagree about
// which member is which.
// Entry `i` of the banker's queue: a position in the settled half, or counted
// from the other end of the pending one.
// By index, through `tyix`: the queue below gave a position in one of its two halves,
// and `nth` walked to it from the head.
// §4.8a's type: every member joined. Lowering a member is how its type is
// read; the tree is thrown away, which costs the slots a discarded `$decl`
// would have taken and nothing else.
$fwd union_ty

$decl union_ty $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                      $decl acc T.proto_ty) $match xs (
  $case {$prop tag "cons"} {
    $decl m   $call type_only (st, e, xs.head)
    $decl ret $call union_ty (st, e, $call Pa.nodes.val (xs.tail), $call T.join (acc, m.ty))
  }.ret,
  $case xs acc
)

// ------------------------------------------------------------------ closures
//
// §7.3: a closure captures its bindings *by copy*, and those captures belong to
// the body rather than the type — two functions of one type are interchangeable
// however they were built. So a `$func` literal lifts to an ordinary top-level
// function whose first business is its captured copies, and the expression it
// leaves behind is the pair.
//
// Every name the body mentions is looked up in the *enclosing* environment;
// the ones bound to a slot or an existing capture are what must travel. A name
// the body rebinds is looked up too and simply never read, which costs one
// copied word and no correctness.

$fwd free_names

$decl free_names_list $func ($decl xs Pa.nodes.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call free_names_list ($call Pa.nodes.val (xs.tail), $call free_names (xs.head, acc)),
  $case xs acc
)

$decl free_names $func ($decl n Pa.proto_node, $decl acc strs.node) $match n (
  $case {$prop tag "name"}
    $if ($call mem_str (acc, n.text)) acc ($call strs.cons (n.text, acc)),
  // §7.6: `$alloc` draws from the `allocator` in lexical scope, so it reads that name
  // although it never spells it — `Pa.free_names`'s rule, which this copy lacked. A closure
  // that allocated from a local arena captured nothing, and its `$alloc` then read the
  // enclosing frame's slot of that number from its own frame.
  $case {$prop tag "form"}
    ($call free_names_list ($call Pa.nodes.val (n.operands),
        $if ($call eq_str (n.keyword, "alloc"))
            ($if ($call mem_str (acc, "allocator")) acc ($call strs.cons ("allocator", acc)))
            acc)),
  $case {$prop tag "group"} ($call free_names_list ($call Pa.nodes.val (n.items), acc)),
  $case {$prop tag "block"} ($call free_names_list ($call Pa.nodes.val (n.items), acc)),
  $case {$prop tag "proj_name"}  ($call free_names (n.target, acc)),
  $case {$prop tag "proj_index"} ($call free_names (n.target, acc)),
  $case n acc
)

$decl caps $func ($decl ns strs.node, $decl e benv.node, $decl acc benv.node) $match ns (
  $case {$prop tag "cons"} {
    $decl f $call lookup (e, ns.head)
    $decl keep $if f.hit
        ($if ($or $call eq_str (f.bnd.kind, "local") $call eq_str (f.bnd.kind, "capture"))
             true
             ($call is_fwd_kind (f.bnd.kind)))
        false
    $decl ret $call caps (ns.tail, e,
                $if keep ($call benv.cons ($call bind_ent6 (f.bnd.name, f.bnd.kind, f.bnd.slot,
                              f.bnd.ty, f.bnd.mod, f.bnd.tmpl), acc)) acc)
  }.ret,
  $case ns acc
)

// The captured values, as expressions in the *enclosing* frame — §7.3's copy
// happens where the literal stood.
$decl cap_exprs $func ($decl st proto_lst, $decl cs benv.node, $decl acc IR.exprs.node) $match cs (
  $case {$prop tag "cons"} {
    $decl id $call intern (st, $call cap_ty (cs.head))
    $decl ir $if ($or $call eq_str (cs.head.kind, "local")
                      $call eq_str (cs.head.kind, "fwdl"))
                 ($call IR.e_local (id, cs.head.slot))
                 ($call IR.e_capture (id, cs.head.slot))
    $decl ret  $call cap_exprs (st, cs.tail, $call IR.exprs.cons (ir, acc))
  }.ret,
  $case cs ($call IR.exprs.reverse (acc, IR.exprs.nil))
)

$decl cap_tys $func ($decl st proto_lst, $decl cs benv.node, $decl acc IR.ints.node) $match cs (
  $case {$prop tag "cons"}
    $call cap_tys (st, cs.tail,
        $call IR.ints.cons ($call intern (st, $call cap_ty (cs.head)), acc)),
  $case cs ($call IR.ints.reverse (acc, IR.ints.nil))
)

// Inside the lifted body the same names are captures, numbered in order. A capture is
// still the module or template its binding named: a template's value is unit, so without
// `tmpl` a `$specialize` of a captured generic inside a `$func` found no template.
$decl cap_env $func ($decl cs benv.node, $decl i 0, $decl acc benv.node) $match cs (
  $case {$prop tag "cons"}
    $call cap_env (cs.tail, $call add (i, 1),
        $call benv.cons ($call bind_ent6 (cs.head.name,
            $if ($call is_fwd_kind (cs.head.kind)) "fwdc" "capture", i,
            $call T.tval (cs.head.ty), cs.head.mod, cs.head.tmpl), acc)),
  $case cs acc
)

// §4.7 lowered to a discriminator switch (§7.5). Arms keep source order, which
// §5.6 already checked for exhaustiveness and reachability, so the last arm is
// the catch-all every `$match` must end in and becomes the default.
// §4.7: "Inside an arm, `e` (by its name) is narrowed to `type(e) & P`." The
// narrowed value needs somewhere to live, so the arm gets a slot of the member
// type and the scrutinee's name is rebound to it for the body. `slot` is -1
// when there is nothing to narrow — an unnamed scrutinee, or an arm answering
// for more than one member.
$decl narrowed $func ($decl e benv.node, $decl s 0) { $decl env e  $decl slot s }

// A scrutinee that is no union is its one member, so it narrows to itself — `$case ()`
// on a `Str` — and needs no slot either.
$decl narrow_arm $func ($decl st proto_lst, $decl e benv.node, $decl nm "",
                        $decl ms T.tys.node, $decl ds IR.ints.node)
  $if ($or $call eq_str (nm, "") $call eq_int ($call T.tys.length (ms, 0), 1))
      ($call narrowed (e, -1))
  ($match ds (
      $case {$prop tag "cons"} {
        $decl rest $call IR.ints.val (ds.tail)
        $decl ret $match rest (
            // More than one member: the narrowed type is their union, which
            // is what the scrutinee already has, so there is nothing to bind.
            $case {$prop tag "cons"} ($call narrowed (e, -1)),
            $case rest {
              $decl mt $call T.tys.nth (ms, ds.head)
              $decl sl $call fresh_slot (st, $call intern (st, mt))
              $decl ret2  $call narrowed (
                  $call benv.cons ($call bind_ent (nm, "local", sl, mt), e), sl)
            }.ret2
          )
      }.ret,
      $case ds ($call narrowed (e, -1))
    ))

$decl lower_arms $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                        $decl tail  P.boolean, $decl ms T.tys.node, $decl nm "",
                        $decl taken IR.ints.node, $decl acc IR.arms.node,
                        $decl ty    T.proto_ty) $match xs (
  $case {$prop tag "cons"} {
    $decl pty  $call pattern_ty (st, e, $call op (xs.head, 0))
    // §4.7 is first fit, so this arm answers for every member no earlier one
    // has claimed.
    $decl ds   $call disc_of (ms, pty, 0, taken, IR.ints.nil)
    $decl nw   $call narrow_arm (st, e, nm, ms, ds)
    $decl body $call lval ($call lower (st, nw.env, $call op (xs.head, 1), tail))
    $decl ty2  $call T.join (ty, body.ty)
    $decl rest $call Pa.nodes.val (xs.tail)
    // Every arm is a case, including the last: its narrowing has to be
    // loaded like any other, and §5.6 already checked that the arms are
    // exhaustive — so the C `default` is unreachable rather than the
    // catch-all's home.
    $decl acc2 $call IR.arms.cons ($call IR.arm (ds, nw.slot, body.ir), acc)
    $decl ret  $match rest (
        $case {$prop tag "cons"}
          $call lower_arms (st, e, rest, tail, ms, nm, $call append_ints (ds, taken),
              acc2, ty2),
        $case rest ($call arms_res ($call IR.arms.reverse (acc2, IR.arms.nil),
                        $call IR.e_unit ($call intern (st, T.t_unit)), ty2))
      )
  }.ret,
  $case xs ($call arms_res ($call IR.arms.reverse (acc, IR.arms.nil), $call IR.e_unit (0), ty))
)

// §3.2: "`$if` is `$match` over them". A boolean carries no discriminator of
// its own — its value *is* the answer — so a `$match` on one lowers to an `$if`
// rather than to a switch, and the question of which member sits at which
// index never arises.
$decl arm_for $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                     $decl want T.proto_ty) $match xs (
  $case {$prop tag "cons"} {
    $decl pty $call pattern_ty (st, e, $call op (xs.head, 0))
    $decl ret $if ($call T.sub (want, pty)) ($call op (xs.head, 1))
                ($call arm_for (st, e, $call Pa.nodes.val (xs.tail), want))
  }.ret,
  $case xs ($call Pa.n_err ("no arm covers this boolean", 0, 0))
)

$decl lower_bool_match $func ($decl st proto_lst, $decl e benv.node, $decl scrut proto_lres,
                              $decl items Pa.nodes.node, $decl tail P.boolean) {
  $decl t   $call lval ($call lower (st, e, $call arm_for (st, e, items, T.t_true), tail))
  $decl f   $call lval ($call lower (st, e, $call arm_for (st, e, items, T.t_false), tail))
  $decl ty  $call T.join (t.ty, f.ty)
  $decl ret $call lres ($call IR.e_if ($call intern (st, ty), scrut.ir, t.ir, f.ir), ty)
}.ret

// ------------------------------------------------------ templates (§4.9)
//
// §4.9's three steps, with step 2 done by lowering rather than typing:
// substitute the argument for the generic, lower the substituted body with
// ordinary rules, and have exactly what that produced. There is no
// `$template` node in the tree (ir.mpl says so) — by this point the program is
// monomorphic, which is what makes a block type a C struct.
//
// The generic is bound the same way a prop is, and for the same reason: its
// value is source the compiler still has, and every use has to lower it afresh
// or two uses would share one node's index (§9.3). The module table is exactly
// that, so a specialisation's generics are a module of their own.

$decl generic_names_list $func ($decl xs Pa.nodes.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call generic_names_list ($call Pa.nodes.val (xs.tail),
        $call strs.cons ($call Pa.generic_name (xs.head), acc)),
  $case xs ($call strs.reverse (acc, strs.nil))
)

// §2.3: with one generic the whole operand is the name; with several it is a
// group.
$decl generic_names $func ($decl n Pa.proto_node, $decl acc strs.node) $match n (
  $case {$prop tag "name"}  ($call strs.cons (n.text, acc)),
  $case {$prop tag "group"} ($call generic_names_list ($call Pa.nodes.val (n.items), acc)),
  // `($decl K bound)`: lowering reads the name; the bound is inference's to check (§4.9).
  $case {$prop tag "form"}  ($call strs.cons ($call Pa.generic_name (n), acc)),
  $case n acc
)

$decl gen_props $func ($decl gs strs.node, $decl xs Pa.nodes.node, $decl acc mprops.node)
  $match gs (
    $case {$prop tag "cons"} $match xs (
      $case {$prop tag "cons"}
        $call gen_props (gs.tail, $call Pa.nodes.val (xs.tail),
            $call mprops.cons ($call mprop (gs.head, xs.head, "prop"), acc)),
      $case xs ($call mprops.reverse (acc, mprops.nil))),
    $case gs ($call mprops.reverse (acc, mprops.nil))
  )

$decl with_gens $func ($decl e benv.node, $decl gs strs.node, $decl mid 0) $match gs (
  $case {$prop tag "cons"}
    $call with_gens ($call benv.cons ($call bind_ent6 (gs.head, "prop", 0, T.t_bot, mid, -1), e),
        $call strs.val (gs.tail), mid),
  $case gs e
)

// The memo key: each argument's interned type index. Lowering the argument is
// how its type is known (§5.7 never evaluates it, but lowering has to derive
// it), and the node that produces is discarded — §9.3 lets indices be skipped,
// only not repeated.
//
// A template argument's value is unit, which says nothing about which template it is, so
// its key is the template type at inference's identity — what inference's `memo_key`
// renders, and what `key_bind` reads back. Keyed by its unit, `t (box, 5)` and
// `t (box2, 5)` were one specialisation.
$decl arg_keys $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                      $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"} {
    $decl a   $call type_only (st, e, xs.head)
    $decl hit $if ($call lt (a.tmpl, 0)) tmpls_list.nil
                  ($call find_tmpl ($call eval_tmpls (st.tmpls), a.tmpl))
    $decl k   $match hit (
        $case {$prop tag "cons"} $call intern (st, $call T.t_tmpl (hit.head.iid)),
        $case hit $call intern (st, a.ty))
    $decl ret $call arg_keys (st, e, $call Pa.nodes.val (xs.tail), $call IR.ints.cons (k, acc))
  }.ret,
  $case xs ($call IR.ints.reverse (acc, IR.ints.nil))
)

// A specialisation's **stable name**: the template's key and the structural hashes of
// its arguments, e.g. `prelude_list_4172…`. §4.9 identifies a specialisation by its
// argument types and nothing else, and `T.hash_of` is a function of a type's structure
// — so this is the same identity the memo uses, spelled as a name.
//
// It replaces no name at all. `spec_build` used to create the generics module with
// `fresh_mod`, which passes an **empty path**, and `fn_key` maps `mod ""` to `"e"` — so
// `$specialize P.list Int`'s `cons` took the *entry file's* name and shared its rank
// counter. Two consequences, both fatal to caching a module: the name depended on which
// module reached the specialisation first, and the functions landed in the entry file's
// output while two other modules' outputs called them.
$decl spec_hash $func ($decl st proto_lst, $decl ks IR.ints.node, $decl acc 0) $match ks (
  $case {$prop tag "cons"}
    $call spec_hash (st, $call IR.ints.val (ks.tail),
        $call T.hmix (acc, $call T.hash_of ($call ty_at (st, ks.head)))),
  $case ks acc
)

// `vk` is hashed in too; empty, it hashes to nothing, so a template with no
// compile-time generic keeps the name it always had.
$decl spec_key $func ($decl st proto_lst, $decl r proto_tmpl, $decl ks IR.ints.node)
  $call concat (r.key, $call concat ("_",
      $call int_to_str ($call spec_hash (st, ks,
          $call T.hash_str (r.vk, 0, $call T.hash_str (r.key, 0, 0))))))

$decl infer_key $func ($decl st proto_lst, $decl i 0, $decl ks IR.ints.node,
    $decl acc "") $match ks (
  $case {$prop tag "cons"}
    $call infer_key (st, i, $call IR.ints.val (ks.tail),
        $call concat (acc, $call concat ("|", $call T.show_key ($call ty_at (st, ks.head))))),
  $case ks ($call concat ($call int_to_str (i), acc))
)

// Inference's memo key for this specialisation, value part included — exactly
// `infer.mpl`'s `memo_key` followed by its `ct_vals`.
$decl spec_ictx $func ($decl st proto_lst, $decl r proto_tmpl, $decl ks IR.ints.node)
  $call concat ($call infer_key (st, r.iid, ks, ""), r.vk)

$decl spec_build_props $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                        $decl args Pa.nodes.node, $decl keys IR.ints.node,
                        $decl n    Pa.proto_node) {
  $decl sk $call spec_key (st, r, keys)
  // The key goes in as the module's `path`, which is what `mod_name` reads when a
  // member of it is lowered — and `mod_name` is the identity on anything not ending
  // `.mpl`, so the members come out named from the specialisation.
  $decl gm $call fresh_mod_gen (st, $call gen_props (r.generics, args, mprops.nil), e,
               sk, r.file, "$gen")
  $decl be $call with_gens (r.env, $call strs.val (r.generics), gm)
  // Entered around the body, not only around each member: the body is a block with
  // props, and `const_of` gives each one its compile-time identity from the module
  // in scope. Without this the props of `P.list Int` and `P.list Str` would be
  // identified by whoever happened to be lowering when they were first reached.
  // Inference's memo key for the same specialisation (`infer.mpl`'s `memo_key`):
  // the template's id, then each argument type rendered. Every identity minted in
  // the body hashes it, exactly as inference's `sctx` does.
  $decl ms $call enter_mod_in (st, sk, r.file, $call spec_ictx (st, r, keys), r.bfile)
  $decl v0 $call lval ($call lower (st, be, r.body, false))
  $decl mr $call leave_mod (st, ms)
  $decl v  v0
  $decl ok $if ($call lt (v.mod, 0))
      ($call err (st, "$specialize: this template's body is not a block with props or $decls, which is the only shape lowered so far", n))
      0
  $decl sp  $call add_spec (st, $call spec_ent_v (r.id, keys, v.mod, v.ty, r.vk))
  $decl ret v
}.ret

// A second use of the same specialisation. §4.9 memoises per argument type, so
// this shares the first one's module — and therefore its lifted functions,
// which is the whole point: one `cons` per element type, not one per mention.
// The value is rebuilt rather than shared, because a node index belongs to one
// node (§9.3).
$decl spec_reuse $func ($decl st proto_lst, $decl sp proto_spec) {
  $decl bt  $call T.tval (sp.bty)
  $decl ret $call lres3 ($call IR.e_block ($call intern (st, bt), IR.bslots.nil), bt, sp.mod)
}.ret

// ------------------------------------------ a template body with `$decl`s (§4.9)
//
// §4.9: "Typing is memoized per argument type; values are not." A body that builds
// anything at run time — a `$decl`, or a §3.3 effect — is evaluated where the
// `$specialize` stands, like a block literal written there, so each use lowers its
// items into **this** frame. Its props are compile-time and part of the type, so
// they are shared: the props module is made once per argument type and reused,
// which is what keeps a prop function lifted once rather than once per mention.
//
// Step 1 evaluates each argument **once** and binds it to its generic: the
// argument is lowered at the site, into a slot of its own, and the generic names
// that slot. (The props-only path binds a generic to the argument's *source* and
// lowers it at each mention, which is right there and only there: §4.10 lets a
// prop mention a generic only in a type-only position, never evaluated.)
$decl inst_items $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "prop")) ($call inst_items ($call Pa.nodes.val (xs.tail))) true,
  $case xs false
)

$decl inst_body $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} ($call inst_items ($call Pa.nodes.val (n.items))),
  $case n false
)

$decl body_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} ($call Pa.nodes.val (n.items)),
  $case n Pa.nodes.nil
)

$decl drop_props $func ($decl xs Pa.nodes.node, $decl acc Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_props ($call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop")) acc ($call Pa.nodes.cons (xs.head, acc))),
  $case xs ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
)

// The props' compile-time values, newest first — the order `lower_item` builds them in.
$decl inst_props $func ($decl st proto_lst, $decl xs Pa.nodes.node,
    $decl acc T.props.node) $match xs (
  $case {$prop tag "cons"}
    $call inst_props (st, $call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop"))
            ($call T.props.cons ($call T.prop_entry ($call name_of ($call op (xs.head, 0)),
                 $call const_of (st, $call op (xs.head, 1))), acc))
            acc),
  $case xs acc
)

$decl props_of_ty $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call T.props.val (t.props)),
      $case t T.props.nil
    )
}.ret

// The generics, each bound to a slot holding its argument's value.
$decl gen_acc $func ($decl en benv.node, $decl sl IR.bslots.node, $decl fl T.fields.node)
  { $decl env en  $decl slots sl  $decl flds fl }
$decl proto_genacc $call gen_acc (benv.nil, IR.bslots.nil, T.fields.nil)

$decl bind_args $func ($decl st proto_lst, $decl site benv.node, $decl gs strs.node,
                       $decl xs Pa.nodes.node, $decl a proto_genacc) $match gs (
  $case {$prop tag "cons"} $match xs (
    $case {$prop tag "cons"} {
      $decl v  $call lval ($call lower (st, site, xs.head, false))
      $decl id $call intern (st, v.ty)
      $decl sl $call fresh_slot (st, id)
      $decl a2 $call gen_acc (
          $call benv.cons ($call bind_ent6 (gs.head, "local", sl, v.ty, v.mod, v.tmpl),
              $call benv.val (a.env)),
          $call IR.bslots.cons ($call IR.bslot (sl, v.ir), $call IR.bslots.val (a.slots)),
          $call T.fields.cons ($call T.field (gs.head, v.ty), $call T.fields.val (a.flds)))
      $decl ret  $call bind_args (st, site, $call strs.val (gs.tail), $call Pa.nodes.val (xs.tail),
          a2)
    }.ret,
    $case xs a),
  $case gs a
)


$fwd spec_inst
$fwd spec_knot

// A later use. Entered exactly as the first was, so what its items lift is named and
// placed with the template (§4.9 makes an instantiation the template's code).
$decl spec_reuse_inst $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                             $decl args Pa.nodes.node, $decl keys IR.ints.node,
                             $decl sp   proto_spec, $decl n Pa.proto_node) {
  $decl sk  $call spec_key (st, r, keys)
  $decl ms  $call enter_mod_in (st, sk, r.file, $call spec_ictx (st, r, keys), r.bfile)
  $decl v   $call lval ($call spec_inst (st, e, r, args, -1, sp.mod, sp.bty, false, n))
  $decl mr  $call leave_mod (st, ms)
  $decl ret v
}.ret

$decl spec_build_inst $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                             $decl args Pa.nodes.node, $decl keys IR.ints.node,
                             $decl n    Pa.proto_node, $decl tail P.boolean) {
  $decl sk $call spec_key (st, r, keys)
  $decl gm $call fresh_mod_gen (st, $call gen_props (r.generics, args, mprops.nil), e,
               sk, r.file)
  // In progress: a use reached while the body's own items are being lowered is the
  // body reaching itself (`spec_again`, `spec_knot`).
  $decl d0  $call P.ival (st.lamdepth)
  $decl pg  $call add_spec (st, $call spec_ent_x (r.id, keys, -2, T.t_bot, r.vk, d0, -1))
  $decl ms  $call enter_mod_in (st, sk, r.file, $call spec_ictx (st, r, keys), r.bfile)
  $decl sn  $call take_snap (st)
  $decl er  $call eval_diags (st.errs)
  $decl ns  $call P.ival (st.nslots)
  $decl v1  $call lval ($call spec_inst (st, e, r, args, gm, -1, T.t_bot, true, n))
  $decl rs  $call strs.val (st.sreach)
  $decl dr  $call mem_str (rs, $call concat ("!", sk))
  $decl kn  $or dr $call mem_str (rs, sk)
  $decl v   $if kn
                ($call lval ($call spec_knot (st, e, r, args, keys, n, gm, sn, er, d0, ns,
                     dr, tail)))
                v1
  $decl mr  $call leave_mod (st, ms)
  $decl sp  $if dr 0 ($call add_spec (st, $call spec_ent_v (r.id, keys, v.mod, v.ty, r.vk)))
  $decl ret v
}.ret

// §4.9's compile-time generics, lowering's half — the same scan as inference
// (`Pa.ct_generics`) with lowering's way of resolving a `$specialize`'s target. The
// answer is kept on the template's record, which the snapshot rolls back with it.
$fwd tmpl_ctg

// The identity at `proto_tmpl`: `tmpl_ctg`'s result is §5.5's placeholder above its
// completion, and projecting off one fails.
$decl tmpl_val $func ($decl r proto_tmpl) r

$decl ctg_target_l $func ($decl st proto_lst, $decl en benv.node, $decl own 0, $decl gs strs.node,
                          $decl cur Pa.ctgs.node, $decl x Pa.proto_node) {
  // Asked quietly, as inference's `ctg_target` is: the target may be one of the template's
  // own generics, which `en` does not bind — `$prop kk ($specialize B 0).k` reported
  // "unknown name 'B'" here, for a program inference accepted. Such a target is no template
  // this scan can follow, the same answer inference gets from it.
  $decl ea  $call eval_diags (st.errs)
  $decl v   $call type_only (st, en, x)
  $decl re  $set st.errs ea
  $decl ret $if ($call eq_int (v.tmpl, own)) ($call Pa.ctg_mask (gs, cur, Pa.pstrs.nil))
      ($if ($call lt (v.tmpl, 0)) Pa.pstrs.nil {
        $decl hit $call find_tmpl ($call eval_tmpls (st.tmpls), v.tmpl)
        $decl ret2 $match hit (
            $case {$prop tag "cons"} {
              $decl rr   $call tmpl_val ($call tmpl_ctg (st, hit.head))
              $decl ret3 $call Pa.ctg_mask (rr.generics, rr.ctg, Pa.pstrs.nil)
            }.ret3,
            $case hit Pa.pstrs.nil
          )
      }.ret2)
}.ret

$decl ctg_fix_l $func ($decl st proto_lst, $decl r proto_tmpl, $decl cur Pa.ctgs.node, $decl k 0) {
  $decl rs $func ($decl x Pa.proto_node) $call ctg_target_l (st, r.env, r.id, r.generics, cur, x)
  $decl nx $call Pa.ct_generics (r.body, r.generics, rs)
  $decl ret $if ($or $call eq_int ($call Pa.ctgs.length (nx, 0), $call Pa.ctgs.length (cur,
      0))
                     $call lt (k, 1))
      nx ($call ctg_fix_l (st, r, nx, $call isub (k, 1)))
}.ret

$decl tmpl_ctg $func ($decl st proto_lst, $decl r proto_tmpl)
  $if r.ctok r {
    $decl busy $set st.tmpls ($call tmpls_list.cons ($call tmpl_rec_x (r.id, r.generics, r.body,
                   r.env, r.key, r.file, r.iid, Pa.ctgs.nil, true, "", r.bfile),
                       $call eval_tmpls (st.tmpls)))
    $decl cg   $call ctg_fix_l (st, r, Pa.ctgs.nil, $call strs.length (r.generics, 0))
    $decl done $call tmpl_rec_x (r.id, r.generics, r.body, r.env, r.key, r.file, r.iid, cg, true,
        "", r.bfile)
    $decl kept $set st.tmpls ($call tmpls_list.cons (done, $call eval_tmpls (st.tmpls)))
    $decl ret  done
  }.ret

// `infer.mpl`'s `ct_vals`, spelled the same way: a literal by its text, anything else
// by where it is written — `opaque_at` is inference's `ct_id` with tag 3.
$decl spec_vals $func ($decl st proto_lst, $decl gs strs.node, $decl args Pa.nodes.node,
                       $decl cg Pa.ctgs.node, $decl acc "") $match gs (
  $case {$prop tag "cons"} $match args (
    $case {$prop tag "cons"} {
      $decl p  $call Pa.ctg_prop (cg, gs.head)
      $decl lk $call Pa.lit_key (args.head)
      $decl v  $if ($call eq_str (p, "")) ""
                   ($if ($call eq_str (lk, ""))
                        ($call concat ("=@", $call int_to_str ($call opaque_at (st, args.head))))
                        ($call concat ("=", lk)))
      $decl ret  $call spec_vals (st, gs.tail, $call Pa.nodes.val (args.tail), cg,
          $call concat (acc,
          v))
    }.ret,
    $case args acc),
  $case gs acc
)

$decl subst_ct_l $func ($decl body Pa.proto_node, $decl gs strs.node, $decl args Pa.nodes.node,
                        $decl cg Pa.ctgs.node) $match gs (
  $case {$prop tag "cons"} $match args (
    $case {$prop tag "cons"}
      $call subst_ct_l (
          $if ($and $call not ($call eq_str ($call Pa.ctg_prop (cg, gs.head), ""))
                    $call not ($call eq_str ($call Pa.lit_key (args.head), "")))
              ($call Pa.subst_lit (body, gs.head, args.head)) body,
          gs.tail, $call Pa.nodes.val (args.tail), cg),
    $case args body),
  $case gs body
)

// §4.9 lets a template's body be any expression, and the build paths below lower a
// block. A `$func` body is lowered as the block `{ $prop $fn <body> }` and the function
// read back off it, which makes it a prop function: lifted once per memo key, and named
// and placed with the specialisation, exactly as `P.list`'s members are. `$fn` cannot be
// written in source — an identifier may not start with `$` (§2.1) — so no template
// written as such a block is mistaken for one. Wrapped here rather than where the
// template is recorded, so `tmpl_ctg` reads the body as written, which is what
// inference's compile-time generics are computed from.
$decl fn_wrap $func ($decl b Pa.proto_node) {
  $decl sp  $call P.span_of (b)
  $decl ret $call Pa.n_block ($call Pa.nodes.cons ($call Pa.n_form ("prop",
                $call Pa.nodes.cons ($call Pa.n_name ("$fn", sp.line, sp.col),
                    $call Pa.nodes.cons (b, Pa.nodes.nil)), sp.line, sp.col), Pa.nodes.nil),
                sp.line, sp.col)
}.ret

// A use reached while its own specialisation is being built, which §4.9 makes evaluate the
// instance in turn — like any recursion, it ends if a branch stops it, and inside a `$func`
// literal it waits for the call. Either way building it inline would not end. On the first
// build it is only noted — `"!"` before the key when no `$func` stands between — and the
// build starts again as a builder function (`spec_knot`); while that builder is lowered it
// is a call to it, typed with §5.5's placeholder and then with the closed type.
$decl spec_args_v $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                         $decl acc IR.exprs.node) $match xs (
  $case {$prop tag "cons"}
    $call spec_args_v (st, e, $call Pa.nodes.val (xs.tail),
        $call IR.exprs.cons (($call as_value (st, $call lower (st, e, xs.head, false))).ir, acc)),
  $case xs ($call IR.exprs.reverse (acc, IR.exprs.nil))
)
// What a key binds its generic to in a builder: the value's type and, for a template
// argument (`arg_keys`), unit and the template.
$decl key_ent $func ($decl t T.proto_ty, $decl m 0) { $decl ty t  $decl tmpl m }
$decl key_bind $func ($decl st proto_lst, $decl k 0) {
  $decl t   $call ty_at (st, k)
  $decl ret $match t (
      $case {$prop tag "tmpl"} {
        $decl hit  $call find_tmpl_iid ($call eval_tmpls (st.tmpls), t.id)
        $decl ret2 $call key_ent (T.t_unit,
                       $match hit ($case {$prop tag "cons"} hit.head.id, $case hit -1))
      }.ret2,
      $case t ($call key_ent (t, -1)))
}.ret
$decl key_tys $func ($decl st proto_lst, $decl ks IR.ints.node, $decl acc T.tys.node) $match ks (
  $case {$prop tag "cons"}
    $call key_tys (st, $call IR.ints.val (ks.tail),
        $call T.tys.cons (($call key_bind (st, ks.head)).ty, acc)),
  $case ks ($call T.tys.reverse (acc, T.tys.nil))
)
// What a template's body reads from the frame it was written in: `caps` over the body's free
// names less the generics, which an instance or a builder binds itself — looked up in the
// template's view (`tview_ent`), so the bindings are this frame's whichever frame that is.
$decl drop_names $func ($decl xs strs.node, $decl gs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_names ($call strs.val (xs.tail), gs,
        $if ($call mem_str (gs, xs.head)) acc ($call strs.cons (xs.head, acc))),
  $case xs acc
)
$decl find_tview $func ($decl xs tviews.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.id, i)) xs ($call find_tview (xs.tail, i)),
  $case xs xs
)
// What a template's body is lowered against here: its view, or where it was written.
$decl tmpl_env $func ($decl st proto_lst, $decl r proto_tmpl) {
  $decl v   $call find_tview ($call tviews.val (st.tview), r.id)
  $decl ret $match v ($case {$prop tag "cons"} v.head.env, $case v ($call benv.val (r.env)))
}.ret
$decl find_ldef $func ($decl xs ldef_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (8, $call ldef_list.length (xs, 0))) 0)
             xs)
        ($call find_ldef (xs.tail, i)),
  $case xs xs
)
// A source's environment here, by its identity: a template's (`tmpl_env`), or a local
// function's defaults' — its view, or where the `$func` was written.
$decl src_env $func ($decl st proto_lst, $decl i 0) {
  $decl v   $call find_tview ($call tviews.val (st.tview), i)
  $decl ret $match v (
      $case {$prop tag "cons"} v.head.env,
      $case v ($if ($call lt (i, 0)) {
        $decl d    $call find_ldef ($call ldef_list.val (st.ldefs), i)
        $decl ret2 $match d ($case {$prop tag "cons"} ($call benv.val (d.head.env)),
                             $case d benv.nil)
      }.ret2 {
        $decl r    $call find_tmpl ($call eval_tmpls (st.tmpls), i)
        $decl ret3 $match r ($case {$prop tag "cons"} ($call benv.val (r.head.env)),
                             $case r benv.nil)
      }.ret3))
}.ret
$decl seen_tview $func ($decl xs tviews.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.id, i)) true ($call seen_tview (xs.tail, i)),
  $case xs false
)
$decl tmpl_names $func ($decl r proto_tmpl)
  $call drop_names ($call free_names (r.body, strs.nil), $call strs.val (r.generics), strs.nil)
$fwd tmpl_reach
$fwd ldef_reach
// Every template the names `ns` reach, by naming it or naming one that names it, with the
// frame bindings its body reads — taken from its view, never looked up by name where the
// use stands, which a block between could shadow. `acc` is newest first and is also the
// visited set, so a template naming itself ends; one reading no frame is walked and kept,
// with nothing to bind.
$decl frame_caps $func ($decl st proto_lst, $decl e benv.node, $decl ns strs.node,
                        $decl acc tviews.node) $match ns (
  $case {$prop tag "cons"} {
    $decl f    $call lookup (e, ns.head)
    $decl tid  $if f.hit f.bnd.tmpl -1
    $decl new  $if ($call eq_int (tid, -1)) false ($call not ($call seen_tview (acc, tid)))
    $decl hit  $if ($and new $call lt (-1, tid))
                   ($call find_tmpl ($call eval_tmpls (st.tmpls), tid)) tmpls_list.nil
    $decl dh   $if ($and new $call lt (tid, -1))
                   ($call find_ldef ($call ldef_list.val (st.ldefs), tid)) ldef_list.nil
    $decl acc2 $match hit (
        $case {$prop tag "cons"} ($call tmpl_reach (st, hit.head, acc)),
        $case hit $match dh (
            $case {$prop tag "cons"} ($call ldef_reach (st, dh.head, acc)),
            $case dh acc))
    $decl ret  $call frame_caps (st, e, $call strs.val (ns.tail), acc2)
  }.ret,
  $case ns acc
)
$decl tmpl_reach $func ($decl st proto_lst, $decl r proto_tmpl, $decl acc tviews.node) {
  $decl en  $call tmpl_env (st, r)
  $decl nm  $call tmpl_names (r)
  $decl ret $call frame_caps (st, en, nm,
                $call tviews.cons ($call tview_ent (r.id, $call caps (nm, en, benv.nil)), acc))
}.ret
$decl param_names $func ($decl ps Pa.nodes.node, $decl acc strs.node) $match ps (
  $case {$prop tag "cons"}
    $call param_names ($call Pa.nodes.val (ps.tail),
        $if ($call is_form (ps.head, "decl"))
            ($call strs.cons ($call name_of ($call op (ps.head, 0)), acc)) acc),
  $case ps acc
)
// A local function's defaults read what they name in the scope the `$func` was written in,
// with no parameter bound — so the parameters' names are not theirs to read.
$decl ldef_reach $func ($decl st proto_lst, $decl d proto_ldef, $decl acc tviews.node) {
  $decl en  $call src_env (st, d.id)
  $decl ps  $call Pa.nodes.val (d.params)
  $decl nm  $call drop_names ($call free_names_list (ps, strs.nil),
                $call param_names (ps, strs.nil), strs.nil)
  $decl ret $call frame_caps (st, en, nm,
                $call tviews.cons ($call tview_ent (d.id, $call caps (nm, en, benv.nil)), acc))
}.ret
// The groups in a fixed order, oldest first, and their bindings end to end: what a builder
// takes after its generics, and what a call to it passes.
$decl tmpl_groups $func ($decl st proto_lst, $decl r proto_tmpl)
  $call tviews.reverse ($call tmpl_reach (st, r, tviews.nil), tviews.nil)
$decl flat_caps $func ($decl gs tviews.node, $decl acc benv.node) $match gs (
  $case {$prop tag "cons"}
    $call flat_caps (gs.tail, $call benv.reverse (gs.head.env, acc)),
  $case gs ($call benv.reverse (acc, benv.nil))
)
$decl tmpl_cs $func ($decl st proto_lst, $decl r proto_tmpl)
  $call flat_caps ($call tmpl_groups (st, r), benv.nil)
// Inside a `$func` literal, each template's view is its frame bindings rebound to the
// captures they became, numbered from `i` in `frame_caps`' order.
$decl cap_views $func ($decl st proto_lst, $decl gs tviews.node, $decl i 0, $decl acc tviews.node)
    $match gs (
  $case {$prop tag "cons"} {
    $decl en  $call src_env (st, gs.head.id)
    $decl ret $call cap_views (st, gs.tail, $call add (i, $call benv.length (gs.head.env, 0)),
        $call tviews.cons ($call tview_ent (gs.head.id, $call cap_env (gs.head.env, i, en)), acc))
  }.ret,
  $case gs acc
)
$decl cap_tys_t $func ($decl cs benv.node, $decl acc T.tys.node) $match cs (
  $case {$prop tag "cons"} $call cap_tys_t (cs.tail, $call T.tys.cons ($call cap_ty (cs.head), acc)),
  $case cs ($call T.tys.reverse (acc, T.tys.nil))
)
// A call to the builder `sp.fn`, whose result is `sp.bty`; `m` is the instance's props module.
// `cs` is `tmpl_groups`' bindings, flattened: read where the call stands, through the view.
$decl spec_call $func ($decl st proto_lst, $decl e benv.node, $decl args Pa.nodes.node,
                       $decl keys IR.ints.node, $decl sp proto_spec, $decl m 0,
                       $decl tail P.boolean, $decl cs benv.node, $decl n Pa.proto_node) {
  $decl kt  $call key_tys (st, keys, T.tys.nil)
  $decl fty $call T.t_func ($call T.tys.reverse ($call T.tys.reverse (kt, T.tys.nil),
                $call cap_tys_t (cs, T.tys.nil)), sp.bty)
  $decl av  $call spec_args_v (st, e, args, IR.exprs.nil)
  $decl ret $call lres3 ($call IR.e_call ($call intern (st, sp.bty),
                $call IR.e_global ($call intern (st, fty), sp.fn),
                $call IR.exprs.reverse ($call IR.exprs.reverse (av, IR.exprs.nil),
                    $call cap_exprs (st, cs, IR.exprs.nil)), tail), sp.bty, m)
}.ret
$decl spec_again $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                        $decl args Pa.nodes.node, $decl keys IR.ints.node, $decl sp proto_spec,
                        $decl n Pa.proto_node, $decl tail P.boolean)
  $if ($call eq_int (sp.mod, -2)) {
    $decl sk  $call spec_key (st, r, keys)
    $decl dk  $if ($call lt (sp.depth, $call P.ival (st.lamdepth))) sk ($call concat ("!", sk))
    $decl nt  $set st.sreach ($call strs.cons (dk, $call strs.val (st.sreach)))
    $decl ret $call lres ($call IR.e_unit ($call intern (st, T.t_bot)), T.t_bot)
  }.ret
      ($call spec_call (st, e, args, keys, sp, -1, tail, $call tmpl_cs (st, r), n))

// A `$func` body that reads the frame its template was written in (`tmpl_cs`) cannot be a
// prop function, which has nowhere to keep a capture: it was refused as a prop's capture,
// or — reached through an `$overload` — read the frame's slot out of the lifted function's
// own frame. So it is lowered where the use stands, against the template's view of this
// frame with the generics bound as `spec_build_props` binds them — type-only, so a generic
// inferred by application needs no value — and the literal is a closure over this frame,
// lifted once per specialisation all the same (`fnmemo` keys on the context entered here).
$decl tf_self $func ($decl st proto_lst, $decl r proto_tmpl, $decl keys IR.ints.node)
  $call concat ("$tf:", $call spec_key (st, r, keys))
$decl spec_fn_frame $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                           $decl args Pa.nodes.node, $decl keys IR.ints.node) {
  $decl sk  $call spec_key (st, r, keys)
  $decl gm  $call fresh_mod_gen (st, $call gen_props (r.generics, args, mprops.nil), e,
                sk, r.file, "$gen")
  $decl be  $call with_gens ($call tmpl_env (st, r), $call strs.val (r.generics), gm)
  $decl ms  $call enter_mod_in (st, sk, r.file, $call spec_ictx (st, r, keys), r.bfile)
  $decl ts  $set st.tfself ($call tf_self (st, r, keys))
  $decl v   $call lval ($call lower (st, be, r.body, false))
  $decl mr  $call leave_mod (st, ms)
  $decl ret v
}.ret

// §4.9 lets a template's body be any expression, and only a block and a `$func` have a path
// of their own: anything else — `$template T $union ({…none}, {…some $decl v T})`, an option
// type — was refused ("the only shape lowered so far") although the checker accepted it and
// stage 0 ran it. Such a body is a *value*, and §4.9 does not memoise values: it is lowered
// where the use stands, the arguments bound into slots once, as an instance's are
// (`bind_args`), against the template's view of the frame — the value is an outer block of
// those slots and the body's, read at the body's. Not the props path: its generics module
// keeps the first site's argument sources for every use at those types, which §4.10 makes
// harmless for a prop and is wrong for a body that evaluates a generic.
// A body the props path cannot take: one that may name or build a module — a name, which may
// be one, or a `$specialize`, `$override`, `$impl` or `$import` — stays on it, as before.
$decl value_body $func ($decl b Pa.proto_node) $match b (
  $case {$prop tag "name"} false,
  $case {$prop tag "form"}
    $if ($or $call eq_str (b.keyword, "specialize")
         $or $call eq_str (b.keyword, "override") $call eq_str (b.keyword, "impl")) false
   ($call not ($call eq_str (b.keyword, "import"))),
  $case b true
)
$decl find_sx $func ($decl xs sxs.node, $decl k "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.key, k)) xs ($call find_sx (xs.tail, k)),
  $case xs xs
)
$decl spec_expr_lower $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                             $decl args Pa.nodes.node, $decl keys IR.ints.node, $decl sk "") {
  $decl ms  $call enter_mod_in (st, sk, r.file, $call spec_ictx (st, r, keys), r.bfile)
  $decl ga  $call bind_args (st, e, $call strs.val (r.generics), args,
                $call gen_acc ($call tmpl_env (st, r), IR.bslots.nil, T.fields.nil))
  $decl v   $call lval ($call lower (st, $call benv.val (ga.env), r.body, false))
  $decl mr  $call leave_mod (st, ms)
  $decl vid $call intern (st, v.ty)
  $decl sl  $call fresh_slot (st, vid)
  $decl oty $call T.t_block ($call T.fields.reverse ($call T.fields.cons ($call T.field ("$v", v.ty),
                $call T.fields.val (ga.flds)), T.fields.nil), T.props.nil)
  $decl oid $call intern (st, oty)
  $decl oir $call IR.e_block (oid, $call IR.bslots.reverse (
                $call IR.bslots.cons ($call IR.bslot (sl, v.ir), $call IR.bslots.val (ga.slots)),
                IR.bslots.nil))
  $decl ret $call lres4 ($call IR.e_field (vid, oir, $call strs.length (r.generics, 0)), v.ty,
                v.mod, v.tmpl)
}.ret
// §5.5's knot, as `lower_prop_value` ties a recursive prop's: a use of this specialisation
// inside its own body — a recursive generic `$union`, `$alloc $specialize lst T` in a later
// member — takes a placeholder, the body derives `B(R)`, and a second pass is lowered
// against `μR. B(R)`.
$decl spec_expr_go $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                          $decl args Pa.nodes.node, $decl keys IR.ints.node, $decl sk "",
                          $decl n Pa.proto_node) {
  $decl pv   $call fresh_var (st)
  $decl old  $call sxs.val (st.sxpend)
  $decl s0   $set st.sxpend ($call sxs.cons ($call sx_ent (sk, $call T.t_var (pv)), old))
  // The snapshot holds neither diagnostics nor frame slots, so the first pass's are put
  // back by hand, as `spec_knot` does.
  $decl sn   $call take_snap (st)
  $decl er   $call eval_diags (st.errs)
  $decl ns   $call P.ival (st.nslots)
  $decl v0   $call spec_expr_lower (st, e, r, args, keys, sk)
  $decl self $call T.occurs (v0.ty, pv)
  $decl ty   $if self ($call T.close_var (v0.ty, pv)) ($call T.tval (v0.ty))
  $decl gd   $if ($call T.unguarded_rec (ty))
      ($call err (st, $call concat (
          "this template's value recurs through a value, not storage, so it has no layout: write $alloc at the recursive position (§5.5). Derived ",
          $call T.show (ty)), n))
      0
  $decl und  $if self ($do ($call put_snap (st, sn)) ($do ($set st.errs er)
                 ($do ($set st.nslots ns) 0))) 0
  $decl s1   $set st.sxpend ($call sxs.cons ($call sx_ent (sk, ty), old))
  $decl v    $if self ($call spec_expr_lower (st, e, r, args, keys, sk)) v0
  $decl s2   $set st.sxpend old
  $decl ret  $call lres4 (v.ir, ty, v.mod, v.tmpl)
}.ret
$decl spec_site $func ($decl st proto_lst, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ($call P.sval (st.curfile), $call concat (":",
                $call keep_key (sp.line, sp.col)))
}.ret
$decl spec_expr $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                       $decl args Pa.nodes.node, $decl keys IR.ints.node, $decl n Pa.proto_node) {
  $decl sb  $set st.sbodies ($call sbs.cons ($call sb_ent ($call spec_site (st, n), r.body),
                $call sbs.val (st.sbodies)))
  $decl sk  $call spec_key (st, r, keys)
  $decl hit $call find_sx ($call sxs.val (st.sxpend), sk)
  // In a type-only position (§5.7) only the type is wanted, and it is the knot's. Evaluated,
  // the value would be itself again, with nothing to stop it.
  $decl ret $match hit (
      $case {$prop tag "cons"}
        $if ($call lt (0, $call P.ival (st.tonly)))
            ($call lres ($call IR.e_unit ($call intern (st, hit.head.ty)), hit.head.ty))
            ($call lres ($call IR.e_unit ($call err (st,
                "this template's value specialises itself where it is evaluated, which has no end (§4.9); only a type-only position may, as a $union's later member does",
                n)), T.t_bot)),
      $case hit ($call spec_expr_go (st, e, r, args, keys, sk, n)))
}.ret

// §4.9: a `$specialize` "evaluates each argument once" — its side effects happen once per
// evaluation — however the body uses it. An instance binds each argument into a slot, but
// a props-only body binds the generic to the argument's source, read only where a type
// is wanted, so `($specialize t ($call bump ())).k` never bumped. Those arguments are
// evaluated in front, left to right, where they may have an effect.
$fwd ast_pure
$decl asts_pure $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call ast_pure (xs.head)) ($call asts_pure (xs.tail)) false,
  $case xs true
)
$decl ast_pure $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "name"}  true,
  $case {$prop tag "int"}   true,
  $case {$prop tag "float"} true,
  $case {$prop tag "str"}   true,
  $case {$prop tag "bool"}  true,
  $case {$prop tag "unit"}  true,
  $case {$prop tag "group"} $call asts_pure ($call Pa.nodes.val (n.items)),
  $case {$prop tag "proj_name"}  $call ast_pure (n.target),
  $case {$prop tag "proj_index"} $call ast_pure (n.target),
  // `tyhole`: a generic §4.9's application inferred (`lower_apply`), a type and no value.
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "func")
         $or $call eq_str (n.keyword, "template") $call eq_str (n.keyword, "primitives"))
        true
        ($call eq_str (n.keyword, "tyhole")),
  $case n false
)
$decl spec_eff $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                      $decl r proto_lres) $match xs (
  $case {$prop tag "cons"} {
    $decl rest $call lval ($call spec_eff (st, e, $call Pa.nodes.val (xs.tail), r))
    $decl ret  $if ($call ast_pure (xs.head)) rest {
      $decl v    $call lval ($call lower (st, e, xs.head, false))
      $decl ret2 $if ($call ir_pure (v.ir)) rest
          ($call lres4 ($call IR.e_do ($call intern (st, rest.ty), v.ir, rest.ir), rest.ty,
               rest.mod, rest.tmpl))
    }.ret2
  }.ret,
  $case xs r
)

$decl lc_keytys $func ($decl st proto_lst, $decl ks IR.ints.node, $decl acc T.tys.node)
    $match ks (
  $case {$prop tag "cons"}
    $call lc_keytys (st, $call IR.ints.val (ks.tail), $call T.tys.cons ($call ty_at (st, ks.head),
        acc)),
  $case ks ($call T.tys.reverse (acc, T.tys.nil))
)
$decl spec_args $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                       $decl args Pa.nodes.node, $decl n Pa.proto_node) {
  $decl tail $call P.bval (st.sptail)
  $decl tc   $set st.sptail false
  $decl rx   $call rq_cross (st, r.file)
  $decl ret {
        $decl keys $call arg_keys (st, e, args, IR.ints.nil)
        $decl r0   $call tmpl_ctg (st, r)
        $decl b0   $call subst_ct_l (r0.body, r0.generics, args, r0.ctg)
        $decl isfn $call is_form (b0, "func")
        $decl fr   $if isfn ($call not ($call benv.is_nil ($call tmpl_cs (st, r0)))) false
        $decl wr   $if fr false isfn
        $decl ex   $if ($or isfn $call is_block_ast (b0)) false ($call value_body (b0))
        $decl r    $call tmpl_rec_x (r0.id, r0.generics, $if wr ($call fn_wrap (b0)) b0,
                       r0.env, r0.key, r0.file, r0.iid, r0.ctg, true,
                       $call spec_vals (st, r0.generics, args, r0.ctg, ""), r0.bfile)
        $decl hit  $call find_spec (st.specs, r.id, keys, r.vk)
        $decl inst $call inst_body (r.body)
        // INCREMENTAL.md 3c: a specialisation made, whosever the template, so a load read from
        // its record makes the module again (`lc_replay`); then, of another file's, a request.
        $decl note $if ($call not ($if ($or fr ex) true inst)) ($match hit (
                       $case {$prop tag "cons"}
                         $if ($call lt (hit.head.mod, -1)) 0
                             ($call rq_again (st, $call rq_ent ("S", r.key, r.vk, 0,
                                 $call lc_keytys (st, keys, T.tys.nil)))),
                       $case hit ($call rq_note (st, $call rq_ent ("S", r.key, r.vk, 0,
                           $call lc_keytys (st, keys, T.tys.nil)))))) 0
        $decl rin  $if rx ($call rq_in (st)) 0
        // Directly in its own body: the closure being lowered (`self_closure`).
        $decl me   $if fr ($call eq_str ($call P.sval (st.scname), $call tf_self (st, r, keys)))
                       false
        $decl ret2 $if me ($call self_closure (st))
                   ($if fr ($call spec_fn_frame (st, e, r, args, keys))
                   ($if ex ($call spec_expr (st, e, r, args, keys, n)) $match hit (
            $case {$prop tag "cons"}
              $if inst
                  ($if ($call lt (hit.head.mod, -1))
                       ($call spec_again (st, e, r, args, keys, hit.head, n, tail))
                       ($if ($call lt (-1, hit.head.fn))
                            ($call spec_call (st, e, args, keys, hit.head, hit.head.mod, tail,
                                 $call tmpl_cs (st, r), n))
                            ($call spec_reuse_inst (st, e, r, args, keys, hit.head, n))))
                  ($call spec_reuse (st, hit.head)),
            $case hit
              $if inst ($call spec_build_inst (st, e, r, args, keys, n, tail))
                  ($call spec_build_props (st, e, r, args, keys, n))
          )))
        $decl ret3 $if ($and wr $call lt (-1, ret2.mod))
                       ($call lower_prop (st, ret2.mod, "$fn", n)) ret2
        $decl ret4 $if ($or $or me $or fr ex inst) ret3
                       ($call spec_eff (st, e, args, ret3))
        $decl rout $if rx ($call rq_out (st)) 0
      }.ret4
}.ret

$decl spec_with $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                       $decl argn Pa.proto_node, $decl n Pa.proto_node) {
  $decl ng   $call strs.length (r.generics, 0)
  $decl args $if ($call eq_int (ng, 1)) ($call Pa.nodes.cons (argn, Pa.nodes.nil))
                 ($call group_items (argn))
  $decl na   $call Pa.nodes.length (args, 0)
  $decl ret  $if ($call not ($call eq_int (ng, na)))
      ($call lres ($call IR.e_unit ($call err (st, $call concat ("this template has ",
           $call concat ($call int_to_str (ng), $call concat (" generic parameters, found ",
           $call int_to_str (na)))), n)), T.t_bot))
      ($call spec_args (st, e, r, args, n))
}.ret

// ----------------------------------------------------------- $import (§4.14)
//
// §3.3 makes a file a block, and §4.14 makes `$import` load one — so a module
// is a block whose members are its top-level `$decl`s. The compile-time half
// is all of it: a projection onto a module resolves to the global its member
// was lifted to, and the module itself has no layout. Using one *as a value*
// is not lowered, which is the only thing this gives up.
//
// Members are lowered **eagerly, in source order**, and that is not an
// optimisation — it is what makes the initialisation order right. §4.10
// initialises a `$decl` once, in source order; the backend does that by
// assigning each thunk's static in index order, so the index a member is
// lifted to has to follow the order it was written in. Lowering them lazily
// would number them in order of first *use*, and a member that reads another
// would then read it before it was assigned.

$decl str_of $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "str"} n.text,
  $case n ""
)

$decl find_completing $func ($decl xs Pa.nodes.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_form (xs.head, "decl")
              $call eq_str ($call name_of ($call op (xs.head, 0)), nm))
        xs.head ($call find_completing ($call Pa.nodes.val (xs.tail), nm)),
  $case xs ($call Pa.n_err ("no completing $decl", 0, 0))
)

// A file's top level, as module members, **in the order they become visible**.
//
// §4.10 makes that source order for a `$decl`, and §4.11 makes `$fwd` the way
// to move it earlier: "`$fwd` reserves a layout slot at its own position". So a
// `$fwd`'d name enters the list where the `$fwd` stands, carrying the value its
// ------------------------------------------------------- §3.3's top-level effects
//
// "A non-`$decl` expression runs for effect and is discarded" — the *value* is
// discarded, not the expression. §4.10 runs a file's items once in **source
// order**, so such an item has a position among them, and a backend that drops
// it produces a program missing whatever it did. `parser.mpl` builds §2.2's
// arity table with twenty-three of them; without them the compiled parser
// reports `unknown keyword '$decl'` for every form in its input.
//
// `after` is the index in the function table before whose initialisation the
// effect runs. For a file's own item that is the *field* index — §4.11 is why
// it cannot be the item's index, since a `$fwd` takes a field at its own
// position and the `$decl` completing it takes none. For a module's item it is
// the effect's own lifted index, which sits between the member lowered before
// it and the one lowered after. Both say the same thing to `emit_inits`.
$decl lower_effect $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                          $decl after 0) {
  $decl o   $call slots_push (st)
  $decl idx $call reserve_lifted (st)
  // In tail position: this is a whole function body, so §7.7 applies to it
  // exactly as it does to a thunk's. `verify` reports every unmarked tail
  // call otherwise, which is how the `false` here was found. A `$defer` is registered
  // to run at the program's exit, and storage with deferrals goes through the owner
  // walk (DEFER.md example 12).
  $decl v   $if ($call is_form (n, "defer"))
      ($call lres ($call IR.eval ($call exit_reg (st, $call dfr_ent ($call op (n, 0), e, "", -1),
           true)), T.t_unit))
      ($if ($or $call Pa.storage_defers (n) $call ctor_in (st, e, n))
           ($call lval ($call top_item (st, e, n)))
           ($call lval ($call lower (st, e, n, true))))
  // Not a thunk: a thunk *is* a global and is named by its static. This has
  // no name and nothing reads it, so it is an ordinary zero-argument
  // function that is called and whose result is dropped.
  $decl f   $call IR.fn_p ("(top-level effect)", IR.ints.nil, $call intern (st, v.ty),
                $call take_slots (st), v.ir, false, false, IR.ints.nil,
                $call P.sval (st.curfile), $call next_rank (st), false,
                $call P.sval (st.curmod))
  $decl put $call put_lifted (st, idx, f)
  $decl b   $call restore_slots (st, o)
  // A module's effect is placed by its **source position**, encoded as `-1 - pos`
  // so a negative still says "module": the same numbering a member's rank uses,
  // which is what lets a module's initialiser interleave the two (`emit_mod_init`).
  // It was the effect's lifted index, which is source order only while members are
  // lowered in source order — and a `$fwd`'d function lowered early pulls later
  // members forward, so it is not.
  $decl inm $call lt (after, 0)
  $decl at  $if inm ($call isub (-1, after)) after
  $decl s   $set st.effs ($call IR.effects.cons ($call IR.effect (at, idx, inm),
                 $call IR.effects.val (st.effs)))
  $decl ret   0
}.ret

// A file's own items, paired with the field they stand before. Counting a name
// only the first time it is bound is exactly the rule that builds the field
// list, which is what makes the two agree across §4.11's `$fwd`.
$decl eff_item  $func ($decl a 0, $decl n Pa.proto_node) { $decl after a  $decl node n }
$decl proto_eff_item $call eff_item (0, Pa.proto_node)
$decl eff_items $specialize P.slist proto_eff_item

$decl binder_of $func ($decl n Pa.proto_node)
  $if ($or $call is_form (n, "decl") $call is_form (n, "fwd")) ($call name_of ($call op (n, 0))) ""

// A `$prop` is in **neither** of the two categories this walk sorts items into, and
// treating it as the second was half of why a top-level prop did not lower. It binds
// a name, so it is not a §3.3 bare expression — but the name goes in the block's
// *props*, not its fields (§4.10: "a prop is in the block's namespace and type, not
// its layout"), so counting it would desynchronise `k` from the field list that
// `after` indexes. Skipped outright: `lower_file` registers the props as a module of
// their own instead.
$decl scan_effects $func ($decl xs Pa.nodes.node, $decl k 0, $decl seen strs.node,
                          $decl acc eff_items.node) $match xs (
  $case {$prop tag "cons"} {
    $decl pr $call is_form (xs.head, "prop")
    $decl nm $if pr "" ($call binder_of (xs.head))
    $decl new $and $call not ($call eq_str (nm, ""))
                  $call not ($call mem_str (seen, nm))
    $decl ret   $call scan_effects ($call Pa.nodes.val (xs.tail),
                  $if new ($call add (k, 1)) k,
                  $if new ($call strs.cons (nm, seen)) seen,
                  $if ($and $call not (pr) $call eq_str (nm, ""))
                      ($call eff_items.cons ($call eff_item (k, xs.head), acc)) acc)
  }.ret,
  $case xs ($call eff_items.reverse (acc, eff_items.nil))
)

// Everything standing before field `k`, lowered here so it sees exactly the
// names bound so far (§4.10). The remainder is handed back so the walk over
// the fields keeps its place.
$decl eff_split $func ($decl st proto_lst, $decl e benv.node, $decl xs eff_items.node,
                       $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (k, xs.head.after)) xs
        ($do ($call lower_effect (st, e, xs.head.node, xs.head.after))
             ($call eff_split (st, e, $call eff_items.val (xs.tail), k))),
  $case xs xs
)

// completing `$decl` gives it — and the completing `$decl` is then skipped,
// having already been counted. That ordering is what `later_members` reads.
$decl file_props_at $func ($decl all Pa.nodes.node, $decl xs Pa.nodes.node,
                           $decl acc mprops.node, $decl fwds strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl nm  $if ($or $call is_form (xs.head, "fwd")
                   $or $call is_form (xs.head, "decl") $call is_form (xs.head, "prop"))
                  ($call name_of ($call op (xs.head, 0)))
                  ""
    // §3.3: an item that binds nothing is not skipped — it runs for effect,
    // and it has to keep its place among the members so §4.10's order holds.
    $decl bare $call eq_str (nm, "")
    // §4.1 binds a name once in a block, so a name already seen is a `$fwd`'s: asked of
    // those alone, as scanning every earlier member made a module's members quadratic.
    $decl isf  $call is_form (xs.head, "fwd")
    $decl seen $if bare false ($call mem_strs (fwds, nm))
    $decl a2 $if bare ($call mprops.cons ($call mprop ("", xs.head, "effect"), acc))
        ($if seen acc
        ($if ($call is_form (xs.head, "fwd"))
             ($call mprops.cons ($call mprop (nm,
                  $call op ($call find_completing (all, nm), 1), "decl"), acc))
        ($if ($call is_form (xs.head, "prop"))
             ($call mprops.cons ($call mprop (nm, $call op (xs.head, 1), "prop"), acc))
             ($call mprops.cons ($call mprop (nm, $call op (xs.head, 1), "decl"), acc)))))
    $decl ret $call file_props_at (all, $call Pa.nodes.val (xs.tail), a2,
                  $if ($and isf $call not (seen)) ($call strs.cons (nm, fwds)) fwds)
  }.ret,
  $case xs ($call mprops.reverse (acc, mprops.nil))
)

$decl file_props $func ($decl xs Pa.nodes.node, $decl acc mprops.node)
  $call file_props_at (xs, xs, acc, strs.nil)

// The entry file's `$prop` items, and **only** those. `file_props` takes every member
// because §4.14 answers a projection onto a module for all of them; the entry file is
// not projected onto, and its `$decl`s must stay globals — they have layout slots,
// §4.10's statics and an initialisation order that `lower_top` is what implements.
// So the props alone are registered, and everything else is untouched.
$decl top_props $func ($decl xs Pa.nodes.node, $decl acc mprops.node) $match xs (
  $case {$prop tag "cons"}
    $call top_props ($call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop"))
            ($call mprops.cons ($call mprop ($call name_of ($call op (xs.head, 0)),
                 $call op (xs.head, 1), "prop"), acc))
            acc),
  $case xs ($call mprops.reverse (acc, mprops.nil))
)

// §4.10's source order, which for a module is what `force_props` *is*: each
// member's thunk takes the next lifted index, so index order is source order.
// An effect takes one of those indices too and `mpl_init` runs it there, which
// is how it lands between the member before it and the member after.
$decl mod_effect $func ($decl st proto_lst, $decl mid 0, $decl pn Pa.proto_node, $decl pos 0) {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        // A **fourth** place that lowers a module's code, beside the three
        // `lower_prop_*`. Without entering the module here, the effect's function is
        // attributed to the entry file, and a per-module initialiser never claims it —
        // `tests/fixtures/effect.mpl` answers 4 instead of 46, which is exactly what
        // "dropped" looks like.
        $decl pe    $call benv.val (ms.head.penv)
        $decl msave $call enter_mod_in (st, $call mod_name (st, ms.head.path), ms.head.file,
            ms.head.isctx, ms.head.bfile)
        $decl ret2  $call lower_effect (st, pe, pn, $call isub (-1, pos))
        $decl mrest $call leave_mod (st, msave)
      }.ret2,
      $case ms 0
    )
}.ret

// `pos` is the item's position in the module, which is the rank a member is named by
// (`prop_rank`) and so the order its initialiser runs in.
$decl force_props $func ($decl st proto_lst, $decl mid 0, $decl xs mprops.node,
                         $decl n Pa.proto_node, $decl pos 0) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call eq_str (xs.head.kind, "effect"))
             ($call mod_effect (st, mid, xs.head.node, pos))
             ($do ($call lower_prop (st, mid, xs.head.name, n)) 0))
        ($call force_props (st, mid, xs.tail, n, $call add (pos, 1))),
  $case xs 0
)

// §4.14 makes `$import` evaluate to the file's block, and §4.5 makes that block a
// record like any other — so a module's value has the layout its type says: its
// `$decl` members in source order (§7.2), each slot initialised from the global the
// member was lifted to, and its `$prop`s in the type (§4.10).
//
// It used to be the empty block. A projection never noticed, because `lower_proj`
// asks the module before the type and resolves `M.f` to the member's global without
// reading the value — which is still how a projection works, so naming a member costs
// what it did. But inference types the import with every member as a field, so
// anything else that received the value disagreed with it: a module passed to a
// function emitted a field read of a struct with no fields, which `cc` rejected, and
// `$new M` was refused here with "no field" for a program inference had accepted.
// Stage 0 ran both.
//
// **Memoised per module, and the first version shows why.** Building the record at
// every `$import` made the compiler emit itself in 3m50s against 26s: interning a
// record compares it structurally (`T.same` was 70% of the profile), a member's type
// that mentions `proto_ty` is enormous, and there is no pointer equality to stop a
// comparison of a type with itself. So the first build interns, and the rest reuse the
// record's type and its members' indices from `mrec`. Building it only where the value
// is *used* as one was tried too, and cost more than it saved: it needs the decision in
// `lower_name`/`lower`'s dispatch, and any edge from there put more of this file inside
// the first passes §5.5 rolls back — importing `lower` as a module went from 24s to out
// of memory.
//
// Every member is read off `done`, which `force_props` filled when the module was
// loaded — not through `lower_prop`, for the same reason. A member that is a module is
// already its record, since that member's own `$import` built it.
$decl racc $func ($decl sl IR.bslots.node, $decl fl T.fields.node, $decl pr T.props.node,
                  $decl fs IR.ints.node, $decl ok P.boolean)
  { $decl slots sl  $decl flds fl  $decl prps pr  $decl fids fs  $decl settled ok }
$decl proto_racc $call racc (IR.bslots.nil, T.fields.nil, T.props.nil, IR.ints.nil, true)

// A `$decl` member's node at the type index `ti`. A `$template` member has no runtime
// value (§4.9), so its slot holds the empty block. Found through the module's `dix`: a scan
// of `done` per member made a record quadratic in its module (3% of a warm `mplc build`).
$decl member_ir $func ($decl md proto_mod, $decl nm "", $decl ti 0) {
  $decl d $call find_mdone_m (md, nm)
  $decl ret $match d (
      $case {$prop tag "cons"}
        $if ($call eq_str (d.head.kind, "global")) ($call IR.e_global (ti, d.head.idx))
            ($call IR.e_block (ti, IR.bslots.nil)),
      $case d ($call IR.e_block (ti, IR.bslots.nil))
    )
}.ret

$decl member_ty $func ($decl md proto_mod, $decl nm "") {
  $decl d $call find_mdone_m (md, nm)
  $decl ret $match d (
      $case {$prop tag "cons"}
        $if ($call eq_str (d.head.kind, "global")) ($call T.tval (d.head.ty)) T.t_unit,
      $case d T.t_unit
    )
}.ret

// The first build: everything interned, and whether every member had settled — a
// member still holding §5.5's placeholder (a cycle, which inference reports) is not
// a layout, so that build is used once and not remembered.
// One member taken into the record, apart from `rec_build` so that the walk over a module's
// members is a tail call (§7.7): inside its block, every member of the compiler's largest
// module held a frame.
$decl rec_step $func ($decl st proto_lst, $decl md proto_mod, $decl m proto_mprop,
                      $decl a proto_racc) {
    $decl ret $if ($call eq_str (m.kind, "decl")) {
      $decl t  $call member_ty (md, m.name)
      $decl ok $call not ($call T.has_var (t, 0))
      $decl ti $if ok ($call intern (st, t)) ($call intern (st, T.t_unit))
      $decl sl $call fresh_slot (st, ti)
      // A constructor member's value is its shim (`ctor_value`), as a name's is.
      $decl mv $call lval ($call ctor_value (st, $call lres ($call member_ir (md, m.name, ti), t),
                   m.node))
      $decl ret2  $call racc ($call IR.bslots.cons ($call IR.bslot (sl, mv.ir),
                                                 $call IR.bslots.val (a.slots)),
                   $call T.fields.cons ($call T.field (m.name, t), $call T.fields.val (a.flds)),
                   $call T.props.val (a.prps),
                   $call IR.ints.cons (ti, $call IR.ints.val (a.fids)),
                   $if ok a.settled false)
    }.ret2
        // A §3.3 effect binds nothing and has run; it has no place in the value.
        ($if ($call eq_str (m.kind, "prop"))
             ($call racc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
                  $call T.props.cons ($call T.prop_entry (m.name, $call const_of (st, m.node)),
                                      $call T.props.val (a.prps)),
                  $call IR.ints.val (a.fids), a.settled))
             a)
}.ret
$decl rec_build $func ($decl st proto_lst, $decl md proto_mod, $decl xs mprops.node,
                       $decl a proto_racc) $match xs (
  $case {$prop tag "cons"}
    $call rec_build (st, md, $call mprops.val (xs.tail), $call rec_step (st, md, xs.head, a)),
  $case xs a
)

$decl ps_int $func ($decl xs IR.ints.node) $match xs ($case {$prop tag "cons"} xs.head, $case xs 0)
$decl ints_tail $func ($decl xs IR.ints.node) $match xs (
  $case {$prop tag "cons"} ($call IR.ints.val (xs.tail)),
  $case xs IR.ints.nil
)

// Every later build: the slots alone, at the indices the first one found. A constructor
// member is its shim here too: without it the first `$import` of a module held the shim and
// every later one the constructor's own function, so a module's output depended on which
// module imported another first, and a call through the record had the wrong signature
// (`ctor_rec.mpl`).
$decl rec_slots $func ($decl st proto_lst, $decl md proto_mod, $decl xs mprops.node,
                       $decl fs IR.ints.node, $decl acc IR.bslots.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.kind, "decl")) {
      $decl ti $call ps_int (fs)
      $decl sl $call fresh_slot (st, ti)
      $decl nm xs.head.name
      $decl mv $call lval ($call ctor_value (st, $call lres ($call member_ir (md, nm, ti),
                   $call member_ty (md, nm)), xs.head.node))
      $decl ret  $call rec_slots (st, md, $call mprops.val (xs.tail), $call ints_tail (fs),
                   $call IR.bslots.cons ($call IR.bslot (sl, mv.ir), acc))
    }.ret
        ($call rec_slots (st, md, $call mprops.val (xs.tail), fs, acc)),
  $case xs ($call IR.bslots.reverse (acc, IR.bslots.nil))
)

$decl mod_value $func ($decl st proto_lst, $decl mid 0) {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        $decl m  ms.head
        $decl mr $call mrec_val (m.rec)
        $decl ps $call mprops.val (m.props)
        $decl ds $call mdones.val (m.done)
        $decl ret2  $if mr.has
            ($call lres3 ($call IR.e_block (mr.id, $call rec_slots (st, m, ps, mr.fids,
                IR.bslots.nil)),
                         mr.ty, mid)) {
              // The module is entered while its props' identities are minted, so
              // every value of one module has one type — `const_of` names an
              // opaque prop by `curmod`.
              $decl msave $call enter_mod_in (st, $call mod_name (st, m.path), m.file, m.isctx,
                              m.bfile)
              $decl a     $call rec_build (st, m, ps, proto_racc)
              $decl reg   $call note_opaqs (st, mid, ps)
              $decl back  $call leave_mod (st, msave)
              // Fields in layout order; props as `lower_block` leaves them.
              $decl t  $call T.t_block ($call T.fields.rev_free ($call T.fields.val (a.flds),
                  T.fields.nil),
                                        $call T.props.val (a.prps))
              $decl id $call intern (st, t)
              $decl fs $call IR.ints.rev_free ($call IR.ints.val (a.fids), IR.ints.nil)
              $decl kept $if a.settled ($call rec_set (st, m, $call mrec (true, t, id, fs))) 0
              $decl ret3  $call lres3 ($call IR.e_block (id,
                           $call IR.bslots.rev_free ($call IR.bslots.val (a.slots),
                               IR.bslots.nil)), t, mid)
            }.ret3
      }.ret2,
      $case ms {
        $decl t    $call T.t_block (T.fields.nil, T.props.nil)
        $decl ret2 $call lres3 ($call IR.e_block ($call intern (st, t), IR.bslots.nil), t, mid)
      }.ret2
    )
}.ret

// §4.14: "A file sees the root block plus what it imports, nothing else" — so a module is
// lowered in the root environment, never in the importer's.
$fwd lc_enter
$fwd lc_leave
$fwd lc_replay
$decl load_items $func ($decl st proto_lst, $decl key "", $decl xs Pa.nodes.node,
                        $decl n Pa.proto_node) {
  $decl lc  $call P.bval (st.lcheck)
  // INCREMENTAL.md 3c: a nested load is a request of the load around it; this load's own
  // requests are logged afresh.
  $decl lq  $call rq_note (st, $call rq_ent ("L", key, "", 0, T.tys.nil))
  $decl q0  $call rqs.val (st.rqlog)
  $decl d0  $call P.ival (st.rqdep)
  $decl c0  $call strs.val (st.rqctr)
  $decl qz  $do ($set st.rqlog rqs.nil) ($do ($set st.rqdep 0) ($set st.rqctr strs.nil))
  // A load read from its record: the checking build's second lowering, or a build's hit.
  $decl hr  $if ($call P.bval (lc_rep)) ($call lc_rfind ($call lcrec_list.val (lc_rrecs), key))
                proto_lcrec
  $decl lc0 $if lc ($call lc_enter (st)) IR.ints.nil
  $decl was $call P.sval (st.loading)
  $decl ld  $set st.loading ($call mod_name (st, key))
  $decl mid $call fresh_mod_at (st, $call file_props (xs, mprops.nil), $call benv.val (st.rootenv),
                $call P.dirname (key), key)
  $decl f   $if ($call eq_str (hr.key, "")) ($call force_props (st, mid, $call mod_props (st, mid),
                n, 0)) ($call lc_replay (st, mid, hr, xs, n))
  $decl ret $call mod_value (st, mid)
  $decl bk  $set st.loading was
  $decl lc1 $if lc ($call lc_leave (st, key, mid, lc0,
                $call P.not ($call eq_str (hr.key, "")))) 0
  $decl qb  $do ($set st.rqlog q0) ($do ($set st.rqdep d0) ($set st.rqctr c0))
}.ret
// The items inference parsed (`st.srcs`), or the file read and parsed here when lowering was
// not handed them — parsing every module twice was 3.6% of an edited `mplc build`.
$decl load_module $func ($decl st proto_lst, $decl key "", $decl nm "", $decl n Pa.proto_node) {
  $decl got $call Pa.parsed_at ($call Pa.srcs.val (st.srcs), key)
  $decl ret $match got (
      $case {$prop tag "cons"} ($call load_items (st, key, $call Pa.nodes.val (got.head.exprs), n)),
      $case got {
        $decl rf   $call read_file (key)
        // On the option, not on the text. Flattening it to a string made a file that could
        // not be read and a file that is *empty* the same case, so importing an empty
        // module reported "cannot read" for a file that was read perfectly well — and §3.3
        // makes an empty file a valid empty block. Matched on `some` rather than through a
        // catch-all, since §4.7's catch-all pattern is a name and does not narrow.
        $decl ret2 $match rf (
            $case {$prop tag "some"}
              ($call load_items (st, key, $call Pa.nodes.val (($call Pa.parse (rf.v)).exprs), n)),
            $case rf
              ($call lres ($call IR.e_unit ($call err (st,
                   $call concat ("cannot read the file for $import \"",
                   $call concat (nm, $call concat ("\" (", $call concat (key, ")")))), n)), T.t_bot))
          )
      }.ret2
    )
}.ret

// §4.14: the module's "top-level effects run once, at first import, depth-first from the
// entry file in source order of `$import`s" — so evaluating an `$import` initialises the
// module, there, before it answers the record: `init:<module>`, an internal prim emit makes
// `mpl_init_<module>()`, which runs once however often it is reached. Initialising every
// module before the entry file's first item, as `mpl_init` used to, hoisted a module's
// effects and deferrals above whatever the importer wrote before its `$import`.
$decl init_first $func ($decl st proto_lst, $decl key "", $decl r proto_lres) {
  $decl uid $call intern (st, T.t_unit)
  $decl ic  $call IR.e_call (uid, $call IR.e_prim ($call intern (st,
                $call T.t_func (T.tys.nil, T.t_unit)),
                $call concat ("init:", $call mod_name (st, key))),
                IR.exprs.nil, false)
  $decl ret $call lres4 ($call IR.e_do ($call intern (st, r.ty), ic, r.ir), r.ty, r.mod, r.tmpl)
}.ret

// The importing file's directory: the module being lowered, whose path `path_of` finds by its
// short name, or the entry's, `base`. `Pa.resolve_from` resolves against it as inference does.
$decl import_from $func ($decl st proto_lst) {
  $decl fl  $call P.sval (st.curfile)
  $decl pt  $if ($call eq_str (fl, "")) "" ($call path_of ($call mods_list.val (st.mods), fl))
  $decl ret $if ($call eq_str (pt, "")) ($call P.sval (st.base)) ($call P.dirname (pt))
}.ret
$decl lower_import $func ($decl st proto_lst, $decl n proto_form) {
  $decl nm  $call str_of ($call op (n, 0))
  $decl key $call Pa.resolve_from ($call import_from (st), $call P.sval (st.base),
                $call strs.val (st.roots), nm)
  $decl hit $call find_mod_path (st.mods, key)
  $decl r   $match hit (
      // §4.14: "Loaded once. All imports of the same resolved file yield the
      // same module." A cycle finds the entry too, because it is registered
      // before its members are lowered.
      $case {$prop tag "cons"} ($call mod_value (st, hit.head.id)),
      // Two files one name would share their functions' symbols, their output and every
      // identity minted in them (`Pa.mod_name`), so the second is refused, naming both.
      $case hit {
        $decl mn    $call mod_name (st, key)
        $decl other $call path_of ($call mods_list.val (st.mods), mn)
        $decl clash $if ($call eq_str (other, ""))
                        ($if ($call eq_str (mn, $call P.sval (st.entry))) "the entry file"
                             ($if ($call eq_str (mn, req_file))
                                  "the output of code modules ask of each other" ""))
                        ($call concat ("'", $call concat (other, "'")))
        $decl msg   $call concat ("'", $call concat (key, $call concat ("' and ",
                        $call concat (clash, $call concat (" are both named '", $call concat (mn,
                        "' (BUILD.md's B1): rename one, or put it under a root of its own"))))))
        $decl ret2  $if ($call eq_str (clash, "")) ($call load_module (st, key, nm, n))
            ($call lres ($call IR.e_unit ($call err (st, msg, n)), T.t_bot))
      }.ret2
    )
  $decl ret $call init_first (st, key, r)
}.ret

// ----------------------------------------------- an overload of templates (STDLIB.md, P7)
//
// A template has no run-time value, so an `$overload` with one among its candidates is
// recorded as a template of its own — generics none, body `$over` listing each candidate's
// template id (-1 for a candidate that is not one), a keyword no source can write (§2.1) —
// and a name bound to it carries it as a name carries a template. Lowering does not choose
// a candidate: it derives types and has no bounds to check, so it follows the choice
// inference recorded for the site (`infer.mpl`'s `note_over`), a path through nested
// overloads. A `$call` that chose a function candidate records nothing and resolves as
// any overloaded call does, which skips the templates, as inference's first fit did.
$decl is_over_tmpl $func ($decl r proto_tmpl) $call is_form (r.body, "$over")

$decl over_body $func ($decl rs lres_list.node, $decl n Pa.proto_node, $decl acc Pa.nodes.node) {
  $decl sp  $call P.span_of (n)
  $decl ret $match rs (
      $case {$prop tag "cons"}
        $call over_body ($call lres_list.val (rs.tail), n,
            $call Pa.nodes.cons ($call Pa.n_int (rs.head.tmpl, sp.line, sp.col), acc)),
      $case rs ($call Pa.n_form ("$over", $call Pa.nodes.reverse (acc, Pa.nodes.nil),
                                 sp.line, sp.col)))
}.ret
$decl any_tmpl $func ($decl rs lres_list.node) $match rs (
  $case {$prop tag "cons"} $if ($call lt (-1, rs.head.tmpl)) true
                               ($call any_tmpl ($call lres_list.val (rs.tail))),
  $case rs false
)

// What inference chose at `n`, or "" — keyed as `over_key` keys it.
$decl choice_in $func ($decl xs strs.node, $decl pre "") $match xs (
  $case {$prop tag "cons"} {
    $decl k   $call len (pre)
    $decl hit $if ($call lt (k, $call len (xs.head)))
                  ($call eq_str ($call slice (xs.head, 0, k), pre)) false
    $decl ret $if hit ($call slice (xs.head, k, $call len (xs.head)))
                  ($call choice_in ($call strs.val (xs.tail), pre))
  }.ret,
  $case xs ""
)
$decl over_choice $func ($decl st proto_lst, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl key $call concat ("o:", $call concat ($call P.sval (st.isctx), $call concat ("|",
                $call concat ($call fshort (st, $call P.sval (st.curfile)), $call concat (":",
                $call concat ($call int_to_str (sp.line), $call concat (":",
                $call concat ($call int_to_str (sp.col), "="))))))))
  $decl ret $call choice_in ($call strs.val (st.ualloc), key)
}.ret

$decl slash_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 47)) i ($call slash_at (s, $call add (i, 1)))) i
$decl num_in $func ($decl s "", $decl i 0, $decl j 0, $decl acc 0)
  $if ($call lt (i, j))
      ($call num_in (s, $call add (i, 1), j,
           $call add ($call mul (acc, 10), $call sub ($call byte (s, i), 48)))) acc
$decl int_val $func ($decl n Pa.proto_node) $match n ($case {$prop tag "int"} n.value, $case n -1)

// The template a path chooses, or none: the path ran out of candidates, or names one that
// is not a template.
$decl over_resolve $func ($decl st proto_lst, $decl r proto_tmpl, $decl path "") {
  $decl j   $call slash_at (path, 0)
  $decl i   $call num_in (path, 0, j, 0)
  $decl b   r.body
  $decl ops $match b ($case {$prop tag "form"} ($call Pa.nodes.val (b.operands)), $case b Pa.nodes.nil)
  $decl id  $if ($or $call eq_str (path, "")
                     $call P.not ($call lt (i, $call Pa.nodes.length (ops, 0)))) -1
                ($call int_val ($call Pa.nodes.nth (ops, i)))
  $decl hit $if ($call lt (id, 0)) tmpls_list.nil ($call find_tmpl (st.tmpls, id))
  $decl ret $match hit (
      $case {$prop tag "cons"}
        $if ($call lt (j, $call len (path)))
            ($if ($call is_over_tmpl (hit.head))
                 ($call over_resolve (st, hit.head,
                      $call slice (path, $call add (j, 1), $call len (path))))
                 tmpls_list.nil)
            hit,
      $case hit hit
    )
}.ret

$decl lower_specialize $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                             $decl tail P.boolean) {
  $decl f  $call lval ($call lower (st, e, $call op (n, 0), false))
  // Read by `spec_args` before it lowers anything else: a builder call is a tail call.
  $decl tl $set st.sptail tail
  $decl t0 $if ($call lt (f.tmpl, 0)) tmpls_list.nil
               ($call find_tmpl (st.tmpls, f.tmpl))
  $decl ts $match t0 (
      $case {$prop tag "cons"}
        $if ($call is_over_tmpl (t0.head))
            ($call over_resolve (st, t0.head, $call over_choice (st, n))) t0,
      $case t0 t0)
  $decl ret $match ts (
      $case {$prop tag "cons"} ($call spec_with (st, e, ts.head, $call op (n, 1), n)),
      $case ts ($call lres ($call IR.e_unit ($call err (st,
          "$specialize expects a template", n)), T.t_bot))
    )
}.ret

$decl lower_match $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                         $decl tail P.boolean) {
  $decl sn    $call op (n, 0)
  $decl d0    $call dfr_list.val (st.defers)
  // DEFER.md step 5: an arm cannot name an expression scrutinee, so what it made is consumed
  // once it is evaluated.
  $decl scrut $call lval ($call consume_at (st, d0,
                  $call as_value (st, $call lower (st, e, sn, false)), true, ""))
  $decl items $call group_items ($call op (n, 1))
  $decl ret $if ($call T.same (scrut.ty, T.t_bool))
      ($call lower_bool_match (st, e, scrut, items, tail))
  // §4.7: a trait object is not inspected, so inference has already decided that the
  // first arm is the one — it matches always, and an arm before it would have been an
  // error. Its name is the object itself, so nothing is narrowed or rebound.
  ($if ($call T.is_trait ($call T.unroll (scrut.ty))) {
    $decl body $call lval ($call lower (st, e, $call op ($call Pa.nodes.nth (items, 0), 1), tail))
    $decl ret2 $call lres ($call IR.e_do ($call intern (st, body.ty), scrut.ir, body.ir), body.ty)
  }.ret2 {
        $decl a $call lower_arms (st, e, items, tail,
                    $call members_of ($call canon_ty (st, scrut.ty)),
                    $call name_of (sn), IR.ints.nil, IR.arms.nil, T.t_bot)
        $decl ret2 $call lres (
            $call IR.e_switch ($call intern (st, a.ty), scrut.ir, a.arms, a.default), a.ty)
      }.ret2)
}.ret


// ---------------------------------------------- §3.4's defaults at a short call
//
// "Defaults are evaluated at call time when the argument is omitted" — and stage 0
// evaluates them in the *callee's* lexical scope, with no parameter bound yet. Only the
// callee's definition has that scope, so a call site cannot simply lower the default
// where it stands: its names would resolve to the caller's bindings. So a short call to
// a known function `f` calls a generated wrapper instead, lowered in `f`'s recorded
// definition context (`fdef_ent`): it takes the arguments supplied, evaluates the
// omitted defaults there, and tail-calls `f` with all of them. One wrapper per function
// and argument count, built when first wanted; `f` itself is untouched, so a full call
// costs what it did.
//
// This used to be lowered as written, and `verify` refused the arity mismatch — so a
// program inference accepted and stage 0 ran could not be compiled, which is why five
// of the stage-1 test suites never built under `mplc`.
//
// A short call through a function *value* has no knowable callee and is reported. A
// call reached before its callee's definition is recorded — a `$fwd`, or a member a
// later projection lowers — reserves the wrapper's index and is built at the end of the
// file (`resolve_wraps`), as a deferred prop read is.
$decl find_fdef $func ($decl xs fdef_list.node, $decl g 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.idx, g))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (3, $call fdef_list.length (xs, 0))) 0)
             xs)
        ($call find_fdef ($call fdef_list.val (xs.tail), g)),
  $case xs fdef_list.nil
)

$decl find_wrap $func ($decl xs wrap_list.node, $decl g 0, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.fn, g) $call eq_int (xs.head.nargs, k))
        ($do ($if ($call P.bval (lc_on)) ($call lc_hit (4, $call wrap_list.length (xs, 0))) 0)
             xs.head.idx)
        ($call find_wrap ($call wrap_list.val (xs.tail), g, k)),
  $case xs -1
)

$decl note_fdef $func ($decl st proto_lst, $decl d proto_fdef) {
  $decl s   $set st.fdefs ($call fdef_list.cons (d, st.fdefs))
  $decl ret 0
}.ret

$decl ts_take $func ($decl xs T.tys.node, $decl k 0, $decl acc T.tys.node)
  $if ($call eq_int (k, 0)) ($call T.tys.reverse (acc, T.tys.nil))
      ($match xs (
        $case {$prop tag "cons"} ($call ts_take ($call T.tys.val (xs.tail), $call isub (k, 1),
                                     $call T.tys.cons (xs.head, acc))),
        $case xs ($call T.tys.reverse (acc, T.tys.nil))
      ))

// The wrapper's frame: its parameters first (§7.2), then whatever the defaults need.
$decl wrap_params $func ($decl st proto_lst, $decl ts T.tys.node, $decl i 0, $decl tys IR.ints.node,
                         $decl args IR.exprs.node) $match ts (
  $case {$prop tag "cons"} {
    $decl ti $call intern (st, $call T.tval (ts.head))
    $decl sl $call fresh_slot (st, ti)
    $decl ret  $call wrap_params (st, $call T.tys.val (ts.tail), $call add (i, 1),
                 $call IR.ints.cons (ti, tys), $call IR.exprs.cons ($call IR.e_local (ti, sl),
                     args))
  }.ret,
  $case ts ($call args_res ($call IR.exprs.reverse (args, IR.exprs.nil), T.tys.nil))
)

// The omitted defaults, in the callee's scope: a value position (§5.4) unless the
// parameter is storage, as for any argument (`lower_args`).
$decl wrap_defaults $func ($decl st proto_lst, $decl en benv.node, $decl ds Pa.nodes.node,
                           $decl ts T.tys.node, $decl acc IR.exprs.node) $match ds (
  $case {$prop tag "cons"} {
    $decl raw $call lval ($call lower (st, en, $call op (ds.head, 1), false))
    $decl v   $if ($call wants_ref ($call ps_head (ts))) raw ($call as_value (st, raw))
    $decl ret   $call wrap_defaults (st, en, $call Pa.nodes.val (ds.tail), $call ps_tail (ts),
                  $call IR.exprs.cons (v.ir, acc))
  }.ret,
  $case ds ($call IR.exprs.reverse (acc, IR.exprs.nil))
)

$decl nodes_drop $func ($decl xs Pa.nodes.node, $decl k 0)
  $if ($call eq_int (k, 0)) xs
      ($match xs ($case {$prop tag "cons"} ($call nodes_drop ($call Pa.nodes.val (xs.tail),
          $call isub (k, 1))),
                  $case xs xs))

$decl ts_drop $func ($decl xs T.tys.node, $decl k 0)
  $if ($call eq_int (k, 0)) xs ($call ts_drop ($call ps_tail (xs), $call isub (k, 1)))

// Nothing to append is the usual case (a call's omitted defaults), and costs no copy.
$decl append_exprs $func ($decl xs IR.exprs.node, $decl ys IR.exprs.node) $match ys (
  $case {$prop tag "cons"} ($call IR.exprs.reverse ($call IR.exprs.reverse (xs, IR.exprs.nil), ys)),
  $case ys xs
)

$decl ints_of_tys $func ($decl st proto_lst, $decl ts T.tys.node,
    $decl acc IR.ints.node) $match ts (
  $case {$prop tag "cons"}
    $call ints_of_tys (st, $call T.tys.val (ts.tail), $call IR.ints.cons ($call intern (st,
        $call T.tval (ts.head)), acc)),
  $case ts ($call IR.ints.reverse (acc, IR.ints.nil))
)

// Build the wrapper for `g` taking `k` arguments, at type `fty` (the callee's). It is
// named from the callee *as written* (`wm`, `wn`): through an alias that is the alias,
// so `$call f (2)` and `$call al (3)` with `$decl al f` get two wrappers of two names
// rather than one name twice.
// The names `n` reads from outside itself, by scope — unlike `free_names`, which is for a
// closure's capture list, where a name the body rebinds costs only a copied word. Here it
// costs an error: `no_caps` refused a member whose body bound a local of the same name as
// one of its block's fields (`{ $decl n … }` inside a member of a block with field `n`).
// Subtracting every name bound anywhere inside would hide a genuine read made *before* a
// rebinding — `{ $decl a n  $decl n 5 … }` reads the outer `n` — so the walk follows §4.10:
// a block's props are bound throughout it, a `$decl` from after its own initializer, and a
// `$func`'s parameters in its body, its defaults being read outside (§3.4).
$fwd free_sc

$decl free_sc_list $func ($decl xs Pa.nodes.node, $decl bound strs.node, $decl acc strs.node)
    $match xs (
  $case {$prop tag "cons"}
    $call free_sc_list ($call Pa.nodes.val (xs.tail), bound, $call free_sc (xs.head, bound, acc)),
  $case xs acc
)

$decl prop_names $func ($decl xs Pa.nodes.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call prop_names ($call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop"))
            ($call strs.cons ($call name_of ($call op (xs.head, 0)), acc)) acc),
  $case xs acc
)

// A block's items in order: an initializer is read before its own name is bound.
$decl free_sc_items $func ($decl xs Pa.nodes.node, $decl bound strs.node, $decl acc strs.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl it  xs.head
    $decl bnd $if ($call is_form (it, "decl")) true ($call is_form (it, "prop"))
    $decl a2  $if bnd ($call free_sc ($call op (it, 1), bound, acc))
                  ($if ($call is_form (it, "fwd")) acc ($call free_sc (it, bound, acc)))
    $decl nm  $call binder_of (it)
    $decl b2  $if ($call eq_str (nm, "")) bound ($call strs.cons (nm, bound))
    $decl ret $call free_sc_items ($call Pa.nodes.val (xs.tail), b2, a2)
  }.ret,
  $case xs acc
)

// A `$func`'s defaults, read outside it, and its parameter names.
$decl param_defaults $func ($decl ps Pa.nodes.node, $decl bound strs.node, $decl acc strs.node)
    $match ps (
  $case {$prop tag "cons"}
    $call param_defaults ($call Pa.nodes.val (ps.tail), bound,
        $if ($call is_form (ps.head, "decl")) ($call free_sc ($call op (ps.head, 1), bound, acc))
            acc),
  $case ps acc
)

$decl free_sc_form $func ($decl n Pa.proto_node, $decl bound strs.node, $decl acc strs.node)
  $if ($call is_form (n, "func")) {
    $decl ps   $call group_items ($call op (n, 0))
    $decl a2   $call param_defaults (ps, bound, acc)
    $decl ret2 $call free_sc ($call op (n, 1), $call param_names (ps, bound), a2)
  }.ret2
  ($match n (
      $case {$prop tag "form"}
        ($call free_sc_list ($call Pa.nodes.val (n.operands), bound,
            // §7.6: `$alloc` reads `allocator` without spelling it (`free_names`).
            $if ($call eq_str (n.keyword, "alloc"))
                ($if ($or $call mem_str (bound, "allocator") $call mem_str (acc, "allocator"))
                     acc
                     ($call strs.cons ("allocator", acc)))
                acc)),
      $case n acc
    ))

$decl free_sc $func ($decl n Pa.proto_node, $decl bound strs.node, $decl acc strs.node) $match n (
  $case {$prop tag "name"}
    $if ($or $call mem_str (bound, n.text) $call mem_str (acc, n.text))
        acc
        ($call strs.cons (n.text, acc)),
  $case {$prop tag "form"}  ($call free_sc_form (n, bound, acc)),
  $case {$prop tag "group"} ($call free_sc_list ($call Pa.nodes.val (n.items), bound, acc)),
  $case {$prop tag "block"} {
    $decl xs   $call Pa.nodes.val (n.items)
    $decl ret2 $call free_sc_items (xs, $call prop_names (xs, bound), acc)
  }.ret2,
  $case {$prop tag "proj_name"}  ($call free_sc (n.target, bound, acc)),
  $case {$prop tag "proj_index"} ($call free_sc (n.target, bound, acc)),
  $case n acc
)

$decl drop_srcs $func ($decl xs benv.node, $decl acc benv.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_srcs ($call benv.val (xs.tail),
        $if ($call lt (xs.head.tmpl, 0)) ($call benv.cons ($call bind_ent6 (xs.head.name,
                xs.head.kind, xs.head.slot, xs.head.ty, xs.head.mod, xs.head.tmpl), acc)) acc),
  $case xs ($call benv.reverse (acc, benv.nil))
)
// A `$func` value's own defaults are not among them: a default is type-only where it is
// written (§5.7), so `$prop use $func ($decl s $traitsof proto) …` over a local `proto` reads
// nothing here. A short call that would evaluate one is refused there (`build_wrap`).
$decl val_sc $func ($decl n Pa.proto_node) $if ($call is_form (n, "func"))
  ($call free_sc ($call op (n, 1), $call param_names ($call group_items ($call op (n, 0)),
      strs.nil), strs.nil))
  ($call free_sc (n, strs.nil, strs.nil))
// The frame bindings reading `fns` in `pe` would capture. `frame_caps` keeps a template's
// own slot among what its body reads, when the body names it (§4.9's self-specialisation),
// so its answer is filtered too.
$decl frame_reads $func ($decl st proto_lst, $decl pe benv.node, $decl fns strs.node)
  $call benv.reverse ($call drop_srcs ($call caps (fns, pe, benv.nil), benv.nil),
      $call drop_srcs ($call flat_caps ($call frame_caps (st, pe, fns, tviews.nil),
          benv.nil), benv.nil))
// A default that reads a frame binding — a `$func` prop's, written in a function, may name a
// local for its type (§5.7, `val_sc`) — has no frame to read it from in a wrapper, which is
// a function of its own: the omitted defaults as units, after the error at the call.
$decl dflt_reads $func ($decl ds Pa.nodes.node, $decl acc strs.node) $match ds (
  $case {$prop tag "cons"}
    $call dflt_reads ($call Pa.nodes.val (ds.tail),
        $if ($call is_form (ds.head, "decl")) ($call free_sc ($call op (ds.head, 1), strs.nil,
            acc)) acc),
  $case ds acc
)
$decl unit_args $func ($decl ds Pa.nodes.node, $decl acc IR.exprs.node) $match ds (
  $case {$prop tag "cons"}
    $call unit_args ($call Pa.nodes.val (ds.tail), $call IR.exprs.cons ($call IR.e_unit (0), acc)),
  $case ds acc
)
$decl build_wrap $func ($decl st proto_lst, $decl d proto_fdef, $decl g 0, $decl k 0,
    $decl fty T.proto_ty,
                        $decl wm "", $decl wn "", $decl n Pa.proto_node) {
  $decl msave $call enter_mod_in (st, d.mod, d.file, d.isctx, d.bfile)
  $decl outer $call slots_push (st)
  $decl org   $call rg_off (st)
  $decl ps    $call params_of (fty)
  $decl rty   $call result_of (fty)
  $decl pv    $call wrap_params (st, $call ts_take (ps, k, T.tys.nil), 0, IR.ints.nil, IR.exprs.nil)
  // SPEC §5.3a, composition: a constructor's region is passed through, after the arguments.
  $decl gc    $call find_ctor ($call ctor_list.val (st.ctors), g)
  $decl rpt   $if ($call has_rg (gc)) ($call intern (st, $call T.t_ref ("", gc.rg))) -1
  $decl rsl   $if ($call lt (-1, rpt)) ($call fresh_slot (st, rpt)) -1
  $decl rgv   $if ($call lt (-1, rpt)) ($call IR.exprs.cons ($call IR.e_local (rpt, rsl),
                  IR.exprs.nil)) IR.exprs.nil
  $decl om    $call nodes_drop ($call Pa.nodes.val (d.params), k)
  $decl fr    $call frame_reads (st, $call benv.val (d.env), $call dflt_reads (om, strs.nil))
  $decl dv    $match fr (
      $case {$prop tag "cons"} ($do ($call err (st,
          $call concat ("an omitted argument's default reads '", $call concat (
              $call Pa.ov_plain (fr.head.name),
              "', a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument")),
          n)) ($call unit_args (om, IR.exprs.nil))),
      $case fr ($call wrap_defaults (st, $call benv.val (d.env), om,
                  $call ts_drop (ps, k), IR.exprs.nil))
    )
  $decl pty0  $call ints_of_tys (st, $call ts_take (ps, k, T.tys.nil), IR.ints.nil)
  $decl pty   $if ($call lt (-1, rpt)) ($call IR.ints.reverse ($call IR.ints.cons (rpt,
                  $call IR.ints.reverse (pty0, IR.ints.nil)), IR.ints.nil)) pty0
  $decl body  $call IR.e_call ($call intern (st, rty), $call IR.e_global ($call intern (st, fty),
      g),
                  $call append_exprs ($call append_exprs (pv.irs, dv), rgv), true)
  // Exported, since a call in any module's output may want it, and placed in the
  // callee's file. Named from the callee and the argument count — `pub` puts a name
  // in the module-member space (`fn_key`'s `_m`), so ranking it off the module's
  // counter collided with a member, which `cc` rejected as conflicting types.
  $decl f     $call IR.fn_p ("defaults", pty, $call intern (st, rty), $call take_slots (st), body,
                  false, false, IR.ints.nil, $call P.sval (st.curfile), k, true,
                  $call concat ($if ($call eq_str (wm, "")) "e" wm,
                      $call concat ("_", $call concat (wn, "_dflt"))))
  $decl back  $call restore_slots (st, outer)
  $decl rgb   $set st.rgn org
  $decl mrest $call leave_mod (st, msave)
  $decl ret   f
}.ret

// The wrapper's index for `g` with `k` arguments: memoised, built now when `g`'s
// definition is known, and otherwise reserved and built at the end of the file.
$decl wrapper_for $func ($decl st proto_lst, $decl g 0, $decl k 0, $decl fty T.proto_ty,
    $decl n Pa.proto_node) {
  $decl hit $call find_wrap ($call wrap_list.val (st.wraps), g, k)
  $decl ret $if ($call not ($call lt (hit, 0))) {
    $decl ds   $if ($call rq_top (st)) ($call find_fdef ($call fdef_list.val (st.fdefs), g))
                   fdef_list.nil
    $decl rx   $match ds ($case {$prop tag "cons"} ($call rq_cross (st, ds.head.mod)),
                          $case ds ($call rq_on (st)))
    $decl rq   $if rx ($call rq_again (st, $call rq_ent ("W", "", $call int_to_str (k), g,
                   $call T.tys.cons (fty, T.tys.nil)))) 0
    $decl ret2 hit
  }.ret2 {
    $decl ds $call find_fdef ($call fdef_list.val (st.fdefs), g)
    // INCREMENTAL.md 3c: a wrapper for a callee of another file, or one not defined yet.
    $decl rx $match ds ($case {$prop tag "cons"} ($call rq_cross (st, ds.head.mod)),
                        $case ds ($call rq_on (st)))
    $decl rq $if rx ($do ($call rq_note (st, $call rq_ent ("W", "", $call int_to_str (k), g,
                 $call T.tys.cons (fty, T.tys.nil)))) ($call rq_in (st))) 0
    $decl w  $match ds (
        $case {$prop tag "cons"} ($call add_lifted (st, $call build_wrap (st, ds.head, g, k, fty,
                                     ds.head.mod, ds.head.name, n))),
        $case ds {
          $decl rw $call reserve_lifted (st)
          $decl pq $set st.wpends ($call wrap_list.cons ($call wrap_ent (g, k, rw, fty, n),
              st.wpends))
          $decl ret3  rw
        }.ret3
      )
    $decl m    $set st.wraps ($call wrap_list.cons ($call wrap_ent (g, k, w, fty, n), st.wraps))
    $decl rqo  $if rx ($call rq_out (st)) 0
    $decl ret2 w
  }.ret2
}.ret

// The callee of a `$call` with `k` arguments: itself, or the wrapper that supplies the
// rest. Only a direct call to a settled function type qualifies — a placeholder means a
// first pass that §5.5 will redo.
$decl short_callee $func ($decl st proto_lst, $decl f proto_lres, $decl k 0,
    $decl n Pa.proto_node) {
  $decl np $call T.tys.length ($call params_of (f.ty), 0)
  $decl ok $if ($call lt (k, np)) ($call not ($call T.has_var (f.ty, 0))) false
  // Bound first: §4.7 narrows a scrutinee by its name.
  $decl fi  f.ir
  $decl ret $if ok
      ($match fi (
          $case {$prop tag "global"} {
            $decl w  $call wrapper_for (st, fi.fn, k, f.ty, n)
            $decl wt $call T.t_func ($call ts_take ($call params_of (f.ty), k, T.tys.nil),
                $call result_of (f.ty))
            $decl ret2  $call IR.e_global ($call intern (st, wt), w)
          }.ret2,
          // A function *value* — a parameter, a field, a closure — has no definition
          // to take defaults from. Lowered as written this was a call with an argument
          // missing: wrong answers, not a refusal.
          $case fi ($call IR.e_unit ($call err (st,
              "an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument", n)))
        ))
      f.ir
}.ret

// A call: the callee is lowered already, because §8's FFI intrinsics are told apart
// by it before their arguments are lowered (`lower_ffi`).
// A callee lowered as `$do (a, f)` — a prop off an expression (`keep_target`), or a
// `$specialize` whose argument is kept for its effect (`spec_eff`) — is called as
// `$do (a, f (args))`: the same order (§7.1 evaluates the callee first), and `f` stays a
// direct callee rather than a function value to call through.
$decl call_through $func ($decl st proto_lst, $decl ty 0, $decl cf IR.proto_expr,
                          $decl args IR.exprs.node, $decl tail P.boolean) $match cf (
  $case {$prop tag "do"}
    $call IR.e_do (ty, $call IR.eval (cf.first),
        $call call_through (st, ty, $call IR.eval (cf.then), args, tail)),
  $case cf ($call IR.e_call (ty, cf, args, tail))
)

$decl lower_call $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                        $decl tail P.boolean, $decl f0 proto_lres) {
  $decl d0   $call dfr_list.val (st.defers)
  $decl ov   $call is_over_l (f0.ty)
  $decl xs   $call group_items ($call op (n, 1))
  $decl rs   $if ov ($call lower_raws (st, e, xs, lres_list.nil)) lres_list.nil
  $decl f    $if ov ($call resolve_call (st, f0, $call over_cands (f0.ty), rs, 0)) f0
  $decl ps   $call params_of (f.ty)
  $decl as   $if ov ($call finish_raws (st, rs, xs, ps, IR.exprs.nil, T.tys.nil))
                    ($call lower_args (st, e, xs, ps))
  $decl ty   $call result_of (f.ty)
  $decl fck  $call check_freed (st, e, f.ty, xs, 0)
  $decl na   $call IR.exprs.length (as.irs, 0)
  // The arguments' types are read nowhere here, and both producers build them fresh
  // (`lower_args`, `finish_raws`), so they are given back: a cell per argument per call.
  $decl gat  $call T.tys.free (as.tys)
  // A short call to a local function lowers the omitted defaults here, in the callee's
  // scope as this frame sees it (`ldef_ent`, `src_env`), and passes every argument.
  $decl np   $call T.tys.length (ps, 0)
  $decl dh   $if ($and $call lt (na, np) $call lt (f.tmpl, -1))
                 ($call find_ldef ($call ldef_list.val (st.ldefs), f.tmpl)) ldef_list.nil
  $decl dv   $match dh (
      $case {$prop tag "cons"}
        ($call wrap_defaults (st, $call src_env (st, f.tmpl),
            $call nodes_drop ($call Pa.nodes.val (dh.head.params), na), $call ts_drop (ps, na),
            IR.exprs.nil)),
      $case dh IR.exprs.nil)
  $decl loc  $match dh ($case {$prop tag "cons"} true, $case dh false)
  // §5.3a: a call to a constructor answers its block (`ctor_body`), and is the `$new` the
  // caller would have written (`ctor_site`) — or, as a constructor's whole body, the block
  // it forwards (`ctorfwd`).
  // A call through a constructor's value has no record to read: it is dynamic, and what it
  // answers is read off the type (`ctor_of_ty`) — `{b, d}`, at the callee's own signature.
  $decl cr0  $call ctor_of (st, f)
  $decl fi   f.ir
  $decl isg  $match fi ($case {$prop tag "global"} true, $case fi false)
  $decl isv  $if ($call eq_int (cr0.key, -1)) ($if isg false ($call ctor_ty (f.ty))) false
  $decl cr   $call ctor_val ($if isv ($call ctor_of_ty (f.ty)) cr0)
  $decl isc  $call not ($call eq_int (cr.key, -1))
  $decl miss $if isc 0 ($if ($call ctor_ty (f.ty)) ($call err (st,
      "this calls a constructing function (§5.3a) lowered after the call, which cannot know how to build it; define it above its callers", n)) 0)
  $decl cres $if cr.dyn ($call dyn_ty (cr)) cr.res
  $decl vft  $if isc ($call T.t_func (ps, cres)) f.ty
  $decl f2   $if isv ($call lval ($call at_dyn (st, f, vft))) ($if isc ($match fi (
                 $case {$prop tag "global"} ($call lres4 ($call IR.e_global ($call intern (st, vft),
                     $if ($call lt (-1, cr.fn)) cr.fn fi.fn), vft, f.mod, f.tmpl)),
                 $case fi ($call lres4 (fi, vft, f.mod, f.tmpl)))) f)
  $decl cty  $if isc cres ty
  $decl fwd  $if ($and isc tail)
                 ($call mem_str ($call strs.val (st.ctorfwd), $call site_key (st, n)))
                 false
  $decl cf   $if loc f2.ir ($call short_callee (st, f2, na, n))
  // SPEC §5.3a, composition: a constructor with storage of its own is handed the region it
  // builds it in, last (`ctor_rg_arg`).
  $decl rga  $if ($and isc $call has_rg (cr))
                 ($call IR.exprs.cons ($call ctor_rg_arg (st, n, cr, fwd), IR.exprs.nil))
                 IR.exprs.nil
  // DEFER.md step 5: storage its arguments made and its value does not hold is released
  // once it returns (`consume_at`), so a call that has any cannot be a tail call. §5.3a
  // leaves one such: a root intrinsic's, which A4 exempts.
  $decl held $call lt ($call dfr_list.length (d0, 0),
                 $call dfr_list.length ($call dfr_list.val (st.defers), 0))
  // Through a value — a block's local constructor is a closure — the C signature is the
  // callee's type's, so that type takes the region too.
  $decl cfr  $if ($or $call IR.exprs.is_nil (rga) isg) cf
                 ($call lres_ir ($call at_dyn (st, $call lres (cf, vft), $call T.t_func (
                     $call T.tys.reverse ($call T.tys.cons ($call T.t_ref ("", cr.rg),
                         $call T.tys.reverse (ps, T.tys.nil)), T.tys.nil), cres))))
  $decl cl   $call call_through (st, $call intern (st, cty), cfr,
                 $call append_exprs ($call append_exprs (as.irs, dv), rga),
                 $if isc fwd ($if held false tail))
  $decl sp   $call P.span_of (n)
  $decl r0   $if fwd ($do ($set st.ctorhit cr) ($call lres (cl, cty)))
                 ($if isc ($call lval ($if cr.dyn ($call ctor_dyn_site (st, n, cr, cl))
                                           ($call ctor_site (st, n, cr, cl))))
                      ($call lres (cl, ty)))
  $decl rgr  $set st.rgas -1
  $decl rgc  $set st.rgcr -1
  $decl ret  $call lval ($call consume_at (st, d0, r0, false, $call keep_key (sp.line, sp.col)))
}.ret

// §8's `box_ptr` and `unbox`, and its arrays, bound at marker types (`T.ffi_box`)
// because the root block cannot say "for any T". Inference typed the call; here the
// intrinsic is given the monomorphic signature this call needs — `(&T) -> Int` with the
// storage passed as itself, `(Int, T) -> &^T`, `(Int, T) -> [T]`, `([T], Int) -> &mut T`,
// `([T]) -> Int`, `(T) -> Int` (`size_of`) or `(Int, Int, T) -> [T]` (`array_view`) — so the
// backend sees an ordinary prim call. The intrinsic is known by
// its marker type alone, as inference knows it: through an alias — `$decl unbox
// $primitives.unbox`, a global — the callee is a read of the alias, which the new prim node
// stands in for, so only a callee with no effect of its own (`ir_pure`) is answered.
$decl ffi_l $func ($decl f proto_lres) {
  $decl t   f.ty
  $decl ret $if ($call ir_pure (f.ir))
      ($if ($call T.same (t, T.ffi_box)) "box_ptr"
      ($if ($call T.same (t, T.ffi_unbox)) "unbox"
      ($if ($call T.same (t, T.ffi_array)) "array"
      ($if ($call T.same (t, T.ffi_at)) "at"
      ($if ($call T.same (t, T.ffi_alen)) "alen"
      ($if ($call T.same (t, T.ffi_aptr)) "array_ptr"
      ($if ($call T.same (t, T.ffi_size)) "size_of"
      ($if ($call T.same (t, T.ffi_aview)) "array_view" "")))))))) ""
}.ret

// What `at` answers through it: `&const T` through a `const [T]` (§8), as inference has it.
$decl arr_qual $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "array"} $if ($call eq_str (t.qual, "const")) "const" "mut",
                      $case t "mut")
}.ret

// An array's element type, read the way inference's `arr_elem` reads it.
$decl elem_of $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "array"} ($call T.tval (t.elem)), $case t T.t_bot)
}.ret

// `lower_args`, but the argument at `k` is §8's example, a type-only position (§5.7): its type
// is read, as a value, and nothing is evaluated — a unit node at that type stands in its
// place, which emit zeroes and never reads. Evaluated, a template's generic used as an
// example (`std/vec`'s `size_of (T)`) re-lowered its argument's source in every member, so the
// argument's effects ran at each use and an entry-file function it called was named from the
// template's output, where nothing declares it.
$fwd lower_args_ex
$decl ex_arg $func ($decl st proto_lst, $decl e benv.node, $decl h Pa.proto_node,
                    $decl tl Pa.nodes.node, $decl ps T.tys.node, $decl k 0) {
  $decl tv  $call example_ty (st, e, h)
  $decl ty  $call deref_ty (tv.ty)
  $decl rs  $call args_val ($call lower_args_ex (st, e, tl, $call ps_tail (ps), $call sub (k, 1)))
  $decl ret $call args_res ($call IR.exprs.cons ($call IR.e_unit ($call intern (st, ty)), rs.irs),
                $call T.tys.cons (ty, rs.tys))
}.ret
$decl norm_arg $func ($decl st proto_lst, $decl e benv.node, $decl h Pa.proto_node,
                      $decl tl Pa.nodes.node, $decl ps T.tys.node, $decl k 0) {
  $decl r   $call finish_arg (st, $call lower (st, e, h, false), h, $call ps_head (ps))
  $decl rs  $call args_val ($call lower_args_ex (st, e, tl, $call ps_tail (ps), $call sub (k, 1)))
  $decl ret $call args_res ($call IR.exprs.cons (r.ir, rs.irs), $call T.tys.cons (r.ty, rs.tys))
}.ret
$decl lower_args_ex $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
                           $decl ps T.tys.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (k, 0)) ($call ex_arg (st, e, xs.head, xs.tail, ps, k))
        ($call norm_arg (st, e, xs.head, xs.tail, ps, k)),
  $case xs args_none
)
// Which argument of an FFI intrinsic is its example, or -1.
$decl ex_at $func ($decl w "")
  $if ($call eq_str (w, "size_of")) 0 ($if ($call eq_str (w, "unbox")) 1
      ($if ($call eq_str (w, "array_view")) 2 -1))

$decl lower_ffi $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                       $decl tail P.boolean, $decl w "") {
  $decl xs  $call group_items ($call op (n, 1))
  $decl box $call eq_str (w, "box_ptr")
  // A parameter typed as storage is what keeps `lower_args` from reading through.
  $decl ps  $if box ($call T.tys.cons ($call T.t_ref ("", T.t_int), T.tys.nil)) T.tys.nil
  $decl as  $if ($call lt (-1, $call ex_at (w)))
                ($call lower_args_ex (st, e, xs, ps, $call ex_at (w)))
                ($call lower_args (st, e, xs, ps))
  $decl a0  $call ps_head (as.tys)
  $decl a1  $call ps_head ($call ps_tail (as.tys))
  $decl ty  $if box T.t_int
            ($if ($call eq_str (w, "array")) ($call T.t_array (a1))
            ($if ($call eq_str (w, "array_view"))
                 ($call T.t_array ($call ps_head ($call ps_tail ($call ps_tail (as.tys)))))
            ($if ($call eq_str (w, "at")) ($call T.t_ref ($call arr_qual (a0), $call elem_of (a0)))
            ($if ($call eq_str (w, "unbox")) ($call T.t_ref_k ("mut", a1, T.k_alloc))
                 T.t_int))))
  $decl ft  $call T.t_func (as.tys, ty)
  $decl cf  $call IR.e_prim ($call intern (st, ft), w)
  $decl ret $call lres ($call IR.e_call ($call intern (st, ty), cf, as.irs, tail), ty)
}.ret

// §4.9's application, lowering's half of `infer.mpl`'s `infer_apply`. The arguments are
// lowered once, as they stand, exactly as an overloaded call's are; each generic is read
// off their types where `Pa.app_sources` says; and the template is specialised through
// the explicit path with each generic bound to a `tyhole` — a node standing for an
// interned type, which is all an inferred generic is. So an application and an explicit
// `$specialize` at the same types share a memo entry, and so their lifted functions.
// A `$func` literal lifted: its body lowered in its own frame, with the enclosing slot space
// put aside. `self` is the name a block's `$decl` gives it when the body names it (P10):
// then the body is lowered twice, as a prop that names itself is — the first pass only to
// learn the result type the self-reference has, rolled back, and the second against it —
// with `self` resolving to the closure over this very function (`self_closure`). The
// self-reference is cleared for any literal nested in the body, whose captures differ.
$decl lam_res $func ($decl i 0, $decl t T.proto_ty) { $decl idx i  $decl ty t }

$decl lower_lam_pass $func ($decl st proto_lst, $decl ce benv.node, $decl n Pa.proto_node,
                            $decl ets IR.ints.node, $decl self "", $decl sty T.proto_ty,
                            $decl lid -1) {
  $decl outer $call slots_push (st)
  $decl idx   $call reserve_lifted (st)
  $decl s0    $set st.scname self
  $decl s4    $set st.sclid lid
  $decl s1    $set st.scidx idx
  $decl s2    $set st.scty sty
  $decl s3    $set st.scets ets
  $decl ld0   $set st.lamdepth ($call add ($call P.ival (st.lamdepth), 1))
  $decl lf    $call lower_func (st, ce, "lambda", n, T.t_bot, ets)
  $decl ld1   $set st.lamdepth ($call isub ($call P.ival (st.lamdepth), 1))
  $decl back  $call restore_slots (st, outer)
  $decl put   $call put_lifted (st, idx, lf)
  $decl ret   $call lam_res (idx, $call fn_ty_c (st, lf))
}.ret

$decl lower_lambda $func ($decl st proto_lst, $decl ce benv.node, $decl n Pa.proto_node,
                          $decl ets IR.ints.node, $decl self "", $decl lid -1) {
  $decl o_n $call P.sval (st.scname)
  $decl o_l $call P.ival (st.sclid)
  $decl o_i $call P.ival (st.scidx)
  $decl o_t $call T.tval (st.scty)
  $decl o_e $call IR.ints.val (st.scets)
  $decl ret $if ($call eq_str (self, "")) ($call lower_lam_pass (st, ce, n, ets, "", T.t_bot)) {
    $decl sn   $call take_snap (st)
    $decl p1   $call lower_lam_pass (st, ce, n, ets, self, T.t_bot, lid)
    $decl rb   $call put_snap (st, sn)
    $decl ret2 $call lower_lam_pass (st, ce, n, ets, self, p1.ty, lid)
  }.ret2
  // A block's constructor, by the id its binding carries (`ctor_of`).
  $decl cg  $call ctor_reg (st, lid)
  $decl r0  $set st.scname o_n
  $decl r1  $set st.scidx o_i
  $decl r2  $set st.scty o_t
  $decl r3  $set st.scets o_e
  $decl r4  $set st.sclid o_l
}.ret

$decl int_node $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "int"} n.value,
  $case n -1
)

$decl tyhole $func ($decl st proto_lst, $decl t T.proto_ty, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call Pa.n_form ("tyhole", $call Pa.nodes.cons ($call Pa.n_int ($call intern (st, t),
                sp.line, sp.col), Pa.nodes.nil), sp.line, sp.col)
}.ret

$decl app_lty $func ($decl s Pa.proto_app_src, $decl rs lres_list.node) {
  $decl at  $if ($and $call lt (-1, s.arg) $call lt (s.arg, $call lres_list.length (rs, 0)))
                ($call lres_list.nth (rs, s.arg)).ty
                T.t_bot
  $decl ft  $call T.unroll ($call deref_ty (at))
  // `kind` 3 reads a field of the argument's union members, as inference does; inference
  // has already reported a call where it is missing or ambiguous.
  $decl mf  $if ($call eq_int (s.kind, 3)) ($call T.member_field ($call deref_ty (at), s.fld))
                T.proto_mfield
  $decl ret $if ($call eq_int (s.kind, 0)) at
      ($if ($call eq_int (s.kind, 3)) ($if ($call eq_int (mf.n, 1)) mf.ty T.t_bot)
      ($match ft (
        $case {$prop tag "func"}
          $if ($call eq_int (s.kind, 2)) ($call T.tval (ft.result))
              ($if ($call lt (s.pos, $call T.tys.length ($call T.tys.val (ft.params), 0)))
                   ($call T.tys.nth ($call T.tys.val (ft.params), s.pos)) T.t_bot),
        $case ft T.t_bot)))
}.ret

$decl app_holes $func ($decl st proto_lst, $decl ss Pa.app_srcs.node, $decl rs lres_list.node,
                       $decl n Pa.proto_node, $decl acc Pa.nodes.node) $match ss (
  $case {$prop tag "cons"}
    $call app_holes (st, $call Pa.app_srcs.val (ss.tail), rs, n,
        $call Pa.nodes.cons ($call tyhole (st, $call app_lty (ss.head, rs), n), acc)),
  $case ss ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
)

$decl lower_apply $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                         $decl tail P.boolean, $decl r proto_tmpl) {
  $decl d0   $call dfr_list.val (st.defers)
  $decl xs   $call group_items ($call op (n, 1))
  $decl rs   $call lower_raws (st, e, xs, lres_list.nil)
  $decl hs   $call app_holes (st, $call Pa.app_sources (r.body, r.generics, Pa.app_srcs.nil),
                 rs, n, Pa.nodes.nil)
  $decl f    $call as_value (st, $call spec_args (st, e, r, hs, n))
  $decl ps   $call params_of (f.ty)
  $decl as   $call finish_raws (st, rs, xs, ps, IR.exprs.nil, T.tys.nil)
  $decl ty   $call result_of (f.ty)
  $decl fck  $call check_freed (st, e, f.ty, xs, 0)
  $decl cf   $call short_callee (st, f, $call IR.exprs.length (as.irs, 0), n)
  $decl held $call lt ($call dfr_list.length (d0, 0),
                 $call dfr_list.length ($call dfr_list.val (st.defers), 0))
  $decl ret  $call lval ($call consume_at (st, d0,
                 $call lres ($call IR.e_call ($call intern (st, ty), cf, as.irs,
                     $if held false tail), ty), false, ""))
}.ret

// §4.12a, lowering's half of `infer.mpl`'s `infer_override`. The value case is `$impl`'s
// shape with the props replaced rather than added: the base's value, the result's type, and
// the override's module, so a projection onto a replaced prop is answered from the override
// and one onto any other from the type, whose identities name the base's sources
// (`lower_proj`). The template case builds the same spliced template inference did — the
// same body, with the override's names renamed and bound to what they are here — under
// inference's identity for it, which every key in its specialisations is minted from.
$decl lov_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} ($call Pa.nodes.val (n.items)),
  $case n Pa.nodes.nil
)
$decl hide_binds $func ($decl e benv.node, $decl ns Pa.pstrs.node, $decl acc benv.node,
                        $decl d 1) $match ns (
  $case {$prop tag "cons"} {
    $decl f   $call lookup (e, ns.head)
    $decl b   f.bnd
    $decl ret $call hide_binds (e, $call Pa.pstrs.val (ns.tail),
                  $if f.hit ($call benv.cons ($call bind_ent6 ($call Pa.ov_hidden_at (ns.head, d),
                                b.kind, b.slot, b.ty, b.mod, b.tmpl), acc)) acc, d)
  }.ret,
  $case ns acc
)
// The spliced template of `n` over base `r`, written in module `md`, file `fl`, context `ic`
// (a record read back registers it again, `lc_iline`).
$decl ov_tmpl $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                     $decl r proto_tmpl, $decl md "", $decl fl "", $decl ic "") {
  $decl ois $call lov_items ($call op (n, 1))
  $decl bis $call lov_items (r.body)
  $decl d   $call add (1, $call Pa.ov_levels (r.bfile))
  $decl ns  $call Pa.ov_names (bis, ois)
  $decl sp  $call P.span_of (n)
  $decl ret $call fresh_tmpl_b (st, r.generics, $call Pa.ov_body (r.body, ois, ns, d),
                $call hide_binds (e, ns, $call benv.val (r.env), d),
                $call concat (md, $call concat ("_o", $call concat ($call int_to_str (sp.line),
                $call concat ("_", $call int_to_str (sp.col))))), fl, ic, n,
                $call Pa.ov_chain (r.file, r.bfile))
}.ret
$decl lower_override $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form) {
  $decl bx  $call as_value (st, $call lower (st, e, $call op (n, 0), false))
  $decl ts  $if ($call lt (bx.tmpl, 0)) tmpls_list.nil ($call find_tmpl (st.tmpls, bx.tmpl))
  $decl ret $match ts (
      $case {$prop tag "cons"} {
        $decl tid  $call ov_tmpl (st, e, n, ts.head, $call P.sval (st.curmod),
                       $call P.sval (st.curfile), $call P.sval (st.isctx))
        $decl ret2 $call lres4 ($call IR.e_unit ($call intern (st, T.t_unit)), T.t_unit, -1, tid)
      }.ret2,
      $case ts {
        $decl ov   $call op (n, 1)
        $decl sp   $call P.span_of (ov)
        $decl sb   $do ($set st.rbase bx.ty) ($do ($set st.rbline sp.line)
                       ($do ($set st.rbcol sp.col) ($set st.rbov true)))
        $decl ovr  $call lval ($call lower (st, e, ov, false))
        $decl rt   $call T.override_ty (bx.ty, $call own_props (ovr.ty))
        $decl ir   $if ($call T.same (rt, bx.ty)) bx.ir
                       ($call IR.e_copy ($call intern (st, rt), bx.ir))
        $decl ret2 $call lres3 (ir, rt, ovr.mod)
      }.ret2
    )
}.ret

// A projection by name. A block literal projected on the spot is discarded there: a scope
// (§4.15a). DEFER.md step 5: a projection consumes what its value does not hold (`consume_at`).
// §8's `$primitives.name`: the intrinsic of that name, which the root binds as `$p:<name>`
// (inference's `prim_key`), a name no source can write, so nothing but the keyword reaches it.
// The node is the one a root name lowered to before TEXT.md's step 6, so the C is the same.
// Inference has refused a name that is not a member.
$decl lower_primitive $func ($decl st proto_lst, $decl n proto_projn) {
  $decl f   $call lookup ($call benv.val (st.rootenv), $call concat ("$p:", n.field))
  // The byte type and `view` are `$primitives`' own, with no root binding (`T.prim_extra`).
  $decl x   $call T.prim_extra (n.field)
  $decl ret $if ($or f.hit x.ok) {
      $decl bt   $if f.hit ($call T.tval (f.bnd.ty)) x.ty
      $decl id   $call intern (st, bt)
      $decl ret2 $call lres ($call IR.e_prim ($if ($call is_over_l (bt))
                     ($call intern_cands (st, $call over_cands (bt), id))
                     ($do ($call seal_fn (st, bt)) id), n.field), bt)
    }.ret2
    ($call lres ($call IR.e_unit ($call err (st, $call concat ("'", $call concat (n.field,
        "' is not one of $primitives' members")), n)), T.t_bot))
}.ret
$decl is_primitives $func ($decl x Pa.proto_node) $match x (
  $case {$prop tag "form"} $call eq_str (x.keyword, "primitives"),
  $case x false
)

$fwd lower_projn_rest
$decl lower_projn $func ($decl st proto_lst, $decl e benv.node, $decl n proto_projn)
  $if ($call is_primitives (n.target)) ($call lower_primitive (st, n))
      ($call lower_projn_rest (st, e, n))
$decl lower_projn_rest $func ($decl st proto_lst, $decl e benv.node, $decl n proto_projn) {
  $decl d0   $call dfr_list.val (st.defers)
  $decl sc   $set st.nextscope $call is_block_ast (n.target)
  $decl pv   $call lower_proj (st, e, n)
  // A function read off a target may be a member holding it as its receiver (§4.10), which
  // its type does not say; the call it is made for releases the target once it returns.
  $decl ret  $call lval ($if ($call is_func_ty (pv.ty)) pv
                 ($call consume_at (st, d0, pv, false, "")))
}.ret

// A call's callee. A constructor named here is called (§5.3a), so it stays the constructor —
// `lower_call` reads its record — where named anywhere else it is its shim (`ctor_value`).
// Only the callee node itself: an `$if` choosing a constructor is a value, and its arms are
// lowered by `lower`.
$decl lower_callee $func ($decl st proto_lst, $decl e benv.node, $decl c Pa.proto_node) $match c (
  $case {$prop tag "name"}      ($call lower_name (st, e, c)),
  $case {$prop tag "proj_name"} ($call lower_projn (st, e, c)),
  $case c ($call lower (st, e, c, false))
)

$decl lower_form $func ($decl st proto_lst, $decl e benv.node, $decl n proto_form,
                        $decl tail P.boolean) {
  $decl k n.keyword
  $decl ret
    // §4.2: the only way storage exists. The operand is a value (§5.4).
    $if ($call eq_str (k, "new")) {
      $decl nk   $call newlit_key ($call op (n, 0))
      $decl kp   $set st.keepat nk
      $decl v    $call as_value (st, $call lower (st, e, $call op (n, 0), false))
      $decl rt   $call T.t_ref ("", v.ty)
      // SPEC §5.3a, composition: in a constructor's own call, in place in its caller's region.
      $decl nw   $call rg_place (st, rt, v.ty, v.ir)
      // Its address, for the item to compare what it binds against (`own_inits`).
      $decl ret2 $if ($call eq_str (nk, "")) ($call lres (nw, rt)) {
        $decl rid  $call intern (st, rt)
        $decl pp   $call fresh_slot (st, rid)
        $decl np   $set st.newptrs ($call strs.cons ($call concat (nk, $call concat ("|",
                       $call concat ($call int_to_str (pp), $call concat ("|",
                       $call int_to_str (rid))))), $call strs.val (st.newptrs)))
        $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("p", rt), T.fields.nil),
                       T.props.nil)
        $decl ob   $call IR.e_block ($call intern (st, oty),
                       $call IR.bslots.cons ($call IR.bslot (pp, nw), IR.bslots.nil))
        $decl ret3 $call lres ($call IR.e_field (rid, ob, 0), rt)
      }.ret3
    }.ret2
    // §4.2a. The same node as `$new`: the storage *kind* (§3.5) is already on
    // the node's type, so the tree needs no second field to carry it, and
    // the backend reads it off the type when it has two ways to allocate.
    ($if ($call eq_str (k, "free")) ($call lower_free (st, e, n, tail))
    ($if ($call eq_str (k, "alloc")) {
      // DEFER.md step 4: a literal's deferrals are kept for `defer_at` (`alloc_fin`).
      $decl dfa  $call dfr_list.val (st.defers)
      $decl kpa  $set st.keepat ($call newlit_key ($call op (n, 0)))
      // §7.6: from the root allocator, the runtime's own; from any other, its `alloc` member
      // asked for the storage's size, through §8's `alloc_in`, which the backend emits.
      $decl sp0  $call P.span_of (n)
      $decl key  $call concat ($call fshort (st, $call P.sval (st.curfile)), $call concat (":",
                     $call concat ($call int_to_str (sp0.line), $call concat (":",
                     $call int_to_str (sp0.col)))))
      $decl user $call mem_strs ($call strs.val (st.ualloc), key)
      // SPEC §5.3a: of a constructing call, the call itself allocates the block (`ctalloc`,
      // `ctor_site`) — so the allocator's member is lowered first, for the call to use — and
      // the `$alloc` answers what it answers: `&^T`, or `<&^T, none>` for one that can fail.
      $decl op0  $call op (n, 0)
      $decl isc  $call is_form (op0, "call")
      $decl ca0  $if ($and isc user) {
          $decl m    $call as_value (st, $call lower (st, e, $call alloc_member (n), false))
          $decl ret3 $call cta_ent ($call cta_key (op0), 1, e,
                         $call IR.exprs.cons (m.ir, IR.exprs.nil), m.ty, n, 0)
        }.ret3 ($if isc ($call cta_ent ($call cta_key (op0), 0, e, IR.exprs.nil, T.t_bot, n, 0))
                    proto_cta)
      $decl sv   $call cta_val (st.ctalloc)
      $decl s1   $set st.ctalloc ca0
      $decl v0   $call lower (st, e, op0, false)
      $decl got  $call cta_val (st.ctalloc)
      $decl s2   $set st.ctalloc sv
      $decl ret2 $if ($call eq_int (got.done, 1)) {
        $decl v    $call lval (v0)
        $decl ret3 $call lres ($call alloc_fin (st, e, n, dfa, v.ir, v.ty), v.ty)
      }.ret3 {
        $decl v    $call as_value (st, v0)
        $decl rt   $call T.t_ref_k ("", v.ty, T.k_alloc)
        $decl ret3 $if user {
          $decl m    $if isc ($call cta_m (ca0))
                         ($call as_value (st, $call lower (st, e, $call alloc_member (n), false)))
          $decl ft   $call T.t_func ($call T.tys.cons (m.ty, $call T.tys.cons (v.ty, T.tys.nil)),
                         rt)
          $decl ai   $call IR.e_call ($call intern (st, rt),
                         $call IR.e_prim ($call intern (st, ft), "alloc_in"),
                         $call IR.exprs.cons (m.ir, $call IR.exprs.cons (v.ir, IR.exprs.nil)),
                         tail)
          $decl ret4 $call lres ($call alloc_fin (st, e, n, dfa, ai, rt), rt)
        }.ret4 ($call lres ($call alloc_fin (st, e, n, dfa,
                    $call IR.e_new ($call intern (st, rt), v.ir), rt),
                    rt))
      }.ret3
    }.ret2
    // §4.3: a view, not a value — no node, only a different type.
    // The node is the operand's own, so it stands where the view does: in tail position when
    // the view is (a call there, `alloc_in`'s included, is a tail call).
    ($if ($or $call eq_str (k, "mut") $call eq_str (k, "const")) {
      $decl v  $call lval ($call lower (st, e, $call op (n, 0), tail))
      // §5.3: a view preserves the kind. §8: `$const` of an array is `const [T]`, laid out
      // as `[T]`, so the node is the array's own.
      $decl au   $call T.unroll (v.ty)
      $decl rt   $match au (
          $case {$prop tag "array"} $call T.t_array_q ($call T.tval (au.elem), "const"),
          $case au ($call T.t_ref_k (k, $call deref_ty (v.ty), $call ref_kind (v.ty))))
      $decl ret2 $call lres (v.ir, rt)
    }.ret2
    // §4.4: writes *through* storage; the type is the written value's.
    ($if ($call eq_str (k, "set")) {
      $decl dst  $call lval ($call lower (st, e, $call op (n, 0), false))
      $decl raw  $call lval ($call lower (st, e, $call op (n, 1), false))
      // §6: storage of trait type holds trait objects, so a conforming value is coerced.
      $decl pt   $call deref_ty (dst.ty)
      $decl v    $if ($call to_trait (pt, raw.ty))
                     ($call lval ($call tobj_of (st, raw, $call op (n, 1), pt, n)))
                     ($call as_value (st, raw))
      $decl ret2 $call lres ($call IR.e_set ($call intern (st, v.ty), dst.ir, v.ir), v.ty)
    }.ret2
    // §4.8b, and the whole reason it exists: the second operand stays in tail
    // position, so a loop written with `$do` keeps §7.7.
    // DEFER.md step 5: the first operand's value goes nowhere, so what it made is consumed
    // before the second runs — which is what keeps a release ahead of a tail call there.
    ($if ($call eq_str (k, "do")) {
      $decl d0   $call dfr_list.val (st.defers)
      $decl a    $call lval ($call consume_at (st, d0,
                     $call lval ($call lower (st, e, $call op (n, 0), false)), true, ""))
      $decl b    $call lval ($call lower (st, e, $call op (n, 1), tail))
      $decl ret2 $call lres ($call IR.e_do ($call intern (st, b.ty), a.ir, b.ir), b.ty)
    }.ret2
    ($if ($call eq_str (k, "if")) {
      $decl d0   $call dfr_list.val (st.defers)
      $decl c    $call lval ($call consume_at (st, d0,
                     $call as_value (st, $call lower (st, e, $call op (n, 0), false)), true, ""))
      $decl ad   $set st.armdepth ($call add ($call P.ival (st.armdepth), 1))
      $decl a    $call lval ($call lower (st, e, $call op (n, 1), tail))
      $decl b    $call lval ($call lower (st, e, $call op (n, 2), tail))
      $decl ad2  $set st.armdepth ($call sub ($call P.ival (st.armdepth), 1))
      $decl ty   $call T.join (a.ty, b.ty)
      $decl ret2 $call lres ($call IR.e_if ($call intern (st, ty), c.ir, a.ir, b.ir), ty)
    }.ret2
    ($if ($call eq_str (k, "match")) {
      $decl ad   $set st.armdepth ($call add ($call P.ival (st.armdepth), 1))
      $decl r    $call lower_match (st, e, n, tail)
      $decl ad2  $set st.armdepth ($call sub ($call P.ival (st.armdepth), 1))
      $decl ret2 r
    }.ret2
    // §4.8a: the expression *evaluates to its first member* and has the
    // type of all of them joined. The rest are type-only positions (§5.7) —
    // lowered here only to read their types off, and their trees discarded.
    //
    // The value is then coerced to that join, because what the members have
    // in common is a union and a member of one is not yet one (§7.4).
    ($if ($call eq_str (k, "union")) {
      $decl ms   $call group_items ($call op (n, 0))
      $decl fst  $call lval ($call lower (st, e, $call Pa.nodes.nth (ms, 0), false))
      $decl ty   $call union_ty (st, e, $call Pa.nodes.val (ms), T.t_bot)
      $decl id   $call intern (st, ty)
      $decl ir   $if ($call T.same (ty, fst.ty)) fst.ir ($call IR.e_copy (id, fst.ir))
      $decl ret2 $call lres (ir, ty)
    }.ret2
    // §4.15, the only non-local exit and only a conditional one: if the
    // value matches the pattern it returns from the enclosing `$func`, and
    // otherwise this expression carries on with what is left of its type.
    // Inference already widened the function's result to include the
    // matched member, so the return has somewhere to go.
    ($if ($call eq_str (k, "try")) {
      $decl v   $call lval ($call lower (st, e, $call op (n, 0), false))
      $decl pty $call pattern_ty (st, e, $call op (n, 1))
      $decl ds  $call disc_of ($call members_of ($call canon_ty (st, v.ty)), pty, 0,
                    IR.ints.nil, IR.ints.nil)
      // `type(e) & ¬pat` — what the value is once the matching member has
      // been taken away.
      $decl rest $call T.minus (v.ty, pty)
      $decl ret2 $match ds (
          // §4.15a: it returns, so every deferral pending in this function runs first.
          // The member it returns is interned here: emit looks it up to inject it into
          // the function's result, and nothing else need have interned it — a program
          // whose only `none` is the one a `$try` returns emitted an uninitialised result.
          $case {$prop tag "cons"}
            $do ($call intern (st, $call T.tys.nth ($call members_of ($call canon_ty (st, v.ty)),
                     ds.head)))
            $do ($set st.tryx ($call T.tys.cons ($call T.tys.nth ($call members_of
                     ($call canon_ty (st, v.ty)), ds.head), st.tryx)))
            ($call lres ($call IR.e_try ($call intern (st, rest), v.ir, ds.head,
                $call lower_dfrs (st, $call dfr_list.val (st.defers),
                    $call dfr_list.length ($call dfr_list.val (st.defers), 0), IR.exprs.nil)),
                rest)),
          $case ds
            ($call lres ($call IR.e_unit ($call err (st,
                "$try's pattern matches nothing in the value's type", n)), T.t_unit))
        )
    }.ret2
    // §7.3: a `$func` literal lifts to a top-level function and leaves the
    // pair behind. Its frame is its own, so the enclosing slot space is put
    // aside and restored.
    ($if ($call eq_str (k, "func")) {
      // The name a block's `$decl` gives this literal, taken so a literal nested in its body
      // does not see it; `self` only when the body names it (P10).
      $decl rnm  $call P.sval (st.recname)
      $decl clr  $set st.recname ""
      $decl tfs  $call P.sval (st.tfself)
      $decl clt  $set st.tfself ""
      $decl fns  $call free_names (n, strs.nil)
      $decl self $if ($call not ($call eq_str (tfs, ""))) tfs
                     ($if ($call eq_str (rnm, "")) "" ($if ($call mem_strs (fns, rnm)) rnm ""))
      $decl cs0  $call caps (fns, e, benv.nil)
      // Bound by a block's `$decl`: its defaults are what a short call to it lowers
      // (`ldef_ent`), so they are kept, with the scope they are read in.
      $decl lid  $if ($call eq_str (rnm, "")) -1
                     ($call isub (-2, $call P.ival (st.nldef)))
      $decl ldn  $set st.nldef ($if ($call eq_str (rnm, "")) ($call P.ival (st.nldef))
                     ($call add ($call P.ival (st.nldef), 1)))
      $decl ldr  $set st.ldefs ($if ($call eq_str (rnm, "")) ($call ldef_list.val (st.ldefs))
                     ($call ldef_list.cons ($call ldef_ent (lid,
                         $call group_items ($call op (n, 0)), e), st.ldefs)))
      // A template the body names is lowered in it against its view, which must be the
      // literal's captures: so its frame bindings are captured too, after the body's own,
      // although the body never spells them (`frame_caps`). A body naming itself is followed
      // to its own defaults the same way, for a short call to itself (`self_closure`).
      $decl se   $if ($call eq_str (self, "")) e
                     ($call benv.cons ($call bind_ent6 (self, "local", 0, T.t_bot, -1, lid), e))
      $decl tg   $call tviews.reverse ($call frame_caps (st, se, fns, tviews.nil), tviews.nil)
      $decl cs   $call benv.reverse ($call benv.reverse (cs0, benv.nil),
                     $call flat_caps (tg, benv.nil))
      $decl vals $call cap_exprs (st, cs, IR.exprs.nil)
      // The captures are found the same way at every evaluation, so they come
      // out in the order the shared function's environment expects; only the
      // slots they are read from differ.
      $decl sp   $call P.span_of (n)
      $decl ovf  $call P.bval (st.ovfn)
      $decl fk   $if ($call eq_str ($call P.sval (st.isctx), ""))
                     ($if ovf ($call concat ("ov@", $call concat ($call P.sval (st.curfile),
                          $call concat (":", $call concat ($call int_to_str (sp.line),
                          $call concat (":", $call int_to_str (sp.col))))))) "")
                     ($call concat ($call P.sval (st.isctx), $call concat ("@",
                      $call concat ($call P.sval (st.curfile), $call concat (":",
                      $call concat ($call int_to_str (sp.line), $call concat (":",
                      $call int_to_str (sp.col))))))))
      $decl hit  $if ($call eq_str (fk, "")) fnm_list.nil ($call find_fnm (st.fnmemo, fk))
      $decl ret2    $match hit (
          $case {$prop tag "cons"}
            ($call lres4 ($call IR.e_closure ($call intern (st, hit.head.ty), hit.head.idx,
                 vals), hit.head.ty, -1, lid)),
          $case hit {
            $decl ets   $call cap_tys (st, cs, IR.ints.nil)
            $decl tv0   $call tviews.val (st.tview)
            $decl tvs   $set st.tview ($call cap_views (st, tg, $call benv.length (cs0, 0), tv0))
            $decl lw    $call lower_lambda (st, $call cap_env (cs0, 0, e), n, ets, self, lid)
            $decl tvr   $set st.tview tv0
            $decl idx   lw.idx
            $decl onm   $if ovf ($call ov_name (st, idx, n)) 0
            $decl fty   lw.ty
            $decl memo $set st.fnmemo ($if ($call eq_str (fk, "")) ($call fnm_list.val (st.fnmemo))
                           ($call fnm_list.cons ($call fnm_ent (fk, idx, fty), st.fnmemo)))
            $decl ret3    $call lres4 ($call IR.e_closure ($call intern (st, fty), idx, vals), fty,
                              -1, lid)
          }.ret3
        )
    }.ret2
    // §4.9: a template is compile-time and has no runtime value, so this
    // registers the body and evaluates to nothing. `$specialize` is the
    // only thing that can consume it, and it finds it by the index here.
    ($if ($call eq_str (k, "template")) {
      $decl gs  $call generic_names ($call op (n, 0), strs.nil)
      // An inline `$template` has no member name to be identified by, so its key
      // is where it is **written**: the module and the form's own span. That is a
      // stable identity for the same reason a diagnostic's is — it names a place
      // in a source file rather than a position in this program's load order.
      $decl sp  $call P.span_of (n)
      $decl tid $call fresh_tmpl (st, gs, $call op (n, 1), e,
                    $call concat ($call P.sval (st.curmod),
                    $call concat ("_t", $call concat ($call int_to_str (sp.line),
                    $call concat ("_", $call int_to_str (sp.col))))),
                    $call P.sval (st.curfile), $call P.sval (st.isctx), n)
      $decl ret2   $call lres4 ($call IR.e_unit ($call intern (st, T.t_unit)), T.t_unit,
                    -1, tid)
    }.ret2
    ($if ($call eq_str (k, "specialize")) ($call lower_specialize (st, e, n, tail))
    ($if ($call eq_str (k, "import")) ($call lower_import (st, n))
    // §4.16. The signature is a **type-only position** (§5.7): it is never
    // evaluated, so it is lowered for its type and the tree thrown away — and
    // `type_only` is what keeps its slots out of this frame, exactly as for
    // `$union`'s later members. The symbol comes off the AST; §4.16's ABI
    // mapping needs nothing but the type, which is why the node carries only
    // those two things.
    ($if ($call eq_str (k, "extern")) {
      $decl sg   $call type_only (st, e, $call op (n, 1))
      $decl sy   $call str_of ($call op (n, 0))
      $decl ret2 $call lres ($call IR.e_extern ($call intern (st, sg.ty), sy), sg.ty)
    }.ret2
    // §4.8: at run time an overload *is* the group of its candidates, typed as an
    // overload set so a call or a typed position can resolve it.
    ($if ($call eq_str (k, "overload")) {
      $decl rs   $call lower_raws (st, e, $call group_items ($call op (n, 0)), lres_list.nil)
      $decl vs   $call over_vals (st, rs, IR.exprs.nil, T.tys.nil)
      $decl ty   $call T.t_over (vs.tys)
      // Keyed where it is written, as an inline `$template` is: a record names it by key.
      $decl osp  $call P.span_of (n)
      $decl tid  $if ($call any_tmpl (rs))
                     ($call fresh_tmpl (st, strs.nil, $call over_body (rs, n, Pa.nodes.nil), e,
                          $call concat ($call P.sval (st.curmod), $call concat ("_v",
                          $call concat ($call int_to_str (osp.line), $call concat ("_",
                          $call int_to_str (osp.col))))),
                          $call P.sval (st.curfile), $call P.sval (st.isctx), n)) -1
      $decl ret2 $call lres4 ($call IR.e_group ($call intern (st, ty), vs.irs), ty, -1, tid)
    }.ret2
    // §4.13: the trait of the operand's type, with the operand as the referent.
    ($if ($call eq_str (k, "traitsof")) {
      $decl raw  $call lval ($call lower (st, e, $call op (n, 0), false))
      $decl tr   $call T.unroll (raw.ty)
      $decl q    $match tr ($case {$prop tag "ref"} ($if ($call eq_str (tr.qual, "mut")) "mut" ""),
                            $case tr "")
      $decl v0   $match tr ($case {$prop tag "ref"} ($call T.tval (tr.inner)), $case tr raw.ty)
      $decl ret2 $call tobj_of (st, raw, $call op (n, 0), $call ltrait_of (st, v0, q, n), n)
    }.ret2
    // §4.12: the base's value at the base's type with the override's props added. The
    // trait is type-only (§5.7). The override is lowered as a block so its props register
    // under its span the way any block literal's do, and told the base first, because
    // its receiver is the result (`lower_block`).
    // The trait may name the `$decl` in progress (inference's `infer_impl`), so it is typed
    // once the result is known, with that name bound to it as a member's defaults see the
    // receiver (`lower_prop_func`); nothing reads its type here.
    ($if ($call eq_str (k, "impl")) {
      $decl ov   $call op (n, 2)
      $decl sp   $call P.span_of (ov)
      $decl rn   $call P.sval (st.rname)
      $decl mine $and $call not ($call eq_str (rn, ""))
                     $and $call eq_int ($call P.ival (st.rline), sp.line)
                      $call eq_int ($call P.ival (st.rcol), sp.col)
      $decl bx   $call as_value (st, $call lower (st, e, $call op (n, 0), false))
      $decl sb   $do ($set st.rbase bx.ty) ($do ($set st.rbline sp.line)
                     ($do ($set st.rbcol sp.col) ($set st.rbov false)))
      $decl ovr  $call lval ($call lower (st, e, ov, false))
      $decl rt   $call T.impl_ty (bx.ty, $call own_props (ovr.ty))
      $decl tro  $call type_only (st, $if mine ($call benv.cons ($call bind_ent (rn, "capture", 0, rt),
                     e)) e, $call op (n, 1))
      $decl ir   $if ($call T.same (rt, bx.ty)) bx.ir
                     ($call IR.e_copy ($call intern (st, rt), bx.ir))
      $decl ret2 $call lres3 (ir, rt, ovr.mod)
    }.ret2
    ($if ($call eq_str (k, "override")) ($call lower_override (st, e, n))
    // §4.8: an overload as the callee resolves to its first fitting candidate — the
    // arguments lowered first, as they stand, then made what that candidate's parameters
    // want; lowering them twice could lift a `$func` literal twice.
    ($if ($call eq_str (k, "call")) {
      $decl f0   $call as_value (st, $call lower_callee (st, e, $call op (n, 0)))
      $decl fw   $call ffi_l (f0)
      $decl ts   $if ($call lt (f0.tmpl, 0)) tmpls_list.nil ($call find_tmpl (st.tmpls, f0.tmpl))
      $decl ret2 $match ts (
          $case {$prop tag "cons"}
            $if ($call is_over_tmpl (ts.head)) {
              $decl ch   $call over_resolve (st, ts.head, $call over_choice (st, n))
              $decl ret3 $match ch (
                  $case {$prop tag "cons"} ($call lower_apply (st, e, n, tail, ch.head)),
                  $case ch ($call lower_call (st, e, n, tail, f0)))
            }.ret3
                ($call lower_apply (st, e, n, tail, ts.head)),
          $case ts $if ($call eq_str (fw, "")) ($call lower_call (st, e, n, tail, f0))
                       ($call lower_ffi (st, e, n, tail, fw)))
    }.ret2
    // An inferred generic (`lower_apply`): its type, and no value to read.
    ($if ($call eq_str (k, "tyhole")) {
      $decl ti   $call int_node ($call op (n, 0))
      $decl t    $call ty_at (st, ti)
      $decl bad  $if ($call lt (0, $call P.ival (st.tonly))) 0
                     ($call err (st, "a generic inferred by application has a type and no value; write the $specialize to give it one (§4.9)", n))
      $decl ret2 $call lres ($call IR.e_panic (ti, "an inferred generic has no value"), t)
    }.ret2
    // §8's `$array (e, …)`, as inference typed it (`Pa.array_expand`); it refused an empty one.
    ($if ($call eq_str (k, "array")) ($call lower (st, e, $call Pa.array_expand (n), tail))
      ($call lres ($call IR.e_unit ($call err (st, $call concat ("$", $call concat (k,
           " is not lowered yet")), n)), T.t_unit)))))))))))))))))))))))
}.ret

$decl lower0 $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                    $decl tail P.boolean) $match n (
  $case {$prop tag "int"}   ($call lres ($call IR.e_int ($call intern (st, T.t_int), n.value),
      T.t_int)),
  $case {$prop tag "str"}   ($call lres ($call IR.e_str ($call intern (st, T.t_str), n.text),
      T.t_str)),
  $case {$prop tag "float"} ($call lres ($call IR.e_float ($call intern (st, T.t_float), n.text),
      T.t_float)),
  // At its own type, `true` or `false` (§3.2), as the result says: interned at `Bool`, the
  // node disagreed with it, and `$if c 5 true` — `<Int, true>` — was asked to take a `Bool`.
  $case {$prop tag "bool"}
    ($call lres ($call IR.e_bool ($call intern (st, $if n.value T.t_true T.t_false), n.value),
                 $if n.value T.t_true T.t_false)),
  $case {$prop tag "unit"}  ($call lres ($call IR.e_unit ($call intern (st, T.t_unit)), T.t_unit)),
  // §5.3a: a constructor named as a value is its shim (`ctor_value`); a callee is lowered by
  // `lower_callee`, which leaves it the constructor.
  $case {$prop tag "name"}  ($call ctor_value (st, $call lower_name (st, e, n), n)),
  $case {$prop tag "proj_name"} ($call ctor_value (st, $call lower_projn (st, e, n), n)),
  $case {$prop tag "proj_index"} {
    $decl d0   $call dfr_list.val (st.defers)
    $decl ret2 $call lval ($call consume_at (st, d0,
                   $call lower_projidx (st, e, n, n.target, n.index), false, ""))
  }.ret2,
  $case {$prop tag "block"} ($call lower_block (st, e, $call Pa.nodes.val (n.items), n)),
  $case {$prop tag "group"} ($call lower_group (st, e, $call Pa.nodes.val (n.items))),
  $case {$prop tag "form"}  ($call lower_form (st, e, n, tail)),
  $case n ($call lres ($call IR.e_unit ($call err (st,
      $call concat ($call kind_of (n), " is not lowered yet"), n)), T.t_unit))
)

// `mplc -g`: a node on a line of its own, not its parent's, noted for emit's `#line` (BUILD.md's
// B9), so a call or an `$if` written over several lines names the line each part is on.
// Without `lines_on`, `lower` is `lower0` and nothing more: one test, and a tail call either way.
$decl lower_noted $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                         $decl tail P.boolean) {
  $decl sp   $call P.span_of (n)
  $decl prev $call P.ival (st.lline)
  $decl s0   $set st.lline sp.line
  $decl r    $call lval ($call lower0 (st, e, n, tail))
  $decl s1   $set st.lline prev
  $decl ln   $if ($and $call lt (0, sp.line) $call not ($call eq_int (sp.line, prev)))
                 ($call note_line (st, r.ir, n)) ()
  $decl ret  r
}.ret
$decl lower $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                   $decl tail P.boolean)
  $if ($call P.bval (lines_on)) ($call lower_noted (st, e, n, tail)) ($call lower0 (st, e, n, tail))

// ------------------------------------------------------------------ functions
//
// §7.2's frame: the parameters take the first slots, in order, then every
// `$decl` in the body. The counter left over is the frame size.

// P11: whether a type carries a function-valued prop whose source lowering has not seen
// yet. A parameter's type is inference's, so a body can reach a member through it before
// the code building the block is lowered — and a deferred read (`prop_pending`) cannot
// know the member names its receiver, so it would be called with no environment. The
// default builds a value of the type (§3.4), so lowering it registers the source first.
// Through a reference too: a constructor's result is the storage it built (§5.3a), so a
// parameter defaulted to a call of one — `$decl v ($call ivec.new (0))` — is a reference
// to the block whose members name it.
$decl unseen_props $func ($decl st proto_lst, $decl ps T.props.node) $match ps (
  $case {$prop tag "cons"} {
    $decl c   ps.head.value
    $decl hit $match c (
        $case {$prop tag "copaque"}
          ($call lt ($call prop_by_id ($call opq_list.val (st.opaqs), c.id, ps.head.name), 0)),
        $case c false
      )
    $decl ret $if hit true ($call unseen_props (st, $call T.props.val (ps.tail)))
  }.ret,
  $case ps false
)

$decl src_unseen $func ($decl st proto_lst, $decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call unseen_props (st, $call T.props.val (t.props))),
      $case {$prop tag "ref"} ($call src_unseen (st, $call T.tval (t.inner))),
      $case t false
    )
}.ret

// `de` is where the defaults are lowered when that differs from `e`: a member's, whose
// defaults see the declaring name as the block's type (§4.10, a type-only position) while
// its body sees the receiver, a reference. Empty means `e`. Inference splits the same way
// (`infer_rec_func`'s `pe`).
$decl bind_params $func ($decl st proto_lst, $decl e benv.node, $decl ps Pa.nodes.node,
                         $decl ts T.tys.node, $decl acc IR.ints.node, $decl de benv.node)
    $match ps (
  $case {$prop tag "cons"} {
    $decl nm $call name_of ($call op (ps.head, 0))
    // §3.4: "each default fixes the parameter's type". Inference already
    // solved a top-level function's, and passes it in; a `$func` literal
    // lifted out of an expression has none, so its defaults are the source.
    $decl de2 $if ($call benv.is_nil (de)) e de
    $decl ty $match ts (
        $case {$prop tag "cons"} {
          $decl seen $if ($call src_unseen (st, ts.head))
                         ($call type_only (st, de2, $call op (ps.head, 1))).ty ts.head
          $decl ret2 ts.head
        }.ret2,
        $case ts ($call type_only (st, de2, $call op (ps.head, 1))).ty
      )
    $decl tid $call intern (st, ty)
    $decl sl  $call fresh_slot (st, tid)
    $decl e2  $call benv.cons ($call bind_ent (nm, "local", sl, ty), e)
    $decl rt  $match ts ($case {$prop tag "cons"} ($call T.tys.val (ts.tail)), $case ts T.tys.nil)
    $decl ret  $call bind_params (st, e2, ps.tail, rt,
                 $call IR.ints.cons (tid, acc), de)
  }.ret,
  $case ps ($call binding_done (e, $call IR.ints.rev_free (acc, IR.ints.nil)))
)

$decl join_exits $func ($decl t T.proto_ty, $decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} $call join_exits ($call T.join (t, xs.head), $call T.tys.val (xs.tail)),
  $case xs t
)

// `xs` with its `i`th entry `v`.
$decl ints_put $func ($decl xs IR.ints.node, $decl i 0, $decl v 0, $decl k 0,
                      $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call ints_put (xs.tail, i, v, $call add (k, 1),
        $call IR.ints.cons ($if ($call eq_int (k, i)) v xs.head, acc)),
  $case xs ($call IR.ints.reverse (acc, IR.ints.nil))
)

// Lower one `$func` whose type inference already solved. `fty` is that type, so
// the parameter types come from it rather than from re-reading the defaults.
$decl lower_func $func ($decl st proto_lst, $decl e benv.node, $decl nm "",
                        $decl n Pa.proto_node, $decl fty T.proto_ty, $decl ev IR.ints.node,
                        $decl de benv.node) {
  $decl reset $call take_slots (st)
  // §5.3a: a body that is a `$new` constructs — it answers the block, and the caller makes
  // the storage (`ctor_body`) — and so does one that is a tail call to a constructor, which
  // the call recognises by `ctorfwd` and answers in `ctorhit` — or arms that each are one.
  $decl body0 $call op (n, 1)
  $decl cnew  $call ctor_shape (body0)
  $decl ofw   $call strs.val (st.ctorfwd)
  $decl oht   $call ctor_val (st.ctorhit)
  $decl sfw   $set st.ctorfwd ($call fwd_sites (st, body0, strs.nil))
  $decl sht   $set st.ctorhit proto_ctor
  $decl ps    $call group_items ($call op (n, 0))
  $decl ptys  $match fty ($case {$prop tag "func"} ($call T.tys.val (fty.params)), $case fty T.tys.nil)
  $decl b     $call bind_params (st, e, ps, ptys, IR.ints.nil, de)
  // SPEC §5.3a, composition: a constructor whose block makes storage of its own builds it in
  // a region its caller passes as a hidden last parameter — the slot after the parameters,
  // whose type is known once the body is (`rg_type`) — and a function forwarding to such a
  // constructor takes one to pass on. Any other function's storage is its own.
  $decl orgn  $call rg_off (st)
  $decl blk0  $if cnew ($call op ($if ($call is_form (body0, "new")) body0 ($call op (body0, 0)), 0))
                  body0
  $decl rneed $if cnew ($call rg_need (st, blk0)) false
  $decl frg   $if ($or cnew $call strs.is_nil ($call strs.val (st.ctorfwd))) T.t_bot
($call fwd_rg (st, b.env, body0))
  $decl hfrg  $call not ($call T.same (frg, T.t_bot))
  $decl rsl   $if rneed ($call fresh_slot (st, $call intern (st, T.t_int)))
                  ($if hfrg ($call fresh_slot (st, $call intern (st, $call T.t_ref ("", frg)))) -1)
  $decl srg   $set st.rgn ($if rneed ($call rg_ent (rsl, T.tys.nil, -1, rsl))
                  ($call rg_ent (-1, T.tys.nil, $if hfrg rsl -1, -1)))
  // §4.15a: `$try` returns from the nearest `$func`, so the enclosing one's deferrals are
  // not this body's to run.
  $decl odf   $call dfr_list.val (st.defers)
  $decl clr   $set st.defers dfr_list.nil
  $decl oad   $call P.ival (st.armdepth)
  $decl cad   $set st.armdepth 0
  $decl oap   $call strs.val (st.aprov)
  $decl otx   $call T.tys.val (st.tryx)
  $decl ctx   $set st.tryx T.tys.nil
  // DEFER.md: a parameter the function's type says it frees (`128 + i`) came from the root,
  // which every caller checks — so `$free` of it here routes there.
  $decl cla   $set st.aprov ($call mfree_provs ($call strs.val (st.mfree), $call alloc_ident (e),
                  $call freed_provs (fty, 0, $call IR.ints.length (b.tys, 0),
                      $call alloc_ident (e), strs.nil)))
  $decl clm   $set st.mfree strs.nil
  // The body is in tail position: it *is* the function's result (§7.7).
  $decl body  $if cnew ($call lval ($call ctor_body (st, b.env, nm, body0)))
                  ($call lval ($call lower (st, b.env, body0, true)))
  $decl bln   $call note_line (st, body.ir, n)
  $decl cinf  $if cnew ($call ctor_val (st.ctorlast)) ($call ctor_val (st.ctorhit))
  $decl rgx   $call rg_val (st.rgn)
  $decl rback $set st.rgn orgn
  $decl rgt   $if rneed ($call rg_type (rgx.tys)) T.t_bot
  $decl rfw   $set st.ctorfwd ofw
  $decl rht   $set st.ctorhit oht
  $decl rdf   $set st.defers odf
  $decl rad   $set st.armdepth oad
  $decl rap   $set st.aprov oap
  $decl exits $call T.tys.val (st.tryx)
  $decl rtx   $set st.tryx otx
  // §4.15 widens the *inferred* result to include what `$try` can return, so
  // the declared type is the one to believe — not the body's own, which does
  // not know about the non-local exits inside it. A lifted literal has no declared
  // type, so the exits its `$try`s recorded are joined into the body's.
  // A constructor answers its block by value, which is not the reference inference
  // gave the call.
  // A `$try` in its block leaves with what it matched (`st.tryx`), so the block is one member
  // of what it answers and the reference one member of what its call is.
  $decl ctr  $call not ($call eq_int (cinf.key, -1))
  // Named for its shim (`ctor_shim`) from this function, wherever its record came from.
  $decl md   $call P.sval (st.curmod)
  $decl nsp  $call P.span_of (n)
  $decl cin1 $if cnew ($call ctor_ent (cinf.key, cinf.drop, cinf.dty, cinf.vty, cinf.rty,
                 $call join_exits (cinf.vty, exits), $call join_exits (cinf.rty, exits), -1, false,
                 "", "", 0, rgt)) cinf
  // It is called as itself: `fn` redirects a thunk's or a shim's call, and the record a
  // body forwards to (`ctorhit`) may be an alias thunk's, naming the constructor it aliases.
  $decl cin2 $call ctor_ent (cin1.key, cin1.drop, cin1.dty, cin1.vty, cin1.rty, cin1.res,
                 cin1.out, -1, cin1.dyn,
                 $call concat ($if ($call eq_str (md, "")) "e" md, $call concat ("_", nm)),
                 $call P.sval (st.curfile), $call add ($call mul (nsp.line, 1000), nsp.col),
                 cin1.rg)
  // A dynamic one — forwarding through a value — answers `{b, d}`, as a call through one does.
  $decl rty0 $if ctr ($if cin2.dyn ($call dyn_ty (cin2)) cin2.res)
                 ($match fty ($case {$prop tag "func"} ($call T.tval (fty.result)),
                 $case fty ($call join_exits (body.ty, exits))))
  $decl rty  $call intern (st, rty0)
  // The region parameter, typed now that the body has said what it holds.
  $decl rpt   $if ($call has_rg (cin2)) ($call intern (st, $call T.t_ref ("", cin2.rg))) -1
  $decl pts   $if ($call lt (-1, rpt)) ($call IR.ints.reverse ($call IR.ints.cons (rpt,
                  $call IR.ints.reverse (b.tys, IR.ints.nil)), IR.ints.nil)) b.tys
  $decl sls0  $call take_slots (st)
  $decl sls   $if rneed ($call ints_put (sls0, rsl, rpt, 0, IR.ints.nil)) sls0
  $decl ret   $call IR.fn_p (nm, pts, rty, sls, body.ir, false, false,
                  ev, $call P.sval (st.curfile), $call next_rank (st), false,
                  $call P.sval (st.curmod))
  $decl last $set st.ctorlast cin2
}.ret

// The type of a lifted function, rebuilt from the types its slots were
// interned under — lowering derives, it does not carry (§5.7).
$decl param_tys $func ($decl st proto_lst, $decl ts T.tys.node, $decl xs IR.ints.node,
                       $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call param_tys (st, ts, xs.tail, $call T.tys.cons ($call ty_at (st, xs.head), acc)),
  $case xs ($call T.tys.rev_free (acc, T.tys.nil))
)

$decl fn_ty $func ($decl st proto_lst, $decl f IR.proto_fn) {
  $decl ts T.tys.nil
  $decl ret  $call T.t_func_own ($call param_tys (st, ts, $call IR.ints.val (f.params),
               T.tys.nil), $call ty_at (st, f.result))
}.ret
// The type of a function `lower_func` just lowered, as its callers see it: a constructor's
// region is a hidden last parameter (SPEC §5.3a, composition), which no call writes.
$decl fn_ty_c $func ($decl st proto_lst, $decl f IR.proto_fn) {
  $decl c   $call ctor_val (st.ctorlast)
  $decl ps0 $call IR.ints.val (f.params)
  $decl rv  $call IR.ints.reverse (ps0, IR.ints.nil)
  $decl hr  $call has_rg (c)
  $decl ps  $if hr ($match rv (
                $case {$prop tag "cons"} ($call IR.ints.reverse (rv.tail, IR.ints.nil)),
                $case rv ps0)) ps0
  $decl ts  T.tys.nil
  $decl ret $call T.t_func_own ($call param_tys (st, ts, ps, T.tys.nil),
                $call ty_at (st, f.result))
  // Both copies are this call's own, and `param_tys` keeps neither.
  $decl f1  $call IR.ints.free (rv)
  $decl f2  $if ($and hr $call P.not ($call IR.ints.is_nil (rv))) ($call IR.ints.free (ps)) ()
}.ret


// ------------------------------------------------------- props, as values
//
// §4.10 makes a prop compile-time and gives it no layout slot, so a projection
// onto one is resolved here rather than emitted. The block's *type* carries a
// prop's value only when it is a scalar; §1.1's other initializers — a
// prop-only block, a `$func`, a `$template` — become `cv_opaque`, an identity
// rather than code. So lowering keeps the source and answers from that.

// What a member's initializer or body may name. §4.10 is source order: a `$decl` is
// visible from its own position onward, which is why `$fwd` exists to reserve an earlier
// one — and why `types.mpl`'s `$decl isub sub` at the top captures the integer intrinsic
// before the file's own `sub` shadows it. A `$prop` is visible throughout its block
// regardless of order.
//
// Both kinds of member resolve against `penv`, the finished block with every member bound,
// made and indexed once per module, and `later_members` puts source order back. That is
// all it has to do: a later member the root does not also bind is an unknown name to the
// checker, so lowering never meets a reference to one, and §5.7 lets a type-only position
// name the member in progress itself. A thunk used to build its own scope instead — every
// member up to itself, then a fresh index trie over the lot — which is quadratic in a
// module's members: 195 MB of a self-emit, appearing the moment `types.mpl` was imported
// rather than compiled as the entry (PERF.md, "What grows faster than the input").

// §4.1 for a `$func` member: a member after `nm` is not in scope in its body, so where
// one shadows a root name the body reads the root's — `with_props` would hand it the
// later member. Any other later name is unknown to the checker, and a prop is visible
// throughout its block (§4.10), so only later `$decl`s that the root also binds change.
//
// Only a member in `sh`, the module's `shadow`, can be one, so `later_members` reads those
// alone, against `nm`'s position (`mp`, the module's `mix`); one with none answers `e` at
// once. Walking every member and looking each later one up in the root was 11% of building
// the language server. `later_go` is that walk, for a module registered before the root was.
$decl later_go $func ($decl st proto_lst, $decl xs mprops.node, $decl nm "",
                      $decl seen P.boolean, $decl e benv.node) $match xs (
  $case {$prop tag "cons"} {
    $decl k    xs.head.kind
    $decl live $if seen ($if ($or $call eq_str (k, "prop") $call eq_str (k, "effect")) false true) false
    $decl e2   $if live {
                 $decl f    $call lookup ($call benv.val (st.rootenv), xs.head.name)
                 $decl ret2 $if f.hit ($call benv.cons ($call bind_ent6 (f.bnd.name,
                                f.bnd.kind, f.bnd.slot, f.bnd.ty, f.bnd.mod, f.bnd.tmpl), e)) e
               }.ret2 e
    $decl sn   $if seen true ($call eq_str (xs.head.name, nm))
    $decl ret  $call later_go (st, $call mprops.val (xs.tail), nm, sn, e2)
  }.ret,
  $case xs e
)
// The shadowing members after the one at position `at` (none when `nm` is no member, as the
// walk found none), each bound as the root binds it, the latest first.
$decl later_one $func ($decl st proto_lst, $decl nm "", $decl e benv.node) {
  $decl f   $call lookup ($call benv.val (st.rootenv), nm)
  $decl ret $if f.hit ($call benv.cons ($call bind_ent6 (f.bnd.name, f.bnd.kind, f.bnd.slot,
                f.bnd.ty, f.bnd.mod, f.bnd.tmpl), e)) e
}.ret
$decl later_sh $func ($decl st proto_lst, $decl sh pbinds.node, $decl at 0, $decl e benv.node)
  $match sh (
    $case {$prop tag "cons"}
      $call later_sh (st, $call pbinds.val (sh.tail), at,
          $if ($and $call lt (-1, at) $call lt (at, sh.head.slot))
              ($call later_one (st, sh.head.name, e)) e),
    $case sh e
  )
$decl later_members $func ($decl st proto_lst, $decl xs mprops.node, $decl nm "",
                           $decl seen P.boolean, $decl e benv.node, $decl sh pbinds.node,
                           $decl mp mp_none)
  $match sh (
    $case {$prop tag "cons"}
      $if ($call eq_str (sh.head.name, "$all")) ($call later_go (st, xs, nm, seen, e))
          ($call later_sh (st, sh, ($call mp_find (mp, nm)).pos, e)),
    $case sh e
  )


// A function-valued prop lifts like any other `$func` (§7.3) — except that a
// prop has no position at which a capture could be evaluated, because it has
// no position at all. Worth its own message: without the check, a captured
// local would silently become a read of the *lifted* function's own frame.
//
// A template is not a capture (§4.9: it has no runtime value) — its identity is on the
// binding (`tmpl`, 0 and up), and `drop_srcs` removes it. A local `$func` carries an
// identity too (-2 and below, `ldef_ent`) and *is* a runtime value, a closure, so it stays.
// What a template reads from the frame is a capture wherever it is used: `frame_caps`
// follows each name through the templates and definitions it reaches, as a `$func` literal
// does to build its captures, and any frame binding found there is one this prop would have
// to capture. The checker's `prop_cap_name` follows a template the same way.
$decl no_caps $func ($decl st proto_lst, $decl pe benv.node, $decl n Pa.proto_node) {
  $decl cs  $call frame_reads (st, pe, $call val_sc (n))
  $decl ret $match cs (
      $case {$prop tag "cons"}
        ($call err (st, $call concat ("a $prop's value may not capture '",
            $call concat ($call Pa.ov_plain (cs.head.name),
            "': a prop is compile-time (§4.10), so there is nowhere to evaluate the capture")), n)),
      $case cs 0
    )
}.ret

// Recorded against whatever the module looks like *now*: lowering a prop's
// body can lower its siblings, so the entry read at the start is stale by the
// time the body is done.
$decl note_prop $func ($decl st proto_lst, $decl mid 0, $decl d proto_mdone) {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        // In the module's own cells, which every copy of its entry shares, so no copy read
        // earlier is stale. Numbered, so a rollback can take it back (`md_undo`).
        $decl m    ms.head
        $decl e    $call mdone (d.name, d.kind, d.idx, d.ty, d.mod, d.tmpl, $call md_seq (st, mid))
        $decl dn   $set m.done ($call mdones.cons (e, $call mdones.val (m.done)))
        $decl tr   $call dx_val (m.dix)
        $decl ret2 $match tr (
            $case {$prop tag "branch"} $do ($call dx_write (tr, $call dx_key (e.name), 0, e)) 0,
            $case tr $do ($set m.dix ($call dx_add (tr, $call dx_key (e.name), 0, e))) 0)
      }.ret2,
      $case ms 0
    )
}.ret

$decl bump_place $func ($decl st proto_lst) {
  $decl i   $call P.ival (st.nplace)
  $decl n   $set st.nplace ($call add (i, 1))
  $decl ret 0
}.ret

$decl places $func ($decl st proto_lst) $call P.ival (st.nplace)

$decl lp_pop $func ($decl xs strs.node) $match xs (
  $case {$prop tag "cons"} ($call strs.val (xs.tail)),
  $case xs xs
)
$decl note_read $func ($decl st proto_lst, $decl d proto_mdone) {
  $decl dp  $call lp_find ($call strs.val (st.lpstack), $call int_to_str (d.idx), 1000000000)
  $decl unk $if ($call lt (dp, 1000000000)) ()
                ($do ($set st.nunk ($call add ($call P.ival (st.nunk), 1))) ())
  $decl ret $if ($call lt (dp, $call P.ival (st.minread))) ($do ($set st.minread dp) 0) 0
}.ret

// Is this the type a member has before its body has given one up? Both stand
// for "not known yet": a `$func` member starts at ⊥ and a value member at a
// §5.5 placeholder.
$decl unsettled $func ($decl t T.proto_ty)
  $if ($call T.has_var (t, 0)) true ($call T.same (t, T.t_bot))

$decl prop_global $func ($decl st proto_lst, $decl d proto_mdone) {
  $decl t $call T.tval (d.ty)
  // A module with a record is settled — only a settled record is kept — so its
  // type needs neither walk below, and walking it is `T.has_var` over the whole
  // record at every member access.
  $decl mr $call mod_rec_of (st, d.mod)
  $decl bp $if mr.has 0 ($if ($call unsettled (t))
                             ($do ($call note_read (st, d)) ($call bump_place (st))) 0)
  // While the member's own body is being lowered its type is §5.5's
  // placeholder. That is the right *type* — it is what the knot is tied on —
  // but not a layout, so the node's type index is a harmless stand-in.
  $decl ti $if mr.has mr.id
               ($if ($call T.has_var (t, 0)) ($call intern (st, T.t_unit)) ($call intern (st, t)))
  $decl ret $call lres4 ($call IR.e_global (ti, d.idx), t, d.mod, d.tmpl)
}.ret

$fwd lower_prop_new

// A prop's body lowered as a function of its own, with the enclosing frame put
// aside and restored (§7.2: a lifted function's frame is its own).
// A member's discriminator is its **position among its module's props**, which
// `block_props` and `file_props` both build in source order — not a counter.
//
// For a real module the two already agree: §4.14 lowers its members eagerly in source
// order, so the counter *was* the index. For a `$specialize` they do not, because its
// members are lowered lazily on first projection — so `P.list`'s `cons` came out
// `…_2` in one program and `…_19` in another, depending only on which member the
// program happened to project first. Reading the index makes lazy lowering agree with
// eager, which is the property §4.10 asks for anyway.
//
// A member not found takes -1, which cannot collide with an index and shows up in the
// C as a name rather than passing silently.
// Read off the module's `mix`, as `find_mprop`'s answers are.
$decl prop_rank $func ($decl m proto_mod, $decl nm "") ($call mp_find (m.mix, nm)).pos

// §4.10: the receiver a `$decl`'s initializer gives the block it is, recorded around the
// lowering of that initializer — exactly as inference does — so `lower_block` can claim it.
$decl recv_mark $func ($decl n "", $decl q "", $decl k "", $decl l 0, $decl c 0)
  { $decl name n  $decl qual q  $decl kind k  $decl line l  $decl col c }
$decl proto_mark $call recv_mark ("", "", "", -1, -1)

$decl recv_put $func ($decl st proto_lst, $decl r proto_mark) {
  $decl a   $set st.rname r.name
  $decl b   $set st.rqual r.qual
  $decl c   $set st.rkind r.kind
  $decl d   $set st.rline r.line
  $decl ret $set st.rcol r.col
}.ret

$decl recv_enter $func ($decl st proto_lst, $decl nm "", $decl init Pa.proto_node) {
  $decl old $call recv_mark ($call P.sval (st.rname), $call P.sval (st.rqual),
                $call P.sval (st.rkind), $call P.ival (st.rline), $call P.ival (st.rcol))
  $decl b   $call Pa.recv_target (init)
  $decl sp  $call P.span_of (b)
  $decl nw  $if ($call Pa.is_block (b))
                ($call recv_mark (nm, $call Pa.recv_qual (init), $call Pa.recv_kind (init),
                     sp.line, sp.col))
                proto_mark
  $decl put $call recv_put (st, nw)
  $decl ret old
}.ret

$decl lower_prop_body $func ($decl st proto_lst, $decl pe benv.node, $decl nm "",
                             $decl pn Pa.proto_node, $decl fty T.proto_ty, $decl rk 0,
                             $decl ets IR.ints.node, $decl de benv.node) {
  $decl o $call slots_push (st)
  // Marked here rather than inside `lower_func`, which also serves an entry-file
  // top-level `$decl` — §4.14 lets an importer project a *member*, and nothing
  // imports the entry file. `rk` is its source-order index, not a counter: see
  // `prop_rank`.
  $decl f   $call IR.fn_member ($call lower_func (st, pe, nm, pn, fty, ets, de), rk)
  $decl b   $call restore_slots (st, o)
  $decl ret f
}.ret

$decl nd_val $func ($decl n Pa.proto_node) n
$decl digits_int $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($call lt (i, $call len (s)))
      ($call digits_int (s, $call add (i, 1), $call add ($call mul (acc, 10),
          $call sub ($call byte (s, i), 48))))
      acc
// DEFER.md: what inference recorded for a function a file declares at its top level
// (`member_facts`): the parameters it frees, and whether its result is root storage.
// Lowering rebuilds a module member's type from its body, without either, so they come
// from here — keyed as `ualloc`'s are, by the file's short name.
$decl fact_tail $func ($decl xs strs.node, $decl pre "", $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl n   $call len (pre)
    $decl hit $if ($call lt (n, $call len (xs.head)))
                  ($call eq_str ($call slice (xs.head, 0, n), pre)) false
    $decl ret $call fact_tail ($call strs.val (xs.tail), pre,
                  $if hit ($call strs.cons ($call slice (xs.head, n, $call len (xs.head)), acc))
                      acc)
  }.ret,
  $case xs acc
)
$decl member_freed $func ($decl st proto_lst, $decl key "")
  $call fact_tail ($call strs.val (st.ualloc), $call concat ("p:", $call concat (key, ":")), strs.nil)
$decl member_root $func ($decl st proto_lst, $decl key "")
  $call mem_strs ($call strs.val (st.ualloc), $call concat ("r:", $call concat (key, ":root")))
$decl member_nonroot $func ($decl st proto_lst, $decl key "")
  $call mem_strs ($call strs.val (st.ualloc), $call concat ("r:", $call concat (key, ":nonroot")))

// A member's type with the facts put back, so a call — through the member, or through a
// value of its type — is checked as one to an entry-file function is.
$decl esc_of_idx $func ($decl xs strs.node, $decl acc T.cints.node) $match xs (
  $case {$prop tag "cons"}
    $call esc_of_idx ($call strs.val (xs.tail), $call T.cints.cons ($call add (128,
        $call digits_int (xs.head, 0, 0)), acc)),
  $case xs acc
)
$decl with_facts $func ($decl st proto_lst, $decl t T.proto_ty, $decl key "") {
  $decl fr  $call member_freed (st, key)
  $decl nr  $call member_nonroot (st, key)
  $decl es0 $call esc_of_idx (fr, T.cints.nil)
  $decl es  $if nr ($call T.cints.cons (1000, es0)) es0
  $decl ret $if ($call T.cints.is_nil (es)) t
      ($match t (
          $case {$prop tag "func"}
            ($call T.t_func_esc ($call T.tys.val (t.params), $call T.tval (t.result), t.frame,
                $call T.ci_sort ($call T.ci_union (es, $call T.cints.val (t.esc)), T.cints.nil),
                $call T.cints.val (t.marks))),
          $case t t
        ))
}.ret

$decl mod_key_x $func ($decl st proto_lst, $decl mid 0, $decl nm "")
  $if ($call lt (mid, 0)) "" {
    $decl ms   $call find_mod_st (st, mid)
    $decl ret  $match ms (
        $case {$prop tag "cons"}
          ($call concat ($call mod_name (st, ms.head.path), $call concat (":", nm))),
        $case ms ""
      )
  }.ret

// The member key of a callee naming a module member: `M.f`, or `f` inside the module.
$decl member_key $func ($decl st proto_lst, $decl e benv.node, $decl c Pa.proto_node) $match c (
  $case {$prop tag "name"} {
    $decl f    $call lookup (e, c.text)
    $decl ret2 $if ($and f.hit $call eq_str (f.bnd.kind, "prop"))
                   ($call mod_key_x (st, f.bnd.mod, c.text)) ""
  }.ret2,
  $case {$prop tag "proj_name"} {
    $decl tg   $call nd_val (c.target)
    $decl ret2 $match tg (
        $case {$prop tag "name"} {
          $decl f    $call lookup (e, tg.text)
          $decl ret3 $if f.hit ($call mod_key_x (st, f.bnd.mod, c.field)) ""
        }.ret3,
        $case tg ""
      )
  }.ret2,
  $case c ""
)
// §5.5's knot for a member, when retrying cannot settle its type. A retry lowers the body
// against the first pass's answer, and that answer holds ⊥ wherever a sibling still in
// progress was read — `f` returning `{v, k: &^g}` and `g` returning `{v, k: &^f}` came out
// `{v, k: &^[Int] -> {v, k: &^!}}`, each pass one level deeper and none of them a type. So
// the body is lowered once more with the member at `[params] -> R`, which every read of it
// sees, and its result closes into `μR. B(R)`, written once (`T.canon`) as inference writes
// it. `fty` is the first pass's type; the pass is rolled back like the first.
$decl knot_func $func ($decl st proto_lst, $decl m proto_mod, $decl nm "", $decl idx 0,
                       $decl pn Pa.proto_node, $decl pe benv.node, $decl fty T.proto_ty,
                       $decl ets IR.ints.node, $decl dpe benv.node, $decl mkey "",
                       $decl sn proto_lsnap, $decl er0 Pa.diags.node) $match fty (
  $case {$prop tag "func"} {
    $decl pv   $call fresh_var (st)
    $decl ph   $call T.t_func_x ($call T.tys.val (fty.params), $call T.t_var (pv), fty.frame,
                   fty.rmut, $call T.cints.val (fty.esc), $call T.cints.val (fty.marks))
    $decl p0   $call note_prop (st, m.id, $call mdone (nm, "global", idx, ph, -1, -1))
    $decl lk   $call lower_prop_body (st, pe, nm, pn, T.t_bot, $call prop_rank (m, nm),
                   ets, dpe)
    // Read before the rollback, which `fn_ty`'s interned indices do not survive.
    $decl fk   $call with_facts (st, $call fn_ty_c (st, lk), mkey)
    $decl und  $do ($call put_snap (st, sn)) ($do ($set st.errs er0) 0)
    $decl ret2 $match fk (
        $case {$prop tag "func"} {
          $decl r    $call T.tval (fk.result)
          $decl rc   $if ($call T.occurs (r, pv))
                         ($call T.canon ($call T.close_var ($call T.drop_var (r, pv), pv))) r
          $decl ret3 $call T.t_func_x ($call T.tys.val (fk.params), rc, fk.frame, fk.rmut,
                         $call T.cints.val (fk.esc), $call T.cints.val (fk.marks))
        }.ret3,
        $case fk fty
      )
  }.ret2,
  $case fty fty
)

// What a function member's first pass is lowered against: inference's type for it, read
// off the module's type, when that is a function type with nothing left to solve; ⊥ when
// there is none, as there is none for a specialisation's module. Lowering *derives* a
// member's type, so a member reading itself while its body is lowered read ⊥ and had to be
// lowered again — 1,698 of a self-emit's 1,711 retries (PERF.md). Against inference's
// answer that read is settled, and the pass is kept when the type it derives is that type.
$decl seed_mod $func ($decl xs T.fields.node, $decl p "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, p)) ($call T.tval (xs.head.ty))
        ($call seed_mod ($call T.fields.val (xs.tail), p)),
  $case xs T.t_bot
)
$decl seed_field $func ($decl xs T.fields.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, nm)) ($call T.tval (xs.head.ty))
        ($call seed_field ($call T.fields.val (xs.tail), nm)),
  $case xs T.t_bot
)
$decl seed_ty $func ($decl st proto_lst, $decl path "", $decl nm "") {
  $decl mt  $call T.unroll ($call seed_mod ($call T.fields.val (st.imods), path))
  $decl ft  $match mt (
      $case {$prop tag "block"} $call seed_field ($call T.fields.val (mt.fields), nm),
      $case mt T.t_bot)
  $decl ret $match ft (
      $case {$prop tag "func"} $if ($call T.has_var (ft, 0)) T.t_bot ft,
      $case ft T.t_bot)
}.ret

$decl lower_prop_func $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                             $decl pn Pa.proto_node, $decl n Pa.proto_node) {
  $decl msave $call enter_mod_in (st, $call mod_name (st, m.path), m.file, m.isctx, m.bfile)
  $decl org   $call rg_off (st)
  // §4.10: a constructor's block is its members' receiver, as inference claims it.
  $decl rse   $call recv_enter (st, nm, pn)
  $decl pe0   $call later_members (st, $call mprops.val (m.props), nm, false,
                  $call benv.val (m.penv), $call pbinds.val (m.shadow),
                  $call mp_val (m.mix))
  $decl chk   $call no_caps (st, pe0, pn)
  // §4.10: a member that names its receiver captures it — capture 0, at the type the
  // module recorded — and a projection onto it is a closure over the target (`recv_wrap`).
  $decl rv    $call lc_rcv (9, $call find_rcv ($call rcv_list.val (st.recvs), m.id))
  $decl rn    $call rcv_name (rv, pn)
  $decl rt    $call rcv_ty (rv)
  $decl pe    $if ($call eq_str (rn, "")) pe0
                  ($call benv.cons ($call bind_ent (rn, "capture", 0, rt), pe0))
  // The defaults see the declaring name as the block (§4.10): the receiver's pointee.
  $decl dpe   $if ($call eq_str (rn, "")) pe0
                  ($call benv.cons ($call bind_ent (rn, "capture", 0, $call deref_ty (rt)), pe0))
  $decl ets   $if ($call eq_str (rn, "")) IR.ints.nil
                  ($call IR.ints.cons ($call intern (st, rt), IR.ints.nil))
  // The index is reserved before the body exists, because the body may name
  // this prop — §4.9 memoises before typing for exactly the same reason.
  $decl idx $call reserve_lifted (st)
  $decl rfn $set st.recvfns ($if ($call eq_str (rn, "")) ($call rcv_list.val (st.recvfns))
                ($call rcv_list.cons ($call rcv_ent (idx, rn, rt), st.recvfns)))
  $decl seed $call seed_ty (st, m.path, nm)
  $decl sd    $call P.not ($call T.same (seed, T.t_bot))
  $decl p0  $call note_prop (st, m.id, $call mdone (nm, "global", idx, seed, -1, -1))
  // §3.4: where a short call's omitted defaults are evaluated. Before the snapshot,
  // so a first pass that §5.5 rolls back does not take it with it.
  $decl fd    $call note_fdef (st, $call fdef_ent (idx, $call group_items ($call op (pn, 0)), pe,
                  $call mod_name (st, m.path), m.file, m.isctx, nm, m.bfile))
  // A prop that names itself has to be lowered twice, and the reason is the
  // one place lowering feels the absence of §5.5's knot: it *derives* types,
  // so while the body is being lowered its own result is not known yet and a
  // call to it types as ⊥. The first pass is only for that result — `join`
  // absorbs ⊥, so the body's type comes out right even though one node in it
  // does not — and the second is lowered against it.
  //
  // A prop that does not name itself is lowered once. Checking is a scan of
  // the body's free names, which lifting needs anyway.
  // Naming itself is the commonest reason the first pass is not usable, but
  // not the only one: a *group* of members that name each other has the same
  // problem, and the member reached first does not name itself at all. So the
  // question asked is the real one — did this body read anything whose type
  // was not settled yet — and `nplace` answers it for siblings and self
  // alike. `types.mpl`'s `show` and `show_fields` are such a group, and the
  // node the first pass left behind carried a placeholder into the backend,
  // where `cc` refused the C it produced.
  // DEFER.md: what inference knows of this member and lowering's derived type does not —
  // the parameters it frees and whether its result is root storage (`with_facts`).
  $decl mkey  $call concat ($call mod_name (st, m.path), $call concat (":", nm))
  $decl mfr   $call member_freed (st, mkey)
  $decl sn    $call take_snap (st)
  $decl er0   $call eval_diags (st.errs)
  $decl q0    $call places (st)
  $decl mf0   $set st.mfree mfr
  // In progress at depth `dx`; a read of an ancestor (a depth below it) defers the retry.
  $decl dx    $call strs.length ($call strs.val (st.lpstack), 0)
  $decl lpu   $set st.lpstack ($call strs.cons ($call int_to_str (idx),
                  $call strs.val (st.lpstack)))
  $decl om    $call P.ival (st.minread)
  $decl mr0   $set st.minread 1000000000
  $decl u00   $call P.ival (st.nunk)
  $decl lfa   $call lower_prop_body (st, pe, nm, pn, seed, $call prop_rank (m, nm), ets, dpe)
  // Seeded (`seed_ty`), the pass stands when the type it derives is the seed: lowered again
  // against that type, it would be this pass. Otherwise it goes, and the member is lowered
  // from ⊥ as it is without a seed, which is what the rest of this function expects.
  $decl miss  $and sd $call P.not ($call T.same ($call with_facts (st, $call fn_ty_c (st, lfa),
                  mkey), seed))
  $decl rb0   $if miss
      ($do ($call put_snap (st, sn))
           ($do ($set st.errs er0)
                ($do ($call note_prop (st, m.id, $call mdone (nm, "global", idx, T.t_bot, -1, -1)))
                     ($do ($set st.minread 1000000000) ($set st.mfree mfr)))))
      0
  $decl u0    $if miss ($call P.ival (st.nunk)) u00
  $decl lf0   $if miss
                  ($call lower_prop_body (st, pe, nm, pn, T.t_bot, $call prop_rank (m, nm), ets,
                       dpe))
                  lfa
  $decl mr1   $call P.ival (st.minread)
  // Lowered again when this member itself was read unsettled — a descendant read has been
  // answered by that descendant's own retry, and an ancestor's will redo this one — or
  // when something not in progress was.
  $decl again $if ($call lt (mr1, dx)) false
                  ($or $call eq_int (mr1, dx) $call lt (u0, $call P.ival (st.nunk)))
  // Everything the first pass built is discarded, exactly as a self-naming
  // `$prop` discards it: the siblings it lowered were lowered against this
  // member's placeholder, so their lifted bodies are wrong in the same way
  // and have to be built again too.
  // **Before the rollback**, because `fn_ty` reads `lf0`'s interned *indices*
  // and the rollback invalidates them — which is precisely the
  // `nth: index out of range` an earlier attempt at this hit. A `T.proto_ty` is
  // structural, so once it is out it survives, and the second pass re-interns
  // whatever it needs. The other two rollback sites need no such care: they
  // read `v0.ty` / `b0.val.ty`, which are already structural.
  $decl fty $call with_facts (st, $call fn_ty_c (st, lf0), mkey)
  // A retry drops the first pass's diagnostics with its tree: the second reports what is
  // wrong, and a self-taken trait (`self_knot`) is a placeholder the first cannot project.
  $decl und $if again ($do ($call put_snap (st, sn)) ($do ($set st.errs er0) 0)) 0
  $decl ftk $if ($and again $call T.bot_in (fty))
                ($call knot_func (st, m, nm, idx, pn, pe, fty, ets, dpe, mkey, sn, er0)) fty
  // Completed now that the body has given up its result type. The new entry
  // goes in front of the placeholder, which `find_mdone` therefore stops at.
  $decl p1  $call note_prop (st, m.id, $call mdone (nm, "global", idx, ftk, -1, -1))
  // A self-taken trait (`self_knot`): its placeholder in `fty` becomes the trait taken again,
  // which this member's now-known type lets `self_knot` close — `μR. trait{…}` — and the
  // second pass is lowered against that.
  $decl tv  $call find_ts ($call tsl.val (st.tself), idx)
  $decl fty1 $match tv (
      $case {$prop tag "cons"}
        $if ($and again $call T.occurs (ftk, tv.head.var))
            ($call T.subst (ftk, tv.head.var, $call ltrait_of (st, tv.head.blk, tv.head.qual, pn)))
            ftk,
      $case tv ftk)
  $decl p1b $if ($call T.same (fty1, ftk)) 0
                ($call note_prop (st, m.id, $call mdone (nm, "global", idx, fty1, -1, -1)))
  $decl mf1 $set st.mfree mfr
  $decl lf  $if again
      ($call lower_prop_body (st, pe, nm, pn, fty1, $call prop_rank (m, nm), ets, dpe))
      lf0
  $decl cg  $call ctor_reg (st, idx)
  $decl mf2 $set st.mfree strs.nil
  $decl mr2 $call P.ival (st.minread)
  $decl mrs $set st.minread ($if ($call lt (mr2, om)) mr2 om)
  $decl lpo $set st.lpstack ($call lp_pop ($call strs.val (st.lpstack)))
  $decl put $call put_lifted (st, idx, lf)
  $decl rsb $call recv_put (st, rse)
  $decl ret $call lres ($call IR.e_global ($call intern (st, fty1), idx), fty1)
  $decl rgb $set st.rgn org
  // Restored after the result is computed, not before: a nested `$import` inside
  // this member has already moved `curmod` on, and everything this member lowers
  // must still be attributed to it.
  $decl mrest $call leave_mod (st, msave)
}.ret

// A prop that is not a function: a literal or a prop-only block (§1.1). It has
// no index of its own — it is lowered afresh wherever it is named, which is
// also what keeps §9.3's node indices distinct.
// §5.5 in full, and the one place lowering needs it. A recursive data type is
// *inferred*, never declared, and the way to write one is a `$prop` whose value
// names itself through storage — prelude's `node` is
// `$union (nil, {… $decl tail $new node})`. Inference solves that knot and
// lowering normally reads the answer off its result; inside a specialised
// template there is no answer to read, because §4.9 made this body new. So the
// rule is applied here: the name takes a placeholder `R`, the body derives as
// `B(R)`, and the result is `μR. B(R)` — or simply `B`, when `R` did not occur.
// The `$func` literals a prop's value evaluates — inference's `prop_val_cap` walk: an
// `$overload`'s candidates, a `$union`'s first member, an `$impl`'s or `$override`'s base and
// override. Each is held to `no_caps` as a lone `$func` value is: this value is lowered afresh
// at every projection against the block's environment, so a capture would be read out of the
// projection's frame, which from a nested `$func` is the wrong one. The checker refuses these
// first; this is for what its scope-blind walk misses.
$fwd prop_val_fns
$decl prop_vals_fns $func ($decl xs Pa.nodes.node, $decl acc Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call prop_vals_fns ($call Pa.nodes.val (xs.tail), $call prop_val_fns (xs.head, acc)),
  $case xs acc
)
$decl prop_val_fns $func ($decl n Pa.proto_node, $decl acc Pa.nodes.node) $match n (
  $case {$prop tag "form"} {
    $decl k   n.keyword
    $decl ret $if ($call eq_str (k, "func")) ($call Pa.nodes.cons (n, acc))
      ($if ($call eq_str (k, "overload"))
           ($call prop_vals_fns ($call Pa.group_list ($call op (n, 0)), acc))
      ($if ($call eq_str (k, "union"))
           ($call prop_val_fns ($call Pa.nodes.nth ($call Pa.group_list ($call op (n, 0)), 0),
                acc))
      ($if ($call eq_str (k, "impl"))
           ($call prop_vals_fns ($call Pa.nodes.cons ($call op (n, 0),
               $call Pa.nodes.cons ($call op (n, 2), Pa.nodes.nil)), acc))
      ($if ($call eq_str (k, "override"))
           ($call prop_vals_fns ($call Pa.nodes.cons ($call op (n, 0),
               $call Pa.nodes.cons ($call op (n, 1), Pa.nodes.nil)), acc))
           acc))))
  }.ret,
  $case n acc
)
$decl no_caps_all $func ($decl st proto_lst, $decl pe benv.node, $decl xs Pa.nodes.node)
  $match xs (
  $case {$prop tag "cons"}
    $do ($call no_caps (st, pe, xs.head))
        ($call no_caps_all (st, pe, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)

// §4.10: an `$overload` member's candidates capture the receiver as a lone member does,
// and the overload is resolved at the call, so its value is lowered where the projection
// stands with the receiver in a fresh slot of that frame (`mode` 1): each candidate a
// closure over it, and the one a call chooses taken out of the group (`pick_at`). With no
// projection to say what the receiver is — a block's props lowered with it, for their
// types — it is lowered as a type-only position over an unread slot (`mode` 0), and a
// bare name reaching it is refused, as `bare_recv` refuses a lone member (`mode` 2). Any
// other prop's value is lowered as it always was (`mode` -1).
$decl ov_res $func ($decl en benv.node, $decl md 0, $decl sl 0, $decl rt T.proto_ty,
                    $decl cp IR.proto_expr, $decl nm "")
  { $decl env en  $decl mode md  $decl slot sl  $decl ty rt  $decl cap cp  $decl name nm }
$decl ov_rbind $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                      $decl pn Pa.proto_node, $decl n Pa.proto_node) {
  $decl px  $call P.ival (st.prx)
  $decl clr $set st.prx 0
  $decl pe  $call benv.val (m.penv)
  $decl rv  $if ($call is_form (pn, "overload"))
                ($call lc_rcv (9, $call find_rcv ($call rcv_list.val (st.recvs), m.id)))
                rcv_list.nil
  $decl rn  $call rcv_name (rv, pn)
  $decl rt  $call rcv_ty (rv)
  $decl unit $call IR.e_unit ($call intern (st, T.t_unit))
  $decl ret $if ($call eq_str (rn, "")) ($call ov_res (pe, -1, 0, T.t_bot, unit, ""))
      ($if ($call eq_int (px, 1)) {
        $decl cap  $call recv_cap (st, $call lres ($call IR.eval (st.pr_raw),
                       $call T.tval (st.pr_rawty)),
                       $call lres ($call IR.eval (st.pr_tgt), $call T.tval (st.pr_tgtty)),
                       st.pr_x, rt)
        $decl sl   $call fresh_slot (st, $call intern (st, rt))
        $decl used $set st.prcv 3
        $decl ret2 $call ov_res ($call benv.cons ($call bind_ent (rn, "local", sl, rt), pe), 1,
                       sl, rt, cap, rn)
      }.ret2 {
        $decl bad  $if ($call eq_int (px, 2))
                       ($call err (st, $call concat ("'", $call concat (nm,
                           "' names its receiver, so it is reached through it (§4.10)")), n))
                   ($if ($call eq_int (px, 4))
                       ($call err (st, $call concat ("'", $call concat (nm,
                           "' is an $overload naming its receiver, which a trait object's table cannot hold yet (§6)")),
                           n)) 0)
        $decl ret2 $call ov_res ($call benv.cons ($call bind_ent (rn, "local",
                       $call P.ival (st.nslots), rt), pe),
                       $if ($or $call eq_int (px, 2) $call eq_int (px, 4)) 2 0, 0, rt,
                       unit, rn)
      }.ret2)
}.ret
$decl proto_ovres $call ov_res (benv.nil, -1, 0, T.t_bot, IR.proto_expr, "")
$decl ov_lower $func ($decl st proto_lst, $decl rb proto_ovres, $decl pn Pa.proto_node) {
  $decl o   $call P.bval (st.ovfn)
  $decl s   $set st.ovfn ($call P.not ($call eq_int (rb.mode, -1)))
  $decl ret $if ($or $call eq_int (rb.mode, 1) $call eq_int (rb.mode, -1))
                ($call lval ($call lower (st, rb.env, pn, false)))
                ($call lval ($call type_only (st, rb.env, pn)))
  $decl r   $set st.ovfn o
}.ret
// The value with its receiver's slot set first, when it took one; nothing, once a bare name
// reaching it has been refused (`mode` 2).
$decl ov_bound $func ($decl st proto_lst, $decl rb proto_ovres, $decl ty T.proto_ty,
                      $decl v IR.proto_expr)
  $if ($call eq_int (rb.mode, 1)) {
    $decl bt   $call T.t_block ($call T.fields.cons ($call T.field (rb.name, rb.ty),
                   T.fields.nil), T.props.nil)
    $decl blk  $call IR.e_block ($call intern (st, bt),
                   $call IR.bslots.cons ($call IR.bslot (rb.slot, rb.cap), IR.bslots.nil))
    $decl ret2 $call IR.e_do ($call intern (st, ty), blk, v)
  }.ret2 ($if ($call eq_int (rb.mode, 2)) ($call IR.e_unit ($call intern (st, ty))) v)

$decl lower_prop_value $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                              $decl pn Pa.proto_node, $decl n Pa.proto_node) {
  $decl msave $call enter_mod_in (st, $call mod_name (st, m.path), m.file, m.isctx, m.bfile)
  $decl rb    $call ov_rbind (st, m, nm, pn, n)
  $decl pe0   $call benv.val (m.penv)
  $decl chk   $call no_caps_all (st, pe0, $call prop_val_fns (pn, Pa.nodes.nil))
  $decl pe    rb.env
  $decl self  $call mem_str ($call free_names (pn, strs.nil), nm)
  $decl pv    $call fresh_var (st)
  $decl p0    $call note_prop (st, m.id, $call mdone (nm, "pend", pv, T.t_bot, -1, -1))
  $decl sn    $call take_snap (st)
  $decl v0    $call ov_lower (st, rb, pn)
  $decl und   $if self ($call put_snap (st, sn)) 0
  $decl ty    $if ($call T.occurs (v0.ty, pv)) ($call T.close_var (v0.ty,
      pv)) ($call T.tval (v0.ty))
  $decl gd $if ($call T.unguarded_rec (ty))
      ($call err (st, $call concat (
          "this recursive prop has no layout: it recurs through a value, not storage. Write $new at the recursive position (§5.5). Derived ",
          $call T.show (ty)), n))
      0
  // Tied: the knot is closed, so a self-reference in the second pass gets
  // the real type rather than the placeholder. Lowering again is what puts
  // that type on the nodes *inside* the body, whose indices were handed out
  // while the placeholder stood.
  $decl p1 $call note_prop (st, m.id, $call mdone (nm, "tied", 0, ty, v0.mod, v0.tmpl))
  $decl v  $if self ($call ov_lower (st, rb, pn)) v0
  // Remembered as what it *is*: re-lowering would build a second module or
  // register the template twice, and then two mentions of one name would
  // name two different things.
  $decl p2    $call note_prop (st, m.id, $call mdone (nm, "value", 0, ty, v.mod, v.tmpl))
  $decl ret   $call lres4 ($call ov_bound (st, rb, ty, v.ir), ty, v.mod, v.tmpl)
  $decl mrest $call leave_mod (st, msave)
}.ret

// §4.9: a template has no runtime value at all, so it is registered once and
// remembered — registering it twice would make two templates of one, and every
// `$specialize` of the second would emit its own copy of everything.
$decl lower_prop_tmpl $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                             $decl pn Pa.proto_node, $decl n Pa.proto_node) {
  $decl pe $call benv.val (m.penv)
  $decl gs $call generic_names ($call op (pn, 0), strs.nil)
  // The template's stable key: the module it is written in, and its member name.
  $decl tid $call fresh_tmpl (st, gs, $call op (pn, 1), pe,
                $call concat ($call mod_name (st, m.path), $call concat ("_", nm)), m.file, "", pn)
  $decl p1  $call note_prop (st, m.id, $call mdone (nm, "tmpl", 0, T.t_unit, -1, tid))
  $decl ret   $call lres4 ($call IR.e_block ($call intern (st, T.t_unit), IR.bslots.nil),
                T.t_unit, -1, tid)
}.ret

// §3.3 makes a file a block, so a module's members are `$decl`s — one cell
// each, initialised once in source order (§4.10), which is a thunk. That is
// the whole difference from a `$prop`, whose value is compile-time and is
// lowered afresh wherever it is named.
$decl tbody $func ($decl v proto_lres, $decl ss IR.ints.node) { $decl val v  $decl slots ss }

// A member's body lowered as a thunk body, with the enclosing frame put aside
// and restored — so it can be done twice and the second result used.
$decl thunk_body $func ($decl st proto_lst, $decl pe benv.node, $decl pn Pa.proto_node,
                        $decl nm "") {
  $decl o   $call slots_push (st)
  // DEFER.md example 12, as a member: the item is `$decl nm pn`, and the owner walk wants it.
  $decl sp  $call P.span_of (pn)
  $decl v   $if ($or $call Pa.storage_defers (pn) $call ctor_in (st, pe, pn))
                ($call lval ($call top_item (st, pe, $call Pa.n_form ("decl", $call Pa.nodes.cons (
                     $call Pa.n_name (nm, sp.line, sp.col), $call Pa.nodes.cons (pn, Pa.nodes.nil)),
                     sp.line, sp.col))))
                ($call lval ($call lower (st, pe, pn, true)))
  $decl r   $call tbody (v, $call take_slots (st))
  $decl b   $call restore_slots (st, o)
  $decl ret r
}.ret

$decl lower_prop_thunk $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                              $decl pn Pa.proto_node, $decl n Pa.proto_node) {
  $decl msave $call enter_mod_in (st, $call mod_name (st, m.path), m.file, m.isctx, m.bfile)
  // A member is a function of its own, lowered wherever it is first reached — which may be
  // inside a constructor's call, so the constructor's region is put aside (`rg_off`), as
  // every other boundary that lowers a body does; reached there, `proto_st`'s `$new`s were
  // placed in its caller's region.
  $decl org   $call rg_off (st)
  $decl pe   $call later_members (st, $call mprops.val (m.props), nm, false,
                 $call benv.val (m.penv), $call pbinds.val (m.shadow),
                  $call mp_val (m.mix))
  $decl chk $call no_caps (st, pe, pn)
  $decl idx $call reserve_lifted (st)
  // §5.5 again, and for the same reason as a `$prop`: a module's members are
  // where recursive *data* is written — `types.mpl`'s `proto_ty` is a
  // top-level `$decl` whose `$union` names itself — and inside a module
  // lowering derives rather than reads, so the knot is tied here. The index
  // is reserved for a self *call*; the placeholder is for a self *type*.
  // A member that names itself is lowered **twice**, and it is the same
  // reason a self-naming `$prop` function is: lowering derives rather than
  // solves, so during the first pass the member's own type is §5.5's
  // placeholder — and not only its result. Every node inside that reached it
  // holds the placeholder too, and a node's type is an interned *index*, so
  // those cannot be revised afterwards. Closing the knot and lowering again
  // is what gives them the real type. The first pass exists only to find it.
  $decl self $call mem_str ($call free_names (pn, strs.nil), nm)
  $decl pv   $call fresh_var (st)
  $decl p0   $call note_prop (st, m.id, $call mdone (nm, "global", idx, $call T.t_var (pv), -1, -1))
  $decl rs   $call recv_enter (st, nm, pn)
  $decl sn   $call take_snap (st)
  // A self-naming member's first pass is rolled back and done again, so while it runs it is
  // in progress as a `$func` member is (`lpstack`): a function lowered beneath it that reads
  // it reads an ancestor, which `lower_prop_func` leaves to that ancestor. As a read of
  // something not in progress it retried, and every member around it with it — 31 retries
  // of `types.mpl`'s `same` group under `proto_ty`, none of which could settle the read.
  // Such a read reaches no member outside the pass, so none is passed on (`minread`).
  $decl dt   $call strs.length ($call strs.val (st.lpstack), 0)
  $decl om   $call P.ival (st.minread)
  $decl lpu  $if self ($do ($set st.lpstack ($call strs.cons ($call int_to_str (idx),
                 $call strs.val (st.lpstack)))) 0) 0
  $decl b0   $call thunk_body (st, pe, pn, nm)
  $decl lpo  $if self ($do ($set st.lpstack ($call lp_pop ($call strs.val (st.lpstack)))) 0) 0
  $decl mr1  $call P.ival (st.minread)
  $decl mrs  $if ($and self $call P.not ($call lt (mr1, dt))) ($set st.minread om) 0
  $decl und  $if self ($call put_snap (st, sn)) 0
  $decl t    $if ($call T.occurs (b0.val.ty, pv)) ($call T.close_var (b0.val.ty, pv))
                 ($call T.tval (b0.val.ty))
  $decl gd   $if ($call T.unguarded_rec (t))
      ($call err (st, $call concat (
          "this recursive member has no layout: it recurs through a value, not storage. Write $new at the recursive position (§5.5). Derived ",
          $call T.show (t)), n))
      0
  $decl p1   $call note_prop (st, m.id, $call mdone (nm, "global", idx, t,
                 b0.val.mod, b0.val.tmpl))
  $decl bd  $if self ($call thunk_body (st, pe, pn, nm)) b0
  $decl rb  $call recv_put (st, rs)
  $decl vty $call intern (st, t)
  // A member, so exported (§4.14): an importer projects it and reads its static.
  $decl f    $call IR.fn_p (nm, IR.ints.nil, vty, $call IR.ints.val (bd.slots), bd.val.ir,
                  false, true, IR.ints.nil, $call P.sval (st.curfile),
                  $call prop_rank (m, nm), true, $call P.sval (st.curmod))
  $decl put   $call put_lifted (st, idx, f)
  $decl cg    $call ctor_alias (st, idx, bd.val.ir, t)
  $decl ret   $call lres4 ($call IR.e_global (vty, idx), t, bd.val.mod, bd.val.tmpl)
  $decl rgb   $set st.rgn org
  $decl mrest $call leave_mod (st, msave)
}.ret

// ------------------------------------------------- a member's own dependencies first
//
// **A member reached inside another's first pass is thrown away with it.** §5.5's retry
// (`lower_prop_func`) rolls back everything lowered since its snapshot, not only what read
// the member being retried: `types.mpl`'s `show_to` reaches `sort_key`, which reaches the
// rendering cache's helpers, and each retry of the `show` group lowered those helpers again.
// The language server's 3,848 member functions took 10,319 member lowerings. So when a
// `$func` member of an imported module is lowered, the members its strongly connected
// component names outside itself (`ext`) are lowered first, outside its snapshot. None of
// them can reach the component back, so none reads it unsettled, and each would have been
// lowered inside the pass anyway; a module lowers every member (`force_props`), so only the
// order changes — which is all an on-demand projection ever chose. A block's or a
// specialisation's module lowers a member only when it is projected, so it is left alone
// (`eager_mod`).
//
// The components come from the members' source (`Pa.free_names`; a name that is a local
// only adds an edge), by Tarjan's walk over member positions, once per module (`mod_scc_memo`).
// If an edge is missed the nested projection lowers the member as before, and `lower_prop`
// finds it done: the order is only ever a matter of time.
$decl eager_mod $func ($decl m proto_mod) {
  $decl n   $call len (m.path)
  $decl ret $if ($call lt (4, n))
                ($call eq_str ($call slice (m.path, $call isub (n, 4), n), ".mpl")) false
}.ret
// The module as it is now: `note_prop` rebuilds the entry, so one read earlier is stale.
$decl cur_mod $func ($decl st proto_lst, $decl m proto_mod) {
  $decl ms  $call find_mod_st (st, m.id)
  $decl ret $match ms ($case {$prop tag "cons"} ms.head, $case ms m)
}.ret
$decl is_func_src $func ($decl src mprops.node) $match src (
  $case {$prop tag "cons"} ($call is_form (src.head.node, "func")),
  $case src false
)
$decl not_lowered $func ($decl m proto_mod, $decl y "")
  $call mdones.is_nil ($call find_mdone_m (m, y))

// One module's walk: its members' names, sources and the names each source mentions
// (`fnms`, `Pa.free_names`, found once: the walk and `sg_ext` both read them) by position,
// Tarjan's arrays, and `ctr` holding the next index, the next component and the stack's
// height. All of it but `comp` is given back once the components are found (`sg_free`).
$decl sgraph $func ($decl nm $call array (0, ""), $decl ss $call array (0, mprops.node),
                    $decl ix $call array (0, 0), $decl lo $call array (0, 0),
                    $decl on $call array (0, 0), $decl cp $call array (0, 0),
                    $decl sk $call array (0, 0), $decl ct $call array (0, 0), $decl mx mp_none,
                    $decl fn $call array (0, Pa.pstrs.node))
  { $decl names nm  $decl srcs ss  $decl idx ix  $decl low lo  $decl onst on  $decl comp cp
    $decl stk sk  $decl ctr ct  $decl mix mx  $decl fnms fn }
$decl proto_sgraph $call sgraph ($call array (0, ""), $call array (0, mprops.node),
    $call array (0, 0), $call array (0, 0), $call array (0, 0), $call array (0, 0),
    $call array (0, 0), $call array (0, 0), mp_none, $call array (0, Pa.pstrs.node))
$decl sg_fill $func ($decl g proto_sgraph, $decl xs mprops.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($set ($call at (g.names, i)) xs.head.name)
        ($do ($set ($call at (g.srcs, i)) xs)
             ($do ($set ($call at (g.fnms, i)) ($call Pa.free_names (xs.head.node, Pa.pstrs.nil)))
                  ($call sg_fill (g, $call mprops.val (xs.tail), $call add (i, 1))))),
  $case xs g
)
$decl sg_new $func ($decl m proto_mod) {
  $decl ps  $call mprops.val (m.props)
  $decl n   $call mprops.length (ps, 0)
  $decl g   $call sgraph ($call array (n, ""), $call array (n, mprops.node),
                $call array (n, -1), $call array (n, 0), $call array (n, 0), $call array (n, -1),
                $call array (n, 0), $call array (3, 0), $call mp_val (m.mix),
                $call array (n, Pa.pstrs.node))
  $decl ret $call sg_fill (g, ps, 0)
}.ret
// The names member `v`'s source mentions.
$decl sg_names $func ($decl g proto_sgraph, $decl v 0) $call Pa.pstrs.val ($call at (g.fnms, v))
$decl sg_free_fnms $func ($decl g proto_sgraph, $decl i 0)
  $if ($call lt (i, $call alen (g.fnms)))
      ($do ($call Pa.pstrs.free ($call at (g.fnms, i))) ($call sg_free_fnms (g, $call add (i, 1))))
      0
$decl sg_free $func ($decl g proto_sgraph) {
  $decl a   $call sg_free_fnms (g, 0)
  $decl b   $do ($call P.raw_free ($call P.array_ptr (g.fnms)))
                ($do ($call P.raw_free ($call P.array_ptr (g.names)))
                     ($call P.raw_free ($call P.array_ptr (g.srcs))))
  $decl c   $do ($call P.raw_free ($call P.array_ptr (g.idx)))
                ($do ($call P.raw_free ($call P.array_ptr (g.low)))
                     ($call P.raw_free ($call P.array_ptr (g.onst))))
  $decl ret $do ($call P.raw_free ($call P.array_ptr (g.stk)))
                ($call P.raw_free ($call P.array_ptr (g.ctr)))
}.ret
$decl sg_pos $func ($decl g proto_sgraph, $decl f "") ($call mp_find (g.mix, f)).pos
$decl imin $func ($decl a 0, $decl b 0) $if ($call lt (a, b)) a b
$decl sg_pop $func ($decl g proto_sgraph, $decl v 0, $decl c 0) {
  $decl h   $call isub ($call at (g.ctr, 2), 1)
  $decl w   $call P.ival ($call at (g.stk, h))
  $decl s1  $set ($call at (g.ctr, 2)) h
  $decl s2  $set ($call at (g.onst, w)) 0
  $decl s3  $set ($call at (g.comp, w)) c
  $decl ret $if ($call eq_int (w, v)) 0 ($call sg_pop (g, v, c))
}.ret
$fwd sg_visit
$decl sg_edges $func ($decl g proto_sgraph, $decl v 0, $decl fs Pa.pstrs.node) $match fs (
  $case {$prop tag "cons"} {
    $decl w   $call sg_pos (g, fs.head)
    $decl d   $if ($call lt (w, 0)) 0
                  ($if ($call lt ($call at (g.idx, w), 0))
                       ($do ($call sg_visit (g, w))
                            ($set ($call at (g.low, v)) ($call imin ($call at (g.low, v),
                                                                     $call at (g.low, w)))))
                       ($if ($call eq_int ($call at (g.onst, w), 1))
                            ($set ($call at (g.low, v)) ($call imin ($call at (g.low, v),
                                                                     $call at (g.idx, w))))
                            0))
    $decl ret $call sg_edges (g, v, $call Pa.pstrs.val (fs.tail))
  }.ret,
  $case fs 0
)
$decl sg_visit $func ($decl g proto_sgraph, $decl v 0) {
  $decl k   $call P.ival ($call at (g.ctr, 0))
  $decl s1  $set ($call at (g.idx, v)) k
  $decl s2  $set ($call at (g.low, v)) k
  $decl s3  $set ($call at (g.ctr, 0)) ($call add (k, 1))
  $decl h   $call P.ival ($call at (g.ctr, 2))
  $decl s4  $set ($call at (g.stk, h)) v
  $decl s5  $set ($call at (g.ctr, 2)) ($call add (h, 1))
  $decl s6  $set ($call at (g.onst, v)) 1
  $decl e   $call sg_edges (g, v, $call sg_names (g, v))
  $decl ret $if ($call eq_int ($call at (g.low, v), $call at (g.idx, v))) {
      $decl c    $call P.ival ($call at (g.ctr, 1))
      $decl s7   $set ($call at (g.ctr, 1)) ($call add (c, 1))
      $decl ret2 $call sg_pop (g, v, c)
    }.ret2 0
}.ret
$decl sg_all $func ($decl g proto_sgraph, $decl v 0)
  $if ($call lt (v, $call alen (g.idx)))
      ($do ($if ($call lt ($call at (g.idx, v), 0)) ($call sg_visit (g, v)) 0)
           ($call sg_all (g, $call add (v, 1))))
      g
// Each component's `$func` members named outside it, by component, once each.
$decl sg_ext_names $func ($decl g proto_sgraph, $decl x $call array (0, strs.node), $decl v 0,
                          $decl fs Pa.pstrs.node) $match fs (
  $case {$prop tag "cons"} {
    $decl w   $call sg_pos (g, fs.head)
    $decl c   $call P.ival ($call at (g.comp, v))
    $decl d   $if ($or $call lt (w, 0)
                   $or $call eq_int ($call at (g.comp, w), c)
                   $or $call not ($call is_func_src ($call mprops.val ($call at (g.srcs, w))))
                       $call mem_str ($call strs.val ($call at (x, c)), fs.head)) 0
                  ($do ($set ($call at (x, c)) ($call strs.cons (fs.head,
                            $call strs.val ($call at (x, c))))) 0)
    $decl ret $call sg_ext_names (g, x, v, $call Pa.pstrs.val (fs.tail))
  }.ret,
  $case fs 0
)
$decl sg_ext $func ($decl g proto_sgraph, $decl x $call array (0, strs.node), $decl v 0)
  $if ($call lt (v, $call alen (g.idx)))
      ($do ($call sg_ext_names (g, x, v, $call sg_names (g, v)))
           ($call sg_ext (g, x, $call add (v, 1))))
      x

// A module's components, kept by path and member count (the source never changes), and per
// component the run (`lower_epoch`) in which its `ext` was last found all lowered — after
// which it is not looked at again in that run. A rollback can undo one of them; it is then
// lowered when it is projected, as it always was.
$decl lower_epoch $mut $alloc 0
$decl sent $func ($decl k "", $decl cp $call array (0, 0), $decl x $call array (0, strs.node),
                  $decl fl $call array (0, 0))
  { $decl key k  $decl comp cp  $decl ext x  $decl full fl }
$decl proto_sent $call sent ("", $call array (0, 0), $call array (0, strs.node),
    $call array (0, 0))
$decl sents      $specialize P.slist proto_sent
$decl mod_scc_memo   $call array (509, sents.node)
$decl sm_scan $func ($decl xs sents.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) xs ($call sm_scan ($call sents.val (xs.tail), k)),
  $case xs xs
)
$decl mod_sccs $func ($decl m proto_mod) {
  $decl k   $call concat (m.path, $call concat ("\t",
                $call int_to_str ($call mprops.length ($call mprops.val (m.props), 0))))
  $decl b   $call mod ($call T.key_hash (k), 509)
  $decl f   $call sm_scan ($call sents.val ($call at (mod_scc_memo, b)), k)
  $decl ret $match f (
      $case {$prop tag "cons"} f.head,
      $case f {
        $decl g    $call sg_all ($call sg_new (m), 0)
        $decl nc   $call P.ival ($call at (g.ctr, 1))
        $decl x    $call sg_ext (g, $call array (nc, strs.node), 0)
        $decl e    $call sent (k, g.comp, x, $call array (nc, 0))
        $decl fr   $call sg_free (g)
        $decl put  $set ($call at (mod_scc_memo, b))
                       ($call sents.cons (e, $call sents.val ($call at (mod_scc_memo, b))))
        $decl ret2 e
      }.ret2
    )
}.ret

// Each member named in `ns` and not lowered yet, lowered (`m` read again after each);
// whether any was.
$decl pre_each $func ($decl st proto_lst, $decl m proto_mod, $decl ns strs.node,
                      $decl n Pa.proto_node, $decl any P.boolean) $match ns (
  $case {$prop tag "cons"}
    $if ($call not_lowered (m, ns.head))
        ($do ($call lower_prop (st, m.id, ns.head, n))
             ($call pre_each (st, $call cur_mod (st, m), $call strs.val (ns.tail), n, true)))
        ($call pre_each (st, m, $call strs.val (ns.tail), n, any)),
  $case ns any
)
$decl pre_lower $func ($decl st proto_lst, $decl m proto_mod, $decl x "", $decl n Pa.proto_node) {
  $decl e   $call mod_sccs (m)
  $decl v   $call mp_find (m.mix, x)
  $decl ep  $call P.ival (lower_epoch)
  $decl c   $if ($call lt (v.pos, 0)) -1 ($call P.ival ($call at (e.comp, v.pos)))
  $decl ret $if ($or $call lt (c, 0) $call eq_int ($call at (e.full, c), ep)) false {
    $decl any  $call pre_each (st, m, $call strs.val ($call at (e.ext, c)), n, false)
    $decl mark $if any 0 ($set ($call at (e.full, c)) ep)
    $decl ret2 any
  }.ret2
}.ret
$decl member_func $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                         $decl pn Pa.proto_node, $decl n Pa.proto_node)
  $if ($and $call eager_mod (m) $call pre_lower (st, m, nm, n))
      ($call lower_prop (st, m.id, nm, n))
      ($call lower_prop_func (st, m, nm, pn, n))

$decl lower_prop_ast $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                            $decl pn Pa.proto_node, $decl n Pa.proto_node, $decl kd "")
  $if ($call is_form (pn, "template")) ($call lower_prop_tmpl (st, m, nm, pn, n))
      ($if ($call is_form (pn, "func")) ($call member_func (st, m, nm, pn, n))
           ($if ($call eq_str (kd, "decl")) ($call lower_prop_thunk (st, m, nm, pn, n))
                ($call lower_prop_value (st, m, nm, pn, n))))

$decl lower_prop_new $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                            $decl n Pa.proto_node) {
  $decl f $call mprops.val (($call mp_find (m.mix, nm)).rest)
  // INCREMENTAL.md 3c: another file's module's member, lowered here, is a request.
  $decl rx  $call rq_cross (st, m.file)
  $decl rq  $if rx ($do ($call rq_note (st, $call rq_ent ("M", m.path, nm, 0, T.tys.nil)))
                ($call rq_in (st))) 0
  $decl ret $match f (
      $case {$prop tag "cons"} ($call lower_prop_ast (st, m, nm, f.head.node, n, f.head.kind)),
      $case f ($call lres ($call IR.e_unit ($call err (st, $call concat ("no field '",
          $call concat (nm, "'")), n)), T.t_bot))
    )
  $decl rqo $if rx ($call rq_out (st)) 0
}.ret

// A prop whose value is compile-time only — a template, or a module with no
// layout. There is nothing to rebuild but the node itself (§9.3 gives each its
// own index), and rebuilding the *identity* would be wrong.
$decl prop_const $func ($decl st proto_lst, $decl d proto_mdone) {
  $decl t $call T.tval (d.ty)
  $decl ret $call lres4 ($call IR.e_block ($call intern (st, t), IR.bslots.nil), t,
               d.mod, d.tmpl)
}.ret

// A `$union`-valued prop projected a second time. §9.3 gives every node its own
// index, so the tree cannot be shared and something has to be built — but the
// *type* is settled, and for a `$union` deriving it is the whole expense:
// `union_ty` lowers every member to read its type off, and a prop that names
// itself pays §5.5's two passes on top. §4.8a makes the value the **first
// member alone**, and §5.7 never evaluates the ones after it, so a replay
// lowers one member against the join the memo already holds.
//
// Re-deriving it in full is correct and unaffordable: it took `front.mpl` from
// 0.60 GB to 2.67 GB of `P.list` cons cells and over the cap, because prelude's
// `node` is projected at every list operation in the program.
$decl replay_union $func ($decl st proto_lst, $decl m proto_mod,
                          $decl pn Pa.proto_node, $decl d proto_mdone) {
  $decl pe  $call benv.val (m.penv)
  $decl ms  $call group_items ($call op (pn, 0))
  $decl fst $call lval ($call lower (st, pe, $call Pa.nodes.nth (ms, 0), false))
  $decl ty  $call T.tval (d.ty)
  $decl ir  $if ($call T.same (ty, fst.ty)) fst.ir
                ($call IR.e_copy ($call intern (st, ty), fst.ir))
  $decl ret   $call lres4 (ir, ty, d.mod, d.tmpl)
}.ret

// A prop lowered once already and named again. Everything but a `$union` is
// rebuilt by lowering its source afresh, which is what the first projection
// did — cheap for a literal, and required for a block with fields, whose
// `$decl`s take slots in *this* frame and so cannot be copied from another.
$decl lower_prop_replay $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                               $decl n Pa.proto_node, $decl d proto_mdone) {
  $decl f $call mprops.val (($call mp_find (m.mix, nm)).rest)
  $decl ret $match f (
      $case {$prop tag "cons"}
        ($if ($call is_form (f.head.node, "union"))
             ($call replay_union (st, m, f.head.node, d))
             ($call lower_prop_ast (st, m, nm, f.head.node, n, f.head.kind))),
      $case f ($call lres ($call IR.e_unit ($call err (st, $call concat ("no field '",
          $call concat (nm, "'")), n)), T.t_bot))
    )
}.ret

// Whether a module's members are lowered on first projection: a specialisation's or a block
// literal's, named by a key, not a file's, which its load lowers whole.
$decl lazy_mod $func ($decl m proto_mod) {
  $decl n   $call len (m.path)
  $decl ret $if ($call lt (n, 4)) true
                ($call not ($call eq_str ($call slice (m.path, $call isub (n, 4), n), ".mpl")))
}.ret
$decl lower_prop_in $func ($decl st proto_lst, $decl m proto_mod, $decl nm "",
                           $decl n Pa.proto_node) {
  // What the projection asked (`prcv_ask`), for this prop's value alone: taken here, so
  // nothing lowered on the way reads it, and put aside again once the value is made.
  $decl px0 $set st.prx ($call P.ival (st.prcv))
  $decl px1 $set st.prcv 0
  $decl d $call find_mdone_m (m, nm)
  $decl rq  $match d (
      $case {$prop tag "cons"}
        $if ($and $call rq_cross (st, m.file) $call lazy_mod (m))
            ($call rq_again (st, $call rq_ent ("M", m.path, nm, 0, T.tys.nil))) 0,
      $case d 0)
  $decl ret $match d (
      $case {$prop tag "cons"}
        ($if ($call eq_str (d.head.kind, "global")) ($call prop_global (st, d.head))
        ($if ($or $call eq_str (d.head.kind, "tmpl") $call eq_str (d.head.kind, "tied"))
             ($call prop_const (st, d.head))
             ($if ($call eq_str (d.head.kind, "value"))
                  ($if ($call empty_val (d.head.ty)) ($call prop_const (st, d.head))
                       ($call lower_prop_replay (st, m, nm, n, d.head)))
                  // §5.5: the name stands for `R` while its own body is derived,
                  // and the binder is discharged when that finishes. The tree is
                  // a placeholder too — a prop can only reach itself from a
                  // type-only position (§5.7), which is never evaluated.
                  // The *type* is the placeholder, because that is what §5.5's
                  // knot is tied on; the node's own type index is not, because
                  // the node is discarded and a placeholder is not a layout.
                  ($do ($call bump_place (st))
                       ($call lres ($call IR.e_unit ($call intern (st, T.t_unit)),
                           $call T.t_var (d.head.idx))))))),
      $case d ($call lower_prop_new (st, m, nm, n))
    )
  $decl px2 $set st.prx 0
}.ret

$decl lower_prop $func ($decl st proto_lst, $decl mid 0, $decl nm "", $decl n Pa.proto_node) {
  $decl ms $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} ($call lower_prop_in (st, ms.head, nm, n)),
      $case ms ($call lres ($call IR.e_unit ($call err (st,
          "this block's props were not lowered in this file", n)), T.t_bot))
    )
}.ret

// --------------------------------------------------------------------- blocks
//
// §3.3: a block's value is its `$decl` slots in layout order; `$prop` occupies
// no space but its *value* is part of the block's type (§4.10), which is the
// only place a value appears in a type; and a non-`$decl` expression runs for
// effect and is discarded.
//
// Effects are kept in order by folding each one into the next slot's
// initializer as a `$do` — which is exactly what `$do` is for (§4.8b) and costs
// no tail position, since a slot initializer is not in one anyway.

// A deferral's environment `env` with each frame value it names (`ns`) copied into the
// constructor's region and rebound there (`rgcell`), and the copies, as effects run where the
// deferral is registered, on `pend` (newest first).
$decl rl_res $func ($decl en benv.node, $decl pd IR.exprs.node) { $decl env en  $decl pend pd }
$decl rg_reloc $func ($decl st proto_lst, $decl e benv.node, $decl ns Pa.pstrs.node,
                      $decl env benv.node, $decl pend IR.exprs.node) $match ns (
  $case {$prop tag "cons"} {
    $decl f    $call lookup (e, ns.head)
    $decl k    $if f.hit f.bnd.kind ""
    $decl loc  $or $call eq_str (k, "local") $call eq_str (k, "capture")
    $decl ret2 $if loc {
        $decl bt   $call T.tval (f.bnd.ty)
        $decl id   $call intern (st, bt)
        $decl ir   $if ($call eq_str (k, "local")) ($call IR.e_local (id, f.bnd.slot))
                       ($call IR.e_capture (id, f.bnd.slot))
        $decl sv   $call rg_save (st, bt, ir)
        $decl ret3 $call rg_reloc (st, e, $call Pa.pstrs.val (ns.tail), $call benv.cons (
                       $call bind_ent (ns.head, "rgcell", sv.k, bt), env),
                       $call IR.exprs.cons (sv.ir, pend))
      }.ret3 ($call rg_reloc (st, e, $call Pa.pstrs.val (ns.tail), env, pend))
  }.ret2,
  $case ns ($call rl_res (env, pend))
)

$decl blk_acc $func ($decl sl IR.bslots.node, $decl fl T.fields.node, $decl pr T.props.node,
                     $decl en benv.node, $decl pd IR.exprs.node)
  { $decl slots sl  $decl flds fl  $decl prps pr  $decl env en  $decl pend pd }

$decl proto_blk $call blk_acc (IR.bslots.nil, T.fields.nil, T.props.nil, benv.nil, IR.exprs.nil)

// Fold the effects that ran before this initializer into it, innermost first.
$decl with_pending $func ($decl pd IR.exprs.node, $decl e IR.proto_expr, $decl t 0) $match pd (
  $case {$prop tag "cons"}
    $call with_pending ($call IR.exprs.val (pd.tail), $call IR.e_do (t, pd.head, e), t),
  $case pd e
)

$fwd lower_items



// DEFER.md step 4: which `allocator` binding storage came from, so `$free` can insist on
// the same one. A binding's identity is its kind, slot and name — the root's is a prim's.
$decl alloc_ident $func ($decl e benv.node) {
  $decl f   $call lookup (e, "allocator")
  $decl b   f.bnd
  // One allocation, its parts given back (`Pa.site_key`'s way).
  $decl ret $if f.hit {
      $decl sl   $call int_to_str (b.slot)
      $decl xs   $array (b.kind, ":", sl, ":", b.name)
      $decl ret2 $call concat_all (xs)
      $decl fr   $do ($call P.raw_free ($call P.array_ptr (xs))) ($call Pa.str_free (sl))
    }.ret2 ""
}.ret

$decl is_alloc_init $func ($decl n Pa.proto_node)
  $if ($call is_form (n, "alloc")) true
      ($if ($or $call is_form (n, "mut") $call is_form (n, "const"))
           ($call is_form ($call op (n, 0), "alloc")) false)

$decl prov_find $func ($decl xs strs.node, $decl k "") $match xs (
  $case {$prop tag "cons"} {
    $decl n   $call len (k)
    $decl hit $if ($call lt (n, $call len (xs.head)))
                  ($call eq_str ($call slice (xs.head, 0, n), k)) false
    $decl ret $if hit ($call slice (xs.head, n, $call len (xs.head)))
                  ($call prov_find ($call strs.val (xs.tail), k))
  }.ret,
  $case xs ""
)

// A call's result came from the root when its callee is a function of the entry file —
// whose type is inference's, so `1000` would be there if its result might not (DEFER.md) —
// answering allocated storage without that entry. A module member's type here is rebuilt by
// lowering and says nothing, so a member — `M.f`, or `f` from inside its module — is asked
// of inference's facts instead (`member_facts`).
$decl call_root $func ($decl st proto_lst, $decl e benv.node, $decl x Pa.proto_node) {
  $decl c   $call op (x, 0)
  $decl mk  $call member_key (st, e, c)
  $decl ret $if ($call not ($call eq_str (mk, "")))
      ($if ($call member_root (st, mk)) ($call P.sval (st.rootid)) "")
      ($match c (
      $case {$prop tag "name"} {
        $decl f    $call lookup (e, c.text)
        $decl ft   $call T.unroll ($call T.tval (f.bnd.ty))
        $decl ret2 $if ($and f.hit $call eq_str (f.bnd.kind, "global"))
            ($match ft (
                $case {$prop tag "func"} {
                  $decl r    $call T.tval (ft.result)
                  $decl al   $call T.alloc_res (r)
                  $decl nr   $call T.ci_mem ($call T.cints.val (ft.esc), 1000)
                  $decl ret3 $if ($and al $call not (nr))
                      ($call P.sval (st.rootid)) ""
                }.ret3,
                $case ft ""
              ))
            ""
      }.ret2,
      $case c ""
    ))
}.ret

// The provenance of what slot `sl` is bound to: an `$alloc` (or a view of one) records the
// allocator in scope there; a name already carrying one passes it on.
// Where an initializer's storage was drawn from, as `aprov` records it; "" when not known.
// What survives a `$try` is its operand's (§4.15).
$decl init_prov $func ($decl st proto_lst, $decl e benv.node, $decl init Pa.proto_node)
  $if ($call is_alloc_init (init)) ($call alloc_ident (e))
  ($if ($call is_form (init, "try")) ($call init_prov (st, e, $call op (init, 0)))
  ($if ($call is_form (init, "call")) ($call call_root (st, e, init))
  ($match init (
      $case {$prop tag "name"} {
        $decl f    $call lookup (e, init.text)
        $decl ret2 $if ($and f.hit $call eq_str (f.bnd.kind, "local"))
            ($call prov_find ($call strs.val (st.aprov),
                $call concat ($call int_to_str (f.bnd.slot), "|")))
            ""
      }.ret2,
      $case init ""
    ))))
$decl note_prov $func ($decl st proto_lst, $decl e benv.node, $decl init Pa.proto_node,
                       $decl sl 0) {
  $decl pv  $call init_prov (st, e, init)
  $decl ret $if ($call eq_str (pv, "")) ()
      ($do ($set st.aprov ($call strs.cons ($call concat ($call int_to_str (sl),
          $call concat ("|", pv)), $call strs.val (st.aprov)))) ())
}.ret

// DEFER.md: a function's type records which parameters it frees (`128 + i`), only ever
// through the root. Its own parameters get the root's provenance (`lower_func`), and every
// call checks the argument it passes there was drawn from the root too.
$decl frees_at $func ($decl t0 T.proto_ty, $decl i 0) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "func"} ($call T.ci_mem ($call T.cints.val (t.esc), $call add (128, i))),
      $case t false
    )
}.ret

$decl freed_provs $func ($decl t T.proto_ty, $decl i 0, $decl n 0, $decl id "", $decl acc strs.node)
  $if ($call lt (i, n))
      ($call freed_provs (t, $call add (i, 1), n, id,
          $if ($call frees_at (t, i))
              ($call strs.cons ($call concat ($call int_to_str (i), $call concat ("|", id)), acc))
              acc))
      acc

$decl mfree_provs $func ($decl xs strs.node, $decl id "", $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call mfree_provs ($call strs.val (xs.tail), id,
        $call strs.cons ($call concat (xs.head, $call concat ("|", id)), acc)),
  $case xs acc
)

// Where an argument's storage came from: a name with a recorded provenance, or an `$alloc`.
$decl arg_prov $func ($decl st proto_lst, $decl e benv.node, $decl x Pa.proto_node)
  $if ($call is_alloc_init (x)) ($call alloc_ident (e))
  ($if ($call is_form (x, "call")) ($call call_root (st, e, x))
  ($match x (
      $case {$prop tag "name"} {
        $decl f    $call lookup (e, x.text)
        $decl ret2 $if ($and f.hit $call eq_str (f.bnd.kind, "local"))
            ($call prov_find ($call strs.val (st.aprov),
                $call concat ($call int_to_str (f.bnd.slot), "|")))
            ""
      }.ret2,
      $case x ""
    )))

$decl check_freed $func ($decl st proto_lst, $decl e benv.node, $decl ft T.proto_ty,
                         $decl xs Pa.nodes.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl pv  $if ($call frees_at (ft, i)) ($call arg_prov (st, e, xs.head)) "-"
    $decl chk $if ($call eq_str (pv, "-")) 0
        ($if ($call eq_str (pv, "")) ($call err (st, "the callee frees this argument, so where it came from must be known here: pass a name bound from an $alloc, or an $alloc (DEFER.md)", xs.head))
        ($if ($call eq_str (pv, $call P.sval (st.rootid))) 0
             ($call err (st, "the callee frees this argument through the root allocator, but it came from another (DEFER.md)", xs.head))))
    $decl ret $call check_freed (st, e, ft, $call Pa.nodes.val (xs.tail), $call add (i, 1))
  }.ret,
  $case xs 0
)

// `$free r` (DEFER.md step 4): `r` must be a name this function bound from an `$alloc`, and
// `allocator` here the binding it was drawn from — so the storage goes back to what made it.
// The root's is `raw_free`; any other's is its `free (addr, size)`, through the prim
// `free_in`, whose size only the C compiler knows. Either runs what was registered for the
// storage first: that is the allocator's half of the contract (`defer_at`).
$decl lower_free $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                        $decl tail P.boolean) {
  $decl r    $call op (n, 0)
  $decl pv   $match r (
      $case {$prop tag "name"} {
        $decl f    $call lookup (e, r.text)
        $decl ret2 $if ($and f.hit $call eq_str (f.bnd.kind, "local"))
            ($call prov_find ($call strs.val (st.aprov),
                $call concat ($call int_to_str (f.bnd.slot), "|")))
            ""
      }.ret2,
      $case r ""
    )
  $decl here $call alloc_ident (e)
  $decl chk  $if ($call eq_str (pv, ""))
      ($call err (st, "$free needs a name this function bound from an $alloc: where else it came from, its allocator is not known here (DEFER.md)", n))
      ($if ($call eq_str (pv, here)) 0
           ($call err (st, "this storage came from another allocator than the one in scope here: $free it where the allocator that made it is (DEFER.md)", n)))
  $decl v    $call lval ($call lower (st, e, r, false))
  $decl uid  $call intern (st, T.t_unit)
  $decl fa   $call lookup (e, "allocator")
  $decl root $if fa.hit ($call T.same ($call T.tval (fa.bnd.ty), T.ffi_alloc)) true
  $decl sp   $call P.span_of (n)
  $decl ir   $if root {
    $decl bt   $call T.t_func ($call T.tys.cons (v.ty, T.tys.nil), T.t_int)
    $decl ft   $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_unit)
    $decl ad   $call IR.e_call ($call intern (st, T.t_int),
                   $call IR.e_prim ($call intern (st, bt), "box_ptr"),
                   $call IR.exprs.cons (v.ir, IR.exprs.nil), false)
    $decl ret3 $call IR.e_call (uid, $call IR.e_prim ($call intern (st, ft), "raw_free"),
                   $call IR.exprs.cons (ad, IR.exprs.nil), tail)
  }.ret3 {
    $decl m    $call as_value (st, $call lower (st, e,
                   $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "free",
                       sp.line, sp.col), false))
    $decl ft   $call T.t_func ($call T.tys.cons (m.ty, $call T.tys.cons (v.ty, T.tys.nil)),
                   T.t_unit)
    $decl ret3 $call IR.e_call (uid, $call IR.e_prim ($call intern (st, ft), "free_in"),
                   $call IR.exprs.cons (m.ir, $call IR.exprs.cons (v.ir, IR.exprs.nil)), tail)
  }.ret3
  $decl ret  $call lres (ir, T.t_unit)
}.ret

// §4.11 in a block (a file's and a module's top level are `lower_top`'s and `file_props`').
// The name is empty until its completing `$decl` runs, and a `$func` written between reads
// it — so §7.3's copy cannot be of the name itself. The `$fwd` makes a cell (`fwd_cell`)
// and binds the name to it, so a closure built in between copies the cell, and reads it
// when called; the completing `$decl` writes the cell, then the name's own slot, which the
// `$fwd` reserved at its own position as §4.11 says and zero-filled (`fwd_hole`). After
// that the name is the slot. The type is inference's: lowering derives types bottom-up and
// this one is needed before the body that decides it (`note_fwds`).
$decl fwd_key $func ($decl st proto_lst, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ("f:", $call concat ($call P.sval (st.isctx), $call concat ("|",
                $call concat ($call fshort (st, $call P.sval (st.curfile)), $call concat (":",
                $call concat ($call int_to_str (sp.line), $call concat (":",
                $call concat ($call int_to_str (sp.col), "="))))))))
}.ret
$decl fwd_slot_name $func ($decl nm "") $call concat ("$fwd:", nm)
$decl lower_fwd_item $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node) {
  $decl nm  $call name_of ($call op (it, 0))
  $decl ts  $call choice_in ($call strs.val (st.ualloc), $call fwd_key (st, it))
  $decl ret $if ($call eq_str (ts, "")) {
    $decl e    $call err (st, "no type was recorded for this $fwd: lower through compiler.check", it)
    $decl ret2 a
  }.ret2 {
    $decl t    $call T.tval (($call Y.read_ty (ts, 0)).val)
    $decl id   $call intern (st, t)
    // A call through the name before its `$decl` is typed by this, and §6a's trampoline
    // spells such a call's signature from its parts — which nothing else need have
    // interned: inference closes a block whose prop names it into a μ where lowering
    // does not (`T.show_key`), so a parameter of that block is lowering's type only once
    // the μ is interned and aliased to it. Missing, it was spelled `int64_t`.
    $decl prt  $call seal_fn (st, t)
    $decl rt   $call fwd_cell_ty (t)
    $decl rid  $call intern (st, rt)
    $decl sc   $call fresh_slot (st, rid)
    $decl sl   $call fresh_slot (st, id)
    $decl cell $call IR.e_call (rid, $call IR.e_prim ($call intern (st,
                   $call T.t_func (T.tys.nil, rt)), "fwd_cell"), IR.exprs.nil, false)
    $decl mk   $call IR.e_set (rid, $call IR.e_addr ($call intern (st, $call T.t_ref ("", rt)),
                   $call IR.e_local (rid, sc)), cell)
    $decl hole $call IR.e_call (id, $call IR.e_prim ($call intern (st,
                   $call T.t_func (T.tys.nil, t)), "fwd_hole"), IR.exprs.nil, false)
    $decl ir   $call with_pending ($call IR.exprs.cons (mk, $call IR.exprs.val (a.pend)), hole, id)
    // A short call reached before the completing `$decl` takes the defaults from it, read
    // here: §4.11 types the signature where the `$fwd` stands, so they name nothing later.
    $decl cd   $call find_completing ($call Pa.nodes.val (st.fwdrest), nm)
    $decl fn   $if ($call is_form (cd, "decl")) ($call is_form ($call op (cd, 1), "func")) false
    $decl lid  $if fn ($call isub (-2, $call P.ival (st.nldef))) -1
    $decl ldn  $set st.nldef ($if fn ($call add ($call P.ival (st.nldef), 1))
                   ($call P.ival (st.nldef)))
    $decl ldr  $set st.ldefs ($if fn ($call ldef_list.cons ($call ldef_ent (lid,
                   $call group_items ($call op ($call op (cd, 1), 0)), $call benv.val (a.env)),
                   st.ldefs)) ($call ldef_list.val (st.ldefs)))
    $decl ret2 $call blk_acc (
        $call IR.bslots.cons ($call IR.bslot (sl, ir), $call IR.bslots.val (a.slots)),
        $call T.fields.cons ($call T.field (nm, t), $call T.fields.val (a.flds)),
        $call T.props.val (a.prps),
        $call benv.cons ($call bind_ent6 (nm, "fwdl", sc, t, -1, lid),
            $call benv.cons ($call bind_ent ($call fwd_slot_name (nm), "local", sl, t),
                $call benv.val (a.env))),
        IR.exprs.nil)
  }.ret2
}.ret
$decl fwd_open $func ($decl e benv.node, $decl nm "") {
  $decl f   $call lookup (e, nm)
  $decl ret $if f.hit ($call eq_str (f.bnd.kind, "fwdl")) false
}.ret
// The completing `$decl`: it takes no field of its own — the `$fwd`'s is the name's.
$decl lower_fwd_done $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node) {
  $decl nm  $call name_of ($call op (it, 0))
  $decl fc  $call lookup (a.env, nm)
  $decl fs  $call lookup (a.env, $call fwd_slot_name (nm))
  $decl t   $call T.tval (fc.bnd.ty)
  $decl rn0 $set st.recname ($if ($call is_form ($call op (it, 1), "func")) nm "")
  $decl v   $call lval ($call lower (st, a.env, $call op (it, 1), false))
  $decl rn1 $set st.recname ""
  $decl vid $call intern (st, v.ty)
  $decl wc  $call IR.e_set (vid, $call IR.e_local ($call intern (st, $call fwd_cell_ty (t)),
                fc.bnd.slot), v.ir)
  $decl ws  $call IR.e_set (vid, $call IR.e_addr ($call intern (st, $call T.t_ref ("", t)),
                $call IR.e_local ($call intern (st, t), fs.bnd.slot)), wc)
  $decl ret $call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
      $call T.props.val (a.prps),
      $call benv.cons ($call bind_ent6 (nm, "local", fs.bnd.slot, t, v.mod, v.tmpl),
          $call benv.val (a.env)),
      $call IR.exprs.cons (ws, $call IR.exprs.val (a.pend)))
}.ret

$decl lower_item0 $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node)
  $if ($call is_form (it, "decl"))
  ($if ($call fwd_open (a.env, $call name_of ($call op (it, 0))))
       ($call lower_fwd_done (st, a, it)) {
    $decl nm  $call name_of ($call op (it, 0))
    $decl rs  $call recv_enter (st, nm, $call op (it, 1))
    $decl rn0 $set st.recname ($if ($call is_form ($call op (it, 1), "func")) nm "")
    $decl v   $call lval ($call lower (st, a.env, $call op (it, 1), false))
    $decl rn1 $set st.recname ""
    $decl rb  $call recv_put (st, rs)
    $decl id  $call intern (st, v.ty)
    $decl ir  $call with_pending (a.pend, v.ir, id)
    $decl ln  $call note_line (st, ir, it)
    $decl sl  $call fresh_slot (st, id)
    $decl apv $call note_prov (st, a.env, $call op (it, 1), sl)
    $decl slf $if ($call lt (-1, v.tmpl)) ($call tmpl_self (st, v.tmpl, nm, "local", sl, v.ty)) 0
    // Another name for a global — `$decl h f`, `f` a top-level function — names it, not
    // the slot it is copied into: a short call through `h` takes `f`'s defaults (§3.4),
    // as one through a top-level alias does, and a `$func` naming `h` captures nothing.
    // Another name for an intrinsic — `$decl isub sub` — is the intrinsic the same way
    // (`prim:<name>`), so a call through it is the intrinsic's, inline, where it was an
    // indirect call through the slot, and a `$func` or a `$prop` naming it captures nothing.
    $decl pl  $and $call eq_int (v.mod, -1) $call eq_int (v.tmpl, -1)
    $decl gx  $if pl ($call global_of (v.ir)) -1
    $decl px  $if pl ($call prim_of (v.ir)) ""
    $decl ret   $call blk_acc (
        $call IR.bslots.cons ($call IR.bslot (sl, ir), $call IR.bslots.val (a.slots)),
        $call T.fields.cons ($call T.field (nm, v.ty), $call T.fields.val (a.flds)),
        $call T.props.val (a.prps),
        $call benv.cons ($if ($call not ($call lt (gx, 0)))
                ($call bind_ent6 (nm, "global", gx, v.ty, v.mod, v.tmpl))
                ($if ($call eq_str (px, "")) ($call bind_ent6 (nm, "local", sl, v.ty, v.mod, v.tmpl))
                     ($call bind_ent6 (nm, $call concat ("prim:", px), 0, v.ty, v.mod, v.tmpl))),
            $call benv.val (a.env)),
        IR.exprs.nil)
  }.ret)
  ($if ($call is_form (it, "prop")) {
    // Erased from the layout, kept in the type (§4.10).
    $decl nm $call name_of ($call op (it, 0))
    $decl cv $call const_of (st, $call op (it, 1))
    $decl ret  $call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
        $call T.props.cons ($call T.prop_entry (nm, cv), $call T.props.val (a.prps)),
        $call benv.val (a.env), $call IR.exprs.val (a.pend))
  }.ret
  ($if ($call is_form (it, "fwd")) ($call lower_fwd_item (st, a, it))
  // §4.15a: registered where it stands, lowered where it runs (`with_defers`, `$try`).
  // SPEC §5.3a, composition: in a constructor's own call the deferral may run from its `drop`,
  // which has none of this frame, so what it reads of the frame is copied into the region
  // here (`rg_reloc`) and read from there.
  ($if ($call is_form (it, "defer")) {
    $decl inrg $call lt (-1, ($call rg_val (st.rgn)).slot)
    $decl rl   $if inrg ($call rg_reloc (st, $call benv.val (a.env),
                   $call Pa.free_names ($call op (it, 0), Pa.pstrs.nil),
                   $call benv.val (a.env), $call IR.exprs.val (a.pend)))
                   ($call rl_res ($call benv.val (a.env), $call IR.exprs.val (a.pend)))
    $decl p    $set st.defers ($call dfr_list.cons ($call dfr_ent ($call op (it, 0), rl.env),
                   st.defers))
    $decl ret  $call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
                   $call T.props.val (a.prps), $call benv.val (a.env), rl.pend)
  }.ret {
    // Runs for effect, discarded (§3.3). Held until the next slot. A block written as an
    // item is a scope (§4.15a).
    $decl sc $set st.nextscope $call is_block_ast (it)
    $decl v $call lval ($call lower (st, a.env, it, false))
    $decl ln $call note_line (st, v.ir, it)
    $decl ret $call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
        $call T.props.val (a.prps), $call benv.val (a.env),
        $call IR.exprs.cons (v.ir, $call IR.exprs.val (a.pend)))
  }.ret)))

$fwd lower_item

$decl lower_items $func ($decl st proto_lst, $decl a proto_blk, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl fr  $if ($call is_form (xs.head, "fwd")) ($set st.fwdrest $call Pa.nodes.val (xs.tail))
                  Pa.nodes.nil
    $decl a2  $call lower_item (st, a, xs.head)
    $decl ret $call lower_items (st, a2, $call Pa.nodes.val (xs.tail))
  }.ret,
  $case xs a
)

// §4.15a: deferrals lowered for running, each against the environment it was written in,
// in the order they run — newest first, which is the order the stack keeps them in.
$decl lower_dfrs $func ($decl st proto_lst, $decl xs dfr_list.node, $decl n 0,
                        $decl acc IR.exprs.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, n)) {
      $decl v   $call lval ($call lower (st, $call benv.val (xs.head.env), xs.head.node, false))
      $decl ir  $if ($call lt (xs.head.flag, 0)) v.ir {
        $decl bid  $call intern (st, T.t_bool)
        $decl uid  $call intern (st, T.t_unit)
        $decl ret2 $call IR.e_if (uid, $call IR.e_local (bid, xs.head.flag),
                       $call IR.e_do (uid, v.ir, $call IR.e_unit (uid)), $call IR.e_unit (uid))
      }.ret2
      $decl ret $call lower_dfrs (st, $call dfr_list.val (xs.tail), $call sub (n, 1),
                    $call IR.exprs.cons (ir, acc))
    }.ret ($call IR.exprs.reverse (acc, IR.exprs.nil)),
  $case xs ($call IR.exprs.reverse (acc, IR.exprs.nil))
)

// A block's own deferrals — those registered since `saved` — run once its value is built
// and before it is used, then taken off the stack. The block's value is the first slot of
// an outer block whose second slot runs them: appending them as slots of the block itself
// would change its layout, and §3.3's trailing effects are folded *around* the block, so
// they would run before its slots.
// The top `k` entries tagged as `key`'s storage, the rest left as they are.
$decl tag_store $func ($decl xs dfr_list.node, $decl k 0, $decl key "", $decl fl -1,
                       $decl rest dfr_list.node)
  $match xs (
    $case {$prop tag "cons"}
      $if ($call lt (0, k))
          ($call dfr_list.cons ($call dfr_ent (xs.head.node, $call benv.val (xs.head.env), key,
               fl),
              $call tag_store ($call dfr_list.val (xs.tail), $call sub (k, 1), key, fl, rest)))
          rest,
    $case xs rest
  )

$decl dfr_pair $func ($decl a dfr_list.node, $decl b dfr_list.node) { $decl sel a  $decl others b }
$decl proto_dpair $call dfr_pair (dfr_list.nil, dfr_list.nil)
// A recursive split's result is §5.5's placeholder while it is being solved, so it is read
// through this, at the type it will have.
$decl dpair_val $func ($decl x proto_dpair) x

// `xs` in front of `ys`.
$decl dfr_join $func ($decl xs dfr_list.node, $decl ys dfr_list.node)
  $call dfr_list.reverse ($call dfr_list.reverse (xs, dfr_list.nil), ys)

// The top `k` entries, in order.
$decl dfr_take $func ($decl xs dfr_list.node, $decl k 0, $decl acc dfr_list.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k)) ($call dfr_take ($call dfr_list.val (xs.tail), $call sub (k, 1),
                               $call dfr_list.cons (xs.head, acc)))
        ($call dfr_list.reverse (acc, dfr_list.nil)),
  $case xs ($call dfr_list.reverse (acc, dfr_list.nil))
)

// The top `k` entries split, each side in order: a block's own (`own`) or its storage's.
$decl dfr_split $func ($decl xs dfr_list.node, $decl k 0, $decl own P.boolean)
  $match xs (
    $case {$prop tag "cons"}
      $if ($call lt (0, k)) {
        $decl r    $call dpair_val ($call dfr_split ($call dfr_list.val (xs.tail), $call sub (k, 1),
                       own))
        $decl mine $call eq_str (xs.head.key, "")
        $decl ret2 $if ($if mine own ($call not (own)))
            ($call dfr_pair ($call dfr_list.cons (xs.head, r.sel), r.others))
            ($call dfr_pair (r.sel, $call dfr_list.cons (xs.head, r.others)))
      }.ret2 ($call dfr_pair (dfr_list.nil, dfr_list.nil)),
    $case xs ($call dfr_pair (dfr_list.nil, dfr_list.nil))
  )

$decl lower_dfr_all $func ($decl st proto_lst, $decl xs dfr_list.node, $decl acc IR.exprs.node)
  $call lower_dfrs (st, xs, $call dfr_list.length (xs, 0), acc)

$decl with_defers $func ($decl st proto_lst, $decl saved dfr_list.node, $decl ir IR.proto_expr,
                         $decl id 0, $decl ty T.proto_ty, $decl isc P.boolean) {
  $decl k0  $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                       $call dfr_list.length (saved, 0))
  // A value's own deferrals run at its end; its storage's belong to whatever owns the
  // record (DEFER.md), so they are passed out, still on the stack.
  $decl sp  $call dfr_split ($call dfr_list.val (st.defers), k0, true)
  $decl sel $if isc ($call dfr_take ($call dfr_list.val (st.defers), k0, dfr_list.nil)) sp.sel
  $decl k   $call dfr_list.length (sel, 0)
  $decl ret $if ($call lt (0, k)) {
    $decl run  $call lower_dfr_all (st, sel, IR.exprs.nil)
    $decl back $set st.defers ($if isc saved ($call dfr_join (sp.others, saved)))
    $decl uid  $call intern (st, T.t_unit)
    $decl s0   $call fresh_slot (st, id)
    $decl s1   $call fresh_slot (st, uid)
    // `with_pending` runs its list last first, so the newest-first list goes in reversed.
    $decl d    $call with_pending ($call IR.exprs.reverse (run, IR.exprs.nil),
                   $call IR.e_unit (uid), uid)
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("v", ty),
                   $call T.fields.cons ($call T.field ("d", T.t_unit), T.fields.nil)), T.props.nil)
    $decl oid  $call intern (st, oty)
    $decl ob   $call IR.e_block (oid, $call IR.bslots.cons ($call IR.bslot (s0, ir),
                   $call IR.bslots.cons ($call IR.bslot (s1, d), IR.bslots.nil)))
    $decl ret2 $call IR.e_field (id, ob, 0)
  }.ret2 ir
}.ret

// `ir` with flag slot `fl` set to `v` once it is built, or `ir` itself when there is no
// flag (-1). A `$new` literal in an arm sets its flag true (`lower_block`); the item it is
// in sets it false first (`flag_inits`), since a frame slot starts as nothing.
$decl with_flag $func ($decl st proto_lst, $decl fl 0, $decl v P.boolean, $decl ir IR.proto_expr,
                       $decl id 0, $decl ty T.proto_ty)
  $if ($call lt (fl, 0)) ir {
    $decl bid  $call intern (st, T.t_bool)
    $decl s0   $call fresh_slot (st, id)
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("v", ty),
                   $call T.fields.cons ($call T.field ("f", T.t_bool), T.fields.nil)), T.props.nil)
    $decl oid  $call intern (st, oty)
    $decl ob   $call IR.e_block (oid, $call IR.bslots.cons ($call IR.bslot (s0, ir),
                   $call IR.bslots.cons ($call IR.bslot (fl, $call IR.e_bool (bid, v)),
                       IR.bslots.nil)))
    $decl ret  $call IR.e_field (id, ob, 0)
  }.ret

// A block's effects after its last `$decl` (§3.3) run after its slots. There is no next
// slot to fold them into, and folding them *around* the block — which this used to do —
// ran them first: `{ $decl a $call say (1)  $call say (2) }` said 2 then 1.
$decl with_trail $func ($decl st proto_lst, $decl pd IR.exprs.node, $decl ir IR.proto_expr,
                        $decl id 0, $decl ty T.proto_ty) $match pd (
  $case {$prop tag "cons"} {
    $decl uid  $call intern (st, T.t_unit)
    $decl s0   $call fresh_slot (st, id)
    $decl s1   $call fresh_slot (st, uid)
    $decl d    $call with_pending (pd, $call IR.e_unit (uid), uid)
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("v", ty),
                   $call T.fields.cons ($call T.field ("e", T.t_unit), T.fields.nil)), T.props.nil)
    $decl oid  $call intern (st, oty)
    $decl ob   $call IR.e_block (oid, $call IR.bslots.cons ($call IR.bslot (s0, ir),
                   $call IR.bslots.cons ($call IR.bslot (s1, d), IR.bslots.nil)))
    $decl ret2 $call IR.e_field (id, ob, 0)
  }.ret2,
  $case pd ir
)

// ------------------------------------------------- §5.3a: constructing calls
//
// STORAGE.md R3. A function whose body is a `$new` builds into its caller: the caller's
// call is that `$new`, written where it stands. So the constructor answers its block by
// value and the caller makes the storage — a C local, or a thunk's static — by wrapping
// the call in the `$new` node it would have written. A forwarding body, a tail call to a
// constructor, answers the value it gets back.
//
// The block's deferrals run when the caller's owner dies, after the constructor's frame
// has gone, and inference holds them to the block's own bindings and what is global. They
// are lifted into a function of the block's fields (`build_drop`), lowered once, here, in
// the constructor's own module and against its own environment with every field rebound
// to a parameter — so nothing of the constructor's frame is read. The caller registers a
// call to it, tagged with the call's position as a `$new` literal's entries are with the
// literal's, and the owner walk decides it like any other storage (`flows_form`). The
// call passes the fields of the value the constructor answered, saved before the `$new`
// took it: a deferral reads its block's bindings as they were built, as a `$new` written
// in place reads its frame slots, however the storage is `$set` afterwards.
$decl blk_fields $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "block"} ($call T.fields.val (t.fields)),
                      $case t T.fields.nil)
}.ret
$decl fld_slots $func ($decl st proto_lst, $decl fs T.fields.node, $decl acc IR.ints.node)
  $match fs (
    $case {$prop tag "cons"}
      $call fld_slots (st, $call T.fields.val (fs.tail), $call IR.ints.cons (
          $call fresh_slot (st, $call intern (st, $call T.tval (fs.head.ty))), acc)),
    $case fs ($call IR.ints.reverse (acc, IR.ints.nil))
  )
$decl fld_binds $func ($decl fs T.fields.node, $decl sl IR.ints.node, $decl acc benv.node)
  $match fs (
    $case {$prop tag "cons"} $match sl (
      $case {$prop tag "cons"}
        $call fld_binds ($call T.fields.val (fs.tail), sl.tail, $call benv.cons (
            $call bind_ent (fs.head.name, "local", sl.head, $call T.tval (fs.head.ty)), acc)),
      $case sl acc),
    $case fs acc
  )
$decl fld_tys0 $func ($decl xs T.fields.node, $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call fld_tys0 ($call T.fields.val (xs.tail),
        $call T.tys.cons ($call T.tval (xs.head.ty), acc)),
  $case xs ($call T.tys.reverse (acc, T.tys.nil))
)
// Each deferral with the fields bound in front of the environment it was written in.
$decl drop_ents $func ($decl xs dfr_list.node, $decl bs benv.node, $decl acc dfr_list.node)
  $match xs (
    $case {$prop tag "cons"}
      $call drop_ents ($call dfr_list.val (xs.tail), bs, $call dfr_list.cons ($call dfr_ent (
          xs.head.node, $call benv.reverse ($call benv.reverse (bs, benv.nil),
              $call benv.val (xs.head.env)), "", -1), acc)),
    $case xs ($call dfr_list.reverse (acc, dfr_list.nil))
  )

// The deferrals `top` (newest first, as the stack keeps them) of a constructor `nm`'s block,
// whose value type is `vt`, as a function of its fields in order. Exported and named from
// the constructor and the literal's position, as `build_wrap` names a wrapper from its
// callee: a call in any module's output may want it.
$decl build_drop $func ($decl st proto_lst, $decl nm "", $decl vt T.proto_ty,
                        $decl top dfr_list.node, $decl n Pa.proto_node) {
  $decl outer $call slots_push (st)
  $decl org   $call rg_off (st)
  $decl fs    $call blk_fields (vt)
  $decl sl    $call fld_slots (st, fs, IR.ints.nil)
  // SPEC §5.3a, composition: a constructor with a region hands its `drop` the region too, last,
  // since what its own call made — and the snapshots their deferrals read — is kept there.
  // The body is lowered already, so the region is what it will be.
  $decl hrg   $call lt (-1, org.slot)
  $decl rgp   $call T.t_ref ("", $call rg_type (org.tys))
  $decl rsl   $if hrg ($call fresh_slot (st, $call intern (st, rgp))) -1
  $decl srg   $set st.rgn ($call rg_ent (-1, T.tys.nil, -1, rsl))
  $decl xs    $call drop_ents (top, $call fld_binds (fs, sl, benv.nil), dfr_list.nil)
  $decl odf   $call dfr_list.val (st.defers)
  $decl clr   $set st.defers dfr_list.nil
  $decl oad   $call P.ival (st.armdepth)
  $decl cad   $set st.armdepth 0
  $decl run   $call lower_dfr_all (st, xs, IR.exprs.nil)
  $decl rdf   $set st.defers odf
  $decl rad   $set st.armdepth oad
  $decl uid   $call intern (st, T.t_unit)
  $decl body  $call with_pending ($call IR.exprs.reverse (run, IR.exprs.nil), $call IR.e_unit (uid),
                  uid)
  $decl tys0  $call fld_tys0 (fs, T.tys.nil)
  $decl tys   $if hrg ($call T.tys.reverse ($call T.tys.cons (rgp, $call T.tys.reverse (tys0,
                  T.tys.nil)), T.tys.nil)) tys0
  $decl sp    $call P.span_of (n)
  $decl md    $call P.sval (st.curmod)
  $decl f     $call IR.fn_p ("drop", $call ints_of_tys (st, tys, IR.ints.nil), uid,
                  $call take_slots (st), body, false, false, IR.ints.nil, $call P.sval (st.curfile),
                  $call add ($call mul (sp.line, 1000), sp.col), true,
                  $call concat ($if ($call eq_str (md, "")) "e" md,
                      $call concat ("_", $call concat (nm, "_drop"))))
  $decl back  $call restore_slots (st, outer)
  $decl rgb   $set st.rgn org
  $decl idx   $call add_lifted (st, f)
  $decl ret   $call ctor_ent (0, idx, $call T.t_func (tys, T.t_unit), vt, T.t_bot, vt, T.t_bot)
}.ret

// A constructor's body, `b` being `$new e`, `$mut $new e` or `$const $new e`: `e`'s value,
// with the block's deferrals taken off the stack — they are the caller's — and lifted.
$decl ctor_body $func ($decl st proto_lst, $decl e benv.node, $decl nm "", $decl b Pa.proto_node) {
  $decl isn  $call is_form (b, "new")
  $decl q    $if isn "" ($if ($call is_form (b, "mut")) "mut" "const")
  $decl x    $call op ($if isn b ($call op (b, 0)), 0)
  $decl d0   $call dfr_list.val (st.defers)
  $decl kp   $set st.keepat ($call newlit_key (x))
  $decl v    $call as_value (st, $call lower (st, e, x, false))
  $decl k    $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                 $call dfr_list.length (d0, 0))
  $decl top  $call dfr_take ($call dfr_list.val (st.defers), k, dfr_list.nil)
  $decl back $set st.defers d0
  $decl dr   $if ($call lt (0, k)) ($call build_drop (st, nm, v.ty, top, x)) proto_ctor
  $decl rt   $call T.t_ref_k (q, v.ty, "")
  $decl put  $set st.ctorlast ($call ctor_ent (0, dr.drop, dr.dty, v.ty, rt, v.ty, rt))
  $decl ret  $call lres (v.ir, v.ty)
}.ret

$decl drop_args $func ($decl fs T.fields.node, $decl sp P.proto_span, $decl acc Pa.nodes.node)
  $match fs (
    $case {$prop tag "cons"}
      $call drop_args ($call T.fields.val (fs.tail), sp, $call Pa.nodes.cons ($call Pa.n_projn (
          $call Pa.n_name ("$cs", sp.line, sp.col), fs.head.name, sp.line, sp.col), acc)),
    $case fs ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
  )

// The caller's half: `call` answers the block, and is wrapped in the `$new` it stands for.
// With deferrals it is `$new` literal's shape — the address saved for `own_inits`, a flag
// in an arm, the entry tagged with the call's position — and the value is saved first, in
// a slot the deferral reads its fields from. `val` is the block, `fl` the flag to set once
// it is stored, or -1 for none.
// `$cd ($cs.f0, $cs.f1, …)`, through names no identifier can be (§2.1), and the environment
// that reads them in: the block's `drop`, called over the snapshot of its fields in slot `ss`.
// A dynamic call's `drop` is the slot it saved `d` in (`ctor_dyn_site`).
// `ss`, a dynamic `drop` and the region (`rc`, the call's own, which its `drop` takes last)
// are where `enc_bind` says: in a constructor's own call, in its region, so that its `drop`
// can read them.
$decl drop_site $func ($decl cr proto_ctor, $decl ss 0, $decl sp P.proto_span, $decl rc -1) {
  $decl cd   $if cr.dyn ($call enc_bind ("$cd", cr.drop, cr.dty))
                 ($call bind_ent ("$cd", "global", cr.drop, cr.dty))
  $decl hr   $call has_rg (cr)
  $decl env0 $call benv.cons (cd, $call benv.cons ($call enc_bind ("$cs", ss, cr.vty), benv.nil))
  // A slot holds the region's address; a field of the caller's region is the region itself.
  $decl crb  $if ($call lt (-1, rc)) ($call bind_ent ("$cr", "local", rc, $call T.t_ref ("", cr.rg)))
                 ($call enc_bind ("$cr", rc, cr.rg))
  $decl env  $if hr ($call benv.cons (crb, env0)) env0
  $decl as0  $call drop_args ($call blk_fields (cr.vty), sp, Pa.nodes.nil)
  $decl as   $if hr ($call Pa.nodes.reverse ($call Pa.nodes.cons ($call Pa.n_name ("$cr", sp.line,
                 sp.col), $call Pa.nodes.reverse (as0, Pa.nodes.nil)), Pa.nodes.nil)) as0
  $decl call $call Pa.n_form ("call", $call Pa.nodes.cons ($call Pa.n_name ("$cd", sp.line,
                 sp.col), $call Pa.nodes.cons ($call Pa.n_group (as, sp.line, sp.col),
                 Pa.nodes.nil)), sp.line, sp.col)
}

// SPEC §5.3a: the storage `$alloc` of a constructing call makes for the block (`ctalloc`): the
// root's, or the `alloc` member of the allocator in scope there, through §8's `alloc_in`.
$decl cta_new $func ($decl st proto_lst, $decl val IR.proto_expr, $decl vty T.proto_ty,
                     $decl rt T.proto_ty) {
  $decl ca  $call cta_val (st.ctalloc)
  $decl rid $call intern (st, rt)
  $decl ms  ca.mir
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        $decl ft   $call T.t_func ($call T.tys.cons (ca.mty, $call T.tys.cons (vty, T.tys.nil)),
                       rt)
        $decl ret2 $call IR.e_call (rid, $call IR.e_prim ($call intern (st, ft), "alloc_in"),
                       $call IR.exprs.cons (ms.head, $call IR.exprs.cons (val, IR.exprs.nil)),
                       false)
      }.ret2,
      $case ms ($call IR.e_new (rid, val)))
}.ret

// The object an `$alloc` of a constructing call with a region allocates (`ctor_rg_arg`): the
// block, then its region, so that one `$free` releases both.
$decl rg_obj $func ($decl c proto_ctor)
  $call T.t_block ($call T.fields.cons ($call T.field ("b", c.vty), $call T.fields.cons (
      $call T.field ("r", c.rg), T.fields.nil)), T.props.nil)
// `$alloc` of a constructing call: the block `val` allocated, or, when the call has a region,
// stored in place in the object allocated for both (`rgas`), its first field.
$decl cta_store $func ($decl st proto_lst, $decl val IR.proto_expr, $decl c proto_ctor,
                       $decl rt T.proto_ty) {
  $decl ras $call P.ival (st.rgas)
  $decl ret $if ($call lt (ras, 0)) ($call cta_new (st, val, c.vty, rt)) {
    // The call first: it is what fills the object's slot, which the store's target reads.
    $decl ot   $call T.t_ref_k ("", $call rg_obj (c), T.k_alloc)
    $decl vid  $call intern (st, c.vty)
    $decl vs   $call fresh_slot (st, vid)
    $decl ob   $call IR.e_local ($call intern (st, ot), ras)
    $decl rid  $call intern (st, rt)
    $decl ret2 $call IR.e_do (rid, $call save_in (st, vs, c.vty, val), $call IR.e_do (rid,
                   $call IR.e_set (vid, $call field_at (st, ob, ot, 0, rt), $call IR.e_local (vid,
                   vs)), $call field_at (st, $call IR.e_local ($call intern (st, ot), ras), ot, 0,
                   rt)))
  }.ret2
}.ret

$decl ctor_built $func ($decl st proto_lst, $decl n Pa.proto_node, $decl cr proto_ctor,
                        $decl val IR.proto_expr, $decl fl 0, $decl am P.boolean) {
  $decl rt   cr.rty
  $decl rid  $call intern (st, rt)
  // SPEC §5.3a, composition: in a constructor's own call, the block is built in its caller's
  // region too (`rg_place`), as a `$new` there is.
  // In a constructor's own call the snapshot `drop` reads is kept in its region (`rg_save`),
  // since the deferral runs from that constructor's `drop`, not from this frame.
  $decl inrg $if am false ($call lt (-1, ($call rg_val (st.rgn)).slot))
  $decl ret  $if ($call lt (cr.drop, 0))
      ($if am ($call cta_store (st, val, cr, rt)) ($call rg_place (st, rt, cr.vty, val))) {
    $decl vid  $call intern (st, cr.vty)
    $decl rsv  $if inrg ($call rg_save (st, cr.vty, val)) ($call rg_saved (-1, val))
    $decl ss   $if inrg ($call sub (-2, rsv.k)) ($call fresh_slot (st, vid))
    $decl sty  $call T.t_block ($call T.fields.cons ($call T.field ("s", cr.vty), T.fields.nil),
                   T.props.nil)
    $decl snap $if inrg rsv.ir ($call IR.e_field (vid, $call IR.e_block ($call intern (st, sty),
                   $call IR.bslots.cons ($call IR.bslot (ss, val), IR.bslots.nil)), 0))
    $decl ret2 $if am {
        // Allocated, the block's `drop` is the allocator's: registered with its `defer_at`
        // straight after the storage is made (`alloc_fin`), as an `$alloc` block's own
        // deferrals are, and never the frame's.
        $decl ca   $call cta_val (st.ctalloc)
        $decl sp   $call P.span_of (n)
        $decl ds   $call drop_site (cr, ss, sp, $call P.ival (st.rgcr))
        $decl sv   $call dfr_list.val (st.defers)
        $decl pu   $set st.defers ($call dfr_list.cons ($call dfr_ent (ds.call, ds.env,
                       $call keep_key (sp.line, sp.col), -1), sv))
        $decl ret3 $call alloc_fin (st, ca.env, ca.at, sv, $call cta_store (st, snap, cr, rt), rt)
      }.ret3 {
        $decl nw   $call rg_place (st, rt, cr.vty, snap)
        $decl sp   $call P.span_of (n)
        $decl nk   $call keep_key (sp.line, sp.col)
        $decl pp   $call fresh_slot (st, rid)
        $decl np   $set st.newptrs ($call strs.cons ($call concat (nk, $call concat ("|",
                       $call concat ($call int_to_str (pp), $call concat ("|",
                       $call int_to_str (rid))))), $call strs.val (st.newptrs)))
        $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("p", rt), T.fields.nil),
                       T.props.nil)
        $decl ob   $call IR.e_field (rid, $call IR.e_block ($call intern (st, oty),
                       $call IR.bslots.cons ($call IR.bslot (pp, nw), IR.bslots.nil)), 0)
        $decl ds   $call drop_site (cr, ss, sp, $call P.ival (st.rgcr))
        $decl fck  $if ($and inrg $call lt (-1, fl))
            ($call err (st, "a constructor's block that constructs in only some arms is not lowered yet: construct in every arm, or outside the choice (§5.3a)", n)) 0
        $decl pu   $set st.defers ($call dfr_list.cons ($call dfr_ent (ds.call, ds.env, nk, fl),
                       st.defers))
        $decl ret3 $call with_flag (st, fl, true, ob, rid, rt)
      }.ret3
  }.ret2
}.ret

// The first member of `ms` that is `t`, or -1.
$decl same_ix $func ($decl ms T.tys.node, $decl t T.proto_ty, $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call T.same (ms.head, t)) i
        ($call same_ix ($call T.tys.val (ms.tail), t, $call add (i, 1))),
  $case ms -1
)
// A switch arm for each member of `ms` but the `skip`th, binding it and answering it.
$decl pass_arms $func ($decl st proto_lst, $decl ms T.tys.node, $decl i 0, $decl skip 0,
                       $decl acc IR.arms.node) $match ms (
  $case {$prop tag "cons"}
    $call pass_arms (st, $call T.tys.val (ms.tail), $call add (i, 1), skip,
        $if ($call eq_int (i, skip)) acc {
          $decl mid  $call intern (st, ms.head)
          $decl sl   $call fresh_slot (st, mid)
          $decl ret2 $call IR.arms.cons ($call IR.arm ($call IR.ints.cons (i, IR.ints.nil), sl,
                         $call IR.e_local (mid, sl)), acc)
        }.ret2),
  $case ms acc
)

// A constructor that can fail answers the block or what a `$try` left with (`res`), so the
// call is a switch: the block goes into the `$new`, whose flag says it was built — only
// then do its deferrals run — and anything else is answered as it is, into `out`.
$decl ctor_alloc $func ($decl c proto_ctor)
  $call ctor_ent (c.key, c.drop, c.dty, c.vty, $call T.to_alloc (c.rty), c.res,
      $call T.to_alloc (c.out), c.fn, c.dyn, c.name, c.file, c.at, c.rg)

$decl ctor_site $func ($decl st proto_lst, $decl n Pa.proto_node, $decl cr0 proto_ctor,
                       $decl call IR.proto_expr) {
  // SPEC §5.3a: the operand of an `$alloc` (`ctalloc`) is allocated, and the record is done.
  $decl ca   $call cta_val (st.ctalloc)
  $decl sp   $call P.span_of (n)
  $decl am   $if ($call eq_str (ca.key, "")) false
                 ($call Pa.pos_is (ca.key, sp.line, sp.col))
  $decl dn   $if am ($do ($set st.ctalloc ($call cta_ent ("", ca.user, ca.env, ca.mir, ca.mty,
                 ca.at, 1))) 0) 0
  $decl cr   $if am ($call ctor_alloc (cr0)) cr0
  $decl ret  $if ($call T.same (cr.res, cr.vty)) {
    $decl fl   $if am -1
                   ($if ($if ($call lt (cr.drop, 0)) false
                             ($call lt (0, $call P.ival (st.armdepth))))
                        ($call fresh_slot (st, $call intern (st, T.t_bool))) -1)
    $decl ret2 $call lres ($call ctor_built (st, n, cr, call, fl, am), cr.rty)
  }.ret2 {
    $decl ms   $call members_of ($call canon_ty (st, cr.res))
    $decl ix   $call same_ix (ms, cr.vty, 0)
    $decl mid  $call intern (st, cr.vty)
    $decl bs   $call fresh_slot (st, mid)
    $decl fl   $if ($or am $call lt (cr.drop, 0)) -1
                   ($call fresh_slot (st, $call intern (st, T.t_bool)))
    $decl a0   $call IR.arm ($call IR.ints.cons (ix, IR.ints.nil), bs,
                   $call ctor_built (st, n, cr, $call IR.e_local (mid, bs), fl, am))
    $decl as   $call IR.arms.reverse ($call pass_arms (st, ms, 0, ix, IR.arms.nil), IR.arms.nil)
    $decl uid  $call intern (st, T.t_unit)
    $decl ret2 $call lres ($call IR.e_switch ($call intern (st, cr.out), call,
                   $call IR.arms.cons (a0, as), $call IR.e_unit (uid)), cr.out)
  }.ret2
}.ret

// ------------------------------------------------------ a constructor as a value
//
// SPEC §5.3a, STORAGE.md "A constructor as a value". A call naming a constructor reads its
// `drop` off the record; a call through a value cannot, since two constructors of one type
// may differ in their deferrals and a function's code is not in its type (§7.3). So such a
// call is **dynamic**: it answers `{b, d}`, what the static call answers and the block's
// `drop`, and the caller registers `d`. A constructor named as a value is the pair of a shim
// that calls it and answers that.

// The reference member of a constructor's result: the result, or — when it can fail — the one
// reference among the union's members.
$decl ref_in $func ($decl ms T.tys.node) $match ms (
  $case {$prop tag "cons"} {
    $decl m    $call T.unroll (ms.head)
    $decl ret2 $match m ($case {$prop tag "ref"} m,
                         $case m ($call ref_in ($call T.tys.val (ms.tail))))
  }.ret2,
  $case ms T.t_bot
)
$decl ctor_ref $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "union"} ($call ref_in ($call T.tys.val (t.members))),
                      $case t t)
}.ret

// A dynamic call's record, read off the callee's type `fty` alone: the block is the reference
// member's pointee, `drop` a function of its fields, and `res` the result read through (§5.4),
// as a call by name would answer. Built the same way on both sides — at the call and in the
// shim — so the two agree on `{b, d}`.
$decl ctor_of_ty $func ($decl fty T.proto_ty) {
  $decl r   $call result_of (fty)
  $decl rf  $call ctor_ref (r)
  $decl vt  $call deref_ty (rf)
  $decl dt  $call T.t_func ($call fld_tys0 ($call blk_fields (vt), T.tys.nil), T.t_unit)
  $decl ret $call ctor_ent (0, 0, dt, vt, rf, $call deref_ty (r), r, -1, true)
}.ret
// What a dynamic call answers.
$decl dyn_ty $func ($decl c proto_ctor)
  $call T.t_block ($call T.fields.cons ($call T.field ("b", c.res),
      $call T.fields.cons ($call T.field ("d", c.dty), T.fields.nil)), T.props.nil)

// `x` stored in slot `sl` and answered: `ctor_built`'s snapshot, as one expression.
$decl save_in $func ($decl st proto_lst, $decl sl 0, $decl t T.proto_ty, $decl x IR.proto_expr) {
  $decl id  $call intern (st, t)
  $decl sty $call T.t_block ($call T.fields.cons ($call T.field ("s", t), T.fields.nil),
                T.props.nil)
  $decl ret $call IR.e_field (id, $call IR.e_block ($call intern (st, sty),
                $call IR.bslots.cons ($call IR.bslot (sl, x), IR.bslots.nil)), 0)
}.ret

// A function value at the signature `vft` a dynamic call is made at. It is the same two words
// (§7.3), but emit takes an indirect call's C signature from its callee's type, so the value is
// saved in a slot and read back through a node of that type.
$decl at_dyn $func ($decl st proto_lst, $decl f proto_lres, $decl vft T.proto_ty) {
  $decl sl  $call fresh_slot (st, $call intern (st, f.ty))
  $decl vid $call intern (st, vft)
  $decl ret $call lres4 ($call IR.e_do (vid, $call save_in (st, sl, f.ty, f.ir),
                $call IR.e_local (vid, sl)), vft, f.mod, f.tmpl)
}.ret

// The region a call to constructor `cr` is handed (SPEC §5.3a, composition): a forwarding
// function's own, passed on; in an `$alloc` of the call, the second half of the object
// allocated for the block and the region together, kept in `rgas` for `cta_store`; in a
// constructor's own call, a field of its region in turn; and otherwise the caller's frame.
$decl ctor_rg_arg $func ($decl st proto_lst, $decl n Pa.proto_node, $decl cr proto_ctor,
                         $decl fwd P.boolean) {
  $decl r   $call rg_val (st.rgn)
  $decl pt  $call T.t_ref ("", cr.rg)
  $decl ca  $call cta_val (st.ctalloc)
  $decl sp  $call P.span_of (n)
  $decl am  $if ($call eq_str (ca.key, "")) false
                ($call Pa.pos_is (ca.key, sp.line, sp.col))
  $decl pid $call intern (st, pt)
  $decl ret $if fwd ($call IR.e_local (pid, r.fs))
      ($if ($or am $call lt (r.slot, 0)) {
         // Kept in a slot for the call's `drop` (`rgcr`).
         $decl rp   $call fresh_slot (st, pid)
         $decl s0   $set st.rgcr rp
         $decl ret2 $call save_in (st, rp, pt, $if am {
             $decl ob   $call rg_obj (cr)
             $decl ot   $call T.t_ref_k ("", ob, T.k_alloc)
             $decl oid  $call intern (st, ot)
             $decl rs   $call fresh_slot (st, oid)
             $decl s    $set st.rgas rs
             $decl al   $call cta_new (st, $call hole_of (st, ob), ob, ot)
             $decl ret3 $call IR.e_do (pid, $call save_in (st, rs, ot, al),
                            $call field_at (st, $call IR.e_local (oid, rs), ot, 1, pt))
           }.ret3 ($call IR.e_new (pid, $call hole_of (st, cr.rg))))
       }.ret2 {
         $decl k    $call rg_take (st, cr.rg)
         $decl s0   $set st.rgcr ($call sub (-2, k))
         $decl ret2 $call rg_at (st, k, pt)
       }.ret2)
}.ret

// The caller's half of a dynamic call: `{b, d}` saved, `d` in a slot of its own for the
// deferral to call (`ctor_built` binds `$cd` to it), and `b` made into the storage as a call by
// name's block is.
$decl ctor_dyn_site $func ($decl st proto_lst, $decl n Pa.proto_node, $decl cr proto_ctor,
                           $decl call IR.proto_expr) {
  $decl dt   $call dyn_ty (cr)
  $decl did  $call intern (st, dt)
  $decl tid  $call intern (st, cr.dty)
  $decl sd   $call fresh_slot (st, did)
  // In a constructor's own call, `d` is kept in its region, which its `drop` reads (`enc_bind`).
  $decl inrg $call lt (-1, ($call rg_val (st.rgn)).slot)
  $decl dv   $call IR.e_field (tid, $call IR.e_local (did, sd), 1)
  $decl rsv  $if inrg ($call rg_save (st, cr.dty, dv)) ($call rg_saved (-1, dv))
  $decl dd   $if inrg ($call sub (-2, rsv.k)) ($call fresh_slot (st, tid))
  $decl s1   $call save_in (st, sd, dt, call)
  $decl s2   $if inrg rsv.ir ($call save_in (st, dd, cr.dty, dv))
  $decl b    $call IR.e_field ($call intern (st, cr.res), $call IR.e_local (did, sd), 0)
  $decl site $call lval ($call ctor_site (st, n, $call ctor_drop (cr, dd), b))
  $decl oid  $call intern (st, site.ty)
  $decl ret  $call lres ($call IR.e_do (oid, s1, $call IR.e_do (oid, s2, site.ir)), site.ty)
}.ret

// A constructor with no deferrals still answers a `drop` from its value, so the caller's is
// unconditional: one that does nothing, per `drop` type, memoised in `wraps` under a key no
// function index can be.
$decl noop_drop $func ($decl st proto_lst, $decl c proto_ctor) {
  $decl tid $call intern (st, c.dty)
  $decl key $call sub (-2, tid)
  $decl hit $call find_wrap ($call wrap_list.val (st.wraps), key, -1)
  $decl ret $if ($call lt (-1, hit)) hit {
    $decl outer $call slots_push (st)
    $decl ps    $call params_of (c.dty)
    $decl pv    $call wrap_params (st, ps, 0, IR.ints.nil, IR.exprs.nil)
    $decl uid   $call intern (st, T.t_unit)
    // Ranked by the type's content, as its struct is named: its index is the order the
    // program interned types in, and named by that the output naming it was the program's.
    $decl f     $call IR.fn_p ("nodrop", $call ints_of_tys (st, ps, IR.ints.nil), uid,
                    $call take_slots (st), $call IR.e_unit (uid), false, false, IR.ints.nil,
                    $call P.sval (st.curfile), $call T.hash_of (c.dty), true, "nodrop")
    $decl back  $call restore_slots (st, outer)
    $decl idx   $call add_lifted (st, f)
    $decl m     $set st.wraps ($call wrap_list.cons ($call wrap_ent (key, -1, idx, c.dty,
                    $call Pa.n_unit (0, 0)), st.wraps))
    $decl ret2  idx
  }.ret2
}.ret

// A dynamic call cannot know a constructor's region (SPEC §5.3a, composition): its shim
// allocates it from the root (`rg_dyn_arg`), and the `drop` it answers is this closure over
// that storage, which runs the constructor's own `drop` and then frees it.
$decl rg_drop $func ($decl st proto_lst, $decl c proto_ctor, $decl tr proto_ctor) {
  $decl at    $call T.t_ref_k ("", c.rg, T.k_alloc)
  $decl aid   $call intern (st, at)
  $decl outer $call slots_push (st)
  $decl ps    $call params_of (tr.dty)
  $decl pv    $call wrap_params (st, ps, 0, IR.ints.nil, IR.exprs.nil)
  $decl uid   $call intern (st, T.t_unit)
  $decl bt    $call T.t_func ($call T.tys.cons (at, T.tys.nil), T.t_int)
  $decl ft    $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_unit)
  $decl ad    $call IR.e_call ($call intern (st, T.t_int), $call IR.e_prim ($call intern (st, bt),
                  "box_ptr"), $call IR.exprs.cons ($call IR.e_capture (aid, 0), IR.exprs.nil),
                  false)
  $decl fr    $call IR.e_call (uid, $call IR.e_prim ($call intern (st, ft), "raw_free"),
                  $call IR.exprs.cons (ad, IR.exprs.nil), true)
  $decl body  $if ($call lt (-1, c.drop))
                  ($call IR.e_do (uid, $call IR.e_call (uid, $call IR.e_global ($call intern (st,
                      c.dty), c.drop), $call append_exprs (pv.irs, $call IR.exprs.cons (
                      $call IR.e_capture (aid, 0), IR.exprs.nil)), false), fr)) fr
  $decl f     $call IR.fn_p ("drop_rg", $call ints_of_tys (st, ps, IR.ints.nil), uid,
                  $call take_slots (st), body, false, false, $call IR.ints.cons (aid, IR.ints.nil),
                  c.file, c.at, true, $call concat (c.name, "_rgdrop"))
  $decl back  $call restore_slots (st, outer)
  $decl ret   $call add_lifted (st, f)
}.ret
// The region a shim hands constructor `c`, saved in slot `sl`: allocated from the root.
$decl rg_dyn_arg $func ($decl st proto_lst, $decl c proto_ctor, $decl sl 0) {
  $decl at  $call T.t_ref_k ("", c.rg, T.k_alloc)
  $decl aid $call intern (st, at)
  $decl ret $call IR.exprs.cons ($call IR.e_do (aid, $call save_in (st, sl, at,
                $call IR.e_new (aid, $call hole_of (st, c.rg))), $call IR.e_local (aid, sl)),
                IR.exprs.nil)
}.ret
// What a shim answers as `d`: the constructor's `drop` (`dv`), or, with a region, `rg_drop`'s
// closure over it.
$decl dyn_drop $func ($decl st proto_lst, $decl c proto_ctor, $decl tr proto_ctor, $decl dv 0,
                      $decl sl 0)
  $if ($call has_rg (c))
      ($call IR.e_closure ($call intern (st, tr.dty), $call rg_drop (st, c, tr),
          $call IR.exprs.cons ($call IR.e_local ($call intern (st, $call T.t_ref_k ("", c.rg,
              T.k_alloc)), sl), IR.exprs.nil)))
      ($call IR.e_global ($call intern (st, tr.dty), dv))

// The shim of constructor `g`, whose record is `c` and type `fty`: it takes `g`'s parameters,
// calls it, and answers `{b, d}`. Once per constructor, in its own file and named from it, as
// `drop` is; registered as a constructor itself, calling `g`, so a call naming the shim — a
// thunk `$decl h mk` holds it — is still a static call.
$decl ctor_shim $func ($decl st proto_lst, $decl g 0, $decl c proto_ctor, $decl fty T.proto_ty) {
  $decl hit $call find_wrap ($call wrap_list.val (st.wraps), g, -1)
  $decl ret $if ($call lt (-1, hit)) hit {
    $decl tr    $call ctor_of_ty (fty)
    $decl dt    $call dyn_ty (tr)
    $decl dv    $if ($call lt (-1, c.drop)) c.drop ($call noop_drop (st, tr))
    $decl sfn   $if ($call lt (-1, c.fn)) c.fn g
    $decl outer $call slots_push (st)
    $decl ps    $call params_of (fty)
    $decl pv    $call wrap_params (st, ps, 0, IR.ints.nil, IR.exprs.nil)
    $decl rsl   $if ($call has_rg (c)) ($call fresh_slot (st, $call intern (st,
                    $call T.t_ref_k ("", c.rg, T.k_alloc)))) -1
    $decl rga   $if ($call has_rg (c)) ($call rg_dyn_arg (st, c, rsl)) IR.exprs.nil
    $decl call  $call IR.e_call ($call intern (st, c.res), $call IR.e_global ($call intern (st,
                    $call T.t_func (ps, c.res)), sfn), $call append_exprs (pv.irs, rga), false)
    $decl bv    $if ($call T.same (c.res, tr.res)) call ($call IR.e_copy ($call intern (st, tr.res),
                    call))
    $decl sb    $call fresh_slot (st, $call intern (st, tr.res))
    $decl sd    $call fresh_slot (st, $call intern (st, tr.dty))
    $decl body  $call IR.e_block ($call intern (st, dt), $call IR.bslots.cons ($call IR.bslot (sb,
                    bv), $call IR.bslots.cons ($call IR.bslot (sd, $call dyn_drop (st, c, tr, dv,
                    rsl)), IR.bslots.nil)))
    $decl f     $call IR.fn_p ("ctor_dyn", $call ints_of_tys (st, ps, IR.ints.nil),
                    $call intern (st, dt), $call take_slots (st), body, false, false, IR.ints.nil,
                    c.file, c.at, true, $call concat (c.name, "_dyn"))
    $decl back  $call restore_slots (st, outer)
    $decl idx   $call add_lifted (st, f)
    $decl m     $set st.wraps ($call wrap_list.cons ($call wrap_ent (g, -1, idx, fty,
                    $call Pa.n_unit (0, 0)), st.wraps))
    $decl r     $set st.ctors ($call ctor_list.cons ($call ctor_ent (idx, c.drop, c.dty, c.vty,
                    c.rty, c.res, c.out, sfn, false, c.name, c.file, c.at, c.rg), st.ctors))
    $decl ret2  idx
  }.ret2
}.ret

// The shim of a block's local constructor, whose `ldef` record is `c` under `key`, its value
// of type `vty` and as a constructor `fty`: the same as `ctor_shim`'s, but a closure capturing
// the constructor's own pair and calling through it, since a local function is a closure. The
// `drop` reads no frame (`build_drop`), so it is called as ever. Memoised per constructor
// under `-3`, apart from `noop_drop`'s keys, which share the range of `ldef` ids.
$decl ctor_lshim $func ($decl st proto_lst, $decl key 0, $decl c proto_ctor,
                        $decl fty T.proto_ty, $decl vty T.proto_ty) {
  $decl hit $call find_wrap ($call wrap_list.val (st.wraps), key, -3)
  $decl ret $if ($call lt (-1, hit)) hit {
    $decl tr    $call ctor_of_ty (fty)
    $decl dt    $call dyn_ty (tr)
    $decl dv    $if ($call lt (-1, c.drop)) c.drop ($call noop_drop (st, tr))
    $decl lid   $call intern (st, vty)
    $decl outer $call slots_push (st)
    $decl ps    $call params_of (fty)
    $decl pv    $call wrap_params (st, ps, 0, IR.ints.nil, IR.exprs.nil)
    $decl rsl   $if ($call has_rg (c)) ($call fresh_slot (st, $call intern (st,
                    $call T.t_ref_k ("", c.rg, T.k_alloc)))) -1
    $decl rga   $if ($call has_rg (c)) ($call rg_dyn_arg (st, c, rsl)) IR.exprs.nil
    $decl call  $call IR.e_call ($call intern (st, c.res), $call IR.e_capture (lid, 0),
                    $call append_exprs (pv.irs, rga), false)
    $decl bv    $if ($call T.same (c.res, tr.res)) call ($call IR.e_copy ($call intern (st, tr.res),
                    call))
    $decl sb    $call fresh_slot (st, $call intern (st, tr.res))
    $decl sd    $call fresh_slot (st, $call intern (st, tr.dty))
    $decl body  $call IR.e_block ($call intern (st, dt), $call IR.bslots.cons ($call IR.bslot (sb,
                    bv), $call IR.bslots.cons ($call IR.bslot (sd, $call dyn_drop (st, c, tr, dv,
                    rsl)), IR.bslots.nil)))
    $decl f     $call IR.fn_p ("ctor_dyn", $call ints_of_tys (st, ps, IR.ints.nil),
                    $call intern (st, dt), $call take_slots (st), body, false, false,
                    $call IR.ints.cons (lid, IR.ints.nil), c.file, c.at, false,
                    $call concat (c.name, "_dyn"))
    $decl back  $call restore_slots (st, outer)
    $decl idx   $call add_lifted (st, f)
    $decl m     $set st.wraps ($call wrap_list.cons ($call wrap_ent (key, -3, idx, fty,
                    $call Pa.n_unit (0, 0)), st.wraps))
    $decl ret2  idx
  }.ret2
}.ret

// A constructor's type as its value has it: the result `r`, and the flag that says it
// constructs. A module member's type is derived from its lowered function (`fn_ty`), whose
// result is the block by value and which carries no flag; its value is called at the
// reference, as inference types it (`c.out`).
$decl with_out $func ($decl t0 T.proto_ty, $decl r T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "func"} {
        $decl es   $call T.cints.val (t.esc)
        $decl es2  $if ($call T.ci_mem (es, 2000)) es ($call T.ci_sort ($call T.cints.cons (2000,
                       es), T.cints.nil))
        $decl ret2 $call T.t_func_x ($call T.tys.val (t.params), r, t.frame, t.rmut, es2,
                       $call T.cints.val (t.marks))
      }.ret2,
      $case t t)
}.ret

// A name or projection that is a constructor, as a value: its shim. Left as it is when it
// is no constructor, already a shim or a thunk holding one (`fn` set), or dynamic, whose own
// code answers `{b, d}` already. A block's local constructor is a closure, and so is its shim
// (`ctor_lshim`), which carries no `ldef` mark: it is a value, called dynamically.
$decl ctor_value $func ($decl st proto_lst, $decl r proto_lres, $decl n Pa.proto_node) {
  // Asked of every name, so nothing here walks a type: a record decides, not the type — a
  // module member's or a block function's derived type has no flag.
  $decl x   r.ir
  $decl g   $match x ($case {$prop tag "global"} x.fn, $case x -1)
  $decl c   $if ($call lt (-1, g)) ($call find_ctor ($call ctor_list.val (st.ctors), g))
                proto_ctor
  $decl lc  $if ($call lt (r.tmpl, -1)) ($call find_ctor ($call ctor_list.val (st.ctors), r.tmpl))
                proto_ctor
  $decl ret $if ($call not ($call eq_int (lc.key, -1))) {
         $decl vt   $call with_out (r.ty, lc.out)
         $decl ret2 $call lres4 ($call IR.e_closure ($call intern (st, vt),
                        $call ctor_lshim (st, r.tmpl, lc, vt, r.ty),
                        $call IR.exprs.cons (r.ir, IR.exprs.nil)), vt, r.mod, -1)
       }.ret2
      ($if ($or $or $call eq_int (c.key, -1) c.dyn $call lt (-1, c.fn)) r {
         $decl vt   $call with_out (r.ty, c.out)
         $decl ret2 $call lres4 ($call IR.e_global ($call intern (st, vt),
                        $call ctor_shim (st, g, c, vt)), vt, r.mod, r.tmpl)
       }.ret2)
}.ret

// Whether `n` constructs, where it is evaluated, through a constructor with deferrals: a
// top-level item that does is the program's to own (`top_item`), as storage written there
// with deferrals is (`Pa.storage_defers`).
$fwd ctor_in_list
// Whether call `n` constructs through a constructor with deferrals: a named one by its record;
// any other callee is a value, and whether the call constructs is inference's answer
// (`note_ctor`), since its value may answer a `drop` with deferrals.
$decl ctor_named $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) {
  $decl k   $call callee_idx (st, e, $call op (n, 0))
  $decl ret $if ($call lt (k, 0)) {
      $decl sp   $call P.span_of (n)
      $decl key  $call concat ("c:", $call concat ($call P.sval (st.isctx), $call concat ("|",
                     $call concat ($call fshort (st, $call P.sval (st.curfile)), $call concat (":",
                     $call concat ($call int_to_str (sp.line), $call concat (":",
                     $call int_to_str (sp.col))))))))
      $decl ret2 $call mem_strs ($call strs.val (st.ualloc), key)
    }.ret2
      ($call lt (-1, ($call find_ctor ($call ctor_list.val (st.ctors), k)).drop))
}.ret
$decl ctor_in $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) $match n (
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "func") $call eq_str (n.keyword, "template")) false
    ($if ($and $call eq_str (n.keyword, "call") $call ctor_named (st, e, n))
         true ($call ctor_in_list (st, e, $call Pa.nodes.val (n.operands)))),
  $case {$prop tag "block"}      ($call ctor_in_list (st, e, $call Pa.nodes.val (n.items))),
  $case {$prop tag "group"}      ($call ctor_in_list (st, e, $call Pa.nodes.val (n.items))),
  $case {$prop tag "proj_name"}  ($call ctor_in (st, e, n.target)),
  $case {$prop tag "proj_index"} ($call ctor_in (st, e, n.target)),
  $case n false
)
$decl ctor_in_list $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call ctor_in (st, e, xs.head)) true
        ($call ctor_in_list (st, e, $call Pa.nodes.val (xs.tail))),
  $case xs false
)

// The deferrals' expressions, in the order they run: the stack keeps them newest first.
$decl dfr_nodes $func ($decl xs dfr_list.node, $decl acc Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call dfr_nodes ($call dfr_list.val (xs.tail), $call Pa.nodes.cons (xs.head.node, acc)),
  $case xs ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
)

// `$alloc { … $defer … }` from a library allocator (DEFER.md step 4): the deferrals, which
// `lower_block` left on the stack, become a `$func ()` over the block's fields — what it
// captures is exactly those, since inference refused anything else — handed to the
// allocator's `defer_at` with the storage's address straight after it is made.
$decl alloc_fin $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node,
                       $decl saved dfr_list.node, $decl ir IR.proto_expr, $decl rt T.proto_ty) {
  $decl k    $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                        $call dfr_list.length (saved, 0))
  $decl top  $call dfr_take ($call dfr_list.val (st.defers), k, dfr_list.nil)
  $decl back $set st.defers saved
  $decl ret  $match top (
      $case {$prop tag "cons"} {
        $decl sp   $call P.span_of (n)
        $decl body $call Pa.n_block ($call dfr_nodes (top, Pa.nodes.nil), sp.line, sp.col)
        $decl fn   $call Pa.n_form ("func", $call Pa.nodes.cons ($call Pa.n_unit (sp.line, sp.col),
                       $call Pa.nodes.cons (body, Pa.nodes.nil)), sp.line, sp.col)
        $decl fv   $call as_value (st, $call lower (st, $call benv.val (top.head.env), fn, false))
        $decl da   $call as_value (st, $call lower (st, e,
                       $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "defer_at",
                           sp.line, sp.col), false))
        $decl rid  $call intern (st, rt)
        $decl uid  $call intern (st, T.t_unit)
        $decl s0   $call fresh_slot (st, rid)
        $decl s1   $call fresh_slot (st, uid)
        $decl bt   $call T.t_func ($call T.tys.cons (rt, T.tys.nil), T.t_int)
        $decl ad   $call IR.e_call ($call intern (st, T.t_int),
                       $call IR.e_prim ($call intern (st, bt), "box_ptr"),
                       $call IR.exprs.cons ($call IR.e_local (rid, s0), IR.exprs.nil), false)
        $decl dres $call result_of (da.ty)
        $decl dc   $call IR.e_call ($call intern (st, dres), da.ir,
                       $call IR.exprs.cons (ad, $call IR.exprs.cons (fv.ir, IR.exprs.nil)), false)
        $decl dct  $call with_pending ($call IR.exprs.cons (dc, IR.exprs.nil),
                       $call IR.e_unit (uid), uid)
        $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("v", rt),
                       $call T.fields.cons ($call T.field ("d", T.t_unit), T.fields.nil)),
                       T.props.nil)
        $decl ob   $call IR.e_block ($call intern (st, oty),
                       $call IR.bslots.cons ($call IR.bslot (s0, ir),
                       $call IR.bslots.cons ($call IR.bslot (s1, dct), IR.bslots.nil)))
        $decl ret2 $call IR.e_field (rid, ob, 0)
      }.ret2,
      $case top ir
    )
}.ret

// ------------------------------------------- DEFER.md step 3: whose storage it is
//
// A `$new` literal's deferrals are on the stack, tagged with its key, until the end of
// the block item it was made in. There they are decided: if its place flows into what the
// item's `$decl` binds — that `$decl` is the first to bind it, so it is the owner — they
// stay, and belong to the block the `$decl` is in (a scope runs them at its end; a value
// passes them out to whatever owns the record). Otherwise nothing owns the place any
// more: it is ephemeral, and they run right after the item — the end of the expression
// it was made in, as a full expression ends a C++ temporary. Stage 0 decides the same at
// run time, by whether the bound value reaches the storage.
//
// Flowing is a question about the source: through parentheses, `$if`/`$match` arms (a site
// in one has a flag, so an arm not taken runs nothing of it), `$do`'s second operand,
// `$mut`/`$const`/`$traitsof`, and a record's field initializers. Through a call it only
// *may*: the callee chooses what it hands back, so the item decides at run time, as stage 0
// does (`own_inits`, DEFER.md example 7).
$fwd flows_to

// 0, 1 or 2: does not flow, may (through a call), does.
$decl fmax $func ($decl a 0, $decl b 0) $if ($call lt (a, b)) b a

$decl flows_any $func ($decl st proto_lst, $decl xs Pa.nodes.node, $decl key "", $decl acc 0)
  $match xs (
    $case {$prop tag "cons"}
      $call flows_any (st, $call Pa.nodes.val (xs.tail), key,
          $call fmax (acc, $call flows_to (st, xs.head, key))),
    $case xs acc
  )

$decl flows_fields $func ($decl st proto_lst, $decl xs Pa.nodes.node, $decl key "", $decl acc 0)
  $match xs (
    $case {$prop tag "cons"}
      $call flows_fields (st, $call Pa.nodes.val (xs.tail), key,
          $if ($call is_form (xs.head, "decl"))
              ($call fmax (acc, $call flows_to (st, $call op (xs.head, 1), key))) acc),
    $case xs acc
  )

$decl flows_arms $func ($decl st proto_lst, $decl xs Pa.nodes.node, $decl key "", $decl acc 0)
  $match xs (
    $case {$prop tag "cons"}
      $call flows_arms (st, $call Pa.nodes.val (xs.tail), key,
          $call fmax (acc, $call flows_to (st, $call op (xs.head, 1), key))),
    $case xs acc
  )

// The body the `$specialize` at `n` expanded, or nothing when it expanded none here.
$decl find_sb $func ($decl xs sbs.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) ($call nd_val (xs.head.body))
        ($call find_sb ($call sbs.val (xs.tail), k)),
  $case xs ($call Pa.n_unit (0, 0))
)

// A call may hand back what an argument carries, and which it does is the callee's choice:
// "may", decided at run time (`own_inits`, example 7). A `$specialize` is its body,
// expanded where it stands (§4.9).
$decl flows_form $func ($decl st proto_lst, $decl n Pa.proto_node, $decl k "", $decl key "")
  $if ($call eq_str (k, "new")) ($if ($call eq_str ($call newlit_key ($call op (n, 0)), key)) 2 0)
  ($if ($call eq_str (k, "if"))
       ($call fmax ($call flows_to (st, $call op (n, 1), key),
           $call flows_to (st, $call op (n, 2), key)))
  ($if ($call eq_str (k, "match"))
       ($call flows_arms (st, $call group_items ($call op (n, 1)), key, 0))
  ($if ($call eq_str (k, "do")) ($call flows_to (st, $call op (n, 1), key))
  ($if ($call eq_str (k, "call")) {
       // §5.3a: a constructing call is the `$new` it stands for, keyed by its position
       // (`ctor_site`).
       $decl sp   $call P.span_of (n)
       $decl ret2 $if ($call Pa.pos_is (key, sp.line, sp.col)) 2
           ($if ($call lt (0, $call flows_any (st, $call group_items ($call op (n, 1)), key, 0)))
                1 0)
     }.ret2
  ($if ($or $call eq_str (k, "mut") $or $call eq_str (k, "const")
            $call eq_str (k, "traitsof"))
       ($call flows_to (st, $call op (n, 0), key))
  ($if ($call eq_str (k, "specialize"))
       ($call flows_to (st, $call find_sb ($call sbs.val (st.sbodies), $call spec_site (st, n)),
           key))
       0))))))

$decl flows_to $func ($decl st proto_lst, $decl n Pa.proto_node, $decl key "") $match n (
  $case {$prop tag "block"} ($call flows_fields (st, $call Pa.nodes.val (n.items), key, 0)),
  $case {$prop tag "group"} ($call flows_any (st, $call Pa.nodes.val (n.items), key, 0)),
  $case {$prop tag "form"}  ($call flows_form (st, n, n.keyword, key)),
  $case n 0
)

// DEFER.md example 7: storage that may have come back from a call is owned by the item's
// `$decl` only if what it binds reaches it, which is a run-time fact — and stage 0's rule
// (`reaches`). So the item computes it, as stage 0 does: every reference the bound value
// holds by value — itself, a field, a group's item, a union's member — is compared with
// the address the `$new` saved (`newptrs`). Storage holds no place (A0), so the walk
// stops at every reference.
$decl ir_or $func ($decl st proto_lst, $decl a IR.proto_expr, $decl b IR.proto_expr) {
  $decl bid $call intern (st, T.t_bool)
  $decl ret $call IR.e_if (bid, a, $call IR.e_bool (bid, true), b)
}.ret

$decl addr_of $func ($decl st proto_lst, $decl sl 0, $decl t T.proto_ty)
  $call IR.e_call ($call intern (st, T.t_int),
      $call IR.e_prim ($call intern (st, $call T.t_func ($call T.tys.cons (t, T.tys.nil), T.t_int)),
          "box_ptr"),
      $call IR.exprs.cons ($call IR.e_local ($call intern (st, t), sl), IR.exprs.nil), false)

// The walk is a list of paths, one per reference the value can hold — a path is a `Str`
// of steps, `f<i>,` for a field or group index and `m<i>,` for a union's member — and a
// test built per path. Every function here recurses only on itself and uses list types
// lowering already has: a mutually recursive group, and then a new `$specialize P.list`
// first used from inside `finish_item`'s group, each made lowering the whole compiler run
// out of memory (§5.5's retries; CLAUDE.md).
$decl fld_tys $func ($decl xs T.fields.node, $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call fld_tys ($call T.fields.val (xs.tail), $call T.tys.cons ($call T.tval (xs.head.ty), acc)),
  $case xs ($call T.tys.reverse (acc, T.tys.nil))
)
$decl push_tys $func ($decl ts T.tys.node, $decl acc T.tys.node) $match ts (
  $case {$prop tag "cons"} $call push_tys ($call T.tys.val (ts.tail), $call T.tys.cons (ts.head, acc)),
  $case ts acc
)
$decl push_paths $func ($decl ts T.tys.node, $decl i 0, $decl kind "", $decl p "",
                        $decl acc strs.node) $match ts (
  $case {$prop tag "cons"}
    $call push_paths ($call T.tys.val (ts.tail), $call add (i, 1), kind, p,
        $call strs.cons ($call concat (p, $call concat (kind, $call concat ($call int_to_str (i),
            ","))), acc)),
  $case ts acc
)

// Worklists `ts` and `ps` run in step: a type and the path that reached it.
$decl ref_paths $func ($decl st proto_lst, $decl ts T.tys.node, $decl ps strs.node,
                       $decl acc strs.node) $match ts (
  $case {$prop tag "cons"} $match ps (
    $case {$prop tag "cons"} {
      $decl t    $call T.unroll (ts.head)
      $decl p    ps.head
      $decl rt   $call T.tys.val (ts.tail)
      $decl rp   $call strs.val (ps.tail)
      $decl kids $if ($call lt (40, $call len (p))) T.tys.nil ($match t (
          $case {$prop tag "block"} ($call fld_tys ($call T.fields.val (t.fields), T.tys.nil)),
          $case {$prop tag "group"} ($call T.tys.val (t.items)),
          $case {$prop tag "union"} ($call members_of ($call canon_ty (st, ts.head))),
          $case t T.tys.nil
        ))
      $decl kind $match t ($case {$prop tag "union"} "m", $case t "f")
      $decl isr  $match t ($case {$prop tag "ref"} true, $case t false)
      $decl ret  $call ref_paths (st, $call push_tys (kids, rt),
                     $call push_paths (kids, 0, kind, p, rp),
                     $if isr ($call strs.cons (p, acc)) acc)
    }.ret,
    $case ps acc),
  $case ts acc
)

// The number a step starts with at `i`, and where the next step starts.
$decl step_num $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($and $call lt (i, $call len (s)) $call not ($call eq_int ($call byte (s, i), 44)))
      ($call step_num (s, $call add (i, 1), $call add ($call mul (acc, 10),
          $call sub ($call byte (s, i), 48))))
      acc
$decl step_end $func ($decl s "", $decl i 0)
  $if ($and $call lt (i, $call len (s)) $call not ($call eq_int ($call byte (s, i), 44)))
      ($call step_end (s, $call add (i, 1))) ($call add (i, 1))

// A union's arms for one path through member `m`: `inner` there, false elsewhere.
$decl path_arms $func ($decl st proto_lst, $decl ms T.tys.node, $decl j 0, $decl m 0,
                       $decl sl 0, $decl inner IR.proto_expr, $decl acc IR.arms.node) $match ms (
  $case {$prop tag "cons"} {
    $decl bid  $call intern (st, T.t_bool)
    $decl hit  $call eq_int (j, m)
    $decl arm  $call IR.arm ($call IR.ints.cons (j, IR.ints.nil), $if hit sl -1,
                   $if hit inner ($call IR.e_bool (bid, false)))
    $decl ret  $call path_arms (st, $call T.tys.val (ms.tail), $call add (j, 1), m, sl, inner,
                   $call IR.arms.cons (arm, acc))
  }.ret,
  $case ms ($call IR.arms.reverse (acc, IR.arms.nil))
)

// The type one step reaches: member `n` of a union (`um`), or part `n` of a block or group.
$decl step_ty $func ($decl st proto_lst, $decl t0 T.proto_ty, $decl um P.boolean, $decl n 0) {
  $decl t   $call T.unroll (t0)
  $decl pts $if um ($call members_of ($call canon_ty (st, t0))) ($match t (
      $case {$prop tag "block"} ($call fld_tys ($call T.fields.val (t.fields), T.tys.nil)),
      $case {$prop tag "group"} ($call T.tys.val (t.items)),
      $case t T.tys.nil
    ))
  $decl ret $call T.tys.nth (pts, n)
}.ret

// One step's test around the next one's, `inner`, which reads slot `s2`: a switch binding
// member `n`, or a block reading part `n` into `s2` and then testing.
$decl step_wrap $func ($decl st proto_lst, $decl sl 0, $decl t0 T.proto_ty, $decl um P.boolean,
                       $decl n 0, $decl ct T.proto_ty, $decl s2 0, $decl inner IR.proto_expr) {
  $decl bid $call intern (st, T.t_bool)
  $decl src $call IR.e_local ($call intern (st, t0), sl)
  $decl ret $if um
      ($call IR.e_switch (bid, src,
          $call path_arms (st, $call members_of ($call canon_ty (st, t0)), 0, n, s2, inner,
              IR.arms.nil),
          $call IR.e_unit ($call intern (st, T.t_unit)))) {
    $decl pid  $call intern (st, ct)
    $decl s3   $call fresh_slot (st, bid)
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("v", ct),
                   $call T.fields.cons ($call T.field ("r", T.t_bool), T.fields.nil)), T.props.nil)
    $decl ob   $call IR.e_block ($call intern (st, oty),
                   $call IR.bslots.cons ($call IR.bslot (s2, $call IR.e_field (pid, src, n)),
                   $call IR.bslots.cons ($call IR.bslot (s3, inner), IR.bslots.nil)))
    $decl ret2 $call IR.e_field (bid, ob, 1)
  }.ret2
}.ret

$decl ref_eq $func ($decl st proto_lst, $decl sl 0, $decl t0 T.proto_ty, $decl pp 0,
                    $decl prt T.proto_ty)
  $call IR.e_call ($call intern (st, T.t_bool), $call IR.e_prim ($call intern (st, $call T.t_func (
      $call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int, T.tys.nil)), T.t_bool)), "eq_int"),
      $call IR.exprs.cons ($call addr_of (st, sl, t0),
          $call IR.exprs.cons ($call addr_of (st, pp, prt), IR.exprs.nil)), false)

// Whether the value in slot `sl` (type `t0`), followed down path `p` from byte `i`, is the
// reference in slot `pp`: an `Int` compare of addresses (§8's `box_ptr`). One self-call,
// in straight-line code: two of them in two arms ran lowering out of memory as well.
$decl path_ir $func ($decl st proto_lst, $decl sl 0, $decl t0 T.proto_ty, $decl p "", $decl i 0,
                     $decl pp 0, $decl prt T.proto_ty)
  $if ($call lt (i, $call len (p))) {
    $decl um   $call eq_int ($call byte (p, i), 109)
    $decl n    $call step_num (p, $call add (i, 1), 0)
    $decl ct   $call step_ty (st, t0, um, n)
    $decl s2   $call fresh_slot (st, $call intern (st, ct))
    $decl in   $call path_ir (st, s2, ct, p, $call step_end (p, i), pp, prt)
    $decl ret  $call step_wrap (st, sl, t0, um, n, ct, s2, in)
  }.ret ($call ref_eq (st, sl, t0, pp, prt))

$decl paths_ir $func ($decl st proto_lst, $decl ps strs.node, $decl sl 0, $decl t T.proto_ty,
                      $decl pp 0, $decl prt T.proto_ty, $decl acc IR.proto_expr) $match ps (
  $case {$prop tag "cons"}
    $call paths_ir (st, $call strs.val (ps.tail), sl, t, pp, prt,
        $call ir_or (st, acc, $call path_ir (st, sl, t, ps.head, 0, pp, prt))),
  $case ps acc
)

// A maybe-owned site: its key, the flags the item sets, and the guard its entries had.
$decl mown $func ($decl k "", $decl o 0, $decl p 0, $decl g -1)
  { $decl key k  $decl ow o  $decl ep p  $decl guard g }
$decl mowns $specialize P.slist ($call mown ("", 0, 0, -1))

$decl find_mown $func ($decl xs mowns.node, $decl k "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.key, k)) xs
      ($call find_mown ($call mowns.val (xs.tail), k)),
  $case xs xs
)

// The maybe-owned sites among the top `k` entries, each with two fresh flags.
$decl mown_sites $func ($decl st proto_lst, $decl xs dfr_list.node, $decl k 0,
                        $decl init Pa.proto_node, $decl acc mowns.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k)) {
      $decl maybe $if ($call eq_str (xs.head.key, "")) false
                      ($call eq_int ($call flows_to (st, init, xs.head.key), 1))
      $decl fm    $call find_mown (acc, xs.head.key)
      $decl seen  $match fm ($case {$prop tag "cons"} true, $case fm false)
      $decl acc2  $if ($and maybe $call not (seen)) {
        $decl bid  $call intern (st, T.t_bool)
        $decl ret3 $call mowns.cons ($call mown (xs.head.key, $call fresh_slot (st, bid),
                       $call fresh_slot (st, bid), xs.head.flag), acc)
      }.ret3 acc
      $decl ret2 $call mown_sites (st, $call dfr_list.val (xs.tail), $call sub (k, 1), init, acc2)
    }.ret2 acc,
  $case xs acc
)

$decl bar_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 124)) i ($call bar_at (s, $call add (i, 1)))) i

// The flags' assignments: `ow` — the site ran (its guard) and the bound value in slot `bsl`
// reaches its storage — and `ep`, the site ran and it does not.
$decl own_inits $func ($decl st proto_lst, $decl ms mowns.node, $decl bsl 0, $decl bty T.proto_ty,
                       $decl acc IR.exprs.node) $match ms (
  $case {$prop tag "cons"} {
    $decl bid  $call intern (st, T.t_bool)
    $decl pv   $call prov_find ($call strs.val (st.newptrs), $call concat (ms.head.key, "|"))
    $decl bar  $call bar_at (pv, 0)
    $decl ps   $call ref_paths (st, $call T.tys.cons (bty, T.tys.nil),
                   $call strs.cons ("", strs.nil), strs.nil)
    $decl r    $if ($call lt (0, $call len (pv)))
                   ($call paths_ir (st, ps, bsl, bty,
                       $call digits_int ($call slice (pv, 0, bar), 0, 0),
                       $call ty_at (st, $call digits_int ($call slice (pv, $call add (bar, 1),
                           $call len (pv)), 0, 0)), $call IR.e_bool (bid, false)))
                   ($call IR.e_bool (bid, false))
    $decl g    ms.head.guard
    $decl owv  $if ($call lt (g, 0)) r
                   ($call IR.e_if (bid, $call IR.e_local (bid, g), r, $call IR.e_bool (bid, false)))
    $decl epv  $call IR.e_if (bid, $call IR.e_local (bid, ms.head.ow), $call IR.e_bool (bid, false),
                   $if ($call lt (g, 0)) ($call IR.e_bool (bid, true)) ($call IR.e_local (bid, g)))
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("o", T.t_bool),
                   $call T.fields.cons ($call T.field ("e", T.t_bool), T.fields.nil)), T.props.nil)
    $decl ob   $call IR.e_block ($call intern (st, oty),
                   $call IR.bslots.cons ($call IR.bslot (ms.head.ow, owv),
                   $call IR.bslots.cons ($call IR.bslot (ms.head.ep, epv), IR.bslots.nil)))
    $decl ret  $call own_inits (st, $call mowns.val (ms.tail), bsl, bty,
                   $call IR.exprs.cons (ob, acc))
  }.ret,
  $case ms acc
)

// The top `k` entries split into what stays — a block's own, and storage flowing into
// `init` when the item binds one — and what is ephemeral, each side in order. Storage that
// may flow (`ms`) goes to both sides, each copy guarded by the flag that says it belongs.
$decl eph_split $func ($decl st proto_lst, $decl xs dfr_list.node, $decl k 0,
                       $decl init Pa.proto_node, $decl isd P.boolean, $decl ms mowns.node)
  $match xs (
    $case {$prop tag "cons"}
      $if ($call lt (0, k)) {
        $decl r    $call dpair_val ($call eph_split (st, $call dfr_list.val (xs.tail),
                       $call sub (k, 1), init, isd, ms))
        $decl m    $if ($call eq_str (xs.head.key, "")) mowns.nil
                       ($call find_mown (ms, xs.head.key))
        $decl stay $if ($call eq_str (xs.head.key, "")) true
                       ($if isd ($call eq_int ($call flows_to (st, init, xs.head.key), 2)) false)
        $decl e    $call benv.val (xs.head.env)
        $decl ret2 $match m (
            $case {$prop tag "cons"}
              ($call dfr_pair (
                  $call dfr_list.cons ($call dfr_ent (xs.head.node, e, xs.head.key, m.head.ow),
                      r.sel),
                  $call dfr_list.cons ($call dfr_ent (xs.head.node, e, xs.head.key, m.head.ep),
                      r.others))),
            $case m
              $if stay ($call dfr_pair ($call dfr_list.cons (xs.head, r.sel), r.others))
                       ($call dfr_pair (r.sel, $call dfr_list.cons (xs.head, r.others)))
          )
      }.ret2 ($call dfr_pair (dfr_list.nil, dfr_list.nil)),
    $case xs ($call dfr_pair (dfr_list.nil, dfr_list.nil))
  )

// `irs`, in the order they run, folded onto an effect's place in `pend` (newest first).
$decl push_after $func ($decl pd IR.exprs.node, $decl irs IR.exprs.node) $match irs (
  $case {$prop tag "cons"}
    $call push_after ($call IR.exprs.cons (irs.head, pd), $call IR.exprs.val (irs.tail)),
  $case irs pd
)

$decl finish_item $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node,
                         $decl d0 dfr_list.node, $decl k 0) {
  $decl isd $call is_form (it, "decl")
  $decl ini $if isd ($call op (it, 1)) Pa.proto_node
  $decl ms  $if isd ($call mown_sites (st, $call dfr_list.val (st.defers), k, ini, mowns.nil))
                mowns.nil
  $decl sp  $call eph_split (st, $call dfr_list.val (st.defers), k, ini, isd, ms)
  $decl ret $if ($call dfr_list.is_nil (sp.others)) a {
    $decl put  $set st.defers ($call dfr_join (sp.sel, d0))
    $decl irs0 $call lower_dfr_all (st, sp.others, IR.exprs.nil)
    // The ownership flags are set before anything that reads them (`own_inits`), from the
    // value as it is built — the `$decl`'s own slot is assigned only after this runs, so
    // the value is saved in one of its own (`bv`) first.
    $decl f00  $call T.fields.val (a.flds)
    $decl bty  $match f00 ($case {$prop tag "cons"} ($call T.tval (f00.head.ty)),
                           $case f00 T.t_unit)
    $decl bv   $if ($call mowns.is_nil (ms)) -1 ($call fresh_slot (st, $call intern (st, bty)))
    $decl irs  $if ($call lt (bv, 0)) irs0
                   ($call IR.exprs.reverse ($call own_inits (st, ms, bv, bty, IR.exprs.nil), irs0))
    $decl ret2 $if isd {
      // The newest slot is this `$decl`'s: its value is built, then its storage's
      // deferrals run (`with_trail` runs its list last first).
      $decl s0   $call IR.bslots.val (a.slots)
      $decl f0   $call T.fields.val (a.flds)
      $decl ret3 $match s0 (
          $case {$prop tag "cons"} $match f0 (
            $case {$prop tag "cons"} {
              $decl ty   $call T.tval (f0.head.ty)
              $decl id   $call intern (st, ty)
              $decl i0   $call IR.eval (s0.head.init)
              $decl bi   $if ($call lt (bv, 0)) i0
                  ($call IR.e_field (id, $call IR.e_block ($call intern (st, $call T.t_block (
                      $call T.fields.cons ($call T.field ("v", ty), T.fields.nil), T.props.nil)),
                      $call IR.bslots.cons ($call IR.bslot (bv, i0), IR.bslots.nil)), 0))
              $decl ir   $call with_trail (st, $call IR.exprs.reverse (irs, IR.exprs.nil),
                             bi, id, ty)
              $decl ret4 $call blk_acc ($call IR.bslots.cons ($call IR.bslot (s0.head.slot, ir),
                             $call IR.bslots.val (s0.tail)), f0, $call T.props.val (a.prps),
                             $call benv.val (a.env), $call IR.exprs.val (a.pend))
            }.ret4,
            $case f0 a),
          $case s0 a
        )
    }.ret3
      ($call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
           $call T.props.val (a.prps), $call benv.val (a.env),
           $call push_after ($call IR.exprs.val (a.pend), irs)))
  }.ret2
}.ret

// The flags of the top `k` entries, each once (`dfr_ent`).
$decl dfr_flags $func ($decl xs dfr_list.node, $decl k 0, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k))
        ($call dfr_flags ($call dfr_list.val (xs.tail), $call sub (k, 1),
            $if ($or $call lt (xs.head.flag, 0) $call mem_int (acc, xs.head.flag)) acc
                ($call IR.ints.cons (xs.head.flag, acc))))
        acc,
  $case xs acc
)

// `ir` with each flag in `fs` set false before it runs.
$decl flag_inits $func ($decl st proto_lst, $decl fs IR.ints.node, $decl ir IR.proto_expr,
                        $decl ty T.proto_ty) $match fs (
  $case {$prop tag "cons"} {
    $decl bid  $call intern (st, T.t_bool)
    $decl id   $call intern (st, ty)
    $decl s0   $call fresh_slot (st, id)
    $decl oty  $call T.t_block ($call T.fields.cons ($call T.field ("f", T.t_bool),
                   $call T.fields.cons ($call T.field ("v", ty), T.fields.nil)), T.props.nil)
    $decl oid  $call intern (st, oty)
    $decl ob   $call IR.e_block (oid, $call IR.bslots.cons ($call IR.bslot (fs.head,
                   $call IR.e_bool (bid, false)), $call IR.bslots.cons ($call IR.bslot (s0, ir),
                       IR.bslots.nil)))
    $decl ret  $call flag_inits (st, $call IR.ints.val (fs.tail), $call IR.e_field (id, ob, 1),
                   ty)
  }.ret,
  $case fs ir
)

// DEFER.md step 5: where an ephemeral place is consumed. `v` has just been lowered, and the
// storage entries pushed since `d0` were made in it. With `all` — `$do`'s first operand,
// `$if`'s condition, `$match`'s scrutinee, whose value goes nowhere — every one is released
// right after `v`. Otherwise `v` is a call or a projection and releases what its value
// cannot hold: everything, when its type holds no frame reference; or, when it may, what
// the value turns out not to reach — the item-end test (`own_inits`) asked here, each such
// entry split in two, one released now and one flowing on, each under its flag. `self` is
// a constructing call's own entry, which is its value and flows on (`ctor_site`). Flags of
// sites in `v` are cleared before it, as an item clears its own (`item_flags`), since
// there may be no item: a function body that is not a block is consumed this way too.
$decl cons_sites $func ($decl st proto_lst, $decl xs dfr_list.node, $decl k 0, $decl self "",
                        $decl acc mowns.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k)) {
      $decl key  xs.head.key
      $decl skip $if ($call eq_str (key, "")) true ($call eq_str (key, self))
      $decl fm   $call find_mown (acc, key)
      $decl seen $match fm ($case {$prop tag "cons"} true, $case fm false)
      $decl acc2 $if ($or skip seen) acc {
        $decl bid  $call intern (st, T.t_bool)
        $decl ret3 $call mowns.cons ($call mown (key, $call fresh_slot (st, bid),
                       $call fresh_slot (st, bid), xs.head.flag), acc)
      }.ret3
      $decl ret2 $call cons_sites (st, $call dfr_list.val (xs.tail), $call sub (k, 1), self, acc2)
    }.ret2 acc,
  $case xs acc
)
// The top `k` entries split into what flows on and what is released here, each side in order.
$decl cons_split $func ($decl xs dfr_list.node, $decl k 0, $decl all P.boolean, $decl self "",
                        $decl ms mowns.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k)) {
      $decl r    $call dpair_val ($call cons_split ($call dfr_list.val (xs.tail), $call sub (k, 1),
                     all, self, ms))
      $decl key  xs.head.key
      $decl stay $if ($call eq_str (key, "")) true ($if all false ($call eq_str (key, self)))
      $decl m    $if stay mowns.nil ($call find_mown (ms, key))
      $decl e    $call benv.val (xs.head.env)
      $decl ret2 $match m (
          $case {$prop tag "cons"}
            ($call dfr_pair (
                $call dfr_list.cons ($call dfr_ent (xs.head.node, e, key, m.head.ow), r.sel),
                $call dfr_list.cons ($call dfr_ent (xs.head.node, e, key, m.head.ep), r.others))),
          $case m
            $if stay ($call dfr_pair ($call dfr_list.cons (xs.head, r.sel), r.others))
                     ($call dfr_pair (r.sel, $call dfr_list.cons (xs.head, r.others)))
        )
    }.ret2 ($call dfr_pair (dfr_list.nil, dfr_list.nil)),
  $case xs ($call dfr_pair (dfr_list.nil, dfr_list.nil))
)
$decl consume_at $func ($decl st proto_lst, $decl d0 dfr_list.node, $decl v proto_lres,
                        $decl all P.boolean, $decl self "") {
  $decl k   $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                $call dfr_list.length (d0, 0))
  $decl ret $if ($call lt (0, k)) {
    $decl xs   $call dfr_list.val (st.defers)
    $decl ty   v.ty
    $decl hold $if all false ($call T.frame_bound (ty, 0))
    $decl ms   $if hold ($call cons_sites (st, xs, k, self, mowns.nil)) mowns.nil
    $decl sp   $call cons_split (xs, k, all, self, ms)
    $decl ret2 $if ($call dfr_list.is_nil (sp.others)) v {
      $decl fs   $call dfr_flags (xs, k, IR.ints.nil)
      $decl put  $set st.defers ($call dfr_join (sp.sel, d0))
      $decl id   $call intern (st, ty)
      $decl ir0  $call flag_inits (st, fs, v.ir, ty)
      $decl irs0 $call lower_dfr_all (st, sp.others, IR.exprs.nil)
      $decl bv   $if ($call mowns.is_nil (ms)) -1 ($call fresh_slot (st, id))
      $decl irs  $if ($call lt (bv, 0)) irs0
                     ($call IR.exprs.reverse ($call own_inits (st, ms, bv, ty, IR.exprs.nil), irs0))
      $decl bi   $if ($call lt (bv, 0)) ir0
          ($call IR.e_field (id, $call IR.e_block ($call intern (st, $call T.t_block (
              $call T.fields.cons ($call T.field ("v", ty), T.fields.nil), T.props.nil)),
              $call IR.bslots.cons ($call IR.bslot (bv, ir0), IR.bslots.nil)), 0))
      $decl ret3 $call lres4 ($call with_trail (st, $call IR.exprs.reverse (irs, IR.exprs.nil),
                     bi, id, ty), ty, v.mod, v.tmpl)
    }.ret3
  }.ret2 v
}.ret

// DEFER.md example 10: an item whose arms made storage with deferrals sets those sites'
// flags false first — its `$decl`'s value, or its effect, the newest in `pend`.
$decl item_flags $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node,
                        $decl fs IR.ints.node)
  $if ($call IR.ints.is_nil (fs)) a
  ($if ($call is_form (it, "decl")) {
    $decl s0   $call IR.bslots.val (a.slots)
    $decl f0   $call T.fields.val (a.flds)
    $decl ret2 $match s0 (
        $case {$prop tag "cons"} $match f0 (
          $case {$prop tag "cons"}
            ($call blk_acc ($call IR.bslots.cons ($call IR.bslot (s0.head.slot,
                 $call flag_inits (st, fs, $call IR.eval (s0.head.init),
                     $call T.tval (f0.head.ty))),
                 $call IR.bslots.val (s0.tail)), f0, $call T.props.val (a.prps),
                 $call benv.val (a.env), $call IR.exprs.val (a.pend))),
          $case f0 a),
        $case s0 a
      )
  }.ret2 {
    $decl pd   $call IR.exprs.val (a.pend)
    $decl ret2 $match pd (
        $case {$prop tag "cons"}
          ($call blk_acc ($call IR.bslots.val (a.slots), $call T.fields.val (a.flds),
               $call T.props.val (a.prps), $call benv.val (a.env),
               $call IR.exprs.cons ($call flag_inits (st, fs, pd.head, T.t_unit),
                   $call IR.exprs.val (pd.tail)))),
        $case pd a
      )
  }.ret2)

$decl lower_item $func ($decl st proto_lst, $decl a proto_blk, $decl it Pa.proto_node) {
  $decl d0  $call dfr_list.val (st.defers)
  $decl a1  $call lower_item0 (st, a, it)
  $decl k   $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                       $call dfr_list.length (d0, 0))
  $decl a2  $call item_flags (st, a1, it,
                $call dfr_flags ($call dfr_list.val (st.defers), k, IR.ints.nil))
  $decl ret $if ($call lt (0, k)) ($call finish_item (st, a2, it, d0, k)) a2
}.ret

// DEFER.md example 12: a deferral whose owner's scope is the program, registered to run at
// its exit — the runtime's stack (`at_exit`), which runs after `main` has returned and its
// answer is printed, newest first. Registering where initialisation reaches it is what
// makes the order the reverse of initialisation across files: an imported module is
// initialised first, so its deferrals run last, and every deferral can still use what it
// imports. It is a `$func ()` lowered in the deferral's own environment, so it captures by
// value what it reads that is not a global; its body is a block, so the deferral is never a
// tail call and nothing on the stack reports a pending one (§6a). One in an arm, or on a
// call that may hand its storage back, is registered only if its flag says so. `tl` when the
// registration is a whole function body — a bare `$defer`'s effect — so in tail position.
$decl exit_reg $func ($decl st proto_lst, $decl d proto_dfr, $decl tl P.boolean) {
  $decl sp   $call P.span_of (d.node)
  $decl body $call Pa.n_block ($call Pa.nodes.cons (d.node, Pa.nodes.nil), sp.line, sp.col)
  $decl fn   $call Pa.n_form ("func", $call Pa.nodes.cons ($call Pa.n_unit (sp.line, sp.col),
                 $call Pa.nodes.cons (body, Pa.nodes.nil)), sp.line, sp.col)
  $decl fv   $call as_value (st, $call lower (st, $call benv.val (d.env), fn, false))
  $decl uid  $call intern (st, T.t_unit)
  $decl ft   $call T.t_func ($call T.tys.cons (fv.ty, T.tys.nil), T.t_unit)
  $decl c    $call IR.e_call (uid, $call IR.e_prim ($call intern (st, ft), "at_exit"),
                 $call IR.exprs.cons (fv.ir, IR.exprs.nil), tl)
  $decl ret  $if ($call lt (d.flag, 0)) c
      ($call IR.e_if (uid, $call IR.e_local ($call intern (st, T.t_bool), d.flag),
           $call IR.e_do (uid, c, $call IR.e_unit (uid)), $call IR.e_unit (uid)))
}.ret

// The top `k` entries of the stack (newest first), registered in the order they were made.
$decl exit_regs $func ($decl st proto_lst, $decl xs dfr_list.node, $decl k 0,
                       $decl acc IR.exprs.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k))
        ($call exit_regs (st, $call dfr_list.val (xs.tail), $call sub (k, 1),
             $call IR.exprs.cons ($call exit_reg (st, xs.head, false), acc)))
        acc,
  $case xs acc
)

// An effect's item: what it ran for (§3.3), then the registrations.
$decl top_eff $func ($decl st proto_lst, $decl a proto_blk, $decl regs IR.exprs.node) {
  $decl uid $call intern (st, T.t_unit)
  $decl ret $call lres ($call with_pending ($call push_after ($call IR.exprs.val (a.pend), regs),
                $call IR.e_unit (uid), uid), T.t_unit)
}.ret

// A file's top-level item whose storage has deferrals (`Pa.storage_defers`), lowered as the
// one item of a block whose scope is the program: `lower_item`'s owner walk decides as it
// does in a function — the ephemeral run at the item's end, a call that may hand the
// storage back gets its run-time flags — and what that leaves is the owner's, so it is
// registered (`exit_regs`). A `$decl`'s value, or unit for an effect. A value whose
// storage has deferrals is never a module or a template, so the result carries neither.
$decl top_item $func ($decl st proto_lst, $decl e benv.node, $decl it Pa.proto_node) {
  $decl d0   $call dfr_list.val (st.defers)
  $decl a    $call lower_item (st, $call blk_acc (IR.bslots.nil, T.fields.nil, T.props.nil, e,
                 IR.exprs.nil), it)
  $decl k    $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                        $call dfr_list.length (d0, 0))
  $decl regs $call exit_regs (st, $call dfr_list.val (st.defers), k, IR.exprs.nil)
  $decl back $set st.defers d0
  $decl s0   $call IR.bslots.val (a.slots)
  $decl f0   $call T.fields.val (a.flds)
  $decl ret  $match s0 (
      $case {$prop tag "cons"} $match f0 (
        $case {$prop tag "cons"} {
          $decl ty   $call T.tval (f0.head.ty)
          $decl id   $call intern (st, ty)
          $decl bt   $call T.t_block ($call T.fields.cons ($call T.field (f0.head.name, ty),
                         T.fields.nil), T.props.nil)
          $decl v    $call IR.e_field (id, $call IR.e_block ($call intern (st, bt),
                         $call IR.bslots.cons (s0.head, IR.bslots.nil)), 0)
          $decl ret2 $call lres ($call with_trail (st, $call IR.exprs.reverse (regs, IR.exprs.nil),
                         v, id, ty), ty)
        }.ret2,
        $case f0 ($call top_eff (st, a, regs))),
      $case s0 ($call top_eff (st, a, regs))
    )
}.ret

// The `$prop` items, kept as source. §4.10 makes a prop's value compile-time,
// so it is code the compiler still has rather than anything in the layout —
// and it is the only way to answer a projection onto a prop that is not a
// scalar, since the type keeps only `cv_opaque` for those.
$decl block_props $func ($decl xs Pa.nodes.node, $decl acc mprops.node) $match xs (
  $case {$prop tag "cons"}
    $call block_props ($call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "prop"))
            ($call mprops.cons ($call mprop ($call name_of ($call op (xs.head, 0)),
                 $call op (xs.head, 1), "prop"), acc))
            acc),
  $case xs ($call mprops.reverse (acc, mprops.nil))
)

// §4.5: "a block is scope, record, module, namespace and (props-only) trait at
// once". Both halves are built here — the layout, and, when there are props,
// the module a projection onto one is answered from. The environment recorded
// is the block's own, so a prop's body sees its siblings (§4.10 makes a prop
// visible throughout its block regardless of order).
// A props-bearing block literal is a module (§4.5: a block is scope, record, module,
// namespace and trait at once), so it needs a name — and like a `$prop`'s own identity
// it is **where it is written**: the module in scope and the first prop's span.
//
// This is where a specialisation's members actually come from, which took finding. The
// generics module `spec_build` creates holds only the bindings for `T`; the template's
// *body* is an ordinary block with props, lowered through here, and it used to take
// `fresh_mod`'s empty path — so every `cons`, `nth` and `reverse` in the program was
// named `mpl_fe_<n>` off the **entry file's** rank counter. `spec_build` entering the
// specialisation's key is what makes the body's key distinguish instantiations.
//
// Built once per block literal in the *source*, not per value, so the string costs
// nothing that scales with the program's run.
$decl blk_key $func ($decl st proto_lst, $decl ps mprops.node) $match ps (
  $case {$prop tag "cons"} {
    $decl sp $call P.span_of (ps.head.node)
    $decl ret  $call concat ($call P.sval (st.curmod),
                 $call concat ("_b", $call concat ($call int_to_str (sp.line),
                 $call concat ("_", $call int_to_str (sp.col)))))
  }.ret,
  $case ps ($call P.sval (st.curmod))
)

// A block literal's members, lowered where it is: outside whatever `$func` literal it is in,
// whose own name (`scname`, a self-reference) is not the members' to resolve — a constructor's
// name inside them is its block's receiver (§4.10).
$decl eager_props $func ($decl st proto_lst, $decl md 0, $decl ps mprops.node,
                         $decl n Pa.proto_node) {
  $decl o   $call P.sval (st.scname)
  $decl c   $set st.scname ""
  $decl ret $call force_props (st, md, ps, n, 0)
  $decl b   $set st.scname o
}.ret
$decl lower_block $func ($decl st proto_lst, $decl e benv.node, $decl xs Pa.nodes.node,
    $decl x P.proto_span) {
  // §4.10: the block a `$decl` is declaring claims its receiver, by the literal's span.
  $decl mine $and $call not ($call eq_str ($call P.sval (st.rname), ""))
                 $and $call eq_int ($call P.ival (st.rline), x.line)
                  $call eq_int ($call P.ival (st.rcol), x.col)
  $decl rn   $call P.sval (st.rname)
  $decl rq   $call P.sval (st.rqual)
  $decl rk   $call P.sval (st.rkind)
  $decl dfs  $call dfr_list.val (st.defers)
  // Adopted by the declaring block: left on the stack, so its end and any `$try` run them.
  // Read on entry, since the literal's own `$decl`s set the mark afresh.
  $decl kept $call Pa.pos_is ($call P.sval (st.keepat), x.line, x.col)
  $decl kc   $if kept ($set st.keepat "") ($call P.sval (st.keepat))
  $decl isc  $call P.bval (st.nextscope)
  $decl ns0  $set st.nextscope false
  // The props are registered before the items, which name them (§4.10: a prop is visible
  // throughout its block) — through the module, as a file's top-level props are. They see
  // the enclosing scope and each other, never an ordered sibling, which is inference's
  // environment for them too.
  $decl ps $call block_props (xs, mprops.nil)
  $decl md $if ($call mprops.is_nil (ps)) -1
               ($call fresh_mod_in (st, ps, e, "", $call blk_key (st, ps),
                   $call P.sval (st.curfile)))
  $decl reg $if ($call lt (md, 0)) 0 ($call note_opaqs (st, md, ps))
  $decl a  $call lower_items (st, $call blk_acc (IR.bslots.nil, T.fields.nil, T.props.nil,
                 $if ($call lt (md, 0)) e ($call with_props (e, ps, md)), IR.exprs.nil), xs)
  $decl ty $call T.t_block ($call T.fields.rev_free ($call T.fields.val (a.flds), T.fields.nil),
                            $call T.props.val (a.prps))
  $decl id $call intern (st, ty)
  $decl ir0 $call with_trail (st, $call IR.exprs.val (a.pend),
      $call IR.e_block (id, $call IR.bslots.rev_free ($call IR.bslots.val (a.slots),
          IR.bslots.nil)), id, ty)
  // In an arm, the literal may not run: a flag set once it has is what its deferrals ask.
  $decl fl $if ($and kept $call lt (0, $call P.ival (st.armdepth)))
               ($call fresh_slot (st, $call intern (st, T.t_bool))) -1
  $decl ir $if kept
      ($do ($set st.defers ($call tag_store ($call dfr_list.val (st.defers),
                $call sub ($call dfr_list.length ($call dfr_list.val (st.defers), 0),
                           $call dfr_list.length (dfs, 0)),
                $call keep_key (x.line, x.col), fl, dfs)))
           ($call with_flag (st, fl, true, ir0, id, ty)))
      ($call with_defers (st, dfs, ir0, id, ty, isc))
  // Captured as a reference (§4.10: "the receiver is a reference with the qualifier of
  // what the block was declared as") — read-only for a value, mutable for `$mut` storage —
  // to the block, or for an `$impl`'s override to the `$impl`'s result, which is what the
  // `$decl` over it holds (§4.12). See `recv_wrap`.
  $decl imp $and $call eq_int ($call P.ival (st.rbline), x.line)
                $call eq_int ($call P.ival (st.rbcol), x.col)
  $decl rty $if imp
                ($if ($call P.bval (st.rbov))
                     ($call T.override_ty ($call T.tval (st.rbase), $call T.props.val (a.prps)))
                     ($call T.impl_ty ($call T.tval (st.rbase), $call T.props.val (a.prps))))
                ty
  $decl rct $if ($call eq_str (rq, "mut"))
                ($call T.t_ref_k ("mut", rty, $if ($call eq_str (rk, "alloc")) T.k_alloc ""))
                ($call T.t_ref ("const", rty))
  $decl rcv $set st.recvs ($if ($and mine $call not ($call lt (md, 0)))
                ($call rcv_list.cons ($call rcv_ent (md, rn, rct), st.recvs))
                ($call rcv_list.val (st.recvs)))
  // INCREMENTAL.md 3c: the members are lowered with the block, so they are code of the file
  // the block is written in, as a module's are (`force_props`). Lowered on first projection,
  // a member projected from another module was that module's request (`mpl_req`), and a load
  // read from a record could not ask for it again: its environment is a function's scope.
  // Not in a specialisation: a template may specialise itself without end, and only lowering
  // members on demand keeps that finite (a load read from its record lowers its own
  // specialisations' members again, `lc_relower`). Nor in a type-only position, which is
  // never evaluated.
  $decl egr $if ($if ($call lt (md, 0)) false ($if ($call eq_str ($call P.sval (st.isctx), ""))
                ($call eq_int ($call P.ival (st.tonly), 0)) false))
                ($call eager_props (st, md, ps, $call Pa.n_unit (x.line, x.col))) 0
  $decl ret $call lres3 (ir, ty, md)
}.ret

// §4.9's instance, completing the `$fwd` above `spec_reuse_inst`: it needs the block
// machinery, which is here.
// One instance. `md` and `prps` are the props module and the props' values: made
// here on the first use (`fresh` true), handed in from the memo on every later one.
// The value is the instance block, reached through an outer block whose first slots
// hold the arguments — the IR has no other way to give a slot an initializer, and
// the generics must not become fields of the instance (§4.9 binds them, it does not
// prepend them to the layout).
$decl spec_inst $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                       $decl args  Pa.nodes.node, $decl gm 0, $decl md0 0, $decl bty0 T.proto_ty,
                       $decl fresh P.boolean, $decl n Pa.proto_node) {
  $decl items $call body_items (r.body)
  $decl dfs $call dfr_list.val (st.defers)
  $decl ga  $call bind_args (st, e, $call strs.val (r.generics), args,
                $call gen_acc ($call tmpl_env (st, r), IR.bslots.nil, T.fields.nil))
  $decl a   $call lower_items (st, $call blk_acc (IR.bslots.nil, T.fields.nil, T.props.nil,
                $call benv.val (ga.env), IR.exprs.nil), $call drop_props (items, Pa.nodes.nil))
  $decl prps $if fresh ($call inst_props (st, items, T.props.nil)) ($call props_of_ty (bty0))
  $decl ps   $call block_props (items, mprops.nil)
  // The props see the template's environment and the generics as props — never the
  // instance's slots, since §4.10 forbids a prop reading an ordered sibling.
  $decl md  $if fresh
      ($if ($call mprops.is_nil (ps)) -1
           ($call fresh_mod_in (st, ps, $call with_gens (r.env, $call strs.val (r.generics), gm),
                "", $call blk_key (st, ps), $call P.sval (st.curfile))))
      md0
  $decl reg $if ($and fresh $call lt (-1, md)) ($call note_opaqs (st, md, ps)) 0
  $decl ity $call T.t_block ($call T.fields.reverse ($call T.fields.val (a.flds), T.fields.nil),
      prps)
  $decl iid $call intern (st, ity)
  $decl iir0 $call with_trail (st, $call IR.exprs.val (a.pend),
      $call IR.e_block (iid,
          $call IR.bslots.reverse ($call IR.bslots.val (a.slots), IR.bslots.nil)), iid, ity)
  $decl iir $call with_defers (st, dfs, iir0, iid, ity, false)
  $decl ng  $call strs.length (r.generics, 0)
  $decl isl $call fresh_slot (st, iid)
  $decl oty $call T.t_block ($call T.fields.reverse (
                $call T.fields.cons ($call T.field ("$inst", ity), $call T.fields.val (ga.flds)),
                T.fields.nil), T.props.nil)
  $decl oid $call intern (st, oty)
  $decl oir $call IR.e_block (oid, $call IR.bslots.reverse (
                $call IR.bslots.cons ($call IR.bslot (isl, iir), $call IR.bslots.val (ga.slots)),
                IR.bslots.nil))
  $decl ret $call lres3 ($call IR.e_field (iid, oir, ng), ity, md)
}.ret

// §4.9's self-reaching instance: a body whose `$func` member specialises the template it is
// in, at the same argument types — `counter T { $decl n T  $decl next $func () $specialize
// counter ($call add (n, 1)) }`. Each use builds the instance inline, and `next`'s body is
// one more such use, so lowering it inline lowers `next` again, without end. So the
// instance is lowered once more as a **builder**, a lifted function whose parameters are the
// generics and whose body is the instance block; a use inside a `$func` literal while it is
// lowered is a call to it (`spec_again`). The builder's result type is §5.5's knot, tied as
// a recursive member's is: a first pass against a placeholder `R` derives `B(R)`, the
// result is `μR. B(R)`, and a second pass is lowered against that. The site itself, and
// every later use, still builds the instance inline, sharing `next` through `fnmemo`.
//
// A use directly among the items — `$decl m $if c ($specialize t ($call add (n, 1))).m n`
// — is the same recursion with nothing to defer it, which a branch may still end (§4.9:
// "like any unconditional recursion"). Its builder calls itself there, and since an inline
// build would unfold the use again, the site and every later use call the builder too.
$decl gen_params $func ($decl st proto_lst, $decl gs strs.node, $decl ks IR.ints.node,
                        $decl e benv.node, $decl acc IR.ints.node) $match gs (
  $case {$prop tag "cons"} $match ks (
    $case {$prop tag "cons"} {
      $decl kb  $call key_bind (st, ks.head)
      $decl ki  $call intern (st, kb.ty)
      $decl sl  $call fresh_slot (st, ki)
      $decl ret $call gen_params (st, $call strs.val (gs.tail), $call IR.ints.val (ks.tail),
          $call benv.cons ($call bind_ent6 (gs.head, "local", sl, kb.ty, -1, kb.tmpl), e),
          $call IR.ints.cons (ki, acc))
    }.ret,
    $case ks ($call binding_done (e, $call IR.ints.reverse (acc, IR.ints.nil)))),
  $case gs ($call binding_done (e, $call IR.ints.reverse (acc, IR.ints.nil)))
)


// A builder's frame bindings (`tmpl_groups`), bound to parameter slots after the generics'.
// A `$fwd` binding is its cell, as a closure captures it.
$decl cap_params $func ($decl st proto_lst, $decl cs benv.node, $decl e benv.node,
                        $decl acc IR.ints.node) $match cs (
  $case {$prop tag "cons"} {
    $decl ki  $call intern (st, $call cap_ty (cs.head))
    $decl sl  $call fresh_slot (st, ki)
    $decl ret $call cap_params (st, cs.tail,
        $call benv.cons ($call bind_ent6 (cs.head.name,
            $if ($call is_fwd_kind (cs.head.kind)) "fwdl" "local", sl, $call T.tval (cs.head.ty),
            cs.head.mod, cs.head.tmpl), e),
        $call IR.ints.cons (ki, acc))
  }.ret,
  $case cs ($call binding_done (e, $call IR.ints.reverse (acc, IR.ints.nil)))
)

// The builder's views: each group's bindings on parameter slots in `tmpl_groups`' order,
// rebound onto that template's view — or for the builder's own template, onto `b0`, which
// has the generics.
$decl pviews $func ($decl v tviews.node, $decl ts IR.ints.node) { $decl views v  $decl tys ts }
$decl param_views $func ($decl st proto_lst, $decl gs tviews.node, $decl b0 benv.node,
                         $decl rid 0, $decl accv tviews.node, $decl acct IR.ints.node) $match gs (
  $case {$prop tag "cons"} {
    $decl base $if ($call eq_int (gs.head.id, rid)) b0 ($call src_env (st, gs.head.id))
    $decl c    $call cap_params (st, gs.head.env, base, IR.ints.nil)
    $decl ret  $call param_views (st, gs.tail, b0, rid,
                   $call tviews.cons ($call tview_ent (gs.head.id, c.env), accv),
                   $call IR.ints.reverse (c.tys, acct))
  }.ret,
  $case gs ($call pviews (accv, $call IR.ints.reverse (acct, IR.ints.nil)))
)

$decl knot_pass $func ($decl x IR.proto_expr, $decl t T.proto_ty, $decl m 0, $decl ps IR.ints.node,
                       $decl ss IR.ints.node)
  { $decl ir x  $decl ty t  $decl mod m  $decl params ps  $decl slots ss }

$decl proto_knot $call knot_pass (IR.proto_expr, T.t_bot, -1, IR.ints.nil, IR.ints.nil)

$decl spec_fn_body $func ($decl st proto_lst, $decl r proto_tmpl, $decl keys IR.ints.node,
                          $decl gm 0) {
  $decl items $call body_items (r.body)
  $decl outer $call slots_push (st)
  $decl org   $call rg_off (st)
  $decl odf   $call dfr_list.val (st.defers)
  $decl clr   $set st.defers dfr_list.nil
  $decl oad   $call P.ival (st.armdepth)
  $decl cad   $set st.armdepth 0
  $decl gs    $call tmpl_groups (st, r)
  $decl b     $call gen_params (st, $call strs.val (r.generics), keys, $call tmpl_env (st, r),
                  IR.ints.nil)
  // What the body reads of a frame is a parameter after the generics, and every template it
  // reaches is lowered against those (`tmpl_groups`).
  $decl c     $call param_views (st, gs, b.env, r.id, tviews.nil, IR.ints.nil)
  $decl tv0   $call tviews.val (st.tview)
  $decl tvs   $set st.tview ($call tviews.reverse ($call tviews.reverse (c.views, tviews.nil), tv0))
  $decl a     $call lower_items (st, $call blk_acc (IR.bslots.nil, T.fields.nil, T.props.nil,
                  $call tmpl_env (st, r), IR.exprs.nil), $call drop_props (items, Pa.nodes.nil))
  $decl prps  $call inst_props (st, items, T.props.nil)
  $decl ps    $call block_props (items, mprops.nil)
  $decl md    $if ($call mprops.is_nil (ps)) -1
                  ($call fresh_mod_in (st, ps, $call with_gens (r.env, $call strs.val (r.generics),
                       gm), "", $call blk_key (st, ps), $call P.sval (st.curfile)))
  $decl reg   $if ($call lt (-1, md)) ($call note_opaqs (st, md, ps)) 0
  $decl ity   $call T.t_block ($call T.fields.reverse ($call T.fields.val (a.flds), T.fields.nil),
                  prps)
  $decl iid   $call intern (st, ity)
  $decl iir0  $call with_trail (st, $call IR.exprs.val (a.pend),
                  $call IR.e_block (iid,
                      $call IR.bslots.reverse ($call IR.bslots.val (a.slots), IR.bslots.nil)),
                  iid, ity)
  // A deferral is lowered here, at the frame's exit, and may name a template too — so the
  // views stay until it has been.
  $decl iir   $call with_defers (st, dfr_list.nil, iir0, iid, ity, false)
  $decl tvr   $set st.tview tv0
  $decl rdf   $set st.defers odf
  $decl rad   $set st.armdepth oad
  $decl ss    $call take_slots (st)
  $decl back  $call restore_slots (st, outer)
  $decl rgb   $set st.rgn org
  $decl ret   $call knot_pass (iir, ity, md,
                  $call IR.ints.reverse ($call IR.ints.reverse (b.tys, IR.ints.nil), c.tys), ss)
}.ret

// Lowered against `ty` until the body derives what it was lowered against — up to §5.5's
// unrolling, which is what a `μ` derives. A use projected inside the `$func` is the case
// that needs more than one round: against the placeholder the projection fails and the
// member types as ⊥, and only the next round sees the field.
$decl settled $func ($decl p proto_knot, $decl t T.proto_ty) { $decl pass p  $decl ty t }
$decl knot_settle $func ($decl st proto_lst, $decl r proto_tmpl, $decl keys IR.ints.node,
                         $decl gm 0, $decl sa proto_lsnap, $decl d0 0, $decl f 0,
                         $decl ty T.proto_ty, $decl k 0, $decl n Pa.proto_node) {
  $decl a0  $call add_spec (st, $call spec_ent_x (r.id, keys, -3, ty, r.vk, d0, f))
  $decl ea  $call eval_diags (st.errs)
  $decl pb  $call spec_fn_body (st, r, keys, gm)
  $decl ok  $call T.same ($call T.unroll (ty), pb.ty)
  $decl ret $if ok ($call settled (pb, ty))
      ($if ($call lt (0, k)) {
        $decl rb   $call put_snap (st, sa)
        $decl re   $set st.errs ea
        $decl ret2 $call knot_settle (st, r, keys, gm, sa, d0, f, pb.ty, $call isub (k, 1), n)
      }.ret2 {
        $decl e0   $call err (st, $call concat (
            "this specialisation reaches itself and its type does not settle: lowered against ",
            $call concat ($call T.show (ty), $call concat (", it derives ", $call T.show (pb.ty)))),
            n)
        $decl ret3 $call settled (pb, ty)
      }.ret3)
}.ret

$decl spec_knot $func ($decl st proto_lst, $decl e benv.node, $decl r proto_tmpl,
                       $decl args Pa.nodes.node, $decl keys IR.ints.node, $decl n Pa.proto_node,
                       $decl gm 0, $decl sn proto_lsnap, $decl er Pa.diags.node, $decl d0 0,
                       $decl ns 0, $decl dr P.boolean,
                       $decl tail P.boolean) {
  // The first build is discarded with its diagnostics — what it lowered at the use was a
  // placeholder, and projecting from one fails — and with the slots it took in this frame.
  $decl rb   $call put_snap (st, sn)
  $decl re   $set st.errs er
  $decl rs   $set st.nslots ns
  // The body moves into a function of its own, so what it reads of the frame it was in is
  // passed (`tmpl_groups`).
  $decl cs   $call tmpl_cs (st, r)
  $decl ret  {
    $decl f    $call reserve_lifted (st)
    $decl sa   $call take_snap (st)
    $decl ea   $call eval_diags (st.errs)
    $decl pv   $call fresh_var (st)
    $decl a0   $call add_spec (st, $call spec_ent_x (r.id, keys, -3, $call T.t_var (pv), r.vk,
                   d0, f))
    $decl pa   $call spec_fn_body (st, r, keys, gm)
    $decl rba  $call put_snap (st, sa)
    $decl rea  $set st.errs ea
    $decl ty   $if ($call T.occurs (pa.ty, pv)) ($call T.close_var (pa.ty, pv))
                   ($call T.tval (pa.ty))
    $decl gd   $if ($call T.unguarded_rec (ty))
        ($call err (st, $call concat (
            "this specialisation reaches itself through a value, not storage, so it has no layout (§5.5). Derived ",
            $call T.show (ty)), n))
        0
    $decl kn   $call knot_settle (st, r, keys, gm, sa, d0, f, ty, 3, n)
    $decl pb   kn.pass
    $decl fn   $call IR.fn_p ("spec", pb.params, $call intern (st, kn.ty), pb.slots, pb.ir, false,
                   false, IR.ints.nil, $call P.sval (st.curfile), $call next_rank (st), false,
                   $call P.sval (st.curmod))
    $decl put  $call put_lifted (st, f, fn)
    // Built inline, the site would reach its own direct use again; so it, and every later
    // use, calls the builder. A reach only through a `$func` shares that `$func` instead.
    $decl fe   $call spec_ent_x (r.id, keys, pb.mod, $if dr kn.ty pb.ty, r.vk, 0, $if dr f -1)
    $decl a2   $call add_spec (st, fe)
    $decl ret2 $if dr ($call spec_call (st, e, args, keys, fe, pb.mod, tail, cs, n))
                   ($call spec_inst (st, e, r, args, -1, pb.mod, pb.ty, false, n))
  }.ret2
}.ret

// ----------------------------------------------------------------- the file
//
// §3.3: a file is a block, so its top level is a list of `$decl`s and its
// inferred type is those names with their solved types — which is where the
// global environment comes from, in the same order.
//
// Every top-level `$decl` becomes an `IR.fn`: a `$func` literal becomes itself,
// and anything else becomes a zero-argument thunk that computes it. That keeps
// one rule for the backend — a global is a function index — and leaves the
// order they must run in as the order they appear, which §4.10 already fixes.

// §6a's cheap case needs to know whether the function tail-calls *itself*,
// which is only answerable once its own global index is known — so it is
// decided here rather than in `lower_func`.
$fwd self_tails

$decl self_tails_list $func ($decl xs IR.exprs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call self_tails (xs.head, i)) true
        ($call self_tails_list ($call IR.exprs.val (xs.tail), i)),
  $case xs false
)

$decl self_tails_arms $func ($decl xs IR.arms.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call self_tails (xs.head.body, i)) true ($call self_tails_arms (xs.tail, i)),
  $case xs false
)

$decl self_tails $func ($decl e IR.proto_expr, $decl i 0) $match e (
  $case {$prop tag "call"} {
    $decl c $call IR.eval (e.callee)
    $decl ret $match c (
        $case {$prop tag "global"} ($if e.tail ($call eq_int (c.fn, i)) false),
        // A local `$func` calling itself is a closure over itself (P10).
        $case {$prop tag "closure"} ($if e.tail ($call eq_int (c.fn, i)) false),
        $case c false
      )
  }.ret,
  // Only tail position matters, so the arms of an `$if` and the second operand
  // of a `$do` — never the condition or the first operand (§7.7).
  $case {$prop tag "if"}
    $if ($call self_tails (e.then, i)) true
        ($call self_tails (e.els, i)),
  $case {$prop tag "do"} ($call self_tails (e.then, i)),
  $case {$prop tag "switch"}
    $if ($call self_tails_arms ($call IR.arms.val (e.arms), i)) true
        ($call self_tails (e.default, i)),
  $case e false
)

// ------------------------------------------------- mutually recursive groups
//
// §6a: a direct self tail call is a loop, but a *mutual* one is not — the group
// has to become one function with a state variable and one dispatch loop. The
// group is a strongly connected component of the tail-call graph, which §4.11's
// `$fwd` guarantees is knowable: the slots are completed in one block.

$decl edge       $func ($decl a 0, $decl b 0) { $decl from a  $decl to b }
$decl proto_edge $call edge (0, 0)
$decl edges      $specialize P.slist proto_edge

$fwd tail_targets

$decl tail_targets_arms $func ($decl xs IR.arms.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call tail_targets_arms (xs.tail, $call tail_targets (xs.head.body, acc)),
  $case xs acc
)

// Only tail position counts (§7.7): the arms of an `$if`, the second operand
// of a `$do`, the arms and default of a `$switch`.
$decl tail_targets $func ($decl e IR.proto_expr, $decl acc IR.ints.node) $match e (
  $case {$prop tag "call"} {
    $decl c $call IR.eval (e.callee)
    $decl ret $match c (
        $case {$prop tag "global"}
          $if e.tail ($if ($call mem_int (acc, c.fn)) acc ($call IR.ints.cons (c.fn, acc))) acc,
        $case c acc
      )
  }.ret,
  $case {$prop tag "if"}
    $call tail_targets (e.els, $call tail_targets (e.then, acc)),
  $case {$prop tag "do"} ($call tail_targets (e.then, acc)),
  $case {$prop tag "switch"}
    $call tail_targets (e.default,
        $call tail_targets_arms ($call IR.arms.val (e.arms), acc)),
  $case e acc
)

$decl add_edges $func ($decl i 0, $decl ts IR.ints.node, $decl acc edges.node) $match ts (
  $case {$prop tag "cons"}
    $call add_edges (i, ts.tail, $call edges.cons ($call edge (i, ts.head), acc)),
  $case ts acc
)

$decl collect_edges $func ($decl fs IR.fns.node, $decl i 0, $decl acc edges.node) $match fs (
  $case {$prop tag "cons"}
    $call collect_edges ($call IR.fns.val (fs.tail), $call add (i, 1),
        $call add_edges (i, $call tail_targets (fs.head.body, IR.ints.nil), acc)),
  $case fs acc
)

// The tail-call graph as arrays: entry `i` of `out` is the targets of `i`'s tail calls, and
// of `inn` the functions tail-calling `i`. Mutual reachability is an *intersection* — `j` is
// in `i`'s component exactly when `i` reaches `j` and `j` reaches `i` — and reaching `i`
// backwards is reaching it forwards along `inn`.
$decl adj_fill $func ($decl a $call array (0, IR.ints.node), $decl es edges.node,
                      $decl back P.boolean)
  $match es (
    $case {$prop tag "cons"}
      ($do {
         $decl k   $if back es.head.to es.head.from
         $decl c   $call at (a, k)
         $decl w   $set c ($call IR.ints.cons ($if back es.head.from es.head.to,
                       $call IR.ints.val (c)))
         $decl ret ()
       }.ret ($call adj_fill (a, es.tail, back))),
    $case es a
  )
$decl adj_of $func ($decl es edges.node, $decl n 0, $decl back P.boolean)
  $call adj_fill ($call array (n, IR.ints.node), es, back)
$decl adj_at $func ($decl a $call array (0, IR.ints.node), $decl i 0)
  $call IR.ints.val ($call at (a, i))
// An adjacency array given back, each node's list and then the array.
$decl adj_free $func ($decl a $call array (0, IR.ints.node), $decl i 0)
  $if ($call lt (i, $call alen (a)))
      ($do ($call IR.ints.free ($call adj_at (a, i))) ($call adj_free (a, $call add (i, 1))))
      ($call P.raw_free ($call P.array_ptr (a)))

$decl ints_cat $func ($decl xs IR.ints.node, $decl ys IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call ints_cat ($call IR.ints.val (xs.tail), $call IR.ints.cons (xs.head, ys)),
  $case xs ys
)

// Depth first from `stack`, marking each node reached with `k` in `seen` and collecting it.
// A node lands in its own set exactly when a cycle returns to it, which is what makes the
// intersection mean what it should. `seen` is marked with the search's own `k`, so one
// array serves every search without being cleared.
$decl dfs $func ($decl adj $call array (0, IR.ints.node), $decl seen $call array (0, 0),
                 $decl k 0, $decl stack IR.ints.node, $decl acc IR.ints.node) $match stack (
  $case {$prop tag "cons"}
    $if ($call eq_int ($call P.ival ($call at (seen, stack.head)), k))
        ($call dfs (adj, seen, k, $call IR.ints.val (stack.tail), acc))
        ($do {
           $decl c   $call at (seen, stack.head)
           $decl w   $set c k
           $decl ret ()
         }.ret ($call dfs (adj, seen, k, $call ints_cat ($call adj_at (adj, stack.head),
                    $call IR.ints.val (stack.tail)), $call IR.ints.cons (stack.head, acc)))),
  $case stack acc
)

// `x` into the ascending `xs`.
$decl ins_int $func ($decl xs IR.ints.node, $decl x 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (x, xs.head)) ($call IR.ints.cons (x, xs))
        ($if ($call eq_int (x, xs.head)) xs
             ($call IR.ints.cons (xs.head, $call ins_int ($call IR.ints.val (xs.tail), x)))),
  $case xs ($call IR.ints.cons (x, IR.ints.nil))
)

// The members of `fw` that the backward search from `i` also marked, `i` itself apart, in
// ascending order — and whether any is below `i`, whose component was recorded already.
$decl scc_r $func ($decl ms IR.ints.node, $decl low P.boolean) { $decl mem ms  $decl below low }
$decl scc_of $func ($decl fw IR.ints.node, $decl bseen $call array (0, 0), $decl i 0,
                    $decl acc IR.ints.node, $decl low P.boolean) $match fw (
  $case {$prop tag "cons"}
    $if ($if ($call eq_int (fw.head, i)) false
             ($call eq_int ($call P.ival ($call at (bseen, fw.head)), i)))
        ($call scc_of ($call IR.ints.val (fw.tail), bseen, i, $call ins_int (acc, fw.head),
             $if low true ($call lt (fw.head, i))))
        ($call scc_of ($call IR.ints.val (fw.tail), bseen, i, acc, low)),
  $case fw ($call scc_r (acc, low))
)

// `i`'s component, from its two searches, when `i` is its lowest member.
$decl group_at $func ($decl out $call array (0, IR.ints.node),
                      $decl inn $call array (0, IR.ints.node),
                      $decl fseen $call array (0, 0), $decl bseen $call array (0, 0), $decl i 0,
                      $decl acc IR.groups.node) {
  $decl fw  $call dfs (out, fseen, i, $call adj_at (out, i), IR.ints.nil)
  $decl bw  $call dfs (inn, bseen, i, $call adj_at (inn, i), IR.ints.nil)
  $decl r   $call scc_of (fw, bseen, i, IR.ints.nil, false)
  $decl ret $if ($or r.below $call IR.ints.is_nil ($call IR.ints.val (r.mem))) acc
                ($call IR.groups.cons ($call IR.group_of ($call IR.ints.cons (i,
                    $call IR.ints.val (r.mem))), acc))
}.ret
// One entry per component, recorded against its lowest member so a component is not
// emitted once per member. A function with no tail call out, or none in, is in none, and
// is not searched from. This used to run, per function, two searches each rescanning the
// whole edge list at every node and testing membership in a list: 12% of lowering.
$decl find_groups $func ($decl out $call array (0, IR.ints.node),
                         $decl inn $call array (0, IR.ints.node),
                         $decl fseen $call array (0, 0), $decl bseen $call array (0, 0),
                         $decl i 0, $decl n 0, $decl acc IR.groups.node)
  $if ($call not ($call lt (i, n))) ($call IR.groups.reverse (acc, IR.groups.nil))
      ($call find_groups (out, inn, fseen, bseen, $call add (i, 1), n,
          $if ($or $call IR.ints.is_nil ($call adj_at (out, i))
                   $call IR.ints.is_nil ($call adj_at (inn, i)))
              acc ($call group_at (out, inn, fseen, bseen, i, acc))))

$decl append_fns $func ($decl xs IR.fns.node, $decl ys IR.fns.node) $match xs (
  $case {$prop tag "cons"}
    $call IR.fns.cons (xs.head, $call append_fns ($call IR.fns.val (xs.tail), ys)),
  $case xs ys
)

$decl fns_acc $func ($decl fs IR.fns.node, $decl n 0) { $decl funcs fs  $decl count n }

// §4.11 puts a `$fwd`'s slot at the *`$fwd`'s* position, completed by a later
// `$decl` — so the items and the block's fields are not one to one, and walking
// them in lockstep would misalign every name after the first forward
// declaration. The fields are the authority on order, so this walks those and
// finds each one's completing `$decl`.
// A lowered top-level `$decl`: the function it became, and — when its value
// was compile-time — the module or template it is.
$decl topfn $func ($decl f IR.proto_fn, $decl m 0, $decl tm 0)
  { $decl fn f  $decl mod m  $decl tmpl tm }

// §4.10 in the entry file: a `$decl`'s initializer is evaluated in source order and sees
// what precedes it — but `e` binds every global up front, so a name a *later* field binds
// was visible to it. The one way that changes a meaning is §2.1's shadowable intrinsic,
// whose idiom is exactly this: `$decl isub sub` above the file's own `sub` keeps the root
// one, and stage 0 and the checker both resolve it there. Lowering bound it to the file's
// subtyping `sub` instead — `cc` refused that only because the types differed, and
// `$decl ln len` above a `$decl len` returning 99 compiled to 99 where stage 0 says 3.
// Any other forward name is an unknown name to the checker. So an initializer sees the
// root binding again for every later field that shadows one — a thunk's and, since SPEC
// §4.1 says "visible from this point onward" of a `$func` too, a `$func`'s body and
// defaults: `diff` calling `sub` above the file's own `sub` calls the intrinsic, as the
// checker typed it. A body that wants the later one `$fwd`s it (§4.11). Module members
// get the same from `later_members`.
$decl later_roots $func ($decl st proto_lst, $decl fs T.fields.node, $decl e benv.node)
    $match fs (
  $case {$prop tag "cons"} {
    $decl f   $call lookup ($call benv.val (st.rootenv), fs.head.name)
    $decl e2  $if f.hit ($call benv.cons ($call bind_ent6 (f.bnd.name, f.bnd.kind, f.bnd.slot,
                  f.bnd.ty, f.bnd.mod, f.bnd.tmpl), e)) e
    $decl ret $call later_roots (st, $call T.fields.val (fs.tail), e2)
  }.ret,
  $case fs e
)

// One top-level item lowered: the environment the next sees, its function, and the effects
// left. Apart from `lower_top`, so that the recursion over the items is a tail call (§7.7):
// with this in the same block, an entry file of 900 items held 900 large frames, and lowering
// `lower.mpl` came within a few frames of an 8 MB stack.
$decl top_r $func ($decl e benv.node, $decl f IR.proto_fn, $decl x eff_items.node)
  { $decl env e  $decl fn f  $decl rest x }
$decl lower_top_one $func ($decl st proto_lst, $decl e benv.node, $decl items Pa.nodes.node,
                           $decl fts T.fields.node, $decl acc IR.fns.node,
                           $decl effi eff_items.node, $decl k 0)
  $match fts (
  $case {$prop tag "cons"} {
    // §4.10: whatever stands before this field in source order runs before it,
    // and sees exactly the names bound so far — which is what `e` holds here.
    $decl sp   $call eff_split (st, e, effi, k)
    $decl nm   fts.head.name
    $decl fty  fts.head.ty
    $decl it   $call find_completing (items, nm)
    $decl init $call op (it, 1)
    $decl et   $call later_roots (st, $call T.fields.val (fts.tail), e)
    // §3.4: an entry-file function's defaults are evaluated in the file's scope.
    $decl fd   $if ($call is_form (init, "func"))
        ($call note_fdef (st, $call fdef_ent ($call IR.fns.length (acc, 0),
             $call group_items ($call op (init, 0)), et, "", "", "", nm, ""))) 0
    $decl fm   $if ($call is_form (init, "func")) {
          $decl rs   $call recv_enter (st, nm, init)
          $decl lf   $call lower_func (st, et, nm, init, fty, IR.ints.nil)
          $decl rb   $call recv_put (st, rs)
          $decl cg   $call ctor_reg (st, $call IR.fns.length (acc, 0))
          $decl ret2 $call topfn (lf, -1, -1)
        }.ret2 {
          // A thunk: no parameters, the value as its body (§7.2's frame is
          // whatever slots the initializer needed).
          $decl reset $call take_slots (st)
          $decl rs    $call recv_enter (st, nm, init)
          // DEFER.md example 12: storage with deferrals, owned at the program's scope.
          $decl v     $if ($or $call Pa.storage_defers (init)
                              $call ctor_in (st, et, init))
                          ($call lval ($call top_item (st, et, it)))
                          ($call lval ($call lower (st, et, init, true)))
          $decl rb    $call recv_put (st, rs)
          $decl vty   $call intern (st, v.ty)
          $decl cg    $call ctor_alias (st, $call IR.fns.length (acc, 0), v.ir, v.ty)
          $decl ret2     $call topfn ($call IR.fn_p (nm, IR.ints.nil, vty, $call take_slots (st),
                              v.ir, false, true, IR.ints.nil,
                              $call P.sval (st.curfile), $call next_rank (st), false,
                              $call P.sval (st.curmod)),
                          v.mod, v.tmpl)
        }.ret2
    $decl f   fm.fn
    $decl idx $call IR.fns.length (acc, 0)
    $decl slf  $if ($call lt (-1, fm.tmpl))
        ($call tmpl_self (st, fm.tmpl, nm, "global", idx, $call ty_at (st, f.result))) 0
    // A top-level `$decl` whose value is a block with props is a module, and
    // one whose value is a `$template` is a template — neither of which the
    // environment built up front could know, because the initializer had not
    // been lowered yet. The binding is re-bound in front of the original, so
    // every *later* item sees it (§4.10, source order), and an earlier
    // forward reference still sees the plain global.
    //
    // It is re-bound with the type lowering *gave* it, not the one inference
    // solved. The two used to differ outright — a module's value was the empty
    // block while inference listed every member as a field — and binding
    // inference's made §9's own re-exports (`$decl ir IR`, `$decl types T`)
    // emit a thunk declared to return the member block and returning the empty
    // one. A module's value is its record now (`mod_value`), so they agree in
    // shape; lowering's is still the one to bind, because it is the type the
    // thunk's body actually has. Members resolve through `mod` either way:
    // `lower_proj` asks the module before the type, so naming a member never
    // reads the record.
    $decl e2   $if ($and $call lt (fm.mod, 0) $call lt (fm.tmpl, 0)) e
                   ($call benv.cons ($call bind_ent6 (nm, "global", idx,
                        $call ty_at (st, f.result), fm.mod, fm.tmpl), e))
    $decl ret  $call top_r (e2, f, $call eff_items.val (sp))
  }.ret,
  $case fts $call top_r (e, IR.proto_fn, effi)
  )
$fwd lower_top
$decl lower_top_next $func ($decl r ($call top_r (benv.nil, IR.proto_fn, eff_items.nil)),
                            $decl st proto_lst, $decl items Pa.nodes.node,
                            $decl fts T.fields.node, $decl acc IR.fns.node, $decl k 0)
  $call lower_top (st, r.env, items, fts, $call IR.fns.cons (r.fn, acc), r.rest, $call add (k, 1))
$decl lower_top $func ($decl st proto_lst, $decl e benv.node, $decl items Pa.nodes.node,
                       $decl fts  T.fields.node, $decl acc IR.fns.node,
                       $decl effi eff_items.node, $decl k 0)
  $match fts (
  $case {$prop tag "cons"}
    $call lower_top_next ($call lower_top_one (st, e, items, fts, acc, effi, k), st, items,
                          $call T.fields.val (fts.tail), acc, k),
  // Anything after the last `$decl` still runs (§3.3), so the tail consumes
  // what is left rather than dropping it.
  $case fts {
    $decl sp  $call eff_split (st, e, effi, k)
    $decl ret $call fns_acc ($call IR.fns.reverse (acc, IR.fns.nil), 0)
  }.ret
)

// §6a's cheap case needs to know whether a function tail-calls *itself*, and
// that is only answerable once its final index is known — which is after the
// lifted functions have been appended, not while each is being built. Doing it
// here covers a lifted function too: an anonymous `$func` cannot name itself,
// but a `$prop` can, so one that recurses would otherwise be emitted as a real
// call and §7.7 would not hold.
//
// The body is not rebuilt, only re-pointed at, so no node gains a second
// index (§9.3).
$decl mark_self $func ($decl xs IR.fns.node, $decl i 0, $decl acc IR.fns.node) $match xs (
  $case {$prop tag "cons"}
    $call mark_self ($call IR.fns.val (xs.tail), $call add (i, 1),
        // A copy, so `mod` and `rank` come across — they are this function's name —
        // and `pub` with them, which is its linkage.
        $call IR.fns.cons ($call IR.fn_p (xs.head.name, xs.head.params, xs.head.result,
            xs.head.slots, $call IR.eval (xs.head.body),
            $call self_tails (xs.head.body, i), xs.head.thunk, xs.head.env,
            xs.head.mod, xs.head.rank, xs.head.pub, xs.head.nmod),
            acc)),
  $case xs ($call IR.fns.rev_free (acc, IR.fns.nil))
)

// `fty` is what `check_file` returned for this file (§3.3). Only `$decl` items
// are lowered; a top-level `$prop` or a bare expression is out of the subset
// for a program's top level and reported rather than guessed at.
// The end of the file, where every pending read can be answered: §4.10 makes a prop's
// value part of its block's type, so the identity the read was given names one prop,
// and by now the block holding it has been lowered — something in the program builds
// the value the read is of. Resolving can lower more code and so defer more reads,
// hence the loop; it is bounded because every round lowers something new or stops.
$decl resolve_one $func ($decl st proto_lst, $decl p proto_pend) {
  $decl mid $call prop_by_id ($call opq_list.val (st.opaqs), p.id, p.name)
  $decl ret $if ($call lt (mid, 0))
      ($call err (st, $call concat ("the value of prop '",
          $call concat (p.name, "' is not reachable: no block in this program carries it")), p.node)) {
        $decl reset $call slots_push (st)
        $decl v     $call lval ($call lower_prop (st, mid, p.name, p.node))
        // P11: a member that names its receiver needs it as its environment, and a read
        // deferred here built no closure — so it would be called with none. Every route
        // to that is meant to be closed before this (`src_unseen`); say so if one is not.
        $decl vir   v.ir
        $decl rcv   $match vir (
            $case {$prop tag "global"}
              $if ($call has_recvfn (st, vir.fn))
                  ($call err (st, $call concat ("'", $call concat (p.name,
                      "' names its receiver and was reached before its block was lowered")),
                      p.node)) 0,
            $case vir 0
          )
        // Not `pub` by accident: the read may be in any module's output, and this
        // function lives in the entry file's. Named from the prop's identity rather
        // than ranked off a counter: `pub` puts a name in the member space, where a
        // counter's rank collides with a member's.
        $decl f     $call IR.fn_p (p.name, IR.ints.nil, $call intern (st, p.ty),
                        $call take_slots (st), v.ir, false, true, IR.ints.nil,
                        "", p.id, true, $call concat ("e_", $call concat (p.name, "_prop")))
        $decl put  $call put_lifted (st, p.idx, f)
        $decl back $call restore_slots (st, reset)
        $decl ret2 0
      }.ret2
}.ret

$decl resolve_list $func ($decl st proto_lst, $decl ps pend_list.node) $match ps (
  $case {$prop tag "cons"}
    $do ($call resolve_one (st, ps.head)) ($call resolve_list (st, $call pend_list.val (ps.tail))),
  $case ps 0
)

$decl resolve_pends $func ($decl st proto_lst, $decl rounds 0) {
  $decl ps $call pend_list.val (st.pends)
  $decl ret  $if ($call pend_list.is_nil (ps)) 0 {
    $decl cleared $set st.pends pend_list.nil
    $decl d       $call resolve_list (st, ps)
    $decl ret2    $if ($call lt (rounds, 64)) ($call resolve_pends (st, $call add (rounds, 1))) 0
  }.ret2
}.ret

// ------------------------------------------------- records nothing reads
//
// A module's value is its record (`mod_value`), so every `$decl M $import …` thunk
// builds one — and almost nothing reads it, since `M.f` resolves at compile time
// without touching the value. A record is a block of global reads, so computing it
// has no effect; if no node in the program reads the static it is assigned to, the
// value is unobservable and the thunk can compute the empty block instead. That took
// the emitted compiler's size back down, where every module binding had made it ~14%
// bigger for records nothing used.
//
// This is a pass over the finished table on purpose. Deciding it *during* lowering —
// building a record only where a module is used as a value — needs the decision in
// `lower_name` or `lower`'s dispatch, and every arrangement of that tried made lowering
// `lower.mpl` itself as a module run out of memory (see `mod_value`). Here nothing in
// lowering's knot changes.
//
// Kept is a fixed point, not one scan: `$decl ir IR` is a thunk that reads `IR`'s
// static, so `IR`'s record is used exactly when `ir`'s is.
$fwd pure_slots

$decl pure_rec $func ($decl x IR.proto_expr) $match x (
  $case {$prop tag "block"} ($call pure_slots ($call IR.bslots.val (x.slots))),
  $case x false
)

$decl pure_slots $func ($decl xs IR.bslots.node) $match xs (
  $case {$prop tag "cons"} {
    $decl v  $call IR.eval (xs.head.init)
    $decl ok $match v (
        $case {$prop tag "global"} true,
        $case {$prop tag "block"} ($call pure_rec (v)),
        $case v false
      )
    $decl ret $if ok ($call pure_slots ($call IR.bslots.val (xs.tail))) false
  }.ret,
  $case xs true
)

// An `$import`'s thunk is the module's initialiser and then its record (`init_first`): the
// record is what may go, and the initialiser stays, since it is an effect.
$decl is_init $func ($decl x IR.proto_expr) $match x (
  $case {$prop tag "call"} {
    $decl c   $call IR.eval (x.callee)
    $decl ret $match c (
        $case {$prop tag "prim"}
          $if ($call lt (5, $call len (c.name)))
              ($call eq_str ($call slice (c.name, 0, 5), "init:")) false,
        $case c false
      )
  }.ret,
  $case x false
)
$decl rec_body $func ($decl b IR.proto_expr) $match b (
  $case {$prop tag "do"}
    $if ($call is_init ($call IR.eval (b.first))) ($call IR.eval (b.then)) b,
  $case b b
)

// Thunks whose whole body is a non-empty pure record.
$decl rec_cands $func ($decl fs IR.fns.node, $decl i 0, $decl acc IR.ints.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f fs.head
    $decl b $call rec_body ($call IR.eval (f.body))
    $decl ok $if f.thunk
        ($match b (
            $case {$prop tag "block"}
              ($if ($call IR.bslots.is_nil ($call IR.bslots.val (b.slots))) false
                   ($call pure_rec (b))),
            $case b false
          ))
        false
    $decl ret  $call rec_cands ($call IR.fns.val (fs.tail), $call add (i, 1),
                 $if ok ($call IR.ints.cons (i, acc)) acc)
  }.ret,
  $case fs acc
)

$fwd grefs

$decl grefs_list $func ($decl xs IR.exprs.node, $decl cs IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $call grefs_list ($call IR.exprs.val (xs.tail), cs, $call grefs (xs.head, cs, acc)),
  $case xs acc
)

$decl grefs_slots $func ($decl xs IR.bslots.node, $decl cs IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $call grefs_slots ($call IR.bslots.val (xs.tail), cs, $call grefs (xs.head.init, cs, acc)),
  $case xs acc
)

$decl grefs_arms $func ($decl xs IR.arms.node, $decl cs IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"} $call grefs_arms (xs.tail, cs, $call grefs (xs.head.body, cs, acc)),
  $case xs acc
)

// The candidates `x` names. Only candidates are collected, so the set stays small.
$decl gref_add $func ($decl i 0, $decl cs IR.ints.node, $decl acc IR.ints.node)
  $if ($call mem_int (cs, i)) ($if ($call mem_int (acc, i)) acc ($call IR.ints.cons (i, acc))) acc

$decl gref_fns $func ($decl xs IR.ints.node, $decl cs IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $call gref_fns ($call IR.ints.val (xs.tail), cs, $call gref_add (xs.head, cs, acc)),
  $case xs acc
)

$decl grefs $func ($decl x IR.proto_expr, $decl cs IR.ints.node, $decl acc IR.ints.node) $match x (
  $case {$prop tag "global"}  ($call gref_add (x.fn, cs, acc)),
  $case {$prop tag "closure"}
    ($call grefs_list ($call IR.exprs.val (x.captures), cs, $call gref_add (x.fn, cs, acc))),
  $case {$prop tag "field"}   ($call grefs ($call IR.eval (x.target), cs, acc)),
  $case {$prop tag "new"}     ($call grefs ($call IR.eval (x.init), cs, acc)),
  $case {$prop tag "deref"}   ($call grefs ($call IR.eval (x.src), cs, acc)),
  $case {$prop tag "copy"}    ($call grefs ($call IR.eval (x.src), cs, acc)),
  $case {$prop tag "set"}
    ($call grefs ($call IR.eval (x.value), cs, $call grefs ($call IR.eval (x.target), cs, acc))),
  $case {$prop tag "block"}   ($call grefs_slots ($call IR.bslots.val (x.slots), cs, acc)),
  $case {$prop tag "group"}   ($call grefs_list ($call IR.exprs.val (x.items), cs, acc)),
  $case {$prop tag "call"}
    ($call grefs_list ($call IR.exprs.val (x.args), cs,
        $call grefs ($call IR.eval (x.callee), cs, acc))),
  $case {$prop tag "if"}
    ($call grefs ($call IR.eval (x.els), cs, $call grefs ($call IR.eval (x.then), cs,
        $call grefs ($call IR.eval (x.cond), cs, acc)))),
  $case {$prop tag "switch"}
    ($call grefs ($call IR.eval (x.default), cs, $call grefs_arms ($call IR.arms.val (x.arms), cs,
        $call grefs ($call IR.eval (x.scrut), cs, acc)))),
  $case {$prop tag "do"}
    ($call grefs ($call IR.eval (x.then), cs, $call grefs ($call IR.eval (x.first), cs, acc))),
  $case {$prop tag "try"}
    ($call grefs_list ($call IR.exprs.val (x.pre), cs,
        $call grefs ($call IR.eval (x.value), cs, acc))),
  $case {$prop tag "tobj"}
    ($call grefs ($call IR.eval (x.ref), cs, $call gref_fns ($call IR.ints.val (x.fns), cs, acc))),
  $case {$prop tag "tmem"}    ($call grefs ($call IR.eval (x.obj), cs, acc)),
  $case {$prop tag "addr"}    ($call grefs ($call IR.eval (x.src), cs, acc)),
  $case x acc
)

// The roots: what every function that is not a candidate names.
$decl rec_roots $func ($decl fs IR.fns.node, $decl i 0, $decl cs IR.ints.node,
    $decl acc IR.ints.node) $match fs (
  $case {$prop tag "cons"}
    $call rec_roots ($call IR.fns.val (fs.tail), $call add (i, 1), cs,
        $if ($call mem_int (cs, i)) acc ($call grefs ($call IR.eval (fs.head.body), cs, acc))),
  $case fs acc
)

// `xs` not already in `seen`, consed onto `acc`.
$decl new_ints $func ($decl xs IR.ints.node, $decl seen IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $call new_ints ($call IR.ints.val (xs.tail), seen,
        $if ($call mem_int (seen, xs.head)) acc ($call IR.ints.cons (xs.head, acc))),
  $case xs acc
)

// What the kept records name, until nothing new is kept.
$decl rec_close $func ($decl all IR.fns.node, $decl cs IR.ints.node, $decl todo IR.ints.node,
                       $decl kept IR.ints.node) $match todo (
  $case {$prop tag "cons"} {
    $decl more $call grefs ($call IR.eval (($call IR.fns.nth (all, todo.head)).body), cs,
                   IR.ints.nil)
    $decl ret    $call rec_close (all, cs, $call new_ints (more, kept,
        $call IR.ints.val (todo.tail)),
                   $call new_ints (more, kept, kept))
  }.ret,
  $case todo kept
)

// Every field carried across — `mod`, `rank`, `pub` and `nmod` included, which a pass
// that rebuilds a function has been caught dropping twice (`mark_self`, `fold`).
$decl empty_thunk $func ($decl f IR.proto_fn, $decl eid 0) {
  $decl b0  $call IR.eval (f.body)
  $decl eb  $call IR.e_block (eid, IR.bslots.nil)
  $decl b   $match b0 (
      $case {$prop tag "do"}
        $if ($call is_init ($call IR.eval (b0.first)))
            ($call IR.e_do (eid, $call IR.eval (b0.first), eb)) eb,
      $case b0 eb
    )
  $decl ret $call IR.fn_p (f.name, f.params, eid, IR.ints.nil, b, f.self_tail, f.thunk, f.env,
                f.mod, f.rank, f.pub, f.nmod)
}.ret

$decl rec_drop $func ($decl fs IR.fns.node, $decl i 0, $decl dead IR.ints.node, $decl eid 0,
                      $decl acc IR.fns.node) $match fs (
  $case {$prop tag "cons"}
    $call rec_drop ($call IR.fns.val (fs.tail), $call add (i, 1), dead, eid,
        $call IR.fns.cons ($if ($call mem_int (dead, i)) ($call empty_thunk (fs.head, eid)) fs.head,
            acc)),
  $case fs ($call IR.fns.rev_free (acc, IR.fns.nil))
)

$decl minus_ints $func ($decl xs IR.ints.node, $decl ys IR.ints.node, $decl acc IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $call minus_ints ($call IR.ints.val (xs.tail), ys,
        $if ($call mem_int (ys, xs.head)) acc ($call IR.ints.cons (xs.head, acc))),
  $case xs acc
)

// The candidates that are module members (`pub`). Another module may read one, and whether
// one does is a fact about the program, not the module: emptying it by this program's reads
// made `ir.c` and `types.c` depend on whether `compiler` was imported (INCREMENTAL.md 3a).
// So a member's record is a root, and a module's text stays a function of its closure.
$decl pub_cands $func ($decl fs IR.fns.node, $decl i 0, $decl cs IR.ints.node,
                       $decl acc IR.ints.node) $match fs (
  $case {$prop tag "cons"}
    $call pub_cands ($call IR.fns.val (fs.tail), $call add (i, 1), cs,
        $if ($and fs.head.pub $call mem_int (cs, i)) ($call IR.ints.cons (i, acc)) acc),
  $case fs acc
)

$decl drop_records $func ($decl st proto_lst, $decl all IR.fns.node) {
  $decl cs   $call rec_cands (all, 0, IR.ints.nil)
  $decl ret  $if ($call IR.ints.is_nil (cs)) all {
    $decl read  $call rec_roots (all, 0, cs, IR.ints.nil)
    $decl roots $call new_ints ($call pub_cands (all, 0, cs, IR.ints.nil), read, read)
    $decl kept  $call rec_close (all, cs, roots, roots)
    $decl dead  $call minus_ints (cs, kept, IR.ints.nil)
    $decl eid   $call intern (st, $call T.t_block (T.fields.nil, T.props.nil))
    $decl ret2  $call rec_drop (all, 0, dead, eid, IR.fns.nil)
    // `all` is this call's to give back once copied (`lower_file`).
    $decl fa    $call IR.fns.free (all)
  }.ret2
}.ret

// A function by global index, while the file is still being assembled: the entry
// file's own below `fnbase`, the lifted ones after it.
$decl fn_at $func ($decl st proto_lst, $decl top IR.fns.node, $decl g 0)
  $if ($call lt (g, st.fnbase)) ($call IR.fns.nth (top, g))
      ($call lf_get (st, $call isub (g, st.fnbase)))

// What a callee really is. A thunk whose body is one `global` is an alias —
// `$decl and P.and` — and §4.10 makes it later than its target, so following it ends;
// the bound is only against a malformed table.
$decl chase $func ($decl st proto_lst, $decl top IR.fns.node, $decl g 0, $decl n 0) {
  $decl f $call fn_at (st, top, g)
  $decl b $call IR.eval (f.body)
  $decl ret $if ($and f.thunk $call lt (n, 64))
      ($match b ($case {$prop tag "global"} ($call chase (st, top, b.fn, $call add (n, 1))),
                 $case b g))
      g
}.ret

$decl resolve_wrap $func ($decl st proto_lst, $decl top IR.fns.node, $decl p proto_wrap) {
  $decl t  $call chase (st, top, p.fn, 0)
  $decl ds $call find_fdef ($call fdef_list.val (st.fdefs), t)
  $decl wf $call fn_at (st, top, p.fn)
  $decl ret  $match ds (
      $case {$prop tag "cons"}
        ($call put_lifted (st, p.idx, $call build_wrap (st, ds.head, t, p.nargs, p.ty,
            $call P.sval (wf.nmod), wf.name, p.node))),
      $case ds ($call err (st,
          "an omitted argument needs its default, and this callee's definition is not known (§3.4): pass every argument",
          p.node))
    )
}.ret

$decl resolve_wlist $func ($decl st proto_lst, $decl top IR.fns.node, $decl ps wrap_list.node)
    $match ps (
  $case {$prop tag "cons"}
    $do ($call resolve_wrap (st, top, ps.head))
        ($call resolve_wlist (st, top, $call wrap_list.val (ps.tail))),
  $case ps 0
)

// Deferred prop reads and deferred wrappers, until neither is left: building either can
// lower code that defers more of the other.
$decl resolve_late $func ($decl st proto_lst, $decl top IR.fns.node, $decl rounds 0) {
  $decl a  $call resolve_pends (st, 0)
  $decl ws $call wrap_list.val (st.wpends)
  $decl ret $if ($call wrap_list.is_nil (ws)) 0 {
    $decl cleared $set st.wpends wrap_list.nil
    $decl d       $call resolve_wlist (st, top, ws)
    $decl ret2       $if ($call lt (rounds, 64))
                      ($call resolve_late (st, top, $call add (rounds, 1))) 0
  }.ret2
}.ret

$decl lower_file $func ($decl st proto_lst, $decl items Pa.nodes.node, $decl fty T.proto_ty,
                        $decl prims benv.node, $decl base "") {
  // A run of its own for `pre_lower`'s marks: a member lowered in another program is not
  // lowered in this one.
  $decl ep0  $set lower_epoch ($call add ($call P.ival (lower_epoch), 1))
  $decl flds $match fty ($case {$prop tag "block"} ($call T.fields.val (fty.fields)),
                         $case fty T.fields.nil)
  $decl env0 $call globals_from (flds, 0, prims)
  $decl rid  $set st.rootid ($call alloc_ident (prims))
  // §4.14: an import resolves relative to the entry file, and a module is
  // lowered against the root block alone — so both are recorded before any
  // item is lowered.
  $decl based  $set st.base base
  $decl rooted $set st.rootenv ($call with_index (prims))
  // **§3.3's top-level `$prop`s, which used to be dropped.** A file is a block, so
  // its top level may carry props — inference puts them in the file's type and they
  // resolve normally — but `lower_top` walks the type's *fields*, and a prop is in
  // its props. So the item was never visited, a body naming one got "unknown name",
  // and `scan_effects` took it for a bare expression and reported "$prop is not
  // lowered yet". Exactly the shape §3.3's top-level *expressions* had before `effs`
  // existed, in the one category that fix did not cover: an item that binds a name
  // but takes no field.
  //
  // The machinery already existed on the §4.14 side. The props become a module of
  // their own, bound through `with_props` so naming one reaches `lower_prop`, which
  // lowers its value the way a module member's is lowered. Its `path` and `file` are
  // both "" — the entry file's own — so a prop-valued function is named and placed
  // exactly where the entry file's other functions are, and `fn_key`'s `_m` keeps
  // its prop index clear of `next_rank`'s counter.
  $decl tprops $call top_props (items, mprops.nil)
  $decl pmid $if ($call mprops.is_nil (tprops)) -1
                 ($call fresh_mod_in (st, tprops, env0, base, "", ""))
  $decl env  $call with_index ($if ($call eq_int (pmid, -1)) env0
                 ($call with_props (env0, tprops, pmid)))
  // A global's index is its position among the top-level `$decl`s, so the
  // lifted functions take the indices after them.
  $decl fnbased $set st.fnbase ($call T.fields.length (flds, 0))
  $decl effi    $call scan_effects (items, 0, strs.nil, eff_items.nil)
  $decl done    $call lower_top (st, env, items, flds, IR.fns.nil, effi, 0)
  $decl pend    $call resolve_late (st, $call IR.fns.val (done.funcs), 0)
  // Each copy of the table below is read once into the next, and only `mark_self`'s is
  // kept: `append_fns` copies `done`'s cells, `drop_records` takes `all0` (`lf_list`'s cells
  // its tail) and hands back what it does not free.
  $decl all0 $call append_fns ($call IR.fns.val (done.funcs),
                 $call lf_list (st, $call isub ($call P.ival (st.nlifted), 1), IR.fns.nil))
  $decl fd   $call IR.fns.free ($call IR.fns.val (done.funcs))
  $decl dr   $call drop_records (st, all0)
  $decl all  $call mark_self (dr, 0, IR.fns.nil)
  $decl fdr  $call IR.fns.free (dr)
  $decl es   $call collect_edges (all, 0, edges.nil)
  $decl nfn  $call IR.fns.length (all, 0)
  $decl adf  $call adj_of (es, nfn, false)
  $decl adb  $call adj_of (es, nfn, true)
  $decl sn1  $call array (nfn, -1)
  $decl sn2  $call array (nfn, -1)
  $decl gs   $call find_groups (adf, adb, sn1, sn2, 0, nfn, IR.groups.nil)
  $decl fgs  $do ($call adj_free (adf, 0)) ($do ($call adj_free (adb, 0))
                 ($do ($call P.raw_free ($call P.array_ptr (sn1)))
                      ($call P.raw_free ($call P.array_ptr (sn2)))))
  // Newest first while they are collected, since a file and the modules it
  // imports both append here.
  // `st.fnbase` is the boundary §4.10 needs in the backend, not just here.
  $decl ret  $call IR.program ($call all_types (st), all, gs, 0,
                 $call IR.effects.reverse ($call IR.effects.val (st.effs),
                     IR.effects.nil), $call P.ival (st.fnbase), $call IR.ints.val (st.xreps),
                 $call IR.ints.val (st.xsigs),
                 $call lnote_paths (st, $call IR.lnotes.val (st.lnotes), "\t", "",
                     IR.lnotes.nil))
}.ret

// ------------------------------------------- the checking build (INCREMENTAL.md step 3)
//
// With `st.lcheck` set, `load_items` writes down each module's **record** as it stands once
// the module is loaded — what lowering and emit read of the module from outside it — and
// what loading it added to every whole-program table. A driver (`lcheck.mpl`) renders the
// record again from the finished program and compares the two, so a fact that changes after
// the module's own lowering, or one the record does not hold, shows. Nothing reads a record
// yet; this is the inventory a cache hit would have to reproduce.
//
// The record is text, and identities in it are names, never indices: a member's module by
// its path, a template by its key, a function by `(nmod, rank, pub, name)`, a type by `tyio`
// at the end, a member referring to one by its position there. Lines are tab-separated:
//   M <key>                       the module
//   r <ty>|-                      its record's type (`mod_value`'s `mrec`), once settled
//   R <name> <ty>                 its receiver binding (`recvs`), if it has one
//   o <id> <name>                 each prop identity its blocks registered (`opaqs`)
//   m <name> <kind> <ty> <mod> <tmpl> [<fn>]
//                                 a member (`done`): for a global, its function —
//   fn = <name> <mod> <nmod> <rank> <pub> <thunk> <result> <n> <param>* <alias> <ctor>
//                                 `alias` the target of a thunk whose body is one global
//                                 (`g:<key>`), prim (`p:`) or extern (`x:`), else `-`
//   c <ty> <drop> <fn> <dyn> <name> <file> <at>
//                                 after a constructor's `f` line, its `ctor_ent`: six types
//                                 from `<ty>` on (block, value, reference, result, out, region),
//                                 `drop` and `fn` by key (four fields) or -1
//   q <name> <ty>                 after a member's, the receiver it captures (`recvfns`)
//   O <key> <fn> <ty>             an `$overload` member's candidate the module's load lifted
//                                 (`fnmemo`, `ov_name`), its function by key after its `F`
//   T <n>;<types>                 the types, `tyio`, one writer so `R` spans them all

$decl lc_counts $func ($decl st proto_lst)
  $call IR.ints.cons ($call P.ival (st.ntypes),
  $call IR.ints.cons ($call P.ival (st.nlifted),
  $call IR.ints.cons ($call P.ival (st.nmods),
  $call IR.ints.cons ($call opq_list.length ($call opq_list.val (st.opaqs), 0),
  $call IR.ints.cons ($call pend_list.length ($call pend_list.val (st.pends), 0),
  $call IR.ints.cons ($call ctor_list.length ($call ctor_list.val (st.ctors), 0),
  $call IR.ints.cons ($call fdef_list.length ($call fdef_list.val (st.fdefs), 0),
  $call IR.ints.cons ($call wrap_list.length ($call wrap_list.val (st.wraps), 0),
  $call IR.ints.cons ($call wrap_list.length ($call wrap_list.val (st.wpends), 0),
  $call IR.ints.cons ($call fnm_list.length ($call fnm_list.val (st.fnmemo), 0),
  $call IR.ints.cons ($call mranks_list.length ($call mranks_list.val (st.mranks), 0),
  $call IR.ints.cons ($call P.ival (st.ntmpls),
  $call IR.ints.cons ($call specs_list.length ($call specs_list.val (st.specs), 0),
  $call IR.ints.cons ($call tviews.length ($call tviews.val (st.tview), 0),
  $call IR.ints.cons ($call sbs.length ($call sbs.val (st.sbodies), 0),
  $call IR.ints.cons ($call ldef_list.length ($call ldef_list.val (st.ldefs), 0),
  $call IR.ints.cons ($call IR.effects.length ($call IR.effects.val (st.effs), 0),
  $call IR.ints.cons ($call Pa.diags.length ($call Pa.diags.val (st.errs), 0),
  $call IR.ints.cons ($call rcv_list.length ($call rcv_list.val (st.recvs), 0),
  $call IR.ints.cons ($call rcv_list.length ($call rcv_list.val (st.recvfns), 0),
  $call IR.ints.cons ($call strs.length ($call strs.val (st.sreach), 0),
  $call IR.ints.cons ($call tsl.length ($call tsl.val (st.tself), 0),
  $call IR.ints.cons ($call strs.length ($call strs.val (st.aprov), 0),
  $call IR.ints.cons ($call strs.length ($call strs.val (st.mfree), 0),
  $call IR.ints.cons ($call strs.length ($call strs.val (st.newptrs), 0),
  $call IR.ints.cons ($call strs.length ($call strs.val (st.ctorfwd), 0),
      IR.ints.nil))))))))))))))))))))))))))
$decl lc_names
  "types lifted mods opaqs pends ctors fdefs wraps wpends fnmemo mranks tmpls specs tview sbodies ldefs effs errs recvs recvfns sreach tself aprov mfree newptrs ctorfwd "

// `a + s·b`, element by element, a missing element 0.
$decl lc_comb $func ($decl a IR.ints.node, $decl b IR.ints.node, $decl s 0)
  $if ($and $call IR.ints.is_nil (a) $call IR.ints.is_nil (b)) IR.ints.nil
      ($call IR.ints.cons ($call add ($call ps_int (a), $call mul (s, $call ps_int (b))),
           $call lc_comb ($call ints_tail (a), $call ints_tail (b), s)))

// `excl` rendered `name=n` for each table it is not 0 in, the names read off `lc_names`.
$decl lc_delta $func ($decl xs IR.ints.node, $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call not ($call lt (i, $call len (lc_names)))) ($call P.join_strs
      ($call strs.reverse (acc, strs.nil)))
      ($if ($call eq_str ($call slice (lc_names, i, $call add (i, 1)), " ")) {
         $decl v    $call ps_int (xs)
         $decl nm   $call slice (lc_names, from, i)
         $decl acc2 $if ($call eq_int (v, 0)) acc
                        ($call strs.cons ($call concat (nm, $call concat ("=", $call concat (
                            $call int_to_str (v), " "))), acc))
         $decl ret  $call lc_delta ($call ints_tail (xs), $call add (i, 1), $call add (i, 1),
                        acc2)
       }.ret ($call lc_delta (xs, $call add (i, 1), from, acc)))

// The logged tables' lengths, in `lc_hit`'s numbering.
$decl lc_lens $func ($decl st proto_lst)
  $call IR.ints.cons ($call P.ival (st.nmods),
  $call IR.ints.cons ($call opq_list.length ($call opq_list.val (st.opaqs), 0),
  $call IR.ints.cons ($call ctor_list.length ($call ctor_list.val (st.ctors), 0),
  $call IR.ints.cons ($call fdef_list.length ($call fdef_list.val (st.fdefs), 0),
  $call IR.ints.cons ($call wrap_list.length ($call wrap_list.val (st.wraps), 0),
  $call IR.ints.cons ($call fnm_list.length ($call fnm_list.val (st.fnmemo), 0),
  $call IR.ints.cons ($call tmpls_list.length ($call eval_tmpls (st.tmpls), 0),
  $call IR.ints.cons ($call specs_list.length ($call specs_list.val (st.specs), 0),
  $call IR.ints.cons ($call ldef_list.length ($call ldef_list.val (st.ldefs), 0),
  $call IR.ints.cons ($call rcv_list.length ($call rcv_list.val (st.recvs), 0),
  $call IR.ints.cons ($call rcv_list.length ($call rcv_list.val (st.recvfns), 0),
      IR.ints.nil)))))))))))

$decl lc_enter $func ($decl st proto_lst) {
  $decl p   $set st.lcstack ($call lcvs.cons (IR.ints.nil, $call lcvs.val (st.lcstack)))
  $decl o   $call P.ival (lc_n)
  $decl n   $set lc_n ($call add (o, 1))
  $decl c   $set lc_cur o
  $decl os  $set lc_ords ($call IR.ints.cons (o, $call IR.ints.val (lc_ords)))
  $decl bs  $set lc_bstk ($call lcvs.cons ($call lc_lens (st), $call lcvs.val (lc_bstk)))
  $decl ret $call lc_counts (st)
}.ret

// The text being built and the types it refers to, newest first, with their count.
$decl lcacc $func ($decl ls strs.node, $decl ts T.tys.node, $decl k 0)
  { $decl lines $alloc ls  $decl tys $alloc ts  $decl n k }
$decl proto_lcacc $call lcacc (strs.nil, T.tys.nil, 0)
$decl lc_line $func ($decl a proto_lcacc, $decl l "")
  $call lcacc ($call strs.cons ($call concat (l, "\n"), $call strs.val (a.lines)),
      $call T.tys.val (a.tys), a.n)
$decl lc_ty $func ($decl a proto_lcacc, $decl t T.proto_ty)
  $call lcacc ($call strs.val (a.lines), $call T.tys.cons (t, $call T.tys.val (a.tys)),
      $call add (a.n, 1))
$decl tj $func ($decl a "", $decl b "") $call concat (a, $call concat ("\t", b))
$decl lc_b $func ($decl b P.boolean) $if b "1" "0"

$decl lc_modname $func ($decl st proto_lst, $decl i 0)
  $if ($call lt (i, 0)) "-" {
    $decl ms  $call find_mod_st (st, i)
    $decl ret $match ms (
        $case {$prop tag "cons"}
          $if ($call eq_str (ms.head.path, "")) ($call concat ("#", $call int_to_str (i)))
              ms.head.path,
        $case ms ($call concat ("?", $call int_to_str (i)))
      )
  }.ret
$decl lc_tmplname $func ($decl st proto_lst, $decl i 0)
  $if ($call lt (i, 0)) "-" {
    $decl hs  $call find_tmpl ($call eval_tmpls (st.tmpls), i)
    $decl ret $match hs (
        $case {$prop tag "cons"}
          $if ($call eq_str (hs.head.key, "")) ($call concat ("#", $call int_to_str (i)))
              hs.head.key,
        $case hs ($call concat ("?", $call int_to_str (i)))
      )
  }.ret

// A function by index: from the finished table `top` when `fin`, else as it stands.
$decl lc_fn $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean, $decl g 0)
  $if fin ($call IR.fns.nth (top, g)) ($call fn_at (st, top, g))
$decl lc_key $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean, $decl g 0)
  $if ($and $call not (fin) $call lt (g, st.fnbase)) "entry" {
    $decl f   $call lc_fn (st, top, fin, g)
    $decl ret $call tj ($call P.sval (f.nmod), $call tj ($call int_to_str (f.rank),
                  $call tj ($call lc_b (f.pub), f.name)))
  }.ret
$decl lc_alias $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                      $decl f IR.proto_fn) {
  $decl b   $call IR.eval (f.body)
  $decl ret $if f.thunk ($match b (
      $case {$prop tag "global"} ($call concat ("g:", $call lc_key (st, top, fin, b.fn))),
      $case {$prop tag "prim"}   ($call concat ("p:", b.name)),
      $case {$prop tag "extern"} ($call concat ("x:", b.sym)),
      $case b "-"
    )) "-"
}.ret

$decl lc_params $func ($decl st proto_lst, $decl a proto_lcacc, $decl xs IR.ints.node, $decl l "")
    $match xs (
  $case {$prop tag "cons"}
    $call lc_params (st, $call lc_ty (a, $call ty_at (st, xs.head)), $call IR.ints.val (xs.tail),
        $call tj (l, $call int_to_str (a.n))),
  $case xs ($call lc_line (a, l))
)

// A function's captures' types, when it has any, as a `v` line after its `f` or `F` line: a
// closure over it is built where it is named, from a capture struct named for it.
$decl lc_envts $func ($decl st proto_lst, $decl a proto_lcacc, $decl xs IR.ints.node, $decl l "")
    $match xs (
  $case {$prop tag "cons"}
    $call lc_envts (st, $call lc_ty (a, $call ty_at (st, xs.head)), $call IR.ints.val (xs.tail),
        $call tj (l, $call int_to_str (a.n))),
  $case xs ($call lc_line (a, l))
)
$decl lc_env $func ($decl st proto_lst, $decl a proto_lcacc, $decl f IR.proto_fn)
  $if ($call IR.ints.is_nil ($call IR.ints.val (f.env))) a
      ($call lc_envts (st, a, $call IR.ints.val (f.env), "v"))
// A global's constructor record (`ctor_ent`), when it is one: a call from another module
// reads all of it (INCREMENTAL.md 3b), `drop` and `fn` by key, its types by `tyio`.
// A function a constructor's record names by key that need not be a member — its `drop`, its
// shim — as an `F` line: the `m` line's fields from the function's name on.
$decl lc_sig $func ($decl st proto_lst, $decl a proto_lcacc, $decl f IR.proto_fn) {
  $decl a2  $call lc_ty (a, $call ty_at (st, f.result))
  $decl l   $call tj ("F", $call tj (f.name, $call tj ($call P.sval (f.mod), $call tj (
                $call P.sval (f.nmod), $call tj ($call int_to_str (f.rank), $call tj ($call lc_b (
                f.pub), $call tj ($call lc_b (f.thunk), $call tj ($call int_to_str (a.n),
                $call int_to_str ($call IR.ints.length ($call IR.ints.val (f.params), 0))))))))))
  $decl ret $call lc_params (st, a2, $call IR.ints.val (f.params), l)
}.ret
$decl lc_fline $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                      $decl a proto_lcacc, $decl g 0)
  $if ($call lt (g, 0)) a {
    $decl f   $call lc_fn (st, top, fin, g)
    $decl ret $call lc_env (st, $call lc_sig (st, a, f), f)
  }.ret
$decl lc_gkey $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean, $decl g 0)
  $if ($call lt (g, 0)) ($call int_to_str (g)) ($call lc_key (st, top, fin, g))
$decl lc_ctor $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                     $decl a proto_lcacc, $decl g 0) {
  $decl c   $call find_ctor ($call ctor_list.val (st.ctors), g)
  $decl ret $if ($call eq_int (c.key, -1)) a {
    $decl a0   $call lc_fline (st, top, fin, $call lc_fline (st, top, fin, a, c.drop), c.fn)
    $decl a1   $call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty (a0,
                   c.dty), c.vty), c.rty), c.res), c.out), c.rg)
    $decl ret2 $call lc_line (a1, $call tj ("c", $call tj ($call int_to_str (a0.n), $call tj (
                   $call lc_gkey (st, top, fin, c.drop), $call tj (
                   $call lc_gkey (st, top, fin, c.fn), $call tj ($call lc_b (c.dyn),
                   $call tj (c.name, $call tj (c.file, $call int_to_str (c.at)))))))))
  }.ret2
}.ret
// Whether a global is a member that captures its receiver (`recvfns`), and at what.
$decl lc_recvfn $func ($decl st proto_lst, $decl a proto_lcacc, $decl g 0) {
  $decl r   $call find_rcv ($call rcv_list.val (st.recvfns), g)
  $decl ret $match r (
      $case {$prop tag "cons"} ($call lc_line ($call lc_ty (a, r.head.ty), $call tj ("q",
          $call tj (r.head.name, $call int_to_str (a.n))))),
      $case r a
    )
}.ret
// The module's receiver binding (`recvs`), and the prop identities its blocks registered
// (`opaqs`), oldest first.
$decl lc_opaqs $func ($decl a proto_lcacc, $decl xs opq_list.node, $decl mid 0) $match xs (
  $case {$prop tag "cons"}
    $call lc_opaqs ($if ($call eq_int (xs.head.mod, mid)) ($call lc_line (a, $call tj ("o",
        $call tj ($call int_to_str (xs.head.id), xs.head.name)))) a,
        $call opq_list.val (xs.tail), mid),
  $case xs a
)
$decl lc_modfacts $func ($decl st proto_lst, $decl a proto_lcacc, $decl mid 0) {
  $decl r   $call find_rcv ($call rcv_list.val (st.recvs), mid)
  $decl a1  $match r (
      $case {$prop tag "cons"} ($call lc_line ($call lc_ty (a, r.head.ty), $call tj ("R",
          $call tj (r.head.name, $call int_to_str (a.n))))),
      $case r a
    )
  $decl ret $call lc_opaqs (a1, $call opq_list.reverse ($call opq_list.val (st.opaqs),
                opq_list.nil), mid)
}.ret

// The template a member's value carries, when it is not a member of its own: an `$overload`
// of templates (`over_body`) as a `t` line — its key, file, base file, inference's identity,
// where it is written, and each candidate's template by key (`-` a function), its candidates'
// lines first — and any other, an inline `$template` or an `$override` of one, as an `i` line:
// its key, which ends in where it is written, and inference's identity (`lc_iline`).
$fwd lc_overt
$decl lc_overc $func ($decl st proto_lst, $decl a proto_lcacc, $decl xs Pa.nodes.node, $decl l "")
    $match xs (
  $case {$prop tag "cons"} {
    $decl id  $call int_val (xs.head)
    $decl ret $call lc_overc (st, $call lc_overt (st, a, id), $call Pa.nodes.val (xs.tail),
                  $call tj (l, $call lc_tmplname (st, id)))
  }.ret,
  $case xs ($call lc_line (a, l))
)
$decl lc_overt $func ($decl st proto_lst, $decl a proto_lcacc, $decl tid 0)
  $if ($call lt (tid, 0)) a {
    $decl hs  $call find_tmpl ($call eval_tmpls (st.tmpls), tid)
    $decl ret $match hs (
        $case {$prop tag "cons"}
          $if ($call is_over_tmpl (hs.head)) {
            $decl r    hs.head
            $decl b    r.body
            $decl sp   $call P.span_of (b)
            $decl ops  $match b ($case {$prop tag "form"} ($call Pa.nodes.val (b.operands)),
                                 $case b Pa.nodes.nil)
            $decl ret2 $call lc_overc (st, a, ops, $call tj ("t", $call tj (r.key, $call tj (
                           r.file, $call tj (r.bfile, $call tj ($call int_to_str (r.iid),
                           $call tj ($call int_to_str (sp.line), $call int_to_str (sp.col))))))))
          }.ret2 ($if ($call eq_str (hs.head.key, "")) a
                      ($call lc_line (a, $call tj ("i", $call tj (hs.head.key,
                           $call int_to_str (hs.head.iid)))))),
        $case hs a
      )
  }.ret

$decl lc_member $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                       $decl m proto_mod, $decl a proto_lcacc, $decl mp proto_mprop) {
  $decl d   $call find_mdone_m (m, mp.name)
  $decl ret $match d (
      $case {$prop tag "cons"} {
        $decl e    d.head
        $decl ao   $if ($call eq_str (e.kind, "tmpl")) a ($call lc_overt (st, a, e.tmpl))
        $decl a1   $call lc_ty (ao, $call T.tval (e.ty))
        $decl l    $call tj ("m", $call tj (mp.name, $call tj (e.kind, $call tj (
                       $call int_to_str (ao.n), $call tj ($call lc_modname (st, e.mod),
                       $call lc_tmplname (st, e.tmpl))))))
        $decl ret2 $if ($call eq_str (e.kind, "global")) {
          $decl f    $call lc_fn (st, top, fin, e.idx)
          $decl a2   $call lc_ty (a1, $call ty_at (st, f.result))
          $decl l2   $call tj (l, $call tj (f.name, $call tj ($call P.sval (f.mod), $call tj (
                         $call P.sval (f.nmod), $call tj ($call int_to_str (f.rank), $call tj (
                         $call lc_b (f.pub), $call tj ($call lc_b (f.thunk), $call tj (
                         $call int_to_str (a1.n), $call int_to_str ($call IR.ints.length (
                         $call IR.ints.val (f.params), 0))))))))))
          $decl ctor $call not ($call eq_int (($call find_ctor ($call ctor_list.val (st.ctors),
                         e.idx)).key, -1))
          $decl a3   $call lc_params (st, a2, $call IR.ints.val (f.params), l2)
          // `lc_params` ended the line; the alias and the constructor flag go on one of their own,
          // so a parameter list of any length stays one field per type.
          $decl a4   $call lc_env (st, $call lc_line (a3, $call tj ("f", $call tj (
                         $call lc_alias (st, top, fin, f), $call lc_b (ctor)))), f)
          $decl ret3 $call lc_recvfn (st, $call lc_ctor (st, top, fin, a4, e.idx), e.idx)
        }.ret3 ($call lc_line (a1, l))
      }.ret2,
      $case d ($call lc_line (a, $call tj ("m", $call tj (mp.name, "none"))))
    )
}.ret

$decl lc_members $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                        $decl m proto_mod, $decl a proto_lcacc, $decl xs mprops.node) $match xs (
  $case {$prop tag "cons"}
    $call lc_members (st, top, fin, m,
        $if ($call eq_str (xs.head.kind, "effect")) a ($call lc_member (st, top, fin, m, a, xs.head)),
        $call mprops.val (xs.tail)),
  $case xs a
)

// A function's constructor record that no member's `c` line carries — a constructor's shim
// has one of its own — as a `C` line: the function by key, then a `c` line's fields.
$decl lc_ctor_of $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                        $decl a proto_lcacc, $decl g 0) {
  $decl c   $call find_ctor ($call ctor_list.val (st.ctors), g)
  $decl ret $if ($call eq_int (c.key, -1)) a {
    $decl a0   $call lc_fline (st, top, fin, $call lc_fline (st, top, fin, a, c.drop), c.fn)
    $decl a1   $call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty ($call lc_ty (a0,
                   c.dty), c.vty), c.rty), c.res), c.out), c.rg)
    $decl ret2 $call lc_line (a1, $call tj ("C", $call tj ($call lc_key (st, top, fin, g), $call tj (
                   $call int_to_str (a0.n), $call tj ($call lc_gkey (st, top, fin, c.drop),
                   $call tj ($call lc_gkey (st, top, fin, c.fn), $call tj ($call lc_b (c.dyn),
                   $call tj (c.name, $call tj (c.file, $call int_to_str (c.at))))))))))
  }.ret2
}.ret
// The short-call wrappers made in a file's own output (`wrapper_for`): a load read from its
// record has not built them, and the next short call would build another into `mpl_req`.
// Each as an `F` line and a `w` line: the callee by key, the arguments, the wrapper by key.
$decl lc_has_global $func ($decl xs mdones.node, $decl g 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_str (xs.head.kind, "global") $call eq_int (xs.head.idx, g)) true
        ($call lc_has_global ($call mdones.val (xs.tail), g)),
  $case xs false
)
$decl lc_wraps $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                      $decl m proto_mod, $decl a proto_lcacc, $decl xs wrap_list.node) $match xs (
  $case {$prop tag "cons"} {
    $decl w    xs.head
    $decl wf   $call lc_fn (st, top, fin, w.idx)
    $decl mine $if ($call eq_str (m.path, "")) false
                   ($if ($and $call eq_str ($call P.sval (wf.mod), $call mod_name (st, m.path))
                              $call eq_str (m.file, $call mod_name (st, m.path)))
                        ($call lc_has_global ($call mdones.val (m.done), w.fn)) false)
    $decl a2   $if mine
                   ($call lc_ctor_of (st, top, fin, $call lc_line ($call lc_fline (st, top, fin, a,
                       w.idx), $call tj ("w", $call tj ($call lc_key (st, top, fin, w.fn), $call tj (
                       $call int_to_str (w.nargs), $call lc_key (st, top, fin, w.idx))))), w.idx))
                   a
    $decl ret  $call lc_wraps (st, top, fin, m, a2, $call wrap_list.val (xs.tail))
  }.ret,
  $case xs a
)

$decl lc_put_tys $func ($decl cs Y.proto_cst, $decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call Y.put_ty (cs, xs.head)) ($call lc_put_tys (cs, $call T.tys.val (xs.tail))),
  $case xs 0
)

// The candidates of the module's `$overload` members that its load lifted (`ov_name`):
// another program reading the record finds them made, as this one does (`fnmemo`), rather
// than lifting a second copy into its own output. Oldest first.
$decl lc_ovs $func ($decl st proto_lst, $decl top IR.fns.node, $decl fin P.boolean,
                    $decl nm "", $decl a proto_lcacc, $decl xs fnm_list.node) $match xs (
  $case {$prop tag "cons"} {
    $decl e   xs.head
    $decl ov  $if ($call lt (3, $call len (e.key)))
                  ($call eq_str ($call slice (e.key, 0, 3), "ov@")) false
    $decl f   $if ov ($call lc_fn (st, top, fin, e.idx)) IR.proto_fn
    $decl own $if ov ($call eq_str ($call P.sval (f.nmod), nm)) false
    $decl a2  $if own {
        $decl af   $call lc_fline (st, top, fin, a, e.idx)
        $decl ret2 $call lc_line ($call lc_ty (af, e.ty), $call tj ("O", $call tj (e.key,
                       $call tj ($call lc_key (st, top, fin, e.idx), $call int_to_str (af.n)))))
      }.ret2 a
    $decl ret $call lc_ovs (st, top, fin, nm, a2, $call fnm_list.val (xs.tail))
  }.ret,
  $case xs a
)

// Module `mid`'s record, from the table as it stands, or from the finished one `top` (`fin`).
$decl lc_render $func ($decl st proto_lst, $decl mid 0, $decl top IR.fns.node,
                       $decl fin P.boolean) {
  $decl ms  $call find_mod_st (st, mid)
  $decl ret $match ms (
      $case {$prop tag "cons"} {
        $decl m    ms.head
        $decl a0   $call lc_line (proto_lcacc, $call tj ("M", m.path))
        $decl mr   $call mrec_val (m.rec)
        $decl a1   $if mr.has ($call lc_line ($call lc_ty (a0, mr.ty), $call tj ("r",
                       $call int_to_str (a0.n)))) ($call lc_line (a0, "r\t-"))
        $decl a1o  $call lc_ovs (st, top, fin, $call concat ($call mod_name (st, m.path), "_ov"),
                       $call lc_modfacts (st, a1, mid),
                       $call fnm_list.reverse ($call fnm_list.val (st.fnmemo), fnm_list.nil))
        $decl a2   $call lc_wraps (st, top, fin, m, $call lc_members (st, top, fin, m,
                       a1o, $call mprops.val (m.props)),
                       $call wrap_list.reverse ($call wrap_list.val (st.wraps), wrap_list.nil))
        $decl cs   $call Y.cst ()
        $decl w    $call lc_put_tys (cs, $call T.tys.reverse ($call T.tys.val (a2.tys), T.tys.nil))
        $decl ret2 $call concat ($call P.join_strs ($call strs.reverse ($call strs.val (a2.lines),
                       strs.nil)), $call concat ("T\t", $call concat ($call int_to_str (a2.n),
                       $call concat (";", $call Y.out_of ($call Y.strs.val (cs.out))))))
      }.ret2,
      $case ms ""
    )
}.ret

// The module-id ranges of the loads finished inside load `ord` (every later ordinal is one,
// since `ord` is still open), as start/end pairs.
$decl lc_kids $func ($decl xs lcrec_list.node, $decl ord 0, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call lc_kids ($call lcrec_list.val (xs.tail), ord,
        $if ($or xs.head.sub $call not ($call lt (ord, xs.head.ord))) acc
            ($call IR.ints.cons ($call ps_int ($call IR.ints.val (xs.head.blens)),
                 $call IR.ints.cons ($call ps_int ($call IR.ints.val (xs.head.alens)), acc)))),
  $case xs acc
)
$decl lc_in_kid $func ($decl xs IR.ints.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl rest $call IR.ints.val (xs.tail)
    $decl e    $call ps_int (rest)
    $decl ret  $if ($and $call not ($call lt (i, xs.head)) $call lt (i, e)) true
                   ($call lc_in_kid ($call ints_tail (rest), i))
  }.ret,
  $case xs false
)
// Each module id in `[i, a)` but `mid` and the kids', rendered as a `sub` record onto `acc`.
$decl lc_subs $func ($decl st proto_lst, $decl i 0, $decl a 0, $decl mid 0, $decl kids IR.ints.node,
                     $decl ord 0, $decl acc lcrec_list.node)
  $if ($call not ($call lt (i, a))) acc
      ($call lc_subs (st, $call add (i, 1), a, mid, kids, ord,
          $if ($or $call eq_int (i, mid) $call lc_in_kid (kids, i)) acc
              ($call lcrec_list.cons ($call lcrec ($call lc_modname (st, i),
                   $call lc_render (st, i, IR.fns.nil, false), "", ord, IR.ints.nil, IR.ints.nil,
                   i, true, ""), acc))))

// What the load asked, oldest first, as `E` lines, and the counters its own code drew from as
// `K` lines with their values now, then the types the `E` lines name (`T`, `tyio`).
$decl lc_addtys $func ($decl a proto_lcacc, $decl ts T.tys.node) $match ts (
  $case {$prop tag "cons"} ($call lc_addtys ($call lc_ty (a, ts.head), $call T.tys.val (ts.tail))),
  $case ts a
)
$decl lc_rqlines $func ($decl st proto_lst, $decl a proto_lcacc, $decl xs rqs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl r   xs.head
    $decl at  $call int_to_str (a.n)
    $decl nt  $call int_to_str ($call T.tys.length ($call T.tys.val (r.tys), 0))
    $decl l   $if ($call eq_str (r.kind, "S"))
                  ($call tj ("S", $call tj (r.a, $call tj (r.b, $call tj (nt, at)))))
              ($if ($call eq_str (r.kind, "W"))
                  ($call tj ("W", $call tj ($call lc_key (st, IR.fns.nil, false, r.k), $call tj (
                      r.b, at))))
              ($if ($call eq_str (r.kind, "P"))
                  ($call tj ("P", $call tj ($call int_to_str (r.k), $call tj (r.b, at))))
                  ($call tj (r.kind, $call tj (r.a, r.b)))))
    $decl ret $call lc_rqlines (st, $call lc_line ($call lc_addtys (a, $call T.tys.val (r.tys)),
                  $call tj ("E", l)), $call rqs.val (xs.tail))
  }.ret,
  $case xs a
)
$decl lc_klines $func ($decl st proto_lst, $decl a proto_lcacc, $decl xs strs.node) $match xs (
  $case {$prop tag "cons"}
    $call lc_klines (st, $call lc_line (a, $call tj ("K", $call tj (xs.head, $call int_to_str ($call
        find_mrank ($call mranks_list.val (st.mranks), xs.head))))), $call strs.val (xs.tail)),
  $case xs a
)
$decl lc_rqtext $func ($decl st proto_lst) {
  $decl a0  $call lc_rqlines (st, proto_lcacc, $call rqs.reverse ($call rqs.val (st.rqlog),
                rqs.nil))
  $decl a1  $call lc_klines (st, a0, $call strs.reverse ($call strs.val (st.rqctr), strs.nil))
  $decl cs  $call Y.cst ()
  $decl w   $call lc_put_tys (cs, $call T.tys.reverse ($call T.tys.val (a1.tys), T.tys.nil))
  $decl ret $call concat ($call P.join_strs ($call strs.reverse ($call strs.val (a1.lines),
                strs.nil)), $call concat ("T\t", $call concat ($call int_to_str (a1.n),
                $call concat (";", $call Y.out_of ($call Y.strs.val (cs.out))))))
}.ret

// A load read from its record (`hit`) is entered and left like any, so the modules it made are
// no sub record of the load around it, and its entry has no text: it has a record already.
$decl lc_leave $func ($decl st proto_lst, $decl key "", $decl mid 0, $decl before IR.ints.node,
                      $decl hit P.boolean) {
  $decl total $call lc_comb ($call lc_counts (st), before, -1)
  $decl stk   $call lcvs.val (st.lcstack)
  $decl kids  $match stk ($case {$prop tag "cons"} stk.head, $case stk IR.ints.nil)
  $decl rest  $match stk ($case {$prop tag "cons"} ($call lcvs.val (stk.tail)), $case stk lcvs.nil)
  $decl excl  $call lc_comb (total, kids, -1)
  $decl up    $set st.lcstack $match rest (
                  $case {$prop tag "cons"} ($call lcvs.cons ($call lc_comb (rest.head, total, 1),
                      $call lcvs.val (rest.tail))),
                  $case rest lcvs.nil
                )
  $decl os    $call IR.ints.val (lc_ords)
  $decl bs    $call lcvs.val (lc_bstk)
  $decl ord   $match os ($case {$prop tag "cons"} os.head, $case os -1)
  $decl os2   $match os ($case {$prop tag "cons"} ($call IR.ints.val (os.tail)),
                         $case os IR.ints.nil)
  $decl b0    $match bs ($case {$prop tag "cons"} bs.head, $case bs IR.ints.nil)
  $decl bs2   $match bs ($case {$prop tag "cons"} ($call lcvs.val (bs.tail)), $case bs lcvs.nil)
  $decl a0    $call lc_lens (st)
  $decl po    $set lc_ords os2
  $decl pb    $set lc_bstk bs2
  $decl cur   $set lc_cur $match os2 ($case {$prop tag "cons"} os2.head, $case os2 -1)
  // Rendering looks modules and constructors up, which is not a read the log is about.
  $decl on    $call P.bval (lc_on)
  $decl off   $set lc_on false
  $decl txt   $if hit "" ($call lc_render (st, mid, IR.fns.nil, false))
  $decl kidr  $if hit IR.ints.nil ($call lc_kids ($call lcrec_list.val (st.lcrecs), ord,
                  IR.ints.nil))
  $decl subs  $if hit ($call lcrec_list.val (st.lcrecs))
                  ($call lc_subs (st, $call ps_int (b0), $call ps_int (a0), mid, kidr, ord,
                      $call lcrec_list.val (st.lcrecs)))
  $decl put   $set st.lcrecs ($call lcrec_list.cons ($call lcrec (key, txt,
                  $call lc_delta (excl, 0, 0, strs.nil), ord, b0, a0, mid, false,
                  $if hit "" ($call lc_rqtext (st))), subs))
  $decl back2 $set lc_on on
  $decl ret   0
}.ret

// ------------------------------------------------ reading a record back (INCREMENTAL.md 3c)
//
// `lc_load` fills module `mid`'s tables from a record `lc_render` wrote: a `done` entry per
// member lowered, each `global` a function **stub** (signature, names and flags, no body but
// an alias's), and the constructor, receiver and identity facts. The module entry itself
// (props, environment, paths) is the caller's, since a hit registers it from the parse as
// `load_items` does. Anything a record names outside itself — a function by key, a module by
// path, a template by key — must be one an earlier `lc_load` made (`lcx`): a record that
// names something no record holds is a fact missing from the records, and `miss` says which.
// `test-lcheck` reads every record back into the finished program and renders it again.
$decl lck_ent   $func ($decl k "", $decl i 0) { $decl key k  $decl idx i }
$decl proto_lck $call lck_ent ("", 0)
$decl lcks      $specialize P.list proto_lck
$decl lcx $func () {
  $decl fns   $mut $alloc lcks.node
  $decl mods  $mut $alloc lcks.node
  $decl tmpls $mut $alloc lcks.node
  $decl miss  $mut $alloc strs.node
}
$decl proto_lcx $call lcx ()
$decl lck_find $func ($decl xs lcks.node, $decl k "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.key, k)) xs.head.idx
                               ($call lck_find ($call lcks.val (xs.tail), k)),
  $case xs -1
)
$decl lck_add $func ($decl c lcks.node, $decl k "", $decl i 0)
  $call lcks.cons ($call lck_ent (k, i), c)
$decl lc_miss $func ($decl x proto_lcx, $decl what "")
  $do ($set x.miss ($call strs.cons (what, $call strs.val (x.miss)))) -1

// `s` cut at every byte `c`.
$decl lc_split $func ($decl s "", $decl c 0, $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call not ($call lt (i, $call len (s))))
      ($call strs.reverse ($call strs.cons ($call slice (s, from, i), acc), strs.nil))
      ($if ($call eq_int ($call byte (s, i), c))
           ($call lc_split (s, c, $call add (i, 1), $call add (i, 1),
                $call strs.cons ($call slice (s, from, i), acc)))
           ($call lc_split (s, c, $call add (i, 1), from, acc)))
$decl lc_fields $func ($decl l "") $call lc_split (l, 9, 0, 0, strs.nil)
$decl lc_starts $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))
// A record's lines before its `T` line, and the offset of the types after `T\t`. A type's
// text may hold any byte, so the lines stop there.
$decl lc_txt $func ($decl ls strs.node, $decl o 0) { $decl lines ls  $decl tys o }
$decl lc_lines $func ($decl s "", $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call not ($call lt (i, $call len (s))))
      ($call lc_txt ($call strs.reverse (acc, strs.nil), $call len (s)))
      ($if ($and $call eq_int (i, from) $call lc_starts ($call slice (s, i,
               $if ($call lt ($call add (i, 2), $call len (s))) ($call add (i, 2)) ($call len (s))),
               "T\t"))
           ($call lc_txt ($call strs.reverse (acc, strs.nil), $call add (i, 2)))
           ($if ($call eq_int ($call byte (s, i), 10))
                ($call lc_lines (s, $call add (i, 1), $call add (i, 1),
                     $call strs.cons ($call slice (s, from, i), acc)))
                ($call lc_lines (s, $call add (i, 1), from, acc))))
$decl lc_rdtys $func ($decl cs Y.proto_cst, $decl s "", $decl o 0, $decl i 0,
                      $decl a $call array (0, T.proto_ty))
  $if ($call not ($call lt (i, $call alen (a)))) a {
    $decl r   $call Y.read_at (cs, s, o)
    $decl w   $set ($call at (a, i)) ($call T.tval (r.val))
    $decl ret $call lc_rdtys (cs, s, r.at, $call add (i, 1), a)
  }.ret
$decl lc_tys $func ($decl s "", $decl o 0) {
  $decl n   $call Y.read_n (s, o)
  $decl ret $call lc_rdtys ($call Y.cst (), s, n.at, 0, $call array (n.val, T.proto_ty))
}.ret
$decl lc_int $func ($decl f "") {
  $decl v   $call str_to_int (f)
  $decl ret $match v ($case {$prop tag "some"} v.v, $case v -1)
}.ret
$decl lc_tyof $func ($decl a $call array (0, T.proto_ty), $decl f "")
  $call T.tval ($call at (a, $call lc_int (f)))
$decl lc_nth $func ($decl xs strs.node, $decl k 0)
  $if ($call lt (k, $call strs.length (xs, 0))) ($call strs.nth (xs, k)) ""
$decl lc_drop $func ($decl xs strs.node, $decl k 0)
  $if ($call eq_int (k, 0)) xs ($match xs (
      $case {$prop tag "cons"} ($call lc_drop ($call strs.val (xs.tail), $call isub (k, 1))),
      $case xs xs))
// What `lc_key` wrote, from four fields: the stub some `lc_load` made under that key.
$decl lc_key4 $func ($decl fs strs.node)
  $call tj ($call lc_nth (fs, 0), $call tj ($call lc_nth (fs, 1), $call tj ($call lc_nth (fs, 2),
      $call lc_nth (fs, 3))))
$decl lc_fnof $func ($decl x proto_lcx, $decl k "") {
  $decl i   $call lck_find ($call lcks.val (x.fns), k)
  $decl ret $if ($call lt (i, 0)) ($call lc_miss (x, $call concat ("function ", k))) i
}.ret
$decl lc_modof $func ($decl x proto_lcx, $decl p "")
  $if ($call eq_str (p, "-")) -1 {
    $decl i   $call lck_find ($call lcks.val (x.mods), p)
    $decl ret $if ($call lt (i, 0)) ($call lc_miss (x, $call concat ("module ", p))) i
  }.ret
$decl lc_tmplof $func ($decl x proto_lcx, $decl k "")
  $if ($call eq_str (k, "-")) -1 {
    $decl i   $call lck_find ($call lcks.val (x.tmpls), k)
    $decl ret $if ($call lt (i, 0)) ($call lc_miss (x, $call concat ("template ", k))) i
  }.ret
// `lc_gkey`'s field: a negative number as itself, else a key over four fields. The value, and
// the fields after it.
$decl lc_gv $func ($decl g 0, $decl r strs.node) { $decl val g  $decl rest r }
$decl lc_gread $func ($decl x proto_lcx, $decl fs strs.node) {
  $decl f0  $call lc_nth (fs, 0)
  $decl v   $call str_to_int (f0)
  $decl ret $match v (
      $case {$prop tag "some"} ($call lc_gv (v.v, $call lc_drop (fs, 1))),
      $case v ($call lc_gv ($call lc_fnof (x, $call lc_key4 (fs)), $call lc_drop (fs, 4))))
}.ret

$decl lc_ints $func ($decl st proto_lst, $decl a $call array (0, T.proto_ty), $decl fs strs.node,
                     $decl acc IR.ints.node) $match fs (
  $case {$prop tag "cons"}
    $call lc_ints (st, a, $call strs.val (fs.tail), $call IR.ints.cons ($call intern (st,
        $call lc_tyof (a, fs.head)), acc)),
  $case fs ($call IR.ints.reverse (acc, IR.ints.nil))
)
// An alias thunk's body, from `lc_alias`'s field (`-` none): the stub's body is the alias,
// which `collect_aliases` reads. Anything else is a unit body, nothing to emit or verify.
$decl lc_body $func ($decl st proto_lst, $decl x proto_lcx, $decl fs strs.node, $decl res 0) {
  $decl f1  $call lc_nth (fs, 1)
  $decl tg  $if ($call lt ($call len (f1), 2)) "" ($call slice (f1, 0, 2))
  $decl tl  $if ($call lt ($call len (f1), 2)) "" ($call slice (f1, 2, $call len (f1)))
  $decl ret $if ($call eq_str (tg, "g:"))
      ($call IR.e_global (res, $call lc_fnof (x, $call tj (tl, $call tj ($call lc_nth (fs, 2),
          $call tj ($call lc_nth (fs, 3), $call lc_nth (fs, 4)))))))
      ($if ($call eq_str (tg, "p:")) ($call IR.e_prim (res, tl))
      ($if ($call eq_str (tg, "x:")) ($call IR.e_extern (res, tl))
           ($call IR.e_unit ($call intern (st, T.t_unit)))))
}.ret

// A stub at `idx` from the fields `ms` from the function's name on (an `m` line's from its
// seventh, an `F` line's from its second), with the alias its `f` line `fs` names.
$decl lc_stub $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                     $decl idx 0, $decl ms strs.node, $decl fs strs.node) {
  $decl res $call intern (st, $call lc_tyof (a, $call lc_nth (ms, 6)))
  $decl ps  $call lc_ints (st, a, $call lc_drop (ms, 8), IR.ints.nil)
  $decl f   $call IR.fn_p ($call lc_nth (ms, 0), ps, res, ps, $call lc_body (st, x, fs, res), false,
                $call eq_str ($call lc_nth (ms, 5), "1"), IR.ints.nil, $call lc_nth (ms, 1),
                $call lc_int ($call lc_nth (ms, 3)), $call eq_str ($call lc_nth (ms, 4), "1"),
                $call lc_nth (ms, 2))
  $decl s   $call lf_set (st, $call isub (idx, st.fnbase), f)
  $decl ret 0
}.ret

$decl lc_cands $func ($decl x proto_lcx, $decl fs strs.node, $decl ln 0, $decl cl 0,
                      $decl acc Pa.nodes.node) $match fs (
  $case {$prop tag "cons"}
    $call lc_cands (x, $call strs.val (fs.tail), ln, cl,
        $call Pa.nodes.cons ($call Pa.n_int ($call lc_tmplof (x, fs.head), ln, cl), acc)),
  $case fs ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
)
// A `t` line: the `$overload` of templates registered as `over_body` made it, unless an
// earlier line did. Its environment is never read: a choice specialises a candidate, by id.
$decl lc_tline $func ($decl st proto_lst, $decl x proto_lcx, $decl fs strs.node) {
  $decl key $call lc_nth (fs, 1)
  $decl ret $if ($call lt ($call lck_find ($call lcks.val (x.tmpls), key), 0)) {
    $decl ln   $call lc_int ($call lc_nth (fs, 5))
    $decl cl   $call lc_int ($call lc_nth (fs, 6))
    $decl cs   $call lc_cands (x, $call lc_drop (fs, 7), ln, cl, Pa.nodes.nil)
    $decl i    $call P.ival (st.ntmpls)
    $decl n    $set st.ntmpls ($call add (i, 1))
    $decl t    $set st.tmpls ($call tmpls_list.cons ($call tmpl_rec_x (i, strs.nil,
                   $call Pa.n_form ("$over", cs, ln, cl), benv.nil, key, $call lc_nth (fs, 2),
                   $call lc_int ($call lc_nth (fs, 4)), Pa.ctgs.nil, false, "",
                   $call lc_nth (fs, 3)), $call eval_tmpls (st.tmpls)))
    $decl w    $set x.tmpls ($call lck_add ($call lcks.val (x.tmpls), key, i))
    $decl ret2 0
  }.ret2 0
}.ret
$decl lc_mem $func ($decl st proto_lst, $decl mid 0) {
  $decl ms  $call find_mod_st (st, mid)
  $decl ret $match ms ($case {$prop tag "cons"} ms.head, $case ms proto_mod)
}.ret
// The `$template` or `$override` form written at `ln`:`cl`, inside `n`.
$fwd lc_find_at
$decl lc_find_in $func ($decl xs Pa.nodes.node, $decl ln 0, $decl cl 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r   $call Pa.nodes.val ($call lc_find_at (xs.head, ln, cl))
    $decl ret $if ($call Pa.nodes.is_nil (r))
                  ($call lc_find_in ($call Pa.nodes.val (xs.tail), ln, cl)) r
  }.ret,
  $case xs Pa.nodes.nil
)
$decl lc_find_at $func ($decl n Pa.proto_node, $decl ln 0, $decl cl 0) $match n (
  $case {$prop tag "form"} {
    $decl kw  $or $call eq_str (n.keyword, "template")
                  $call eq_str (n.keyword, "override")
    $decl hit $if kw ($and $call eq_int (n.line, ln) $call eq_int (n.col, cl)) false
    $decl ret $if hit ($call Pa.nodes.cons (n, Pa.nodes.nil))
                  ($call lc_find_in ($call Pa.nodes.val (n.operands), ln, cl))
  }.ret,
  $case {$prop tag "group"} ($call lc_find_in ($call Pa.nodes.val (n.items), ln, cl)),
  $case {$prop tag "block"} ($call lc_find_in ($call Pa.nodes.val (n.items), ln, cl)),
  $case {$prop tag "proj_name"} ($call lc_find_at ($call nd_val (n.target), ln, cl)),
  $case {$prop tag "proj_index"} ($call lc_find_at ($call nd_val (n.target), ln, cl)),
  $case n Pa.nodes.nil
)
// The member of `m` whose source holds it, and the environment it was lowered in there: the
// module's props when it is the member's own value or a `$prop`'s, a `$decl`'s as its thunk
// sees them (`lower_prop_thunk`).
$decl lc_tfound $func ($decl n Pa.nodes.node, $decl en benv.node) { $decl node n  $decl env en }
$decl lc_tsrc $func ($decl st proto_lst, $decl m proto_mod, $decl xs mprops.node, $decl ln 0,
                     $decl cl 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r   $call lc_find_at (xs.head.node, ln, cl)
    $decl ret $match r (
        $case {$prop tag "cons"} {
          $decl own  $call P.span_of (r.head)
          $decl top  $call P.span_of (xs.head.node)
          $decl self $and $call eq_int (own.line, top.line) $call eq_int (own.col, top.col)
          $decl ret2 $call lc_tfound (r, $if ($if self false
                           ($call eq_str (xs.head.kind, "decl")))
                           ($call later_members (st, $call mprops.val (m.props), xs.head.name,
                                false, $call benv.val (m.penv), $call pbinds.val (m.shadow),
                                $call mp_val (m.mix)))
                           ($call benv.val (m.penv)))
        }.ret2,
        $case r ($call lc_tsrc (st, m, $call mprops.val (xs.tail), ln, cl)))
  }.ret,
  $case xs ($call lc_tfound (Pa.nodes.nil, benv.nil))
)
// The digits ending `s` before position `i`, and where they start.
$decl lc_tail_n $func ($decl s "", $decl i 0)
  $if ($call lt (i, 1)) 0
      ($if ($and $call lt (47, $call byte (s, $call isub (i, 1)))
                 $call lt ($call byte (s, $call isub (i, 1)), 58))
           ($call lc_tail_n (s, $call isub (i, 1))) i)
// The template a name or a projection in `e` is, the way `lower` finds it: a binding's own,
// or the `done` entry of the member it names.
$decl lc_mtmpl $func ($decl st proto_lst, $decl mid 0, $decl nm "") {
  $decl d   $call find_mdone_m ($call lc_mem (st, mid), nm)
  $decl ret $match d ($case {$prop tag "cons"} d.head.tmpl, $case d -1)
}.ret
$decl lc_mmod $func ($decl st proto_lst, $decl mid 0, $decl nm "") {
  $decl d   $call find_mdone_m ($call lc_mem (st, mid), nm)
  $decl ret $match d ($case {$prop tag "cons"} d.head.mod, $case d -1)
}.ret
$decl lc_named $func ($decl st proto_lst, $decl e benv.node, $decl nm "", $decl want_mod P.boolean)
  {
  $decl f   $call lookup (e, nm)
  $decl b   f.bnd
  $decl ret $if ($call not (f.hit)) -1
      ($if ($call eq_str (b.kind, "prop"))
           ($if want_mod ($call lc_mmod (st, b.mod, nm)) ($call lc_mtmpl (st, b.mod, nm)))
           ($if want_mod b.mod b.tmpl))
}.ret
$decl lc_base $func ($decl st proto_lst, $decl e benv.node, $decl n Pa.proto_node) $match n (
  $case {$prop tag "name"} ($call lc_named (st, e, n.text, false)),
  $case {$prop tag "proj_name"} {
    $decl tg   $call nd_val (n.target)
    $decl ret2 $match tg (
        $case {$prop tag "name"} {
          $decl md   $call lc_named (st, e, tg.text, true)
          $decl ret3 $if ($call lt (md, 0)) -1 ($call lc_mtmpl (st, md, n.field))
        }.ret3,
        $case tg -1
      )
  }.ret2,
  $case n -1
)
// An `i` line: the template registered again from the module's source, as lowering the
// member did, unless an earlier line did. Inference's identity must come out the same, since a
// specialisation's memo key starts with it.
$decl lc_iline $func ($decl st proto_lst, $decl x proto_lcx, $decl mid 0, $decl fs strs.node) {
  $decl key $call lc_nth (fs, 1)
  $decl ret $if ($call lt ($call lck_find ($call lcks.val (x.tmpls), key), 0)) {
    $decl m    $call lc_mem (st, mid)
    $decl c0   $call lc_tail_n (key, $call len (key))
    $decl l0   $call lc_tail_n (key, $call isub (c0, 1))
    $decl f    $call lc_tsrc (st, m, $call mprops.val (m.props),
                   $call lc_int ($call slice (key, l0, $call isub (c0, 1))),
                   $call lc_int ($call slice (key, c0, $call len (key))))
    $decl ns   $call Pa.nodes.val (f.node)
    $decl en   $call benv.val (f.env)
    $decl ret2 $match ns (
        $case {$prop tag "cons"} {
          $decl n    ns.head
          $decl ov   $call is_form (n, "override")
          $decl bt   $if ov ($call find_tmpl ($call eval_tmpls (st.tmpls),
                         $call lc_base (st, en, $call op (n, 0)))) tmpls_list.nil
          $decl tid  $if ov ($match bt (
                             $case {$prop tag "cons"}
                               ($call ov_tmpl (st, en, n, bt.head, $call mod_name (st, m.path),
                                    m.file, m.isctx)),
                             $case bt ($call lc_miss (x, $call concat ("the base of ", key)))))
                         ($call fresh_tmpl_b (st, $call generic_names ($call op (n, 0), strs.nil),
                              $call op (n, 1), en, key, m.file, m.isctx, n, m.bfile))
          $decl r    $call find_tmpl ($call eval_tmpls (st.tmpls), tid)
          $decl ii   $match r ($case {$prop tag "cons"} r.head.iid, $case r -1)
          $decl w    $set x.tmpls ($call lck_add ($call lcks.val (x.tmpls), key, tid))
          $decl ret3 $if ($call eq_int (ii, $call lc_int ($call lc_nth (fs, 2)))) 0
                         ($call lc_miss (x, $call concat ("the identity of template ", key)))
        }.ret3,
        $case ns ($call lc_miss (x, $call concat ("the source of template ", key))))
  }.ret2 0
}.ret
$decl lc_n0f $call Pa.n_unit (0, 0)
// A `v` line: stub `g`'s captures, which a closure over it is built from.
$decl lc_setenv $func ($decl st proto_lst, $decl g 0, $decl ev IR.ints.node) {
  $decl f   $call fn_at (st, IR.fns.nil, g)
  $decl nf  $call IR.fn_p (f.name, $call IR.ints.val (f.params), f.result,
                $call IR.ints.val (f.slots), $call IR.eval (f.body), f.self_tail, f.thunk, ev,
                f.mod, f.rank, f.pub, f.nmod)
  $decl s   $call lf_set (st, $call isub (g, st.fnbase), nf)
  $decl ret 0
}.ret
// A `w` line: a wrapper the file's own output holds, so a short call finds it (`find_wrap`).
$decl lc_wline $func ($decl st proto_lst, $decl x proto_lcx, $decl fs strs.node) {
  $decl g   $call lc_fnof (x, $call lc_key4 ($call lc_drop (fs, 1)))
  $decl w   $call lc_fnof (x, $call lc_key4 ($call lc_drop (fs, 6)))
  $decl had $call find_wrap ($call wrap_list.val (st.wraps), g, $call lc_int ($call lc_nth (fs, 5)))
  $decl ret $if ($call lt (had, 0))
                ($do ($set st.wraps ($call wrap_list.cons ($call wrap_ent (g,
                     $call lc_int ($call lc_nth (fs, 5)), w, T.t_bot, lc_n0f), st.wraps))) 0) 0
}.ret
// An `F` line: a stub for a function a constructor's record names, unless one is held.
$decl lc_fdecl $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                      $decl fs strs.node) {
  $decl key $call tj ($call lc_nth (fs, 3), $call tj ($call lc_nth (fs, 4), $call tj (
                $call lc_nth (fs, 5), $call lc_nth (fs, 1))))
  $decl ret $if ($call lt ($call lck_find ($call lcks.val (x.fns), key), 0)) {
    $decl idx  $call reserve_lifted (st)
    $decl w    $set x.fns ($call lck_add ($call lcks.val (x.fns), key, idx))
    $decl s    $call lc_stub (st, x, a, idx, $call lc_drop (fs, 1), strs.nil)
    $decl ret2 idx
  }.ret2 -2
}.ret
// A module about to be read, under its path, so a record read before it can name it: a
// load's modules are registered before any of them is read.
$decl lc_reg $func ($decl x proto_lcx, $decl p "", $decl mid 0)
  $set x.mods ($call lck_add ($call lcks.val (x.mods), p, mid))

// A member lowered already, by a request this load's replay asked again (`lc_replay`): kept,
// and named by its key; -2 tells the lines after it there is no stub to fill.
$decl lc_kept $func ($decl st proto_lst, $decl x proto_lcx, $decl mid 0, $decl nm "",
                     $decl fs strs.node) {
  $decl d   $call find_mdone_m ($call lc_mem (st, mid), nm)
  $decl key $call tj ($call lc_nth (fs, 8), $call tj ($call lc_nth (fs, 9), $call tj (
                $call lc_nth (fs, 10), $call lc_nth (fs, 6))))
  $decl w   $match d (
      $case {$prop tag "cons"}
        $if ($call eq_str (d.head.kind, "global"))
            ($set x.fns ($call lck_add ($call lcks.val (x.fns), key, d.head.idx)))
            ($call lcks.val (x.fns)),
      $case d ($call lcks.val (x.fns)))
  $decl ret -2
}.ret
// A `$func` member's definition context, where a short call's omitted arguments are evaluated
// (`short_callee`), as `lower_prop_func` records it.
$decl lc_fdef $func ($decl st proto_lst, $decl mid 0, $decl nm "", $decl idx 0) {
  $decl m   $call lc_mem (st, mid)
  $decl src $call mprops.val (($call mp_find (m.mix, nm)).rest)
  $decl ret $match src (
      $case {$prop tag "cons"}
        $if ($call is_form (src.head.node, "func")) {
          $decl pn   src.head.node
          $decl pe0  $call later_members (st, $call mprops.val (m.props), nm, false,
                         $call benv.val (m.penv), $call pbinds.val (m.shadow), $call mp_val (m.mix))
          $decl rv   $call find_rcv ($call rcv_list.val (st.recvs), m.id)
          $decl rn   $call rcv_name (rv, pn)
          $decl pe   $if ($call eq_str (rn, "")) pe0
                         ($call benv.cons ($call bind_ent (rn, "capture", 0, $call rcv_ty (rv)), pe0))
          $decl ret2 $call note_fdef (st, $call fdef_ent (idx, $call group_items ($call op (pn, 0)),
                         pe, $call mod_name (st, m.path), m.file, m.isctx, nm, m.bfile))
        }.ret2 0,
      $case src 0
    )
}.ret
// One member's `m` line: its `done` entry, and for a global the stub's index reserved.
$decl lc_mline $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                      $decl mid 0, $decl fs strs.node) {
  $decl nm  $call lc_nth (fs, 1)
  $decl k   $call lc_nth (fs, 2)
  $decl ret $if ($call eq_str (k, "none")) -1
      ($if ($call eq_str (k, "tmpl")) {
         $decl m    $call lc_mem (st, mid)
         $decl src  $call find_mprop ($call mprops.val (m.props), nm)
         $decl ret2 $match src (
             $case {$prop tag "cons"} {
               $decl had  $call lck_find ($call lcks.val (x.tmpls), $call lc_nth (fs, 5))
               $decl r    $if ($call lt (had, 0))
                              ($call lower_prop_tmpl (st, m, nm, src.head.node, src.head.node))
                              ($do ($call note_prop (st, mid, $call mdone (nm, "tmpl", 0,
                                   T.t_unit, -1, had))) ($call lres4 ($call IR.e_unit (0),
                                   T.t_unit, -1, had)))
               $decl w    $set x.tmpls ($call lck_add ($call lcks.val (x.tmpls),
                              $call lc_nth (fs, 5), r.tmpl))
               $decl ret3 -1
             }.ret3,
             $case src ($call lc_miss (x, $call concat ("source of ", nm))))
       }.ret2 ($if ($call not ($call mdones.is_nil ($call find_mdone_m ($call lc_mem (st, mid),
         nm)))) ($call lc_kept (st, x, mid, nm, fs)) {
         $decl ty   $call lc_tyof (a, $call lc_nth (fs, 3))
         $decl md   $call lc_modof (x, $call lc_nth (fs, 4))
         $decl tm   $call lc_tmplof (x, $call lc_nth (fs, 5))
         $decl glob $call eq_str (k, "global")
         $decl idx  $if glob ($call reserve_lifted (st)) 0
         $decl p    $call note_prop (st, mid, $call mdone (nm, k, idx, ty, md, tm))
         $decl key  $call tj ($call lc_nth (fs, 8), $call tj ($call lc_nth (fs, 9), $call tj (
                        $call lc_nth (fs, 10), $call lc_nth (fs, 6))))
         $decl w    $if glob ($set x.fns ($call lck_add ($call lcks.val (x.fns), key, idx)))
                        ($call lcks.val (x.fns))
         $decl fd   $if glob ($call lc_fdef (st, mid, nm, idx)) 0
         $decl ret2 $if glob idx -1
       }.ret2))
}.ret

$decl lc_tyk $func ($decl a $call array (0, T.proto_ty), $decl t0 0, $decl k 0)
  $call T.tval ($call at (a, $call add (t0, k)))
// A `c` line for global `g`: its `ctor_ent`.
$decl lc_cline $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                      $decl g 0, $decl fs strs.node) {
  $decl t0  $call lc_int ($call lc_nth (fs, 1))
  $decl d   $call lc_gread (x, $call lc_drop (fs, 2))
  $decl f   $call lc_gread (x, d.rest)
  $decl r   f.rest
  $decl c   $call ctor_ent (g, d.val, $call lc_tyk (a, t0, 0), $call lc_tyk (a, t0, 1),
                $call lc_tyk (a, t0, 2), $call lc_tyk (a, t0, 3), $call lc_tyk (a, t0, 4), f.val,
                $call eq_str ($call lc_nth (r, 0), "1"), $call lc_nth (r, 1), $call lc_nth (r, 2),
                $call lc_int ($call lc_nth (r, 3)), $call lc_tyk (a, t0, 5))
  $decl w   $set st.ctors ($call ctor_list.cons (c, $call ctor_list.val (st.ctors)))
  $decl ret 0
}.ret

// The lines in order. `g` is the global the last `m` line reserved, -1 if none, and `ms`
// that line, which the `f` line after it completes.
$decl lc_walk $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                     $decl mid 0, $decl ls strs.node, $decl g 0, $decl ms strs.node, $decl lv 0)
    $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl k   $call lc_nth (fs, 0)
    $decl nx  $call strs.val (ls.tail)
    $decl ret $if ($call eq_str (k, "m"))
        {
          $decl gi   $call lc_mline (st, x, a, mid, fs)
          $decl ret2 $call lc_walk (st, x, a, mid, nx, gi, fs, gi)
        }.ret2
      ($if ($call eq_str (k, "f"))
        ($do ($if ($call eq_int (g, -2)) 0 ($if ($call lt (g, 0))
                  ($call lc_miss (x, "an f line after no global"))
                  ($call lc_stub (st, x, a, g, $call lc_drop (ms, 6), fs))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "t"))
        ($do ($call lc_tline (st, x, fs)) ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "i"))
        ($do ($call lc_iline (st, x, mid, fs)) ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "F"))
        ($call lc_walk (st, x, a, mid, nx, g, ms, $call lc_fdecl (st, x, a, fs)))
      ($if ($call eq_str (k, "v"))
        ($do ($if ($call lt (lv, 0)) 0 ($call lc_setenv (st, lv, $call lc_ints (st, a,
                 $call lc_drop (fs, 1), IR.ints.nil))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "w"))
        ($do ($call lc_wline (st, x, fs)) ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "C"))
        ($do ($call lc_cline (st, x, a, $call lc_fnof (x, $call lc_key4 ($call lc_drop (fs, 1))),
                 $call strs.cons ("c", $call lc_drop (fs, 5))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "c"))
        ($do ($if ($call eq_int (g, -2)) 0 ($call lc_cline (st, x, a, g, fs)))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "O"))
        ($do ($set st.fnmemo ($call fnm_list.cons ($call fnm_ent ($call lc_nth (fs, 1),
                 $call lc_fnof (x, $call lc_key4 ($call lc_drop (fs, 2))),
                 $call lc_tyof (a, $call lc_nth (fs, 6))), $call fnm_list.val (st.fnmemo))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_int (g, -2)) ($call lc_walk (st, x, a, mid, nx, g, ms, lv))
      ($if ($call eq_str (k, "q"))
        ($do ($set st.recvfns ($call rcv_list.cons ($call rcv_ent (g, $call lc_nth (fs, 1),
                 $call lc_tyof (a, $call lc_nth (fs, 2))), $call rcv_list.val (st.recvfns))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
      ($if ($call eq_str (k, "R"))
        ($do ($set st.recvs ($call rcv_list.cons ($call rcv_ent (mid, $call lc_nth (fs, 1),
                 $call lc_tyof (a, $call lc_nth (fs, 2))), $call rcv_list.val (st.recvs))))
             ($call lc_walk (st, x, a, mid, nx, g, ms, lv)))
        ($call lc_walk (st, x, a, mid, nx, g, ms, lv))))))))))))))
  }.ret,
  $case ls 0
)

// Whether the record's `r` line holds a type: the module's value was built when it was
// loaded, so loading it builds it too (`mod_value`, after every member is bound).
$decl lc_hasrec $func ($decl ls strs.node) $match ls (
  $case {$prop tag "cons"}
    $if ($call lc_starts (ls.head, "r\t"))
        ($call not ($call eq_str (ls.head, "r\t-")))
        ($call lc_hasrec ($call strs.val (ls.tail))),
  $case ls false
)

// The `o` lines: each identity registered against the module, unless it already is — a
// module's value registers its props' (`mod_value`'s `note_opaqs`).
$decl lc_has_opq $func ($decl xs opq_list.node, $decl id 0, $decl nm "", $decl mid 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.mod, mid) $and $call eq_int (xs.head.id, id)
            $call eq_str (xs.head.name, nm)) true
        ($call lc_has_opq ($call opq_list.val (xs.tail), id, nm, mid)),
  $case xs false
)
// The entries of one module: what `lc_opqs` asks about, gathered once rather than scanning
// every module's entries at each line.
$decl lc_opq_of $func ($decl xs opq_list.node, $decl mid 0, $decl acc opq_list.node) $match xs (
  $case {$prop tag "cons"}
    $call lc_opq_of ($call opq_list.val (xs.tail), mid,
        $if ($call eq_int (xs.head.mod, mid)) ($call opq_list.cons (xs.head, acc)) acc),
  $case xs acc
)
$decl lc_opqs $func ($decl st proto_lst, $decl mid 0, $decl ls strs.node,
                     $decl have opq_list.node) $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl id  $call lc_int ($call lc_nth (fs, 1))
    $decl nm  $call lc_nth (fs, 2)
    $decl add $and $call eq_str ($call lc_nth (fs, 0), "o")
                  $call not ($call lc_has_opq (have, id, nm, mid))
    $decl e   $call opq_ent (id, mid, nm)
    $decl w   $if add ($set st.opaqs ($call opq_list.cons (e, $call opq_list.val (st.opaqs))))
                  ($call opq_list.val (st.opaqs))
    $decl ret $call lc_opqs (st, mid, $call strs.val (ls.tail),
                  $if add ($call opq_list.cons (e, have)) have)
  }.ret,
  $case ls 0
)

$decl lc_load $func ($decl st proto_lst, $decl x proto_lcx, $decl mid 0, $decl text "",
                     $decl mv P.boolean) {
  $decl t   $call lc_lines (text, 0, 0, strs.nil)
  $decl a   $call lc_tys (text, t.tys)
  $decl w   $call lc_walk (st, x, a, mid, t.lines, -1, strs.nil, -1)
  // Built here only when `mv`: on a replay the load builds it as lowering it would have, and a
  // second build takes frame slots of whatever function is being lowered.
  $decl v   $if ($and mv $call lc_hasrec (t.lines)) ($do ($call mod_value (st, mid)) 0) 0
  $decl o   $call lc_opqs (st, mid, t.lines,
                $call lc_opq_of ($call opq_list.val (st.opaqs), mid, opq_list.nil))
  $decl ret $call strs.length ($call strs.val (x.miss), 0)
}.ret

// ------------------------------------- a load read from its record (INCREMENTAL.md 3c)
//
// The checking build's second lowering (`lcheck`) reads every load from the first one's
// record instead of lowering it: what the load asked of code not its own, again and in order
// (`E` lines: a nested load, a specialisation made, another file's member lowered, a wrapper, a
// deferred prop read), its counters set where its own code left them (`K`), then the modules it
// made read back (`lc_load`) — a specialisation's made again by its `S` line, a block
// literal's found in the source by where it is written. What the program emits apart from the
// modules' own outputs, `main.c` and `mpl_req.c`, must come out the same.
$decl lc_x $mut $alloc proto_lcx
$decl lcx_val $func ($decl x proto_lcx) x
$decl lc_n0 $call Pa.n_unit (0, 0)
$decl lc_tyholes $func ($decl st proto_lst, $decl a $call array (0, T.proto_ty), $decl t0 0,
                        $decl n 0, $decl i 0, $decl acc Pa.nodes.node)
  $if ($call lt (i, n))
      ($call lc_tyholes (st, a, t0, n, $call add (i, 1), $call Pa.nodes.cons ($call tyhole (st,
          $call lc_tyk (a, t0, i), lc_n0), acc)))
      ($call Pa.nodes.reverse (acc, Pa.nodes.nil))
$decl lc_ev $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                   $decl fs strs.node) {
  $decl k   $call lc_nth (fs, 1)
  $decl ret $if ($call eq_str (k, "L")) {
      $decl key  $call lc_nth (fs, 2)
      $decl ret2 $if ($call mods_list.is_nil ($call find_mod_path (st.mods, key)))
                     ($do ($call load_module (st, key, key, lc_n0)) 0) 0
    }.ret2
    ($if ($call eq_str (k, "S")) {
      $decl tid  $call lc_tmplof (x, $call lc_nth (fs, 2))
      $decl hs   $if ($call lt (tid, 0)) tmpls_list.nil
                     ($call find_tmpl ($call eval_tmpls (st.tmpls), tid))
      $decl ret2 $match hs (
          $case {$prop tag "cons"}
            $if ($call eq_str ($call lc_nth (fs, 3), ""))
                ($do ($call spec_args (st, benv.nil, hs.head, $call lc_tyholes (st, a,
                     $call lc_int ($call lc_nth (fs, 5)), $call lc_int ($call lc_nth (fs, 4)), 0,
                     Pa.nodes.nil), lc_n0)) 0)
                ($call lc_miss (x, $call concat ("a compile-time argument of ",
                     $call lc_nth (fs, 2)))),
          $case hs -1)
    }.ret2
    ($if ($call eq_str (k, "M")) {
      $decl ms   $call find_mod_path (st.mods, $call lc_nth (fs, 2))
      $decl ret2 $match ms (
          $case {$prop tag "cons"}
            ($do ($call lower_prop (st, ms.head.id, $call lc_nth (fs, 3), lc_n0)) 0),
          $case ms ($call lc_miss (x, $call concat ("module ", $call lc_nth (fs, 2)))))
    }.ret2
    ($if ($call eq_str (k, "W"))
      ($do ($call wrapper_for (st, $call lc_fnof (x, $call lc_key4 ($call lc_drop (fs, 2))),
           $call lc_int ($call lc_nth (fs, 6)), $call lc_tyof (a, $call lc_nth (fs, 7)), lc_n0))
           0)
    ($if ($call eq_str (k, "P"))
      ($do ($call prop_pending (st, $call lc_int ($call lc_nth (fs, 2)), $call lc_nth (fs, 3),
           $call lc_tyof (a, $call lc_nth (fs, 4)), lc_n0)) 0)
      ($call lc_miss (x, $call concat ("a request of kind ", k)))))))
}.ret
$decl lc_evs $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                    $decl ls strs.node) $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl k   $call lc_nth (fs, 0)
    $decl w   $if ($call eq_str (k, "E")) ($call lc_ev (st, x, a, fs))
                  ($if ($call eq_str (k, "K")) {
                     $decl nm   $call lc_nth (fs, 1)
                     $decl v    $call lc_int ($call lc_nth (fs, 2))
                     $decl cur  $call find_mrank ($call mranks_list.val (st.mranks), nm)
                     $decl ret2 $if ($call lt (cur, v))
                                    ($do ($set st.mranks ($call put_mrank ($call mranks_list.val (
                                         st.mranks), nm, v, mranks_list.nil))) 0) 0
                   }.ret2 0)
    $decl ret $call lc_evs (st, x, a, $call strs.val (ls.tail))
  }.ret,
  $case ls 0
)

// The props-bearing block literal whose first prop's value is written at `ln`:`cl` — what
// names its module (`blk_key`) — inside `n`, and its items.
$fwd lc_blk_at
$decl lc_blk_in $func ($decl xs Pa.nodes.node, $decl ln 0, $decl cl 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r   $call Pa.nodes.val ($call lc_blk_at (xs.head, ln, cl))
    $decl ret $if ($call Pa.nodes.is_nil (r))
                  ($call lc_blk_in ($call Pa.nodes.val (xs.tail), ln, cl)) r
  }.ret,
  $case xs Pa.nodes.nil
)
$decl lc_blk_at $func ($decl n Pa.proto_node, $decl ln 0, $decl cl 0) $match n (
  $case {$prop tag "form"} ($call lc_blk_in ($call Pa.nodes.val (n.operands), ln, cl)),
  $case {$prop tag "group"} ($call lc_blk_in ($call Pa.nodes.val (n.items), ln, cl)),
  $case {$prop tag "block"} {
    $decl its $call Pa.nodes.val (n.items)
    $decl ps  $call block_props (its, mprops.nil)
    $decl sp  $match ps ($case {$prop tag "cons"} ($call P.span_of (ps.head.node)),
                         $case ps ($call P.span_of (n)))
    $decl hit $if ($call mprops.is_nil (ps)) false
                  ($and $call eq_int (sp.line, ln) $call eq_int (sp.col, cl))
    $decl ret $if hit its ($call lc_blk_in (its, ln, cl))
  }.ret,
  $case {$prop tag "proj_name"} ($call lc_blk_at ($call nd_val (n.target), ln, cl)),
  $case {$prop tag "proj_index"} ($call lc_blk_at ($call nd_val (n.target), ln, cl)),
  $case n Pa.nodes.nil
)
// A module the load made, by its path: made again by now if a specialisation's, else a block
// literal's in the load's file, registered from its props there. Its environment is the
// file's: a prop captures nothing, so it reads only what the file binds (and the root).
$decl lc_submod $func ($decl st proto_lst, $decl x proto_lcx, $decl m proto_mod,
                       $decl xs Pa.nodes.node, $decl path "") {
  $decl ms  $call find_mod_path (st.mods, path)
  $decl ret $match ms (
      $case {$prop tag "cons"} ms.head.id,
      $case ms {
        $decl c0   $call lc_tail_n (path, $call len (path))
        $decl l0   $call lc_tail_n (path, $call isub (c0, 1))
        $decl its  $call lc_blk_in (xs, $call lc_int ($call slice (path, l0, $call isub (c0, 1))),
                       $call lc_int ($call slice (path, c0, $call len (path))))
        $decl ps   $call block_props (its, mprops.nil)
        $decl ret2 $if ($call mprops.is_nil (ps)) ($call lc_miss (x, $call concat ("module ",
          path))) ($call fresh_mod_ic (st, ps, $call benv.val (m.penv), "", path, m.file, "", ""))
      }.ret2
    )
}.ret
$decl lc_subrec $func ($decl m 0, $decl t "") { $decl mid m  $decl text t }
$decl proto_lcsub $call lc_subrec (0, "")
$decl lc_subrecs  $specialize P.list proto_lcsub
$decl lc_subs_of $func ($decl st proto_lst, $decl x proto_lcx, $decl m proto_mod,
                        $decl xs Pa.nodes.node, $decl rs lcrec_list.node, $decl ord 0,
                        $decl acc lc_subrecs.node) $match rs (
  $case {$prop tag "cons"}
    $call lc_subs_of (st, x, m, xs, $call lcrec_list.val (rs.tail), ord,
        $if ($and rs.head.sub $call eq_int (rs.head.ord, ord)) {
          $decl sm   $call lc_submod (st, x, m, xs, rs.head.key)
          $decl w    $if ($call lt (sm, 0)) 0 ($call lc_reg (x, rs.head.key, sm))
          $decl ret2 $if ($call lt (sm, 0)) acc
                         ($call lc_subrecs.cons ($call lc_subrec (sm, rs.head.text), acc))
        }.ret2 acc),
  $case rs ($call lc_subrecs.reverse (acc, lc_subrecs.nil))
)
$decl lc_load_all $func ($decl st proto_lst, $decl x proto_lcx, $decl xs lc_subrecs.node)
    $match xs (
  $case {$prop tag "cons"}
    $do ($call lc_load (st, x, xs.head.mid, xs.head.text, false))
        ($call lc_load_all (st, x, $call lc_subrecs.val (xs.tail))),
  $case xs 0
)
$decl lc_tmpl_ls $func ($decl st proto_lst, $decl x proto_lcx, $decl mid 0, $decl ls strs.node)
    $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl k   $call lc_nth (fs, 0)
    $decl w   $if ($call eq_str (k, "t")) ($call lc_tline (st, x, fs))
                  ($if ($call eq_str (k, "i")) ($call lc_iline (st, x, mid, fs))
                  ($if ($and $call eq_str (k, "m") $call eq_str ($call lc_nth (fs, 2), "tmpl"))
                       ($call lc_mline (st, x, $call array (0, T.proto_ty), mid, fs)) 0))
    $decl ret $call lc_tmpl_ls (st, x, mid, $call strs.val (ls.tail))
  }.ret,
  $case ls 0
)
$decl lc_tmpls $func ($decl st proto_lst, $decl x proto_lcx, $decl mid 0, $decl text "")
  $call lc_tmpl_ls (st, x, mid, ($call lc_lines (text, 0, 0, strs.nil)).lines)
// What emit found of a load's functions, for the stubs that stand for them (`IR.program`'s
// `xreps`, `xsigs`): `Y` a function that reports a pending call, by key, and `G` the callee
// type of an indirect tail call in one of them.
$decl lc_facts_ls $func ($decl st proto_lst, $decl x proto_lcx, $decl a $call array (0, T.proto_ty),
                         $decl ls strs.node) $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl k   $call lc_nth (fs, 0)
    $decl w   $if ($call eq_str (k, "Y"))
                  ($set st.xreps ($call IR.ints.cons ($call lc_fnof (x, $call lc_key4 (
                      $call lc_drop (fs, 1))), $call IR.ints.val (st.xreps))))
              ($if ($call eq_str (k, "G"))
                  ($set st.xsigs ($call IR.ints.cons ($call intern (st, $call lc_tyof (a,
                      $call lc_nth (fs, 1))), $call IR.ints.val (st.xsigs))))
                  ($call IR.ints.val (st.xsigs)))
    $decl ret $call lc_facts_ls (st, x, a, $call strs.val (ls.tail))
  }.ret,
  $case ls 0
)
$decl lc_facts $func ($decl st proto_lst, $decl x proto_lcx, $decl text "") {
  $decl t   $call lc_lines (text, 0, 0, strs.nil)
  $decl ret $call lc_facts_ls (st, x, $call lc_tys (text, t.tys), t.lines)
}.ret
// The members a load lowered of the specialisations it made, which its requests made again:
// lowered again too, rather than read as stubs, since a block literal in one is a module whose
// environment is the instance's, which only lowering the member builds. Their code is the
// load's own output's, which a build has without emitting them.
$decl lc_relower_ls $func ($decl st proto_lst, $decl mid 0, $decl ls strs.node) $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call lc_fields (ls.head)
    $decl w   $if ($and $and $call eq_str ($call lc_nth (fs, 0), "m")
                             $call eq_str ($call lc_nth (fs, 2), "global")
                        $call mdones.is_nil ($call find_mdone_m ($call lc_mem (st, mid),
                           $call lc_nth (fs, 1))))
                  ($do ($call lower_prop (st, mid, $call lc_nth (fs, 1), lc_n0)) 0) 0
    $decl ret $call lc_relower_ls (st, mid, $call strs.val (ls.tail))
  }.ret,
  $case ls 0
)
$decl lc_relowers $func ($decl st proto_lst, $decl rs lcrec_list.node, $decl ord 0) $match rs (
  $case {$prop tag "cons"} {
    $decl r   rs.head
    $decl ms  $if ($and r.sub $call eq_int (r.ord, ord))
                  ($call find_mod_path (st.mods, r.key)) mods_list.nil
    $decl w   $match ms (
        $case {$prop tag "cons"}
          ($call lc_relower_ls (st, ms.head.id, ($call lc_lines (r.text, 0, 0, strs.nil)).lines)),
        $case ms 0)
    $decl ret $call lc_relowers (st, $call lcrec_list.val (rs.tail), ord)
  }.ret,
  $case rs 0
)
// The file's own `$import`s at its top level, in source order, each loaded unless it is: a
// record's `E L` lines are the loads its load made, so a module another load had loaded before
// it in the program the record was written in is not among them, and here it may not be loaded
// yet.
$decl lc_imports $func ($decl st proto_lst, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl x   xs.head
    $decl im  $if ($call is_form (x, "decl")) ($call is_form ($call op (x, 1), "import")) false
    $decl w   $if im {
        $decl nm   $call str_of ($call op ($call op (x, 1), 0))
        $decl key  $call Pa.resolve_from ($call import_from (st), $call P.sval (st.base),
                       $call strs.val (st.roots), nm)
        $decl ret2 $if ($call mods_list.is_nil ($call find_mod_path (st.mods, key)))
                       ($do ($call load_module (st, key, nm, lc_n0)) 0) 0
      }.ret2 0
    $decl ret $call lc_imports (st, $call Pa.nodes.val (xs.tail))
  }.ret,
  $case xs 0
)
// What the load's requests made, registered under the paths and keys records name them by: a
// request that made something here may have found it made in the program the record was
// written in, by a load whose record then held it, which this program need not have.
$decl lc_newmods $func ($decl st proto_lst, $decl x proto_lcx, $decl i 0, $decl n 0)
  $if ($call lt (i, n)) {
    $decl ms  $call find_mod_st (st, i)
    $decl w   $match ms ($case {$prop tag "cons"} ($call lc_reg (x, ms.head.path, i)),
                         $case ms ($call lcks.val (x.mods)))
    $decl ret $call lc_newmods (st, x, $call add (i, 1), n)
  }.ret 0
$decl lc_newfns $func ($decl st proto_lst, $decl x proto_lcx, $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      ($do ($set x.fns ($call lck_add ($call lcks.val (x.fns),
               $call lc_key (st, IR.fns.nil, false, $call add (st.fnbase, i)),
               $call add (st.fnbase, i))))
           ($call lc_newfns (st, x, $call add (i, 1), n)))
      0
$decl lc_replay $func ($decl st proto_lst, $decl mid 0, $decl r proto_lcrec,
                       $decl xs Pa.nodes.node, $decl n Pa.proto_node) {
  $decl x   $call lcx_val (lc_x)
  $decl m   $call lc_mem (st, mid)
  $decl rg  $call lc_reg (x, m.path, mid)
  $decl ms  $call enter_mod_in (st, $call mod_name (st, m.path), m.file, "", "")
  // The file's own templates first: a specialisation it made of one is among its requests.
  $decl tp  $call lc_tmpls (st, x, mid, r.text)
  $decl t   $call lc_lines (r.reqs, 0, 0, strs.nil)
  // In a frame of its own, as the members that asked had: a nested load builds its value there.
  $decl o   $call slots_push (st)
  $decl im  $call lc_imports (st, xs)
  $decl m0  $call P.ival (st.nmods)
  $decl f0  $call P.ival (st.nlifted)
  $decl ev  $call lc_evs (st, x, $call lc_tys (r.reqs, t.tys), t.lines)
  $decl rm  $call lc_newmods (st, x, m0, $call P.ival (st.nmods))
  $decl rf  $call lc_newfns (st, x, f0, $call P.ival (st.nlifted))
  $decl ob  $call restore_slots (st, o)
  $decl bk  $call leave_mod (st, ms)
  $decl rl  $call lc_relowers (st, $call lcrec_list.val (lc_rrecs), r.ord)
  $decl ss  $call lc_subs_of (st, x, m, xs, $call lcrec_list.val (lc_rrecs), r.ord,
                lc_subrecs.nil)
  $decl ls  $call lc_load_all (st, x, ss)
  $decl ld  $call lc_load (st, x, mid, r.text, false)
  $decl ret $if ($call eq_str (r.facts, "")) 0 ($call lc_facts (st, x, r.facts))
}.ret
