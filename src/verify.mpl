// §9.1's `verify`: type-check a `program` and return diagnostics.
//
// This exists because of §9.2. A pass is ordinary user code from `program` to
// `program`, so it can be wrong, and the compiler has no way to tell a tree it
// built from one a pass handed back. `verify` is how a pipeline finds out —
// "mandatory after every pass while developing one, and usually not in a
// release build".
//
// What it checks is everything the tree asserts about *itself*:
//
//   * every index resolves — types into `program.types`, globals into
//     `program.funcs`, slots into the enclosing function's frame, captures
//     into its environment (§7.2: a frame is the sum of its slots, so a slot
//     number that names nothing is a frame the backend cannot declare);
//   * a `closure` carries exactly as many captures as its function has
//     environment entries, and a direct call passes exactly as many arguments
//     as the callee has parameters (§7.3: captures belong to the body);
//   * `tail` says what §7.7 means by tail position, and `self_tail` agrees
//     with the body — both directions, because a *missed* self tail call is
//     not a missed optimisation, it is TCE not happening;
//   * a parameter's type is the type of its frame slot (§7.2: "the parameters
//     take the first of them");
//   * node indices are distinct (§9.3). This is the one a real pass breaks: a
//     pass that duplicates a subtree — inlining, the §9.2 example — copies its
//     ids too, and every side table keyed on them then aliases.
//
// What it does not check: that each node's `ty` is the type the node's
// children *give* it. That is re-running inference over the tree, and it needs
// the subtyping judgement at every join; the local rules here are the ones that
// need no subtyping. A pass that rewrites a node's type to something unrelated
// is not caught yet.
//
// A diagnostic here has no line and column: the typed tree carries no spans —
// they were the AST's and lowering is where they stop. It names the function
// and the node's §9.3 index instead, which is what that index is for.

$decl P  $import "prelude"
$decl Pa $import "parser"
$decl T  $import "types"
$decl IR $import "ir"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl array      $primitives.array
// §8's raw memory, for the sort's cells (`merge_at`, `mpass_at`).
$decl box_ptr    $primitives.box_ptr
$decl raw_free   $primitives.raw_free

$decl not P.not

// A `Bool` whose value is `false`: §4.8a makes `$union` evaluate to its first
// member, so this is `false` with room for `true` (§3.2 makes the two literals
// distinct types, so plain `false` would be storage only `false` fits).
$decl bfalse $union (false, true)
$decl bval   $func ($decl b P.boolean) b

// ------------------------------------------------------------------- state

$decl vstate $func () {
  $decl errs    $mut $alloc Pa.diags.node
  // Every node's index, in visit order; sorted at the end (§9.3 forbids
  // reading anything into the order they were handed out in, so they are
  // sorted rather than assumed).
  $decl ids     $mut $alloc IR.ints.node
  // Whether the function being walked tail-calls itself directly.
  $decl selfhit $mut $alloc bfalse
}

$decl proto_vst $call vstate ()

$decl eval_diags $func ($decl x Pa.diags.node) x
$decl eval_ids   $func ($decl x IR.ints.node) x

// What the indices in the node being walked are allowed to name. `self` is the
// index of the function itself, so a call can be recognised as a self call;
// it is -1 while checking the program rather than a function.
$decl vcx $func ($decl a 0, $decl b 0, $decl c 0, $decl d 0, $decl e 0, $decl f "",
                 $decl g IR.fns.node, $decl h 0, $decl k P.boolean,
                 $decl t $call array (0, IR.proto_fn)) {
  $decl ntypes a  $decl nfuncs b  $decl nslots c  $decl nenv d  $decl self e  $decl fname f
  // The whole table, because a call has to be checked against the callee's
  // arity and a closure against its function's environment — as a list, and as an
  // array (`ftab`, `fn_at`) for asking about one function by its index, which `nth` from
  // the head made 5% of building the language server.
  $decl funcs g
  // §4.10's initialisation order, which the tree also asserts. `fnbase` is
  // where the entry file's globals end, and `early` says this function is a
  // thunk above that boundary — so `mpl_init` runs it in the first pass,
  // before the entry file's own statics are assigned.
  $decl fnbase h  $decl early k
  $decl ftab t
}

$decl proto_vcx $call vcx (0, 0, 0, 0, 0, "", IR.fns.nil, 0, bfalse, $call array (0, IR.proto_fn))

// The table as an array, entry `i` the function at index `i`.
$decl ftab_fill $func ($decl a $call array (0, IR.proto_fn), $decl xs IR.fns.node, $decl i 0)
  $match xs (
    $case {$prop tag "cons"}
      ($do {
         $decl c   $call at (a, i)
         $decl w   $set c xs.head
         $decl ret ()
       }.ret ($call ftab_fill (a, $call IR.fns.val (xs.tail), $call add (i, 1)))),
    $case xs a
  )
$decl ftab_of $func ($decl xs IR.fns.node, $decl n 0)
  $call ftab_fill ($call array (n, IR.proto_fn), xs, 0)
$decl fn_val $func ($decl f IR.proto_fn) f
// The function at index `i`, which `in_funcs` must already have said exists.
$decl fn_at $func ($decl cx proto_vcx, $decl i 0) $call fn_val ($call at (cx.ftab, i))

$decl where_of $func ($decl cx proto_vcx, $decl id 0)
  $if ($call lt (id, 0)) cx.fname
      ($call concat (cx.fname, $call concat (" node ", $call int_to_str (id))))

$decl err $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0, $decl m "") {
  $decl noted $set st.errs ($call Pa.diags.cons (
      $call Pa.diag ($call concat ($call where_of (cx, id), $call concat (": ", m)), 0, 0, ""),
      $call eval_diags (st.errs)))
  $decl ret 0
}.ret

$decl need $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0,
                  $decl i 0, $decl n 0, $decl what "")
  $if ($and $call not ($call lt (i, 0)) $call lt (i, n)) 0
      ($call err (st, cx, id, $call concat (what, $call concat (" index ",
          $call concat ($call int_to_str (i), " names nothing")))))

// ------------------------------------------------------- sorting the indices
//
// Bottom-up mergesort over the list: `n log n` and tail-recursive throughout,
// where the obvious insert-and-scan is quadratic in the node count — which for
// a whole file is tens of thousands. It merges the runs the list already has
// (`runs`): the walk pushes a node before its children, and a node's children
// were built before it, so the indices arrive mostly in order and the runs are long.

$decl ilists $specialize P.list IR.ints.node

// Two runs merged, both descending when `desc` (the larger taken first) and both
// ascending otherwise. The merged prefix accumulates newest-first, so it comes out the
// other way round, which is what the next round merges — nothing is reversed. What is
// left of whichever run survives is pushed onto it in order (that is what `reverse`
// does).
//
// Every run is the sort's own — `runs` builds them from fresh cells and each round's are the
// last round's merged — so a run's cells are given back as they are read: the cell holding the
// rest, at `addr`, once the rest has been read out of it (`merge_at`, `rev_free`). A run's first
// cell is a value, held by the cell of the list of runs it came from, which `mpass` gives back.
$fwd merge_rev
$decl merge_at $func ($decl a IR.ints.node, $decl b IR.ints.node, $decl addr 0,
                      $decl acc IR.ints.node, $decl desc P.boolean)
  $do ($call raw_free (addr)) ($call merge_rev (a, b, acc, desc))
$decl merge_rev $func ($decl a IR.ints.node, $decl b IR.ints.node, $decl acc IR.ints.node,
                       $decl desc P.boolean)
  $match a (
    $case {$prop tag "cons"} $match b (
      $case {$prop tag "cons"}
        $if ($if desc ($call lt (a.head, b.head)) ($call lt (b.head, a.head)))
            ($call merge_at (a, $call IR.ints.val (b.tail), $call box_ptr (b.tail),
                 $call IR.ints.cons (b.head, acc), desc))
            ($call merge_at ($call IR.ints.val (a.tail), b, $call box_ptr (a.tail),
                 $call IR.ints.cons (a.head, acc), desc)),
      $case b ($call IR.ints.rev_free (a, acc))),
    $case a ($call IR.ints.rev_free (b, acc))
  )

// One bottom-up round: merge the runs pairwise. `pend` holds a run waiting for
// its partner, which is a pair of arguments rather than a look at `ls.tail` —
// matching on a boxed tail needs a block, and a block here would cost a frame
// per run (§7.7: a call inside a block is never in tail position). A run left
// without one is reversed, so every run of the next round faces the same way. The list of
// runs is the sort's own too, so its cells go as `merge_rev`'s do (`mpass_at`).
$fwd mpass
$decl mpass_at $func ($decl ls ilists.node, $decl addr 0, $decl pend IR.ints.node,
                      $decl has P.boolean, $decl desc P.boolean, $decl acc ilists.node)
  $do ($call raw_free (addr)) ($call mpass (ls, pend, has, desc, acc))
$decl mpass $func ($decl ls ilists.node, $decl pend IR.ints.node, $decl has P.boolean,
                   $decl desc P.boolean, $decl acc ilists.node)
  $match ls (
    $case {$prop tag "cons"}
      $if has ($call mpass_at ($call ilists.val (ls.tail), $call box_ptr (ls.tail), IR.ints.nil,
                   bfalse, desc,
                   $call ilists.cons ($call merge_rev (pend, ls.head, IR.ints.nil, desc), acc)))
              ($call mpass_at ($call ilists.val (ls.tail), $call box_ptr (ls.tail), ls.head, true,
                   desc, acc)),
    $case ls ($if has ($call ilists.cons ($call IR.ints.rev_free (pend, IR.ints.nil), acc)) acc)
  )

// The rounds themselves: `log n` of them, so the block a two-deep match needs
// costs `log n` frames rather than `n`. Each round turns the runs round.
$decl msort_loop $func ($decl ls ilists.node, $decl desc P.boolean) $match ls (
  $case {$prop tag "cons"} {
    $decl t   $call ilists.val (ls.tail)
    $decl ret $match t (
      $case {$prop tag "cons"}
        $call msort_loop ($call mpass (ls, IR.ints.nil, bfalse, desc, ilists.nil),
            $call not (desc)),
      $case t ls.head)
  }.ret,
  $case ls IR.ints.nil
)

// The list's non-decreasing runs, each pushed newest-first and so descending: `cur` is
// the run being read.
$decl runs $func ($decl xs IR.ints.node, $decl cur IR.ints.node, $decl acc ilists.node)
  $match xs (
    $case {$prop tag "cons"} $match cur (
      $case {$prop tag "cons"}
        $if ($call lt (xs.head, cur.head))
            ($call runs ($call IR.ints.val (xs.tail), $call IR.ints.cons (xs.head, IR.ints.nil),
                 $call ilists.cons (cur, acc)))
            ($call runs ($call IR.ints.val (xs.tail), $call IR.ints.cons (xs.head, cur), acc)),
      $case cur ($call runs ($call IR.ints.val (xs.tail),
                     $call IR.ints.cons (xs.head, IR.ints.nil), acc))),
    $case xs $match cur ($case {$prop tag "cons"} ($call ilists.cons (cur, acc)), $case cur acc)
  )

// The indices sorted, in one direction or the other: what is wanted of them is that
// equal ones sit together (`first_dup`).
$decl msort $func ($decl xs IR.ints.node)
  $call msort_loop ($call runs (xs, IR.ints.nil, ilists.nil), true)

$decl first_dup $func ($decl xs IR.ints.node, $decl prev 0, $decl have P.boolean) $match xs (
  $case {$prop tag "cons"}
    $if ($and have $call eq_int (prev, xs.head)) xs.head
        ($call first_dup ($call IR.ints.val (xs.tail), xs.head, true)),
  $case xs -1
)

// ------------------------------------------------------------- the node walk

$fwd vexpr

// `ty` then `id` are the first two fields of every node, so one function reads
// any of them (§5.1, and the upcast is free — §7.4).
$decl note $func ($decl st proto_vst, $decl cx proto_vcx, $decl n IR.any_node)
  $do ($set st.ids ($call IR.ints.cons (n.id, st.ids)))
      ($call need (st, cx, n.id, n.ty, cx.ntypes, "type"))

$decl has_storage $func ($decl x IR.proto_expr) $match x (
  $case {$prop tag "local"}   true,
  $case {$prop tag "capture"} true,
  $case {$prop tag "global"}  true,
  $case x false
)

$decl vtable $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0, $decl xs IR.ints.node)
    $match xs (
  $case {$prop tag "cons"}
    $do ($call need (st, cx, id, xs.head, cx.nfuncs, "trait member"))
        ($call vtable (st, cx, id, $call IR.ints.val (xs.tail))),
  $case xs 0
)

$decl vlist $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.exprs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call vexpr (st, cx, xs.head, bfalse))
        ($call vlist (st, cx, $call IR.exprs.val (xs.tail))),
  $case xs 0
)

$decl vslots $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.bslots.node) $match xs (
  $case {$prop tag "cons"}
    $do ($do ($call need (st, cx, xs.head.init.id, xs.head.slot, cx.nslots, "slot"))
             ($call vexpr (st, cx, xs.head.init, bfalse)))
        ($call vslots (st, cx, $call IR.bslots.val (xs.tail))),
  $case xs 0
)

// An arm's body is in tail position exactly when the `$match` is (§7.7), which
// is what makes a `$match` in tail position able to end in a tail call at all.
// An arm's slot is -1 when there is nothing to bind: §4.7 narrows to the member
// the discriminator selected, and an arm answering for *several* members
// narrows to their union, which is what the scrutinee already had. The backend
// reads -1 the same way and loads nothing, so it is a value here and not an
// index.
$decl varms $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.arms.node,
                   $decl tl P.boolean) $match xs (
  $case {$prop tag "cons"}
    $do ($do ($if ($call eq_int (xs.head.slot, -1)) 0
                  ($call need (st, cx, xs.head.body.id, xs.head.slot, cx.nslots, "arm slot")))
             ($call vexpr (st, cx, xs.head.body, tl)))
        ($call varms (st, cx, $call IR.arms.val (xs.tail), tl)),
  $case xs 0
)

// A call's callee, when it is a direct one. `-1` means "not a global", which
// covers a prim, a closure value and anything else §6a cannot turn into a loop.
$decl callee_fn $func ($decl e IR.proto_expr) $match e (
  $case {$prop tag "global"} e.fn,
  // A closure literal names its function too: a local `$func` calling itself is one.
  $case {$prop tag "closure"} e.fn,
  $case e -1
)

$decl arity_of $func ($decl cx proto_vcx, $decl i 0)
  $call IR.ints.length ($call IR.ints.val (($call fn_at (cx, i)).params), 0)

$decl env_of $func ($decl cx proto_vcx, $decl i 0)
  $call IR.ints.length ($call IR.ints.val (($call fn_at (cx, i)).env),
      0)

$decl in_funcs $func ($decl cx proto_vcx, $decl i 0)
  $and $call not ($call lt (i, 0)) $call lt (i, cx.nfuncs)

// A top-level `$decl` that is not a `$func` is a thunk: its index names a
// static holding a value (§4.10), so a call *to* it is an indirect call
// through the function that static holds, and its own `params` — none —
// describe the thunk rather than the call. There is nothing to check the
// argument count against here.
$decl is_thunk $func ($decl cx proto_vcx, $decl i 0)
  ($call fn_at (cx, i)).thunk

$decl vcount $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0,
                    $decl got 0, $decl want 0, $decl what "")
  $if ($call eq_int (got, want)) 0
      ($call err (st, cx, id, $call concat (what,
          $call concat (": ", $call concat ($call int_to_str (got),
          $call concat (" where the function takes ", $call int_to_str (want)))))))

// A direct call: arity against the callee, and whether it is the self tail call
// §6a's cheap case turns into a loop.
$decl mark_self $func ($decl st proto_vst) {
  $decl m   $set st.selfhit true
  $decl ret 0
}.ret

$decl vcallee $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0, $decl fn 0,
                     $decl nargs 0, $decl marked P.boolean)
  $if ($call in_funcs (cx, fn))
      ($if ($call is_thunk (cx, fn)) 0
          ($do ($call vcount (st, cx, id, nargs, $call arity_of (cx, fn), "arguments"))
               ($if ($and marked $call eq_int (fn, cx.self)) ($call mark_self (st)) 0)))
      0

// §7.7 decides where a tail call may be, §6a decides what to do with one. A
// mark in the wrong place is the failure a pass produces: a call the backend
// turns into `continue` from somewhere whose value is still needed.
$decl vtail $func ($decl st proto_vst, $decl cx proto_vcx, $decl id 0,
                   $decl marked P.boolean, $decl tl P.boolean)
  $if marked
      ($if tl 0 ($call err (st, cx, id,
          "marked as a tail call, but its value is used where it stands (§7.7)")))
      ($if tl ($call err (st, cx, id,
          "in tail position and not marked; §7.7 makes tail-call elimination mandatory")) 0)

$decl vexpr $func ($decl st proto_vst, $decl cx proto_vcx, $decl e IR.proto_expr,
                   $decl tl P.boolean)
  $do ($call note (st, cx, e)) ($match e (
    $case {$prop tag "local"}   ($call need (st, cx, e.id, e.slot, cx.nslots, "slot")),
    // §4.16: the signature is the whole of what the tree asserts about an
    // extern, and rule 1 makes the call opaque, so the type index resolving is
    // all there is to check. The symbol is a string the backend passes through.
    $case {$prop tag "extern"}  ($call need (st, cx, e.id, e.ty, cx.ntypes, "extern signature")),
    $case {$prop tag "capture"} ($call need (st, cx, e.id, e.slot, cx.nenv, "capture")),
    // A `global` in value position is the function *pair* for a `$func` and the
    // *static* for a thunk, so only a thunk below the boundary is a read of
    // something `mpl_init` has not assigned yet. Naming an entry-file `$func`
    // from lifted code is ordinary and needs no initialisation at all.
    $case {$prop tag "global"}
      $do ($call need (st, cx, e.id, e.fn, cx.nfuncs, "function"))
          ($if ($and $and cx.early $call lt (e.fn, cx.fnbase)
                $and $call lt (e.fn, cx.nfuncs) ($call fn_at (cx, e.fn)).thunk)
               ($call err (st, cx, e.id,
                   "a lifted thunk reads a static of the entry file; §4.10 initialises the lifted region first, so this runs before that static is assigned"))
               0),

    // §7.3: the captures are the environment the body will read, so there are
    // exactly as many of them as the lifted function has entries.
    $case {$prop tag "closure"}
      $do ($do ($call need (st, cx, e.id, e.fn, cx.nfuncs, "function"))
               ($if ($call in_funcs (cx, e.fn))
                    ($call vcount (st, cx, e.id,
                        $call IR.exprs.length ($call IR.exprs.val (e.captures), 0),
                        $call env_of (cx, e.fn), "captures")) 0))
          ($call vlist (st, cx, $call IR.exprs.val (e.captures))),

    $case {$prop tag "field"} ($call vexpr (st, cx, e.target, bfalse)),
    $case {$prop tag "new"}   ($call vexpr (st, cx, e.init, bfalse)),
    $case {$prop tag "deref"} ($call vexpr (st, cx, e.src, bfalse)),
    $case {$prop tag "copy"}  ($call vexpr (st, cx, e.src, bfalse)),
    $case {$prop tag "set"}
      $do ($call vexpr (st, cx, e.target, bfalse)) ($call vexpr (st, cx, e.value, bfalse)),
    // §6: every member of the implementation is a function the table can point at.
    $case {$prop tag "tobj"}
      $do ($call vtable (st, cx, e.id, $call IR.ints.val (e.fns)))
          ($call vexpr (st, cx, e.ref, bfalse)),
    $case {$prop tag "tmem"}  ($call vexpr (st, cx, e.obj, bfalse)),
    // Storage exists only for what has some: a slot, a capture, a global's static.
    $case {$prop tag "addr"}
      $do ($call vexpr (st, cx, e.src, bfalse))
          ($if ($call has_storage ($call IR.eval (e.src))) 0
               ($call err (st, cx, e.id, "an address of something that is not a name"))),

    $case {$prop tag "block"} ($call vslots (st, cx, $call IR.bslots.val (e.slots))),
    $case {$prop tag "group"} ($call vlist (st, cx, $call IR.exprs.val (e.items))),

    $case {$prop tag "call"}
      $do ($do ($call vexpr (st, cx, e.callee, bfalse))
               ($call vlist (st, cx, $call IR.exprs.val (e.args))))
          ($do ($call vtail (st, cx, e.id, e.tail, tl))
               ($call vcallee (st, cx, e.id, $call callee_fn (e.callee),
                    $call IR.exprs.length ($call IR.exprs.val (e.args), 0), e.tail))),

    // The condition is evaluated where the `$if` stands; the arms are where it
    // stands, which is why both of them inherit `tl` (§7.7).
    $case {$prop tag "if"}
      $do ($call vexpr (st, cx, e.cond, bfalse))
          ($do ($call vexpr (st, cx, e.then, tl)) ($call vexpr (st, cx, e.els, tl))),

    $case {$prop tag "switch"}
      $do ($call vexpr (st, cx, e.scrut, bfalse))
          ($do ($call varms (st, cx, $call IR.arms.val (e.arms), tl))
               ($call vexpr (st, cx, e.default, tl))),

    // §4.8b: the whole point of `$do` is that its second operand keeps the
    // position the `$do` had, where a block would not.
    $case {$prop tag "do"}
      $do ($call vexpr (st, cx, e.first, bfalse)) ($call vexpr (st, cx, e.then, tl)),

    // §4.15 returns from the enclosing function when the value matches, so its
    // operand is evaluated where the `$try` stands and is not a tail call.
    // Its deferrals (§4.15a) run before the return, and none is a tail call either.
    $case {$prop tag "try"}
      $do ($call vexpr (st, cx, e.value, bfalse))
          ($call vlist (st, cx, $call IR.exprs.val (e.pre))),

    $case e 0
  ))

// ---------------------------------------------------------------- functions

$decl vints $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.ints.node,
                   $decl what "") $match xs (
  $case {$prop tag "cons"}
    $do ($call need (st, cx, -1, xs.head, cx.ntypes, what))
        ($call vints (st, cx, $call IR.ints.val (xs.tail), what)),
  $case xs 0
)

// §7.2: "The parameters take the first of them" — so a parameter's type is the
// type of the slot it arrives in, and a backend that declares the frame from
// `slots` and the signature from `params` gets one answer.
$decl vprefix $func ($decl st proto_vst, $decl cx proto_vcx, $decl ps IR.ints.node,
                     $decl ss IR.ints.node)
  $match ps (
    $case {$prop tag "cons"} $match ss (
      $case {$prop tag "cons"}
        $if ($call eq_int (ps.head, ss.head))
            ($call vprefix (st, cx, $call IR.ints.val (ps.tail), $call IR.ints.val (ss.tail)))
            ($call err (st, cx, -1, "a parameter's type is not its frame slot's (§7.2)")),
      $case ss ($call err (st, cx, -1, "there are more parameters than frame slots"))),
    $case ps 0
  )

// Both directions. A `self_tail` set on a function that does not tail-call
// itself makes §6a emit a loop nothing ever re-enters; one left unset on a
// function that does makes the backend emit a real call, and §7.7 says a loop
// written as recursion runs in constant space.
$decl vself $func ($decl st proto_vst, $decl cx proto_vcx, $decl flag P.boolean) {
  $decl hit $call bval (st.selfhit)
  $decl ret $if hit
      ($if flag 0 ($call err (st, cx, -1,
          "a direct self tail call is not marked self_tail (§7.7, §6a)")))
      ($if flag ($call err (st, cx, -1,
          "self_tail is set, but no call in the body is a direct self tail call")) 0)
}.ret

$decl vfn $func ($decl st proto_vst, $decl cx0 proto_vcx, $decl f IR.proto_fn, $decl idx 0) {
  $decl slots $call IR.ints.val (f.slots)
  $decl envs  $call IR.ints.val (f.env)
  $decl early $if ($call lt (idx, cx0.fnbase)) bfalse f.thunk
  $decl cx $call vcx (cx0.ntypes, cx0.nfuncs,
               $call IR.ints.length (slots, 0), $call IR.ints.length (envs, 0),
               idx, f.name, $call IR.fns.val (cx0.funcs), cx0.fnbase, early, cx0.ftab)
  $decl a   $call vints (st, cx, slots, "slot type")
  $decl b   $call vints (st, cx, envs, "capture type")
  $decl c   $call need (st, cx, -1, f.result, cx.ntypes, "result type")
  $decl d   $call vprefix (st, cx, $call IR.ints.val (f.params), slots)
  $decl e   $set st.selfhit bfalse
  $decl g   $call vexpr (st, cx, f.body, true)
  $decl h   $call vself (st, cx, f.self_tail)
  $decl ret 0
}.ret

$decl vfns $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.fns.node, $decl i 0)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call vfn (st, cx, xs.head, i))
          ($call vfns (st, cx, $call IR.fns.val (xs.tail), $call add (i, 1))),
    $case xs 0
  )

// ------------------------------------------------------------------ program

$decl vmembers $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.ints.node)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call need (st, cx, -1, xs.head, cx.nfuncs, "group member"))
          ($call vmembers (st, cx, $call IR.ints.val (xs.tail))),
    $case xs 0
  )

$decl vgroups $func ($decl st proto_vst, $decl cx proto_vcx, $decl xs IR.groups.node)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call vmembers (st, cx, $call IR.ints.val (xs.head.members)))
          ($call vgroups (st, cx, $call IR.groups.val (xs.tail))),
    $case xs 0
  )

// §9.3's rule, and the one a pass actually breaks: inlining a call copies the
// callee's subtree, ids and all, and every side table keyed on them then
// aliases two different nodes.
// The sorted list is `msort`'s own and the visit-order one is read nowhere after, so both are
// given back (`free`); `ids` is emptied, since its cell would otherwise name freed cells.
$decl vids $func ($decl st proto_vst, $decl cx proto_vcx) {
  $decl s   $call msort (st.ids)
  $decl d   $call first_dup (s, -1, bfalse)
  $decl gs  $call IR.ints.free (s)
  $decl gi  $call IR.ints.free (st.ids)
  $decl z   $set st.ids IR.ints.nil
  $decl ret $if ($call lt (d, 0)) 0
      ($call err (st, cx, d,
          "two nodes share this index; §9.3 makes a node's index distinct in a program"))
}.ret

// §3.3's top-level effects. Two things the tree asserts about each: the
// function it names exists, and that function takes no arguments — `mpl_init`
// calls it with none, so an arity mismatch here reaches C the way the one
// `verify` already catches for a direct call would.
$decl veffects $func ($decl st proto_vst, $decl cx proto_vcx, $decl es IR.effects.node)
  $match es (
    $case {$prop tag "cons"}
      $do ($do ($call need (st, cx, -1, es.head.fn, cx.nfuncs, "effect"))
               ($if ($call lt (es.head.fn, cx.nfuncs))
                    ($if ($call IR.ints.is_nil ($call IR.ints.val (
                             ($call fn_at (cx, es.head.fn)).params)))
                         0
                         ($call err (st, cx, -1,
                             "a top-level effect names a function that takes parameters; §3.3 runs it with none")))
                    0))
          ($call veffects (st, cx, $call IR.effects.val (es.tail))),
    $case es 0
  )

// ------------------------------------------- §4.10's order, through calls
//
// `vexpr` reports a lifted thunk that reads an entry-file static *directly*. A thunk
// runs whatever it calls, too, so one that calls a function which reads such a static —
// or calls something that does — reads it just as early, and `vexpr` cannot see that
// from inside one body. So each function's body is summarised once (does it read an
// entry-file static, whom does it call directly), "reaches a read" is closed backwards
// over the call graph, and every lifted thunk is checked against the closure.
//
// Lowering does not produce this today, and it is worth knowing why rather than
// assuming: every lifted thunk is a module's, §4.14 lowers a module against the root
// block alone, and an import cycle is an error — so nothing in the lifted region can
// name the entry file. (A `$template` written in the entry file looked like the way in,
// and is not: a template body with a `$decl` is not lowered, and a prop is
// compile-time.) It is checked anyway for the reason `verify` exists — §9.2 lets any
// pass hand back a tree, so what the tree asserts is checked, not what lowering
// happens to build. `compiler_test` builds the tree by hand.
//
// Only *direct* calls are followed: a call through a function value has no knowable
// target, so this can miss but cannot accuse.
$decl ofo        $func ($decl i 0, $decl r P.boolean,
    $decl cs IR.ints.node) { $decl idx i  $decl reads r  $decl calls cs }
$decl proto_ofo  $call ofo (0, bfalse, IR.ints.nil)
$decl ofos       $specialize P.list proto_ofo
$decl osum       $func ($decl r P.boolean, $decl cs IR.ints.node) { $decl reads r  $decl calls cs }
$decl proto_osum $call osum (bfalse, IR.ints.nil)

$decl has_int $func ($decl xs IR.ints.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head,
      i)) true ($call has_int ($call IR.ints.val (xs.tail), i)),
  $case xs false
)

$decl entry_static $func ($decl cx proto_vcx, $decl i 0)
  $if ($and $call lt (i, cx.fnbase) $call in_funcs (cx, i))
      ($call fn_at (cx, i)).thunk false

$fwd osum_of

$decl osum_list $func ($decl cx proto_vcx, $decl xs IR.exprs.node, $decl a proto_osum) $match xs (
  $case {$prop tag "cons"} $call osum_list (cx, $call IR.exprs.val (xs.tail), $call osum_of (cx,
      xs.head, a)),
  $case xs a
)

$decl osum_slots $func ($decl cx proto_vcx, $decl xs IR.bslots.node, $decl a proto_osum) $match xs (
  $case {$prop tag "cons"} $call osum_slots (cx, $call IR.bslots.val (xs.tail), $call osum_of (cx,
      xs.head.init, a)),
  $case xs a
)

$decl osum_arms $func ($decl cx proto_vcx, $decl xs IR.arms.node, $decl a proto_osum) $match xs (
  $case {$prop tag "cons"} $call osum_arms (cx, xs.tail, $call osum_of (cx, xs.head.body, a)),
  $case xs a
)

// A direct call to a function that is not a thunk: that body runs now.
$decl osum_callee $func ($decl cx proto_vcx, $decl c IR.proto_expr, $decl a proto_osum) $match c (
  $case {$prop tag "global"}
    $if ($and $call in_funcs (cx, c.fn) $call not ($call fn_at (cx, c.fn)).thunk)
        ($call osum (a.reads, $if ($call has_int (a.calls, c.fn)) a.calls ($call IR.ints.cons (c.fn,
            a.calls))))
        a,
  $case c a
)

$decl osum_of $func ($decl cx proto_vcx, $decl e IR.proto_expr, $decl a proto_osum) $match e (
  $case {$prop tag "global"}  $if ($call entry_static (cx, e.fn)) ($call osum (true, a.calls)) a,
  // Building a closure runs nothing; its captures are evaluated now.
  $case {$prop tag "closure"} ($call osum_list (cx, $call IR.exprs.val (e.captures), a)),
  $case {$prop tag "field"}   ($call osum_of (cx, $call IR.eval (e.target), a)),
  $case {$prop tag "new"}     ($call osum_of (cx, $call IR.eval (e.init), a)),
  $case {$prop tag "deref"}   ($call osum_of (cx, $call IR.eval (e.src), a)),
  $case {$prop tag "copy"}    ($call osum_of (cx, $call IR.eval (e.src), a)),
  $case {$prop tag "set"}     ($call osum_of (cx, $call IR.eval (e.value), $call osum_of (cx,
      $call IR.eval (e.target), a))),
  $case {$prop tag "block"}   ($call osum_slots (cx, $call IR.bslots.val (e.slots), a)),
  $case {$prop tag "group"}   ($call osum_list (cx, $call IR.exprs.val (e.items), a)),
  $case {$prop tag "call"} {
    $decl c $call IR.eval (e.callee)
    $decl ret $call osum_list (cx, $call IR.exprs.val (e.args),
                $call osum_callee (cx, c, $call osum_of (cx, c, a)))
  }.ret,
  $case {$prop tag "if"}      ($call osum_of (cx, $call IR.eval (e.els), $call osum_of (cx,
      $call IR.eval (e.then),
                                  $call osum_of (cx, $call IR.eval (e.cond), a)))),
  $case {$prop tag "switch"}  ($call osum_of (cx, $call IR.eval (e.default), $call osum_arms (cx,
      $call IR.arms.val (e.arms),
                                  $call osum_of (cx, $call IR.eval (e.scrut), a)))),
  $case {$prop tag "do"}      ($call osum_of (cx, $call IR.eval (e.then), $call osum_of (cx,
      $call IR.eval (e.first), a))),
  $case {$prop tag "try"}
    ($call osum_list (cx, $call IR.exprs.val (e.pre),
        $call osum_of (cx, $call IR.eval (e.value), a))),
  $case {$prop tag "tobj"}    ($call osum_of (cx, $call IR.eval (e.ref), a)),
  $case {$prop tag "tmem"}    ($call osum_of (cx, $call IR.eval (e.obj), a)),
  $case {$prop tag "addr"}    ($call osum_of (cx, $call IR.eval (e.src), a)),
  $case e a
)

// Function `i`'s summary, apart from `summarise` so that the walk over the table is a tail
// call (§7.7): inside its block, the compiler's 3,000 functions held 3,000 frames.
$decl ofo_of $func ($decl cx proto_vcx, $decl f IR.proto_fn, $decl i 0) {
  $decl s   $call osum_of (cx, $call IR.eval (f.body), proto_osum)
  $decl ret $call ofo (i, s.reads, s.calls)
}.ret
$decl summarise $func ($decl cx proto_vcx, $decl fs IR.fns.node, $decl i 0,
    $decl acc ofos.node) $match fs (
  $case {$prop tag "cons"}
    $call summarise (cx, $call IR.fns.val (fs.tail), $call add (i, 1),
        $call ofos.cons ($call ofo_of (cx, fs.head, i), acc)),
  $case fs acc
)

$decl any_in $func ($decl xs IR.ints.node, $decl ys IR.ints.node) $match xs (
  $case {$prop tag "cons"} $if ($call has_int (ys,
      xs.head)) true ($call any_in ($call IR.ints.val (xs.tail), ys)),
  $case xs false
)

$decl first_in $func ($decl xs IR.ints.node, $decl ys IR.ints.node) $match xs (
  $case {$prop tag "cons"} $if ($call has_int (ys,
      xs.head)) xs.head ($call first_in ($call IR.ints.val (xs.tail), ys)),
  $case xs -1
)

// One round: every function not yet known to reach a read, that calls one which does.
$decl reach_round $func ($decl os ofos.node, $decl r IR.ints.node) $match os (
  $case {$prop tag "cons"}
    $call reach_round ($call ofos.val (os.tail),
        $if ($call has_int (r, os.head.idx)) r
            ($if ($call any_in (os.head.calls, r)) ($call IR.ints.cons (os.head.idx, r)) r)),
  $case os r
)

$decl reach_fix $func ($decl os ofos.node, $decl r IR.ints.node, $decl n 0) {
  $decl r2 $call reach_round (os, r)
  $decl ret $if ($call eq_int ($call IR.ints.length (r2, 0), n)) r2
                ($call reach_fix (os, r2, $call IR.ints.length (r2, 0)))
}.ret

$decl readers $func ($decl os ofos.node, $decl acc IR.ints.node) $match os (
  $case {$prop tag "cons"}
    $call readers ($call ofos.val (os.tail), $if os.head.reads ($call IR.ints.cons (os.head.idx,
        acc)) acc),
  $case os acc
)

// One function's report, apart from the walk so that stays a tail call (§7.7): a frame per
// function holding a function record overflowed the stack.
$decl order_one $func ($decl st proto_vst, $decl cx proto_vcx, $decl o proto_ofo,
    $decl r IR.ints.node) {
  $decl f $call fn_at (cx, o.idx)
  $decl c  $if ($and f.thunk $call not ($call lt (o.idx,
      cx.fnbase))) ($call first_in (o.calls, r)) -1
  $decl fx $call vcx (cx.ntypes, cx.nfuncs, 0, 0, o.idx, f.name, cx.funcs, cx.fnbase, bfalse,
               cx.ftab)
  $decl ret $if ($call lt (c, 0)) 0
      ($call err (st, fx, -1, $call concat ("a lifted thunk calls '",
          $call concat (($call fn_at (cx, c)).name,
          "', which reads a static of the entry file, directly or through further calls; §4.10 initialises the lifted region first, so it runs before that static is assigned"))))
}.ret
$decl order_report $func ($decl st proto_vst, $decl cx proto_vcx, $decl os ofos.node,
    $decl r IR.ints.node) $match os (
  $case {$prop tag "cons"}
    $do ($call order_one (st, cx, os.head, r))
        ($call order_report (st, cx, $call ofos.val (os.tail), r)),
  $case os 0
)

$decl vorder $func ($decl st proto_vst, $decl cx proto_vcx, $decl fs IR.fns.node) {
  $decl os $call summarise (cx, fs, 0, ofos.nil)
  $decl r0 $call readers (os, IR.ints.nil)
  $decl ret $if ($call IR.ints.is_nil (r0)) 0
      ($call order_report (st, cx, os, $call reach_fix (os, r0, $call IR.ints.length (r0, 0))))
}.ret

$decl verify $func ($decl p IR.proto_program) {
  $decl st $call vstate ()
  $decl fs $call IR.fns.val (p.funcs)
  $decl nf $call IR.fns.length (fs, 0)
  $decl cx $call vcx ($call T.tys.length ($call T.tys.val (p.types), 0),
               nf, 0, 0, -1, "program", fs, p.fnbase, bfalse, $call ftab_of (fs, nf))
  // A program with no functions has no entry — which is what `check` returns
  // when it could not build one, and not something to report twice.
  $decl a $if ($call eq_int (cx.nfuncs, 0)) 0
              ($call need (st, cx, -1, p.entry, cx.nfuncs, "entry"))
  $decl b   $call vgroups (st, cx, $call IR.groups.val (p.groups))
  $decl c   $call vfns (st, cx, fs, 0)
  $decl o   $call vorder (st, cx, fs)
  $decl e   $call veffects (st, cx, $call IR.effects.val (p.effs))
  $decl d   $call vids (st, cx)
  $decl ret $call Pa.diags.reverse (st.errs, Pa.diags.nil)
}.ret
