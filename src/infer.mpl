// Stage 1's inference traversal — BOOTSTRAP.md stage 1, step 3 (part two).
//
// Computes a type for every expression, on top of the relations in types.mpl.
//
// **There are no unification variables here, and that is not a shortcut.**
// §3.4 says each parameter's default *fixes* its type, so no parameter is ever
// unannotated; §4.9 types a template body only after substitution, so a generic
// name is concrete by the time it is typed; and BOOTSTRAP.md §1.1 drops
// `$call`-time inference of `T`. The only variables the subset needs are
// §5.5's recursion placeholders — `R` — which are introduced by `$decl`,
// `$prop` and `$fwd` and discharged by `close_rec`. Inference is therefore a
// bottom-up computation plus subtype *checks*, which is complete for the
// subset and much smaller than a general constraint solver.
//
// A reported error yields `⊥`. Since `⊥` is a subtype of everything (§3.6),
// one mistake does not cascade into a second.
//
// Not yet done, and known: exhaustiveness and reachability checking (§4.7,
// §5.6), `$template`/`$specialize`, `$import`, and the mutual-recursion half of
// §5.5 — a `$fwd` slot keeps its recursion variable rather than sharing one
// system of equations with its siblings.

$decl T  $import "types"
$decl Pa $import "parser"
$decl Y  $import "tyio"
$decl P  $import "prelude"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file
$decl list_dir   $primitives.list_dir
$decl array      $primitives.array
$decl box_ptr    $primitives.box_ptr
$decl raw_free   $primitives.raw_free

$decl not P.not

// Reading a value out of storage needs a value-expecting position (§5.4), so
// each cell type gets an identity function. See BOOTSTRAP.md §7.
$decl tval $func ($decl x T.proto_ty) x
$decl ival P.ival

// ---------------------------------------------------------------- environment

$decl binding $func ($decl n "", $decl t T.proto_ty) { $decl name n  $decl ty t }
$decl proto_binding $call binding ("", T.t_bot)
// From the scratch arena (`P.slist`, RECLAIM.md step 3): every typing marks it on entry and
// releases it on exit (`infer_file_*`), so an environment must not outlive the typing that made
// it. `root_env` is made before any mark and is every typing's.
$decl env     $specialize P.slist proto_binding

$decl eval_env $func ($decl x env.node) x

$decl var_id $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "var"} t.id,
  $case t -1
)

// `T.tval` for the same reason as `group_items`: a function result is a place
// where a reference stays a reference (§5.4), and `result` is storage now, so
// without it this arm and the next would give the function a union type.
$decl result_of $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "func"} ($call T.tval (t.result)),
  $case t t
)

$decl found $func ($decl o P.boolean, $decl t T.proto_ty) { $decl ok o  $decl ty t }

// An environment is a list searched from its head, and a file's top level makes it thousands
// of entries long: a body naming a root intrinsic walked all of them. So after a file's items
// (`ix_after`) the environment takes an index entry, `$ix` (no identifier starts with `$`),
// whose trie in `ixtab` answers for everything below it: each name's first binding a walk
// meets, and where it sits counted from the far end (`pos`, `env.length` of the list from it,
// as `alloc_at` and `root_named` count). A walk that does not know the entry steps past it
// like any binding and still answers right, so only the hot ones ask it (`lookup`,
// `def_named`, `dfr_named`, `root_named`). The list below an entry never changes, except that
// `env_take` rebuilds entries in place, so the entries it copies it renames (`ix_dead`).
$decl ixent $func ($decl n "", $decl p 0, $decl t T.proto_ty) {
  $decl name n  $decl pos p  $decl ty t
}
$decl proto_ixent $call ixent ("", -1, T.t_bot)
$decl ixents $specialize P.list proto_ixent
// A node carries the generation that made it (`g`): `ix_make`'s fill writes the nodes its own
// generation made in place, and copies the path to anything older, which an earlier index
// entry still reads. A generation below 0 is no one's, so `ix_put`'s trie always copies.
// A leaf's `n` is how many cells at the head of its list its generation consed; the rest
// are the older leaf's it was copied from (`ix_release`).
$decl ixtrie $union (
  { $prop tag "leaf"   $decl g 0  $decl items $mut $alloc ixents.node  $decl n 0 },
  { $prop tag "branch" $decl g 0  $decl lo $mut $alloc ixtrie  $decl hi $mut $alloc ixtrie }
)
$decl ix_leaf   $func ($decl xs ixents.node, $decl gn -1, $decl k 0) {
  $prop tag "leaf" $decl g gn  $decl items $mut $alloc xs  $decl n k
}
$decl ix_branch $func ($decl l ixtrie, $decl h ixtrie, $decl gn -1) {
  $prop tag "branch" $decl g gn  $decl lo $mut $alloc l  $decl hi $mut $alloc h
}
$decl ix_val   $func ($decl x ixtrie) x
$decl ix_items $func ($decl tr ixtrie)
    $match tr ($case {$prop tag "leaf"} ($call ixents.val (tr.items)), $case tr ixents.nil)
$decl ix_nil $call ix_leaf (ixents.nil, -1)
$decl ix_kid $func ($decl tr ixtrie, $decl hi P.boolean) $match tr (
  $case {$prop tag "branch"} ($call ix_val ($if hi tr.hi tr.lo)),
  $case tr ix_nil
)
$decl ix_key $func ($decl n "") $call mod ($call T.key_hash (n), 1021)
// Newest first in a leaf, so an entry added later answers for its name. `gn` is the
// generation adding: a node it made is written in place (`ix_own`).
$decl ix_own $func ($decl tr ixtrie, $decl gn 0) $and $call lt (-1, gn) $call eq_int (tr.g, gn)
$fwd ix_in
$fwd ix_copy
$decl ix_add $func ($decl tr ixtrie, $decl k 0, $decl d 0, $decl e proto_ixent, $decl gn -1)
  $if ($call ix_own (tr, gn)) ($call ix_in (tr, k, d, e, gn)) ($call ix_copy (tr, k, d, e, gn))
$decl ix_copy $func ($decl tr ixtrie, $decl k 0, $decl d 0, $decl e proto_ixent, $decl gn -1)
  $if ($call not ($call lt (d, 10)))
      ($call ix_leaf ($call ixents.cons (e, $call ix_items (tr)), gn, 1)) {
    $decl lo  $call ix_kid (tr, false)
    $decl hi  $call ix_kid (tr, true)
    $decl ret $if ($call eq_int ($call mod (k, 2), 0))
        ($call ix_branch ($call ix_add (lo, $call div (k, 2), $call add (d, 1), e, gn), hi, gn))
        ($call ix_branch (lo, $call ix_add (hi, $call div (k, 2), $call add (d, 1), e, gn), gn))
  }.ret
$decl ix_in $func ($decl tr ixtrie, $decl k 0, $decl d 0, $decl e proto_ixent, $decl gn -1)
    $match tr (
  $case {$prop tag "leaf"} {
    $decl w   $set tr.items ($call ixents.cons (e, $call ixents.val (tr.items)))
    $decl ret { $prop tag "leaf" $decl g tr.g  $decl items tr.items  $decl n $call add (tr.n, 1) }
  }.ret,
  $case {$prop tag "branch"} {
    $decl nk  $call div (k, 2)
    $decl nd  $call add (d, 1)
    $decl w   $if ($call eq_int ($call mod (k, 2), 0))
                  ($set tr.lo ($call ix_add ($call ix_val (tr.lo), nk, nd, e, gn)))
                  ($set tr.hi ($call ix_add ($call ix_val (tr.hi), nk, nd, e, gn)))
    $decl ret $call ix_val (tr)
  }.ret
)
$decl ix_scan $func ($decl xs ixents.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs.head ($call ix_scan ($call ixents.val (xs.tail), n)),
  $case xs proto_ixent
)
$decl ix_go $func ($decl tr ixtrie, $decl k 0, $decl n "") $match tr (
  $case {$prop tag "branch"}
    $if ($call eq_int ($call mod (k, 2), 0))
        ($call ix_go ($call ix_val (tr.lo), $call div (k, 2), n))
        ($call ix_go ($call ix_val (tr.hi), $call div (k, 2), n)),
  $case tr ($call ix_scan ($call ix_items (tr), n))
)
$decl ix_find $func ($decl tr ixtrie, $decl n "") $call ix_go (tr, $call ix_key (n), n)
$decl ix_put  $func ($decl tr ixtrie, $decl n "", $decl p 0, $decl t T.proto_ty, $decl gn -1)
  $call ix_add (tr, $call ix_key (n), 0, $call ixent (n, p, t), gn)
// A set of names is the same trie (`prop_cap_name`'s skipped names).
// A set is written in place (RECLAIM.md): its nodes are a generation of its own, drawn from a
// range no index record's id reaches (`set_next`), so only its first insert copies (from
// `ix_nil`), and `set_free` gives it back when its walk is done. Path copies at generation -1
// made every insert copy ten nodes and kept them all, ~45 MB of a self-emit's garbage. Its
// nodes are never an index record's, nor the global `ixtrie` leaf a context starts from.
$decl set_base 1000000000
$decl set_next $mut $alloc set_base
$decl set_gen $func ($decl tr ixtrie) $if ($call lt (tr.g, set_base)) {
    $decl i   $call ival (set_next)
    $decl w   $set set_next ($call add (i, 1))
  }.i tr.g
$decl set_put $func ($decl tr ixtrie, $decl n "", $decl p 0)
  $call ix_put (tr, n, p, T.t_unit, $call set_gen (tr))
$decl ix_set $func ($decl xs Pa.pstrs.node, $decl tr ixtrie) $match xs (
  $case {$prop tag "cons"}
    $call ix_set ($call Pa.pstrs.val (xs.tail), $call set_put (tr, xs.head, 1)),
  $case xs tr
)
$decl ix_has $func ($decl tr ixtrie, $decl n "") $call lt (-1, ($call ix_find (tr, n)).pos)

// The index entries' tries, by the id the entry's type carries: `ixrec`s in a trie keyed by
// the id, never removed, since an entry may sit in any environment still held.
$decl ixrec $func ($decl i 0, $decl p 0, $decl t ixtrie) {
  $decl id i  $decl pos p  $decl tr $alloc t
}
$decl proto_ixrec $call ixrec (-1, 0, ix_nil)
$decl ixrecs $specialize P.list proto_ixrec
$decl ixtab_t $union (
  { $prop tag "leaf"   $decl items $alloc ixrecs.node },
  { $prop tag "branch" $decl lo $alloc ixtab_t  $decl hi $alloc ixtab_t }
)
$decl xt_leaf   $func ($decl xs ixrecs.node) { $prop tag "leaf" $decl items $alloc xs }
$decl xt_branch $func ($decl l ixtab_t, $decl h ixtab_t) {
  $prop tag "branch" $decl lo $alloc l  $decl hi $alloc h
}
$decl xt_val   $func ($decl x ixtab_t) x
$decl xt_items $func ($decl tr ixtab_t)
    $match tr ($case {$prop tag "leaf"} ($call ixrecs.val (tr.items)), $case tr ixrecs.nil)
$decl xt_nil $call xt_leaf (ixrecs.nil)
$decl xt_kid $func ($decl tr ixtab_t, $decl hi P.boolean) $match tr (
  $case {$prop tag "branch"} ($call xt_val ($if hi tr.hi tr.lo)),
  $case tr xt_nil
)
$decl xt_add $func ($decl tr ixtab_t, $decl k 0, $decl d 0, $decl r proto_ixrec)
  $if ($call not ($call lt (d, 10))) ($call xt_leaf ($call ixrecs.cons (r, $call xt_items (tr)))) {
    $decl lo  $call xt_kid (tr, false)
    $decl hi  $call xt_kid (tr, true)
    $decl ret $if ($call eq_int ($call mod (k, 2), 0))
        ($call xt_branch ($call xt_add (lo, $call div (k, 2), $call add (d, 1), r), hi))
        ($call xt_branch (lo, $call xt_add (hi, $call div (k, 2), $call add (d, 1), r)))
  }.ret
$decl xt_scan $func ($decl xs ixrecs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i)) xs.head ($call xt_scan ($call ixrecs.val (xs.tail), i)),
  $case xs proto_ixrec
)
$decl xt_go $func ($decl tr ixtab_t, $decl k 0, $decl i 0) $match tr (
  $case {$prop tag "branch"}
    $if ($call eq_int ($call mod (k, 2), 0))
        ($call xt_go ($call xt_val (tr.lo), $call div (k, 2), i))
        ($call xt_go ($call xt_val (tr.hi), $call div (k, 2), i)),
  $case tr ($call xt_scan ($call xt_items (tr), i))
)
$decl ixtab  $mut $alloc ixtab_t
$decl ixnext $mut $alloc 0
$decl ix_mark "$ix"
$decl ix_dead "$ix-"
$decl ix_cv $func ($decl c T.proto_cv) $match c ($case {$prop tag "copaque"} c.id, $case c -1)
$decl ix_idof $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "block"} ($call ix_cv (($call T.find_prop (t.props, "id")).value)),
  $case t -1
)
$decl ix_rec $func ($decl t T.proto_ty) {
  $decl i   $call ix_idof ($call T.tval (t))
  $decl ret $call xt_go ($call xt_val (ixtab), $call mod (i, 1021), i)
}.ret
$decl ix_tr $func ($decl t T.proto_ty) $call ix_val (($call ix_rec (t)).tr)
$decl ix_found $func ($decl x proto_ixent) $call found ($call lt (-1, x.pos), x.ty)

$decl lookup $func ($decl e env.node, $decl n "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, n)) ($call found (true, e.head.ty))
        ($if ($call eq_str (e.head.name, ix_mark))
             ($call ix_found ($call ix_find ($call ix_tr (e.head.ty), n)))
             ($call lookup (e.tail, n))),
  $case e ($call found (false, T.t_bot))
)

// Innermost wins, so a binding is prepended.
$decl bind $func ($decl e env.node, $decl n "", $decl t T.proto_ty)
  $call env.cons ($call binding (n, t), e)

// An index entry over `e`: the entries from its head down to the first index entry, oldest
// first (`acc`), added to that entry's trie at the positions above its own. Made only when
// there are more than 32 of them (`ix_due`), so a short environment is never indexed.
$decl ix_fill $func ($decl tr ixtrie, $decl xs env.node, $decl p 0, $decl gn 0) $match xs (
  $case {$prop tag "cons"}
    $call ix_fill ($call ix_put (tr, xs.head.name, p, xs.head.ty, gn), xs.tail, $call add (p, 1),
                   gn),
  $case xs tr
)
$decl ix_make $func ($decl e env.node, $decl acc env.node, $decl r proto_ixrec) {
  $decl i   $call ival (ixnext)
  $decl tr  $call ix_fill ($call ix_val (r.tr), acc, $call add (r.pos, 1), i)
  $decl top $call add ($call add (r.pos, $call env.length (acc, 0)), 1)
  // `ix_seg`'s copy, read now: the trie holds the names and types, never a cell.
  $decl fr  $call env.free (acc)
  $decl put $set ixtab ($call xt_add ($call xt_val (ixtab), $call mod (i, 1021), 0,
                $call ixrec (i, top, tr)))
  $decl nx  $set ixnext ($call add (i, 1))
  $decl ret $call bind (e, ix_mark, $call T.t_block (T.fields.nil,
                $call T.props.cons ($call T.prop_entry ("id", $call T.cv_opaque (i)), T.props.nil)))
}.ret
$decl ix_seg $func ($decl e env.node, $decl whole env.node, $decl acc env.node) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, ix_mark)) ($call ix_make (whole, acc, $call ix_rec (e.head.ty)))
        ($call ix_seg (e.tail, whole, $call env.cons (e.head, acc))),
  $case e ($call ix_make (whole, acc, proto_ixrec))
)
$decl ix_due $func ($decl e env.node, $decl k 0) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, ix_mark)) false
        ($if ($call lt (k, 1)) true ($call ix_due (e.tail, $call sub (k, 1)))),
  $case e false
)
$decl ix_after $func ($decl e env.node) $if ($call ix_due (e, 32)) ($call ix_seg (e, e, env.nil)) e

// What a typing's index entries made, given back when it ends (RECLAIM.md step 2): every
// record from `base` on, which only that typing's environments named. A record owns the
// nodes of its own generation and every box they hold, and a leaf of its own the first `n`
// cells of its list; anything older is an earlier record's, kept. Ids only grow, so a
// bucket's records from `base` on are its list's head. `root_env`'s, made before any typing,
// stay: every later typing starts from it.
$fwd ix_drop_at
$decl ix_drop_cells $func ($decl xs ixents.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (0, k)) ($call ix_drop_at ($call ixents.val (xs.tail), $call box_ptr (xs.tail),
        $call sub (k, 1))) (),
  $case xs ()
)
$decl ix_drop_at $func ($decl xs ixents.node, $decl a 0, $decl k 0)
  $do ($call raw_free (a)) ($call ix_drop_cells (xs, k))
$fwd ix_drop
$decl ix_drop $func ($decl tr ixtrie, $decl gn 0) $if ($call not ($call eq_int (tr.g, gn))) ()
  ($match tr (
    $case {$prop tag "leaf"}
      $do ($call ix_drop_cells ($call ixents.val (tr.items), tr.n))
          ($call raw_free ($call box_ptr (tr.items))),
    $case {$prop tag "branch"}
      $do ($do ($call ix_drop ($call ix_val (tr.lo), gn)) ($call raw_free ($call box_ptr (tr.lo))))
          ($do ($call ix_drop ($call ix_val (tr.hi), gn)) ($call raw_free ($call box_ptr (tr.hi))))
  ))
$fwd xt_drop
$decl xt_drop_at $func ($decl xs ixrecs.node, $decl a 0, $decl base 0)
  $do ($call raw_free (a)) ($call xt_drop (xs, base))
$decl xt_drop $func ($decl xs ixrecs.node, $decl base 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head.id, base)) xs
        ($do ($do ($call ix_drop ($call ix_val (xs.head.tr), xs.head.id))
                  ($call raw_free ($call box_ptr (xs.head.tr))))
             ($call xt_drop_at ($call ixrecs.val (xs.tail), $call box_ptr (xs.tail), base))),
  $case xs xs
)
$fwd xt_prune
$decl xt_prune $func ($decl tr ixtab_t, $decl base 0) $match tr (
  $case {$prop tag "branch"}
    $call xt_branch ($call xt_prune ($call xt_val (tr.lo), base),
                     $call xt_prune ($call xt_val (tr.hi), base)),
  $case tr ($call xt_leaf ($call xt_drop ($call xt_items (tr), base)))
)
$decl ix_release $func ($decl base 0)
  $if ($call lt (base, $call ival (ixnext)))
      ($do ($set ixtab ($call xt_prune ($call xt_val (ixtab), base))) ()) ()
// A set's nodes given back (`set_put`); an empty one owns none.
$decl set_free $func ($decl tr ixtrie)
  $if ($call lt (tr.g, set_base)) () ($call ix_drop (tr, tr.g))

// §3.4: a short call takes its omitted defaults from the callee's definition, so it needs
// a callee that names one (`names_def`). A binding that does — a `$func` literal's name,
// a prop, a `$fwd`, an `$import`, an alias of one of these — is followed by a hidden
// `$k:<name>` entry (no identifier starts with `$`), and the first of the two a walk meets
// answers: a parameter or any other value binding the same name later hides the mark,
// as it hides the name. `binding` stays `T.field`'s shape (see `prims_from`).
$decl def_mark $func ($decl nm "") $call concat ("$k:", nm)
$decl bind_def $func ($decl e env.node, $decl n "", $decl t T.proto_ty)
  $call bind ($call bind (e, n, t), $call def_mark (n), T.t_unit)
$decl bind_if $func ($decl e env.node, $decl n "", $decl t T.proto_ty, $decl d P.boolean)
  $if d ($call bind_def (e, n, t)) ($call bind (e, n, t))
// Whether `k` is met before `n` below an index entry.
$decl ix_before $func ($decl tr ixtrie, $decl k "", $decl n "")
  $call lt (($call ix_find (tr, n)).pos, ($call ix_find (tr, k)).pos)
$decl def_named $func ($decl e env.node, $decl n "", $decl k "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, k)) true
        ($if ($call eq_str (e.head.name, n)) false
             ($if ($call eq_str (e.head.name, ix_mark))
                  ($call ix_before ($call ix_tr (e.head.ty), k, n))
                  ($call def_named (e.tail, n, k)))),
  $case e false
)
// A file's own top-level binding is a global (§7.3): reading one from a `$func` is no capture.
// Marked the same way, `$g:<name>` after the name, so the answer follows scope where
// `topnames` was only a set of names — one module's top-level `helper` made every `helper` global,
// a function's local included, and a `$prop`'s `$func` reading that local was accepted here and
// refused by lowering (`prop_cap_name`). Bound only while `atfile`: what lowering lifts.
$decl glob_mark $func ($decl nm "") $call concat ("$g:", nm)
$decl bind_glob $func ($decl e env.node, $decl n "", $decl g P.boolean)
  $if g ($call bind (e, $call glob_mark (n), T.t_unit)) e
$decl is_glob $func ($decl e env.node, $decl n "") $call def_named (e, n, $call glob_mark (n))
// `is_glob` and then `lookup` in one walk: the name's binding, unless the global mark is met
// first (`caps_frame` asks this of every free name of a `$func` literal).
$decl lookup_local_go $func ($decl e env.node, $decl n "", $decl k "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, k)) ($call found (false, T.t_bot))
        ($if ($call eq_str (e.head.name, n)) ($call found (true, e.head.ty))
             ($if ($call eq_str (e.head.name, ix_mark)) {
                  $decl tr   $call ix_tr (e.head.ty)
                  $decl ret2 $if ($call ix_before (tr, k, n)) ($call found (false, T.t_bot))
                                 ($call ix_found ($call ix_find (tr, n)))
                }.ret2
                  ($call lookup_local_go (e.tail, n, k)))),
  $case e ($call found (false, T.t_bot))
)
$decl lookup_local $func ($decl e env.node, $decl n "")
  $call lookup_local_go (e, n, $call glob_mark (n))
// A block's `$prop` is compile-time (§4.10), never a frame's slot: lowering lifts its value,
// so a constructor's deferral may read one after the frame is gone (`dfr_names`). Marked the
// same way, `$cp:<name>` after the name, so a frame binding shadowing it hides the mark.
$decl prop_mark $func ($decl nm "") $call concat ("$cp:", nm)
$decl is_prop $func ($decl e env.node, $decl n "") $call def_named (e, n, $call prop_mark (n))
$decl bind_prop $func ($decl e env.node, $decl n "") $call bind (e, $call prop_mark (n), T.t_unit)
// A `$func` prop's identity beside its name, for `short_ok` (`dfr_ent`): -1 when the first of
// the two a walk meets is the name.
$decl dfr_mark $func ($decl nm "") $call concat ("$d:", nm)
$decl bind_idm $func ($decl e env.node, $decl k "", $decl f P.boolean, $decl i 0)
  $if f
      ($call bind (e, k, $call T.t_block (T.fields.nil,
          $call T.props.cons ($call T.prop_entry ("id", $call T.cv_opaque (i)), T.props.nil))))
      e
$decl bind_dfr $func ($decl e env.node, $decl n "", $decl f P.boolean, $decl i 0)
  $call bind_idm (e, $call dfr_mark (n), f, i)
$decl opaque_id $func ($decl c T.proto_cv) $match c (
  $case {$prop tag "copaque"} c.id,
  $case c -1
)
$decl mark_id $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "block"} ($call opaque_id (($call T.find_prop (t.props, "id")).value)),
  $case t -1
)
$decl dfr_ix $func ($decl tr ixtrie, $decl n "", $decl k "")
  $if ($call ix_before (tr, k, n)) ($call mark_id ($call T.tval (($call ix_find (tr, k)).ty))) -1
$decl dfr_named $func ($decl e env.node, $decl n "", $decl k "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, k)) ($call mark_id ($call T.tval (e.head.ty)))
        ($if ($call eq_str (e.head.name, n)) -1
             ($if ($call eq_str (e.head.name, ix_mark))
                  ($call dfr_ix ($call ix_tr (e.head.ty), n, k))
                  ($call dfr_named (e.tail, n, k)))),
  $case e -1
)
// DEFER.md step 4: which `allocator` binding storage came from, so `$free` and a call to a
// function freeing its argument can insist on the right one, as lowering does with slots
// (`alloc_ident`). A binding is named by where it sits, counted from the environment's far
// end — distinct for any two a walk can meet, since one function's environments all extend
// the one it was entered with — and the root's (`T.ffi_alloc`) is -1. -2 is unknown.
$decl alloc_at $func ($decl e env.node) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, "allocator"))
        ($if ($call T.same ($call T.tval (e.head.ty), T.ffi_alloc)) -1 ($call env.length (e, 0)))
        ($call alloc_at (e.tail)),
  $case e -1
)
// A local's provenance rides on a hidden `$a:<name>` entry after it, with the depth of the
// `$func` body that bound it: read from another body it is a capture, which lowering has
// no provenance for. The first of the name and the mark a walk meets answers.
$decl prov_mark $func ($decl nm "") $call concat ("$a:", nm)
$decl bind_prov $func ($decl e env.node, $decl n "", $decl pv 0, $decl d 0)
  $if ($call eq_int (pv, -2)) e
      ($call bind (e, $call prov_mark (n), $call T.t_block (T.fields.nil,
          $call T.props.cons ($call T.prop_entry ("id", $call T.cv_opaque (pv)),
              $call T.props.cons ($call T.prop_entry ("fd", $call T.cv_opaque (d)),
                  T.props.nil)))))
$decl mark_fd $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "block"} ($call opaque_id (($call T.find_prop (t.props, "fd")).value)),
  $case t -1
)
$decl prov_named $func ($decl e env.node, $decl n "", $decl d 0) $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, $call prov_mark (n)))
        ($if ($call eq_int ($call mark_fd ($call T.tval (e.head.ty)), d))
             ($call mark_id ($call T.tval (e.head.ty))) -2)
        ($if ($call eq_str (e.head.name, n)) -2 ($call prov_named (e.tail, n, d))),
  $case e -2
)
$decl alloc_ref $func ($decl t0 T.proto_ty) {
  $decl t   $call T.tval (t0)
  $decl ret $match t ($case {$prop tag "ref"} ($call T.is_alloc (t.kind)), $case t false)
}.ret

// ------------------------------------------------------------------ templates
//
// §4.9: "`body` is **not** type-checked at declaration." A template's type is
// therefore only an identity; what makes specialization possible is kept here —
// the generic names, the body, and the environment the template was written in.

$decl strs $specialize P.list ""

$decl join_strs $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} ($call join_strs (xs.tail, $call strs.cons (xs.head, acc))),
  $case xs acc
)


// `file` is the file the template was *written* in. §10.7 checks a template
// body only at specialization, which routinely happens in another file after an
// `$import`, and a node carries a line and column but not a file — so without
// this a diagnostic from a library template is reported against whichever file
// happened to use it. Stage 0 carries the same field on a `$func` for the same
// reason (see `Func.file` in stage0/lib/interp/value.zig).
// `ctg` is §4.9's compile-time generics: the ones whose value reaches a prop, each
// with the prop it reaches. Computed at the declaration (`ctg_fix`).
// `bounds` is each generic's bound in order, unit when it has none (§4.9).
// `bfile` is where the base of an `$override` of a template was written (§4.12a): its
// items sit `Pa.ov_shift` lines down in `body`, and a diagnostic there names that file.
// `gnode` is the generics operand as written, and `gfile` the file it is written in, which
// the index marks each generic's binder from (`bind_gens`).
$decl tmpl_rec_c $func ($decl i 0, $decl gs strs.node, $decl bd Pa.proto_node, $decl en env.node,
                        $decl fl "", $decl cg Pa.ctgs.node, $decl bs Pa.nodes.node, $decl bf "",
                        $decl gn Pa.proto_node, $decl gf "")
  { $decl id i  $decl generics gs  $decl body bd  $decl env en  $decl file fl  $decl ctg cg
    $decl bounds bs  $decl bfile bf  $decl gnode gn  $decl gfile gf }
$decl tmpl_rec $func ($decl i 0, $decl gs strs.node, $decl bd Pa.proto_node, $decl en env.node,
                      $decl fl "")
  $call tmpl_rec_c (i, gs, bd, en, fl, Pa.ctgs.nil)

$decl proto_tmpl $call tmpl_rec (0, strs.nil, Pa.proto_node, env.nil, "")
$decl tmpl_list  $specialize P.slist proto_tmpl

// §4.9: "Typing is memoized per **argument type**."
// `rch`: whether typing the body reached an in-progress entry (`cx.sreach`), so that its
// answer may depend on a placeholder. An in-progress entry says `false`: it is superseded by
// the finished one, and a retry dropping that must not leave it showing (`memo_retry`).
$decl memo_ent   $func ($decl k "", $decl t T.proto_ty, $decl r P.boolean) {
  $decl key k  $decl ty t  $decl rch r
}
$decl proto_memo $call memo_ent ("", T.t_bot)
$decl memo_list  $specialize P.slist proto_memo

// The keys typing a specialisation's body handed lowering (`ualloc`), by its memo key. A
// memo hit hands them on again while the interface cache is on (`skey_hit`), so what a
// module records (`load_go`) holds every key its typing reached, whichever module typed the
// body first — a stored module's keys must not depend on what was memoised before it.
$decl skey_ent  $func ($decl k "", $decl ks strs.node) { $decl key k  $decl keys $alloc ks }
$decl skey_list $specialize P.slist ($call skey_ent ("", strs.nil))
$decl skey_find $func ($decl xs skey_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) ($call strs.val (xs.head.keys))
        ($call skey_find (xs.tail, k)),
  $case xs strs.nil
)
// `xs` in front of `ys`.
$decl keys_cat $func ($decl xs strs.node, $decl ys strs.node)
  $call strs.reverse ($call strs.reverse (xs, strs.nil), ys)

// TRAITS.md, design point 7, through §4.9: a `$traitsof` of a specialisation still being
// typed (`$traitsof ($specialize seq T)` inside `seq`) is answered by the trait placeholder
// `rt`, recorded against the memo's placeholder `ph`; `specialize_at` closes it.
$decl st_pair  $func ($decl p 0, $decl r 0) { $decl ph p  $decl rt r }
$decl st_pairs $specialize P.slist ($call st_pair (0, 0))

// §4.14: "**Loaded once.** All imports of the same resolved file yield the same
// block", and "**Cycles are an error.**" `state` is "loading" while a module is
// being typed, which is what turns a cycle into a diagnostic instead of a hang.
// `ifh` is the hash of this module's **serialised interface**, which is what an
// importer's cache key is built from. Keying on an import's *source* instead was the
// defect that made the cache worthless for a real build: `compiler.mpl` imports
// everything, so a comment added to `emit.mpl` changed `emit`'s source hash, hence
// `compiler`'s key, hence a miss on the most expensive module in the program — and
// editing one leaf cost as much as compiling from scratch (24.06s against 24.53s).
// An interface hash does not move for a comment, so the importer hits.
$decl mod_ent_h $func ($decl k "", $decl st "", $decl t T.proto_ty, $decl h 0)
  { $decl key k  $decl state st  $decl ty t  $decl ifh h }
$decl mod_ent $func ($decl k "", $decl st "", $decl t T.proto_ty)
  $call mod_ent_h (k, st, t, 0)
$decl proto_mod $call mod_ent ("", "", T.t_bot)
$decl mod_list  $specialize P.slist proto_mod

// §4.11 + §5.5: a `$fwd` name and the placeholder standing for its result. A completing
// `$decl` adds a second entry, `done`, holding its type for the field the `$fwd` reserved
// (`fwd_done`), so completing it rebuilds no field list.
$decl fwd_ent_d $func ($decl n "", $decl i 0, $decl d P.boolean, $decl t T.proto_ty)
  { $decl name n  $decl id i  $decl done d  $decl ty t }
$decl fwd_ent   $func ($decl n "", $decl i 0) $call fwd_ent_d (n, i, false, T.t_bot)
$decl proto_fwd $call fwd_ent ("", 0)
$decl fwd_list  $specialize P.slist proto_fwd

// §4.16 rule 2 asks "which `$func` literal did this value come from", so what a
// `$decl` of a literal records is the **literal**, not a verdict about it. The
// capture analysis is two AST walks and is wanted only for an argument that
// actually crosses into C, which in a program with no `$extern` is none.
$decl fnlit_ent   $func ($decl n "", $decl l Pa.proto_node, $decl en env.node, $decl i 0)
  { $decl name n  $decl lit l  $decl env en  $decl id i }
$decl proto_fnlit $call fnlit_ent ("", Pa.proto_node)
$decl fnlit_list  $specialize P.slist proto_fnlit

$decl find_fnlit $func ($decl xs fnlit_list.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, nm)) xs.head
        ($call find_fnlit ($call fnlit_list.val (xs.tail), nm)),
  $case xs ($call fnlit_ent ("", Pa.proto_node))
)
// The literal a name in scope was bound to: its `$c:<name>` mark carries the entry's `id`
// (`bind_cf`), and the first of the name and the mark a walk meets answers, so a parameter or
// a later `$decl` spelled the same hides it. By name alone, a local `cb` answered with
// whichever literal was last bound to any `cb`.
$decl cf_mark $func ($decl nm "") $call concat ("$c:", nm)
$decl bind_cf $func ($decl e env.node, $decl n "", $decl f P.boolean, $decl i 0)
  $call bind_idm (e, $call cf_mark (n), f, i)
$decl cf_named $func ($decl e env.node, $decl n "") $call dfr_named (e, n, $call cf_mark (n))
$decl next_fnlit $func ($decl xs fnlit_list.node) $match xs (
  $case {$prop tag "cons"} ($call add (xs.head.id, 1)),
  $case xs 0
)
$decl find_fnlit_id $func ($decl xs fnlit_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i)) xs.head
        ($call find_fnlit_id ($call fnlit_list.val (xs.tail), i)),
  $case xs ($call fnlit_ent ("", Pa.proto_node))
)

// §3.4 meets lowering's `build_wrap`: a short call to a `$func` prop evaluates the omitted
// defaults in a wrapper, a function of its own, so a default that reads a binding of the
// frame the prop is written in — a local named for its type (§5.7) — has nothing to read
// there. `need` is how many arguments such a call must pass, one past the last parameter
// whose default reads one, and `name` what it reads. Kept by the prop's identity
// (`const_of`), which a projection finds in its target's type; a bare name finds it through
// a hidden `$d:<name>` entry whose type carries the identity (`bind_dfr`).
$decl dfr_ent   $func ($decl i 0, $decl k 0, $decl n "") { $decl id i  $decl need k  $decl name n }
$decl proto_dfr $call dfr_ent (0, 0, "")
$decl dfr_list  $specialize P.slist proto_dfr
// A prototype member's refused read (`gprotos`): the prop's identity and the diagnostic.
$decl gp_ent   $func ($decl i 0, $decl dg Pa.proto_diag) { $decl id i  $decl d dg }
$decl proto_gp $call gp_ent (-1, Pa.proto_diag)
$decl gp_list  $specialize P.slist proto_gp
$decl find_gp $func ($decl xs gp_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i)) xs.head ($call find_gp ($call gp_list.val (xs.tail), i)),
  $case xs proto_gp
)

$decl find_dfr $func ($decl xs dfr_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i)) xs.head ($call find_dfr ($call dfr_list.val (xs.tail), i)),
  $case xs proto_dfr
)

$decl find_fwd $func ($decl xs fwd_list.node, $decl nm "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.name, nm)) xs.head ($call find_fwd (xs.tail, nm)),
  $case xs ($call fwd_ent ("", -1))
)
// The completing `$decl`'s entry for `nm`, if there is one (`done`).
$decl fwd_done $func ($decl xs fwd_list.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and xs.head.done $call eq_str (xs.head.name, nm)) xs.head ($call fwd_done (xs.tail, nm)),
  $case xs ($call fwd_ent ("", -1))
)

// §5.5: "The resulting constraint (e.g. `R <: Int`) is checked after the knot
// is tied; failure is reported at the recursive call." A check against a type
// that still mentions an unresolved placeholder is parked here and re-run once
// the system is solved. `line`/`col` come first so this carries a span (§5.1).
$decl def_ent $func ($decl l 0, $decl c 0, $decl m "", $decl a T.proto_ty, $decl b T.proto_ty)
  { $decl line l  $decl col c  $decl msg m  $decl sub a  $decl sup b }
$decl proto_def $call def_ent (0, 0, "", T.t_bot, T.t_bot)
$decl def_list  $specialize P.slist proto_def


// One equation of the system: this placeholder resolves to this type.
$decl res_ent   $func ($decl i 0, $decl t T.proto_ty) { $decl id i  $decl ty t }
$decl proto_res $call res_ent (0, T.t_bot)
$decl res_list  $specialize P.slist proto_res

// -------------------------------------------------------------------- context

// A call recorded against a function still being typed (§5.3a): the callee's
// placeholder result, the argument's position and what was passed, and the body it was
// made in.
// An open function body: its serial, the depth its body is typed at, and its key — the
// `$func` form's file and span, which a second typing of the same block finds again.
$decl fframe       $func ($decl fs 0, $decl fd 0, $decl fk "")
  { $decl ser fs  $decl depth fd  $decl key fk }
$decl proto_fframe $call fframe (0, 0, "")
$decl fframes      $specialize P.slist proto_fframe

$decl pesc_ent $func ($decl pid 0, $decl pi 0, $decl px Pa.proto_node, $decl pr T.proto_ty,
    $decl pw T.proto_ty, $decl po 0, $decl pk fframes.node, $decl pe env.node)
  { $decl id pid  $decl i pi  $decl x px  $decl raw pr  $decl want pw  $decl own po  $decl stk pk
    $decl env pe }
$decl proto_pesc $call pesc_ent (0, 0, Pa.proto_node, T.t_bot, T.t_bot, 0, fframes.nil, env.nil)
$decl pesc_list  $specialize P.slist proto_pesc

// A parameter found to escape after its function had already closed: its key and index,
// for the next typing of the block to fold in (`func_close`, `infer_block`).
$decl hint_ent   $func ($decl hk "", $decl hj 0) { $decl key hk  $decl j hj }
$decl proto_hint $call hint_ent ("", 0)
$decl hint_list  $specialize P.slist proto_hint

$decl ctx $func () {
  $decl next   $mut $alloc 1
  // §4.2 types storage from its operand, so `$new xs.nil` is storage only the
  // empty list fits into. `node` *is* the list type and still evaluates to
  // nil (§4.8a: a union evaluates to its first member), so it widens the
  // storage to what gets written without changing what it starts as.
  $decl errs   $mut $alloc Pa.diags.node
  // §4.15: the error set of the function currently being typed.
  $decl tryset $mut $alloc T.proto_ty
  // Set while the first of the two prop passes runs, so that a diagnostic is
  // reported once — by the pass that has the resolved types.
  $decl quiet $mut $alloc ($union (false, true))
  $decl tmpls $mut $alloc tmpl_list.node
  $decl memo  $mut $alloc memo_list.node
  $decl mods  $mut $alloc mod_list.node
  $decl defer $mut $alloc def_list.node
  // Where `$import` resolves from. §4.14 makes import names logical and hands
  // resolution to the build program; this is the stage-1 stand-in.
  $decl base   $mut $alloc ""
  // The resolver `$import` reads (`Pa.resolve_from`): library roots in order, and map
  // entries `name\tpath`.
  $decl roots  $mut $alloc strs.node
  // The file currently being typed. A diagnostic belongs to the file whose
  // source raised it, which is not the file the checker was invoked on as
  // soon as anything is imported.
  $decl file   $mut $alloc ""
  // §4.12a: the file an `$override`'s base was written in, while its spliced body is typed.
  $decl bfile  $mut $alloc ""
  // Which `$specialize` body is being typed, as §4.9's memo key — "" at a file's
  // top level. It exists so a compile-time identity can be a function of its
  // *source* rather than of a counter: `specialize_with` retargets `cx.file` to the
  // **template's** file while typing the body, so (file, span) is identical for
  // every instantiation and could not tell `$specialize P.list Int` from
  // `$specialize P.list Str`. Their props are `cv_opaque`, `same_props` compares
  // values, and two props-only blocks with equal props are one type — so without
  // this the two specialisations would compare **equal**. Saved and restored around
  // the body exactly as `file` is.
  $decl sctx   $mut $alloc ""
  // ------------------------------------------------- the interface cache (§9)
  //
  // Where a module's serialised interface is kept, or "" for **off** — which is the
  // default, so the compiler behaves exactly as before unless a driver asks. §9 makes
  // the build a program, so whether to cache is the build's decision and not the
  // compiler's; what the compiler supplies is the hook.
  $decl cdir  $mut $alloc ""
  $decl nhit  $mut $alloc 0
  $decl nmiss $mut $alloc 0
  // §4.10's compile-time names: every `$prop` bound anywhere, and every
  // `$template` generic. A prop initializer may name one of these and nothing
  // else — a parameter or a `$decl` is an enclosing *runtime* binding, and
  // §4.10 requires the initializer to be "fully evaluable by the compiler".
  //
  // It only ever grows: a name that has gone out of scope stays in the set, so
  // the check can be too permissive but never too strict. That is the safe
  // direction — a missed report rather than a rejected valid program — and it
  // avoids a save/restore discipline over a mutable context that is otherwise
  // append-only.
  $decl ctnames $mut $alloc strs.node
  // The same names as a set, which is what every reader asks (`ct_has`): the list holds a
  // name once per block that bound it, and is scanned for every name a prop reads.
  $decl ctset   $mut $alloc ixtrie
  // How many `$func` bodies enclose the expression being typed. §4.15 makes
  // `$try` outside one a compile error — it returns from "the nearest enclosing
  // `$func`", and at a file's top level or in a prop initializer there is none.
  //
  // Bumped at **all three** places a `$func` body is typed (`infer_func`,
  // `infer_rec_func`, `infer_fwd_body`). Two of them are indented alike and the
  // third is not, which is how a first attempt at this patched two and silently
  // missed one — the exact shape of no-op this file warns about twice.
  $decl fdepth  $mut $alloc 0
  // The key (`fn_key_of`) of the body of the `$func` being typed: §5.3a's owner rule
  // (`owner_check`) leaves a function's own body to R2.
  $decl fbody   $mut $alloc ""
  // DEFER.md: names freed in the function being typed — by `$free`, or passed where a
  // callee frees them — as "depth|name", "|!" appended when not through the root.
  // `func_close` turns its own depth's parameters into `128 + i` in the function's type.
  $decl freed   $mut $alloc strs.node
  // Calls whose callee's result may be storage from an allocator other than the root
  // (its type has 1000), by `fn_key_of` — `root_res` asks.
  $decl nonroot $mut $alloc strs.node
  // §5.3a: calls to a constructing function (its type has 2000), by `fn_key_of`. Such a
  // call is a `$new` written where it stands: own in the walk, and a constructor itself when
  // it is a function's whole body.
  $decl ctorcalls $mut $alloc strs.node
  // The placeholders of functions called while still being typed (a `$fwd`, or a body
  // naming itself): such a call cannot know the callee constructs, so a constructor that
  // turns out to be one of them is refused (`func_close`).
  $decl ctorpend  $mut $alloc T.cints.node
  // Whether the block being typed is a file's top level — a module's members are its items.
  $decl atfile  $mut $alloc $union (false, true)
  // How many specialisations are being typed, one inside another. §4.9: "A chain
  // of *distinct* argument types is unbounded; there is a fixed instantiation
  // depth limit and exceeding it is an error." Self-specialisation made the chain
  // reachable; without the limit a template that specialises itself at a growing
  // type would not terminate.
  $decl sdepth  $mut $alloc 0
  // §4.9: a body whose instances share one value — props only, or a `$func` — reads a
  // generic only as a type (`gen_read`). `tonly` counts the type-only positions around what
  // is being typed (`type_only`), and `gshare` the shared bodies, so that outside every one
  // a name asks nothing more.
  $decl tonly   $mut $alloc 0
  $decl gshare  $mut $alloc 0
  // A `$prop`'s `$func` whose body is one such read is a trait member's prototype, which
  // lowering refuses only once the member is reached: `ptop` says a prop's own body is
  // next (`fn_body`), `gpend` holds what it read, and `gprotos` keeps it by the prop's
  // identity for a projection that reaches the member (`gp_say`).
  $decl ptop    $mut $alloc $union (false, true)
  $decl gpend   $mut $alloc Pa.diags.node
  $decl gprotos $mut $alloc gp_list.node
  // How many times a specialisation has been answered with an entry still in
  // progress — §4.9's "hitting an in-progress entry returns its `R`". Compared
  // across a body's first pass to learn whether the body reached itself.
  $decl sreach  $mut $alloc 0
  // §4.10's receiver: the `$decl` whose initializer is the block about to be typed —
  // its name, its qualifier, and the block literal's span, which is how `infer_block`
  // knows it is that block. `rname` is "" when there is none.
  $decl rname   $mut $alloc ""
  $decl rqual   $mut $alloc ""
  $decl rline   $mut $alloc -1
  $decl rcol    $mut $alloc -1
  // §4.12: an `$impl`'s base, and the span of its override block. That block's receiver is
  // the `$impl`'s result, base and props together, so `infer_block` builds the receiver's
  // type from this when — and only when — it is typing the block at that span.
  $decl rbase   $mut $alloc T.proto_ty
  $decl rbline  $mut $alloc -1
  $decl rbcol   $mut $alloc -1
  // §4.12a: whether that form is an `$override`, whose result replaces props, not an
  // `$impl`, whose result adds them.
  $decl rbov    $mut $alloc $union (false, true)
  // A block literal typed only to be projected, `{ … }.ret`: its span and the field. Its
  // type is read for that field alone, so `infer_block` keeps that field alone (`bst`'s
  // `keep`), and the rest of its fields are never made into a type.
  $decl pjline  $mut $alloc -1
  $decl pjcol   $mut $alloc -1
  $decl pjfld   $mut $alloc ""
  // TRAITS.md, design point 7: while a block with a receiver name is typed, `$traitsof` of
  // that name is §5.5's placeholder `stid` — not a trait built from members still being
  // typed, which captured them as ⊥. `stblk` is the block so far, which a projection off
  // the placeholder reads its members from; `stuse` says the placeholder was reached, so
  // `infer_block` closes it into the recursive trait when the block is done.
  $decl stname  $mut $alloc ""
  $decl stid    $mut $alloc -1
  $decl stuse   $mut $alloc $union (false, true)
  $decl stblk   $mut $alloc T.proto_ty
  $decl strps   $mut $alloc st_pairs.node
  // §5.3a for parameters: how many marked parameters are in scope — so a program with
  // none pays nothing for the walks — and the marks that have reached an escape point,
  // each `depth * 64 + index`, until the function at that depth takes its own.
  $decl nmark   $mut $alloc 0
  $decl escd    $mut $alloc T.cints.node
  // §5.3a's borrowing for function- and trait-typed parameters: the marks that reached a
  // function's *result* (`brwd`), which make those parameters borrowed rather than
  // escaping; and, while one call's arguments are checked, the marks and frame-boundness
  // of the arguments its result borrows (`bmarks`, `bframe`).
  $decl brwd    $mut $alloc T.cints.node
  $decl bmarks  $mut $alloc T.cints.node
  $decl bframe  $mut $alloc $union (false, true)
  // Calls to a function still being typed, whose escaping parameters are not known yet:
  // checked when it closes (`func_close`). Function bodies are numbered in the order
  // they start, so one body's own calls — and its nested ones' — are a range.
  $decl pesc    $mut $alloc pesc_list.node
  $decl fser    $mut $alloc 0
  $decl curfn   $mut $alloc 0
  // The function bodies open now, innermost first, and the hints found so far.
  $decl fstack  $mut $alloc fframes.node
  $decl hints   $mut $alloc hint_list.node
  // Functions whose type is still a placeholder, by name and placeholder: a `$decl` of a
  // `$func` while its body is typed, and a `$fwd` until its completion. A call is deferred
  // only to one of these *by name* — a placeholder result alone is not an identity, since
  // a function returning a call to another shares that one's.
  $decl inprog  $mut $alloc hint_list.node
  // §4.16 rule 2. The section makes capture-freeness "a property of the
  // *expression* in the argument position", holding "when the compiler can see
  // which `$func` literal the value came from" — so the check is syntactic, and
  // these two sets are what it can see, with `is_glob` for what is global.
  //
  // `extnames` is the names bound to an `$extern`, which is how a call site
  // knows it is crossing into C: §4.16's signature is an ordinary `$func` type
  // and carries nothing to say so. `cffns` maps a name to the `$func` **literal**
  // its `$decl` gave it — the literal itself, not a verdict about it, since the
  // capture analysis is two AST walks and is wanted only for an argument that
  // actually crosses; it keeps the environment the literal was written in, which is
  // where a free name of its body is judged global (`first_cap`). A global — a file's
  // top-level binding, which lowering lifts — is no capture (§7.3), and `is_glob` asks
  // the scope: `topnames`, a set of bare names, made a local spelled like one module's
  // top-level name read as global here, and the callback crossed into C with its
  // environment dropped (`topname_scope.mpl`).
  //
  // Both grow and never shrink, like `ctnames` above. A name finds its literal through a
  // hidden `$c:<name>` entry carrying the entry's id (`cf_named`), so the answer follows
  // scope: by name, a parameter `cb` was answered for by the top-level literal and a later
  // local `cb` that captured refused the top-level one (`capture_scope.mpl`). `extnames` too
  // large is the one that could reject a valid program, and takes a call to an unrelated
  // name spelled like an extern.
  $decl extnames $mut $alloc strs.node
  $decl cffns    $mut $alloc fnlit_list.node
  // §3.4's short calls to a `$func` prop that must pass some arguments (`dfr_ent`).
  $decl dfrs     $mut $alloc dfr_list.node
  // §5.3a's provenance (`owns_x`): the positions — file, line and column — of call results
  // and arguments whose type contains a place. It is the one type fact the provenance walk
  // needs. Grows and never shrinks: a position typed more than once (a specialised body)
  // is recorded if any typing found a place, which can only make the walk stricter.
  $decl placed   $mut $alloc strs.node
  // §7.6: the `$alloc` sites whose `allocator` is not the root's, by file short name, line
  // and column. Inference decides it, in §4.10's source order, and hands the set to
  // lowering, whose entry-file globals are bound up front and so could not decide it the
  // same way (`lower_ok`).
  $decl ualloc   $mut $alloc strs.node
  // What typing each specialisation added to `ualloc` (`skey_ent`).
  $decl skeys    $mut $alloc skey_list.node
  // §6's coercion of a value — not a reference — to a trait parameter: the object refers to
  // the argument's own storage, a name's slot or fresh frame storage, rather than to a
  // place the argument holds. By position, for `owns_arg`.
  $decl slotref  $mut $alloc strs.node
  // §5.3a's A0 at a `$set` into frame storage: the positions of those whose value holds a
  // place, and of those storing a trait object over frame storage, which `set_walk`
  // decides at the function's close, where provenance is known.
  $decl setchk   $mut $alloc strs.node
  $decl settrait $mut $alloc strs.node
  // What loading modules reported (`load_module`), newest first: a file typed again for
  // §5.3a's hints does not load them again, so it keeps these when it rolls `errs` back.
  $decl kept     $mut $alloc Pa.diags.node
  // The language server's index (lsp/README.md): with `index` on, a binder leaves its site
  // beside its name (`site_bind`) and each name read in the file `ientry` is recorded in
  // `uses` with its type and that site. Off, nothing is bound or recorded.
  $decl index    $mut $alloc $union (false, true)
  $decl ientry   $mut $alloc ""
  $decl uses     $mut $alloc strs.node
  // The one line of `ientry` whose names are recorded, from 1; 0 records every line.
  $decl iline    $mut $alloc 0
  // Whether a use records its type: find-references asks every line and needs no types.
  $decl ityped   $mut $alloc $union (true, false)
  // Completion (lsp/README.md): the name standing for the cursor, the word typed before it,
  // and what is visible there, as `<name>\t<kind>\t<type>` (`comp_add`).
  $decl csent    $mut $alloc ""
  $decl cpre     $mut $alloc ""
  $decl comps    $mut $alloc strs.node
  // Each file's top-level names' sites, as `<file>\t<name>\t<site>`, which a projection
  // onto a module reads (`note_field`).
  $decl msites   $mut $alloc strs.node
  // Each prop's site by its identity (`const_of`'s `cv_opaque`), as `<id>\t<site>`, which a
  // projection off a value reads (`note_field`): the type it is a member of names it by that.
  $decl psites   $mut $alloc strs.node
  // The specialisations loading modules made (`load_module`), newest first: a file typed
  // again for §5.3a's hints keeps these in §4.9's memo and drops the ones its own first
  // typing made, which were typed before the hint and so are typed again.
  $decl lmemo    $mut $alloc memo_list.node
  // Every module loaded, as parsed (`Pa.src_ent`), for lowering (`compiler.check_ok`).
  $decl msrcs    $mut $alloc Pa.srcs.node
}

$decl proto_ctx $call ctx ()
$decl ct_has $func ($decl cx proto_ctx, $decl n "") $call ix_has ($call ix_val (cx.ctset), n)


$decl eval_diags $func ($decl x Pa.diags.node) x
$decl eval_tmpls $func ($decl x tmpl_list.node) x
$decl eval_memo  $func ($decl x memo_list.node) x
$decl eval_mods  $func ($decl x mod_list.node) x
$decl eval_fwds  $func ($decl x fwd_list.node) x
$decl eval_res   $func ($decl x res_list.node) x
$decl eval_defer $func ($decl x def_list.node) x
$decl sval       P.sval

$decl fresh $func ($decl cx proto_ctx) {
  $decl i      $call ival (cx.next)
  $decl bumped $set cx.next ($call add (i, 1))
  $decl ret    i
}.ret

$decl bval $func ($decl b P.boolean) b

$decl diag_at $func ($decl cx proto_ctx, $decl m "", $decl x P.proto_span)
  $call Pa.diag (m, $call Pa.ov_line (x.line), x.col,
      $call Pa.ov_file ($call sval (cx.bfile), $call sval (cx.file), x.line))
$decl err $func ($decl cx proto_ctx, $decl m "", $decl x P.proto_span) {
  $decl noted $if ($call bval (cx.quiet)) ()
      ($set cx.errs ($call Pa.diags.cons ($call diag_at (cx, m, x), cx.errs)))
  $decl ret   T.t_bot
}.ret

$decl diags_take $func ($decl xs Pa.diags.node, $decl k 0, $decl acc Pa.diags.node)
  $if ($call lt (0, k)) ($match xs (
      $case {$prop tag "cons"}
        $call diags_take ($call Pa.diags.val (xs.tail), $call sub (k, 1),
            $call Pa.diags.cons (xs.head, acc)),
      $case xs ($call Pa.diags.reverse (acc, Pa.diags.nil))))
      ($call Pa.diags.reverse (acc, Pa.diags.nil))
$decl diags_cat $func ($decl xs Pa.diags.node, $decl ys Pa.diags.node)
  $call Pa.diags.reverse ($call Pa.diags.reverse (xs, Pa.diags.nil), ys)
// What `xs` gained over `x0`, newest first: every change to a diagnostics list in a load
// conses on, or rolls back to a list the load began with or made.
$decl diags_since $func ($decl xs Pa.diags.node, $decl x0 Pa.diags.node)
  $call diags_take (xs, $call sub ($call Pa.diags.length (xs, 0), $call Pa.diags.length (x0, 0)),
      Pa.diags.nil)

// Back to `e0` after a typing whose diagnostics are not wanted, keeping what loading modules
// reported since `k0` (`cx.kept`): a module that typing loaded is not loaded again, so its
// errors are reported now or never.
$decl errs_back $func ($decl cx proto_ctx, $decl e0 Pa.diags.node, $decl k0 Pa.diags.node)
  $set cx.errs ($call diags_cat ($call diags_since ($call Pa.diags.val (cx.kept), k0), e0))

// ------------------------------------------------------------------ the index
//
// A site is `<file>\t<line>\t<col>`. The mark is `$s:<name>`, a name no source can write
// (§2.1), bound right after the name it is for, its type a props-only block whose `s` is the
// site (`site_ty`). A read takes the first mark for its name a walk meets: narrowing rebinds
// a name without a mark (§4.7), and the definition is still the one the mark names. That is
// `lookup`, which an index entry answers for everything below it (`ix_after`): the mark used
// to carry the site in its name, `$s:<name>@<site>`, found by its prefix, and the walk that
// took went past every index to the root for a name the root binds — 60% of indexing
// `lower.mpl`. A use is `<line>\t<col>\t<len>\t<type>\t<site>`, newest first; the type is
// cut at `use_cap` bytes, since a hover need not show a whole program.
$decl site_pre $func ($decl nm "") $call concat ("$s:", nm)
$decl site_at  $func ($decl cx proto_ctx, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ($call sval (cx.file), $call concat ("\t", $call concat (
                $call int_to_str (sp.line), $call concat ("\t", $call int_to_str (sp.col)))))
}.ret
$decl site_ty $func ($decl s "")
  $call T.t_block (T.fields.nil,
      $call T.props.cons ($call T.prop_entry ("s", $call T.cv_str (s)), T.props.nil))
$decl site_bind $func ($decl cx proto_ctx, $decl e env.node, $decl nm "", $decl n Pa.proto_node)
  $if ($call bval (cx.index))
      ($call bind (e, $call site_pre (nm), $call site_ty ($call site_at (cx, n)))) e
$decl starts_at $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))
// The site a mark's type holds, and the first mark named `key`'s, or "".
$decl site_in $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "block"} $call T.cstr_of (($call T.find_prop (t.props, "s")).value),
  $case t ""
)
$decl site_find $func ($decl e env.node, $decl key "") {
  $decl f   $call lookup (e, key)
  $decl ret $if f.ok ($call site_in ($call T.tval (f.ty))) ""
}.ret
$decl use_cap 400
// The longest prefix of `s` of at most `k` bytes that ends on a code point.
$decl slice_cp $func ($decl s "", $decl k 0)
  $if ($call lt (k, 1)) ""
      ($if ($call eq ($call div ($call byte (s, k), 64), 2)) ($call slice_cp (s, $call sub (k, 1)))
           ($call slice (s, 0, k)))
// For a reader (`T.pretty`), which is bounded — ten members a block, three levels — since a
// module's record is the type of every read of its name, and rendering all of it (`T.show`)
// at each one ran a large file's index out of memory.
$decl use_ty $func ($decl t T.proto_ty) {
  $decl s   $call T.pretty (t)
  $decl ret $if ($call lt (use_cap, $call len (s)))
                ($call concat ($call slice_cp (s, use_cap), " …")) s
}.ret
// Signature help's (lsp/README.md): each signature a callable type has — one for a function,
// one per function candidate of an `$overload` — as its result and then each parameter, every
// part rendered as `use_ty` renders a type and `\u{1f}` between them, and `\u{1e}` between
// signatures. "" for anything else. Rendered apart, since a parameter's type holds commas.
$decl sig_strip $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "ref"} $call sig_strip ($call T.tval (t.inner)),
  $case t $call T.unroll (t)
)
$decl sig_parts $func ($decl ps T.tys.node, $decl acc strs.node) $match ps (
  $case {$prop tag "cons"}
    $call sig_parts ($call T.tys.val (ps.tail),
        $call strs.cons ($call use_ty (ps.head), $call strs.cons ("\u{1f}", acc))),
  $case ps acc
)
$decl sig_one $func ($decl t0 T.proto_ty) {
  $decl t   $call sig_strip (t0)
  $decl ret $match t (
    $case {$prop tag "func"}
      $call P.join_chunks ($call sig_parts ($call T.tys.val (t.params),
          $call strs.cons ($call use_ty (t.result), strs.nil))),
    $case t "")
}.ret
$decl sig_cands $func ($decl cs T.tys.node, $decl acc "") $match cs (
  $case {$prop tag "cons"} {
    $decl s    $call sig_one (cs.head)
    $decl ret2 $call sig_cands ($call T.tys.val (cs.tail),
                   $if ($call eq_str (s, "")) acc
                       ($if ($call eq_str (acc, "")) s
                            ($call concat (acc, $call concat ("\u{1e}", s)))))
  }.ret2,
  $case cs acc
)
$decl use_sigs $func ($decl t0 T.proto_ty) {
  $decl t   $call sig_strip (t0)
  $decl ret $match t (
    $case {$prop tag "over"} $call sig_cands ($call T.tys.val (t.cands), ""),
    $case t $call sig_one (t))
}.ret
// Whether a name at line `l` is recorded: the index is on, this typing is not a quiet one,
// and the name is in the entry file, on the line asked about. Asked before a site is looked
// up, since finding one walks the environment.
$decl wants $func ($decl cx proto_ctx, $decl l 0)
  $if ($call bval (cx.index))
      ($if ($call bval (cx.quiet)) false
           ($if ($call eq_str ($call sval (cx.file), $call sval (cx.ientry)))
                ($or $call eq_int ($call ival (cx.iline), 0)
                     $call eq_int ($call ival (cx.iline), l)) false))
      false
$decl wants_at $func ($decl cx proto_ctx, $decl n Pa.proto_node)
  $call wants (cx, ($call P.span_of (n)).line)
// A name `nm` written in the entry file at line `l`, column `c`, recorded with type `t` and
// the site `site` (three fields, empty when it has none), then `use_sigs`'s signatures, then
// the name: a node the parser wrote (`$derive`'s members) sits where the source spells
// something else, and the language server keeps only a use the document spells there.
$decl note_lc $func ($decl cx proto_ctx, $decl l 0, $decl c 0, $decl nm "", $decl t T.proto_ty,
                     $decl site "")
  $if ($call wants (cx, l)) {
    $decl ty   $if ($call bval (cx.ityped)) ($call use_ty (t)) ""
    $decl sg   $if ($call bval (cx.ityped)) ($call use_sigs (t)) ""
    $decl u    $call P.join_strs ($call strs.cons ($call int_to_str (l),
                   $call strs.cons ("\t", $call strs.cons ($call int_to_str (c),
                   $call strs.cons ("\t", $call strs.cons ($call int_to_str ($call len (nm)),
                   $call strs.cons ("\t", $call strs.cons (ty,
                   $call strs.cons ("\t", $call strs.cons ($if ($call eq_str (site, "")) "\t\t" site,
                   $call strs.cons ("\t", $call strs.cons (sg,
                   $call strs.cons ("\t", $call strs.cons ($call Pa.ov_plain (nm),
                   strs.nil))))))))))))))
    $decl ret2 $do ($set cx.uses ($call strs.cons (u, $call strs.val (cx.uses)))) ()
  }.ret2 ()
$decl note_at $func ($decl cx proto_ctx, $decl n Pa.proto_node, $decl nm "", $decl t T.proto_ty,
                     $decl site "") {
  $decl sp  $call P.span_of (n)
  $decl ret $call note_lc (cx, sp.line, sp.col, nm, t, site)
}.ret
// A read of `nm` at `n`, and a binder of it at `n`, which is its own definition.
$decl note_use $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node, $decl nm "",
                      $decl t T.proto_ty)
  $if ($call wants_at (cx, n))
      ($call note_at (cx, n, nm, t, $call site_find (e, $call site_pre (nm)))) ()
$decl note_def $func ($decl cx proto_ctx, $decl n Pa.proto_node, $decl nm "", $decl t T.proto_ty)
  $if ($call wants_at (cx, n)) ($call note_at (cx, n, nm, t, $call site_at (cx, n))) ()

// A name bound to an `$import` is marked `$m:<name>@<path>`, the module's resolved path, and
// a file's top-level names are kept by file (`msites`), so `M.f` finds where `f` is bound.
$decl mod_pre $func ($decl nm "") $call concat ("$m:", nm)
$decl mod_bind $func ($decl cx proto_ctx, $decl e env.node, $decl nm "", $decl path "")
  $if ($call bval (cx.index)) ($call bind (e, $call mod_pre (nm), $call site_ty (path))) e
$decl msite_key $func ($decl path "", $decl nm "")
  $call concat (path, $call concat ("\t", $call concat (nm, "\t")))
$decl note_member $func ($decl cx proto_ctx, $decl nm "", $decl n Pa.proto_node)
  $if ($and $call bval (cx.index) $call bval (cx.atfile))
      ($do ($set cx.msites ($call strs.cons ($call concat ($call msite_key ($call sval (cx.file),
           nm), $call site_at (cx, n)), $call strs.val (cx.msites)))) ())
      ()
// A prop whose value is an identity in its block's type (`const_of`): where it is written.
$decl psite_key $func ($decl id 0) $call concat ($call int_to_str (id), "\t")
$decl note_psite $func ($decl cx proto_ctx, $decl id 0, $decl n Pa.proto_node)
  $if ($call bval (cx.index))
      ($do ($set cx.psites ($call strs.cons ($call concat ($call psite_key (id),
           $call site_at (cx, n)), $call strs.val (cx.psites)))) ())
      ()
$decl find_pre $func ($decl xs strs.node, $decl pre "") $match xs (
  $case {$prop tag "cons"}
    $if ($call starts_at (xs.head, pre))
        ($call slice (xs.head, $call len (pre), $call len (xs.head)))
        ($call find_pre ($call strs.val (xs.tail), pre)),
  $case xs ""
)

// §5.5: park a check whose types still mention an unresolved placeholder. It is
// re-run once the knot is tied, and reported then if it fails.
$decl defer_check $func ($decl cx proto_ctx, $decl a T.proto_ty, $decl b T.proto_ty,
                         $decl m "", $decl x P.proto_span) {
  $decl noted $set cx.defer ($call def_list.cons ($call def_ent (x.line, x.col, m, a, b),
                                                  $call eval_defer (cx.defer)))
  $decl ret T.t_unit
}.ret

// §5.4: a reference behaves as its pointee wherever a value is expected — and so does a
// union some of whose members are references, member by member: `$if c s "x"` with `s`
// storage is `<&Str, Str>`, and read as a value it is `Str`. Lowering reads it through with a
// `switch` (`as_value`), as it projects such a union.
$fwd deref_ty
$decl refm_any $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl h   $call T.tval (xs.head)
    $decl ret $match h ($case {$prop tag "ref"} true,
                        $case h ($call refm_any ($call T.tys.val (xs.tail))))
  }.ret,
  $case xs false
)
$decl deref_all $func ($decl xs T.tys.node, $decl acc T.proto_ty) $match xs (
  $case {$prop tag "cons"}
    $call deref_all ($call T.tys.val (xs.tail),
        $call T.join (acc, $call deref_ty ($call T.tval (xs.head)))),
  $case xs acc
)
$decl deref_ty $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "ref"} $call deref_ty (t.inner),
  $case {$prop tag "union"}
    $if ($call refm_any ($call T.tys.val (t.members)))
        ($call deref_all ($call T.tys.val (t.members), T.t_bot)) t,
  $case t t
)

$decl is_ref $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "ref"} true,
  $case t false
)

// ------------------------------------------------------- the recursion knot
//
// §5.5: "While typing a body that refers to a name whose type is not yet known,
// that name has placeholder type `R`. The body's type is computed as an
// expression `B(R)`; the result is `μR. B(R)`, or simply `B` if `R` does not
// occur."

// §5.5's occurrence check. It belongs to the type language, so it lives in
// `types.mpl` — lowering needs it too, now that a specialised template's types
// are derived rather than handed over (§4.9).
$decl occurs T.occurs

$fwd hfv

$decl hfv_tys $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} $if ($call hfv (xs.head)) true ($call hfv_tys (xs.tail)),
  $case xs false
)

$decl hfv_fields $func ($decl xs T.fields.node) $match xs (
  $case {$prop tag "cons"} $if ($call hfv (xs.head.ty)) true ($call hfv_fields (xs.tail)),
  $case xs false
)

// Does the type still mention a placeholder that nothing has resolved? A
// variable bound by an enclosing `rec` is not one — that knot is already tied —
// and now it is not a `var` either: tying the knot turns it into a de Bruijn
// index, so every `var` left is by construction unresolved.
// `pv` records a superset of what this walks (a trait's and a `with`'s members too), so a
// subtree it says holds no placeholder is not walked.
$decl hfv $func ($decl t T.proto_ty) $if ($call not ($call T.has_var (t, 0))) false ($match t (
  $case {$prop tag "var"}   true,
  $case {$prop tag "rec"}   $call hfv (t.body),
  $case {$prop tag "block"} $call hfv_fields (t.fields),
  $case {$prop tag "group"} $call hfv_tys (t.items),
  $case {$prop tag "func"}  $if ($call hfv_tys (t.params)) true ($call hfv (t.result)),
  $case {$prop tag "ref"}   $call hfv (t.inner),
  $case {$prop tag "array"} $call hfv (t.elem),
  $case {$prop tag "union"} $call hfv_tys (t.members),
  $case {$prop tag "inter"} $call hfv_tys (t.members),
  $case {$prop tag "over"}  $call hfv_tys (t.cands),
  $case t false
))

// `T.has_var` is a field read and answers false for every type `hfv` would walk to the end
// of — which, once a group's answers are in the environment as soon as it closes
// (`solve_early`), is nearly every type asked about.
$decl has_free_var $func ($decl t T.proto_ty) $if ($call T.has_var (t, 0)) ($call hfv (t)) false

// Every `μ` in a program is tied here, so this is where §5.5's rule that
// recursion must pass through storage is enforced: the type is reported if its
// own binder is reachable without going through a reference. Inference is still
// total — the type is returned either way — and what failed is the layout of
// the type it produced, not the inference of it.
$decl close_rec $func ($decl cx proto_ctx, $decl t T.proto_ty, $decl i 0, $decl x P.proto_span) {
  // `μR. A | R` is `A` (see `T.drop_var`), so simplify before deciding whether
  // a binder is needed at all.
  $decl r   $call T.drop_var (t, i)
  // A prop's type counts as well: a prototype naming itself only in a member's parameter
  // (§4.10) is recursive, and `$traitsof` needs the μ to find `Self` in it.
  $decl ret $if ($or $call occurs (r, i) $call T.occurs_own_props (r, i)) {
    // Closing over a type that is already a `μ` reuses its binder, since `μx. μy. F(x, y)`
    // is `μy. F(y, y)`: the placeholder is the whole result, and so is the `μ`'s own
    // variable. A list wrapper's `of` is the case (`T.occurs_own_props`), and two binders
    // for one type would make it two types.
    $decl m     $match r (
        $case {$prop tag "rec"} ($call T.t_rec ($call T.remap (r.body, $call T.rop_abs (i), 0))),
        $case r ($call T.close_var (r, i))
      )
    $decl noted $if ($call T.unguarded_rec (m))
        ($call err (cx, $call concat (
            "this recursive type has no layout: it recurs through a value, not storage. Write $new at the recursive position (§5.5). Inferred ",
            $call T.show (m)), x))
        T.t_bot
    // §5.5's knot writes one type several ways (`T.canon`).
    $decl ret2   $call T.canon (m)
  }.ret2
      r
}.ret

// ------------------------------------------------------------------ helpers

// A parameter's type is the type of its default (§5.7), and narrowing does not
// cross a call: a helper handed a `$match` arm's already-narrowed node still
// sees the whole `proto_node` union unless its parameter says otherwise. These
// are the shapes the helpers below are only ever called with.
$decl proto_form  $call Pa.n_form ("", Pa.nodes.nil, 0, 0)
$decl proto_projn $call Pa.n_projn (Pa.proto_node, "", 0, 0)
$decl proto_proji $call Pa.n_proji (Pa.proto_node, 0, 0, 0)

$decl is_form $func ($decl n Pa.proto_node, $decl k "") $match n (
  $case {$prop tag "form"} $call eq_str (n.keyword, k),
  $case n false
)
$decl is_blocklit $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} true,
  $case n false
)

// Total, because a caller walking a list of block items has only `$if
// is_form (…)` to go on and §4.7 narrows a `$match` scrutinee, not an `$if`
// condition. Anything without operands answers with an error node, which keeps
// inference total (§5.5) rather than turning a caller's mistake into a halt.
$decl op $func ($decl n Pa.proto_node, $decl i 0) $match n (
  $case {$prop tag "form"} $call Pa.nodes.nth (n.operands, i),
  $case n ($call Pa.n_err ("not a form", 0, 0))
)

$decl name_of $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "name"} n.text,
  $case n ""
)

// §4.14's operand is a string literal, not a name — a different node shape
// carrying a field of the same name.
$decl str_of $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "str"} n.text,
  $case n ""
)

// §2.4 with §2.3: the syntactic shape of a group decides the count, so `()` is
// none, a group is its elements, and anything else is one.
// §5.4 keeps a reference where nothing expects a value, and a function result
// is such a place — so returning the boxed `items` from one arm and a fresh
// list from another would give this a union type. `val` is the value-expecting
// position that settles it.
$decl group_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "unit"}  Pa.nodes.nil,
  $case {$prop tag "group"} ($call Pa.nodes.val (n.items)),
  $case n ($call Pa.nodes.cons (n, Pa.nodes.nil))
)

// ------------------------------------------------------- the typed root block
//
// BOOTSTRAP.md §2's monomorphic root block, with types. §8 defines the numeric
// intrinsics as `$overload` sets; dropping float arithmetic is what lets each
// of these be a single function type.

$decl ii_i $call T.t_func ($call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int, T.tys.nil)),
    T.t_int)
$decl ii_b $call T.t_func ($call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int, T.tys.nil)),
    T.t_bool)
$decl ss_b $call T.t_func ($call T.tys.cons (T.t_str, $call T.tys.cons (T.t_str, T.tys.nil)),
    T.t_bool)
$decl ss_s $call T.t_func ($call T.tys.cons (T.t_str, $call T.tys.cons (T.t_str, T.tys.nil)),
    T.t_str)
$decl i_i $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_int)
$decl s_i $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), T.t_int)
$decl i_s $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_str)
$decl si_i $call T.t_func ($call T.tys.cons (T.t_str, $call T.tys.cons (T.t_int, T.tys.nil)),
    T.t_int)
$decl sii_s $call T.t_func ($call T.tys.cons (T.t_str,
                            $call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int,
                                T.tys.nil))), T.t_str)
$decl s_u   $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), T.t_unit)
$decl s_bot $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), T.t_bot)
$decl i_bot $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_bot)

// §4.15's shapes, and the `option` that §8 requires failing operations to use.
$decl t_none $call T.tag_block ("tag", "none")
$decl t_err  $call T.tag_block ("tag", "err")
// §4.15's success shape, which the root does not name (`std/core` does): `write_file`'s.
$decl t_ok   $call T.tag_block ("tag", "ok")

$decl some_of $func ($decl t T.proto_ty)
  $call T.t_block ($call T.f1 ("v", t), $call T.p1 ("tag", $call T.cv_str ("some")))

$decl opt_int $call T.union2 (t_none, $call some_of (T.t_int))
$decl opt_str $call T.union2 (t_none, $call some_of (T.t_str))

// §8's numeric intrinsics are overloads over `(Int,Int)` and `(Float,Float)`, with no
// implicit conversion; `eq`, `to_int` and `to_str` are overloaded too. The bootstrap's own
// monomorphic names (`eq_int`, `eq_str`, `int_to_str`, `str_to_int`) stay beside them.
$decl ff_f $call T.t_func ($call T.tys.cons (T.t_float, $call T.tys.cons (T.t_float, T.tys.nil)),
    T.t_float)
$decl ff_b $call T.t_func ($call T.tys.cons (T.t_float, $call T.tys.cons (T.t_float, T.tys.nil)),
    T.t_bool)
$decl bb_b $call T.t_func ($call T.tys.cons (T.t_bool, $call T.tys.cons (T.t_bool, T.tys.nil)),
    T.t_bool)
$decl f_f  $call T.t_func ($call T.tys.cons (T.t_float, T.tys.nil), T.t_float)
$decl i_f  $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_float)
$decl f_s  $call T.t_func ($call T.tys.cons (T.t_float, T.tys.nil), T.t_str)
$decl s_oi $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), opt_int)
$decl f_oi $call T.t_func ($call T.tys.cons (T.t_float, T.tys.nil), opt_int)
$decl ov2  $func ($decl a T.proto_ty, $decl b T.proto_ty)
  $call T.t_over ($call T.tys.cons (a, $call T.tys.cons (b, T.tys.nil)))
$decl num2 $call ov2 (ii_i, ff_f)
$decl cmp2 $call ov2 (ii_b, ff_b)
$decl num1 $call ov2 (i_i, f_f)
$decl eq4  $call T.t_over ($call T.tys.cons (ii_b, $call T.tys.cons (ff_b,
               $call T.tys.cons (ss_b, $call T.tys.cons (bb_b, T.tys.nil)))))
$decl toint $call ov2 (s_oi, f_oi)
$decl tostr $call ov2 (i_s, f_s)

// §8's arrays are polymorphic, so `array`, `at`, `alen` and `array_ptr` are bound at
// markers (`T.ffi_array` and the rest) and each call is typed in `infer_ffi`; `array`,
// which allocates and is never freed, is `$primitives`' (TEXT.md step 7), with `size_of`
// and `array_view`, which `std/vec` builds what it owns from. `args` and
// `run` are `[Str]`: what the host hands over is strings. §7.6 makes `at` return a
// base+index handle rather than an interior pointer, which is a reference — so reading
// one is §5.4's transparency, and `$decl p $call at (a, 0)` binds a reference, not a copy.
$decl arr_str $call T.t_array (T.t_str)
// `args` is one array for the whole program, so its elements are read-only (§8's
// `const [T]`, which `at` reads through as `&const T`); `run` and `concat_all` only read
// theirs, so they take one, and a `[Str]` is one (`[T] <: const [T]`).
$decl arr_cstr $call T.t_array_q (T.t_str, "const")
$decl args_t  $call T.t_func (T.tys.nil, arr_cstr)

// §8's FFI addresses are `Int`s — §3.1 has one integer type, and an address is one
// as far as `$extern`'s ABI mapping is concerned. `str_ptr` is monomorphic; `box_ptr`,
// `unbox` and `array_ptr` are bound at markers and typed in `infer_ffi`.

// `str_from_ptr (addr, n)`: §4.16's "bytes received from C become a `Str` only
// through a validating library function returning `option Str`".
$decl strf_t  $call T.t_func ($call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int, T.tys.nil)),
                  opt_str)

// §8's raw memory, for an allocator written in morphl (§7.6): `raw_alloc (n)` answers an
// address, 0 when none is to be had, and `raw_free (addr)` gives one back.
$decl ralloc_t $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_int)
$decl rfree_t  $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), T.t_unit)
// The root `allocator`'s `free (addr, size)`, as `$free` calls every allocator's and an
// `M.any` has it; the size is not needed and ignored (`raw_free_n`).
$decl rfreen_t $call T.t_func ($call T.tys.cons (T.t_int, $call T.tys.cons (T.t_int, T.tys.nil)),
                   T.t_unit)
// DEFER.md: the root's `defer_at (addr, fin)`, the runtime's table `raw_free` runs.
$decl rdefer_t $call T.t_func ($call T.tys.cons (T.t_int, $call T.tys.cons (
                   $call T.t_func (T.tys.nil, T.t_unit), T.tys.nil)), T.t_unit)

// BOOTSTRAP §2's `run (argv)`: the process's exit status, or `none` when it could
// not be started.
$decl run_t   $call T.t_func ($call T.tys.cons (arr_cstr, T.tys.nil), opt_int)
$decl errno_t $call T.t_func (T.tys.nil, T.t_int)
// §8's `concat_all (parts)`: the pieces of a `[Str]` joined in one allocation (STRINGS.md).
$decl catall_t $call T.t_func ($call T.tys.cons (arr_cstr, T.tys.nil), T.t_str)

// §8's `$primitives`: the members with a binding of their own, typed as the root block
// typed them before TEXT.md's step 6. The root binds each under `$p:<name>` (`prim_key`),
// which no source can write (§2.1: no identifier starts with `$`), so the keyword reaches
// them and nothing else does — lowering, handed this environment, finds them the same way.
$decl prim_env
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind (env.nil,
    "concat", ss_s), "concat_all", catall_t), "to_str", tostr), "int_to_str", i_s),
    "from_code", $call T.t_func ($call T.tys.cons (T.t_int, T.tys.nil), opt_str)),
    "read_file", $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), opt_str)),
    "str_ptr", s_i), "str_from_ptr", strf_t), "array_ptr", T.ffi_aptr), "box_ptr", T.ffi_box),
    "unbox", T.ffi_unbox), "raw_alloc", ralloc_t), "raw_free", rfree_t), "array", T.ffi_array),
    "size_of", T.ffi_size), "array_view", T.ffi_aview),
    "list_dir", $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), opt_str))
$decl prim_key $func ($decl n "") $call concat ("$p:", n)
$decl hide_prims $func ($decl xs env.node, $decl acc env.node) $match xs (
  $case {$prop tag "cons"}
    $call hide_prims (xs.tail, $call bind (acc, $call prim_key (xs.head.name), xs.head.ty)),
  $case xs acc
)

// `$array`'s stores reach `at` as `$p:at` (`Pa.array_expand`), which no source can write and
// `$primitives` does not name: `at` stays the root's own name as well.
$decl hidden_at $call bind (env.nil, $call prim_key ("at"), T.ffi_at)

$decl root_env0
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call bind ($call bind (
  $call bind ($call bind ($call bind ($call bind ($call hide_prims (prim_env, hidden_at),
    "add", num2), "sub", num2), "mul", num2), "div", num2), "mod", num2), "neg", num1),
    "lt", cmp2), "eq", eq4), "to_float", i_f), "to_int", toint),
    "run", run_t), "errno", errno_t), "exit", i_bot), "allocator", T.ffi_alloc),
    "add_wrap", ii_i), "sub_wrap", ii_i), "mul_wrap", ii_i),
    "add_sat", ii_i), "sub_sat", ii_i), "mul_sat", ii_i),
    "band", ii_i), "bor", ii_i), "bxor", ii_i), "shl", ii_i), "shr", ii_i),
    "eq_int", ii_b), "eq_str", ss_b), "len", s_i), "slice", sii_s), "byte", si_i),
    "str_to_int", $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), opt_int)),
    "panic", s_bot), "print", s_u), "eprint", s_u),
    "write_file", $call T.t_func ($call T.tys.cons (T.t_str, $call T.tys.cons (T.t_str, T.tys.nil)),
                                  $call T.union2 (t_ok, t_err))),
    "make_dir", $call T.t_func ($call T.tys.cons (T.t_str, T.tys.nil), $call T.union2 (t_ok, t_err))),
    "at", T.ffi_at), "alen", T.ffi_alen), "args", args_t),
    "err", t_err), "none", t_none)
// Indexed (`ix_after`): every environment extends it, and most names a body reads are its.
$decl root_env $call ix_after (root_env0)
// The same as a root list, copied once, for what outlives a typing: lowering's root block
// (`L.prims_from`), which a `binding` is the shape of a `T.field` for.
$decl root_fields $specialize P.list proto_binding
$decl keep_env $func ($decl xs env.node, $decl acc root_fields.node) $match xs (
  $case {$prop tag "cons"} $call keep_env (xs.tail, $call root_fields.cons (xs.head, acc)),
  $case xs $call root_fields.reverse (acc, root_fields.nil)
)
$decl root_list $call keep_env (root_env, root_fields.nil)

// A name that is the root block's own binding where it is read: the first binding a walk meets
// lies in the root's part of the environment, which every environment extends (counted from
// the far end, as `alloc_at` counts), or it is an `$override`'s hidden name for one — a
// `$r:<name>` mark, which `hide_names` binds. Asking `root_env` by name made a local spelled
// like an intrinsic — `add`, `allocator` — read as one, and no capture.
$decl root_len $call env.length (root_env, 0)
$decl root_mark $func ($decl nm "") $call concat ("$r:", nm)
$decl bind_root $func ($decl e env.node, $decl n "", $decl r P.boolean)
  $if r ($call bind (e, $call root_mark (n), T.t_unit)) e
$decl root_ix $func ($decl tr ixtrie, $decl n "", $decl rm "") {
  $decl p   ($call ix_find (tr, n)).pos
  $decl ret $if ($call lt (p, ($call ix_find (tr, rm)).pos)) true
                ($if ($call lt (-1, p)) ($call not ($call lt (root_len, p))) false)
}.ret
// `rm` is `n`'s mark, made once for the walk rather than at every entry it passes.
$decl root_named_go $func ($decl e env.node, $decl n "", $decl rm "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, rm)) true
        ($if ($call eq_str (e.head.name, n))
             ($call not ($call lt (root_len, $call env.length (e, 0))))
        ($if ($call eq_str (e.head.name, ix_mark)) ($call root_ix ($call ix_tr (e.head.ty), n, rm))
             ($call root_named_go (e.tail, n, rm)))),
  $case e false
)
$decl root_named $func ($decl e env.node, $decl n "") {
  $decl rm  $call root_mark (n)
  $decl ret $call root_named_go (e, n, rm)
  $decl fr  $call Pa.str_free (rm)
}.ret

// ------------------------------------------------------------------ the walk

$fwd infer

// A §5.7 type-only position: typed for its type alone, so a shared instance's generic may
// stand there (`gen_read`) — lowering's `type_only` and `example_ty` at the same places.
$decl type_only $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node) {
  $decl in  $set cx.tonly ($call add ($call ival (cx.tonly), 1))
  $decl t   $call infer (cx, e, n)
  $decl out $set cx.tonly ($call sub ($call ival (cx.tonly), 1))
  $decl ret t
}.ret

$decl type_only_tys $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.nodes.node,
                         $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call type_only_tys (cx, e, xs.tail, $call T.tys.cons ($call type_only (cx, e, xs.head), acc)),
  $case xs ($call T.tys.reverse (acc, T.tys.nil))
)

// §4.9: a generic of a body whose instances share one value is followed by a hidden
// `$gv:<name>` entry (`gen_shared`), and a read of it outside every type-only position is
// refused, as lowering's `gen_value` refuses it. A name binding the same name later hides
// the mark, as it hides the generic (`def_named`).
$decl gv_mark $func ($decl nm "") $call concat ("$gv:", nm)
$decl gen_hit $func ($decl cx proto_ctx, $decl e env.node, $decl nm "")
  $if ($and $call lt (0, $call ival (cx.gshare)) $call eq_int ($call ival (cx.tonly), 0))
      ($call def_named (e, nm, $call gv_mark (nm)))
      false
$decl gen_msg $func ($decl nm "")
  $call concat ("'", $call concat ($call Pa.ov_plain (nm),
      "' is a generic of a template whose instances share one value (a body of props, or a $func), so it is read only as a type — a parameter's default, a bound, an example (§4.9)"))
$decl gen_read $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node, $decl nm "")
  $if ($call gen_hit (cx, e, nm)) ($do ($call err (cx, $call gen_msg (nm), n)) ()) ()

// A `$func` body. A prop's that is one name is a trait member's prototype, stating its result
// (`$prop unwrap $func () T`): lowering lowers such a member only once something reaches it,
// so a shared generic read there is kept (`gpend`) for `prop_ty` to file under the prop's
// identity, and reported by a projection that reaches it (`gp_say`).
$decl fn_body $func ($decl cx proto_ctx, $decl e env.node, $decl b Pa.proto_node) {
  // A default's `$func` is in a type-only position and is not the prop's own body.
  $decl top $call eq_int ($call ival (cx.tonly), 0)
  $decl pt  $if top ($call bval (cx.ptop)) false
  $decl clr $if top ($set cx.ptop false) false
  $decl ret $match b (
      $case {$prop tag "name"}
        $if ($and pt $call gen_hit (cx, e, b.text))
            ($do ($set cx.gpend ($call Pa.diags.cons ($call diag_at (cx, $call gen_msg (b.text),
                     b), Pa.diags.nil)))
                 ($call type_only (cx, e, b)))
            ($call infer (cx, e, b)),
      $case b ($call infer (cx, e, b)))
}.ret

$decl infer_tys $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.nodes.node,
    $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call infer_tys (cx, e, xs.tail, $call T.tys.cons ($call infer (cx, e, xs.head), acc)),
  $case xs ($call T.tys.reverse (acc, T.tys.nil))
)

// §4.6: projection reaches `$decl` fields and props uniformly (§4.10).

$fwd proj_one

$decl proj_members $func ($decl cx proto_ctx, $decl ms T.tys.node, $decl fld "",
                          $decl n Pa.proto_node, $decl acc T.proto_ty) $match ms (
  $case {$prop tag "cons"}
    $call proj_members (cx, ms.tail, fld, n, $call T.join (acc, $call proj_one (cx, ms.head, fld,
        n))),
  $case ms acc
)

$decl needs_mut $func ($decl t T.proto_ty) $match t ($case {$prop tag "func"} t.rmut, $case t false)

// A member off the self-trait placeholder, read from the block typed so far — the same
// members the trait will have once it is closed (`close_self`). ⊥ before the block's type
// exists, which is the provisional pass's, whose diagnostics are swallowed.
$decl proj_self $func ($decl cx proto_ctx, $decl fld "", $decl n Pa.proto_node) {
  $decl tr  $call T.trait_of ($call T.tval (cx.stblk), false, "")
  $decl ret $match tr (
      $case {$prop tag "trait"} {
        $decl f    $call T.find_field (tr.members, fld)
        $decl ret2 $if ($call eq_str (f.name, ""))
            ($call err (cx, $call concat ("this trait has no member '", $call concat (fld, "'")), n))
            ($call T.trait_member (tr, fld, $call T.t_var ($call ival (cx.stid))))
      }.ret2,
      $case tr T.t_bot)
}.ret

$decl proj_one $func ($decl cx proto_ctx, $decl tt T.proto_ty, $decl fld "",
    $decl n Pa.proto_node) $match tt (
  $case {$prop tag "block"} {
    $decl f $call T.find_field (tt.fields, fld)
    $decl ret $if ($call not ($call eq_str (f.name, ""))) f.ty {
      $decl p $call T.find_prop (tt.props, fld)
      $decl ret2 $if ($call not ($call eq_str (p.name, ""))) p.ty
          ($call err (cx, $call concat ("block has no field '",
                       $call concat (fld, "'")), n))
    }.ret2
  }.ret,
  // A union is usable wherever all of its members are (§5.1), so a field that
  // every member carries is projectable from the union itself — which is the
  // whole point of every node beginning with the same `line`/`col` prefix.
  // A member without the field reports on its own behalf.
  $case {$prop tag "union"} $call proj_members (cx, tt.members, fld, n, T.t_bot),
  // Projection is the one place a recursive type has to be looked inside.
  $case {$prop tag "rec"}   $call proj_one (cx, $call T.unroll_struct (tt, 0), fld, n),
  // §5.4: a reference reads as its pointee — reached only as a union's member, since
  // `infer_proj_name` reads through a reference target itself.
  $case {$prop tag "ref"}   $call proj_one (cx, $call deref_ty (tt), fld, n),
  // §6: a trait object is read through its members, every one of them: a trait is its
  // members' signatures as written, so every implementation has its shape (TRAITS.md).
  $case {$prop tag "trait"} {
    $decl f   $call T.find_field (tt.members, fld)
    $decl ret $if ($call eq_str (f.name, ""))
        ($call err (cx, $call concat ("this trait has no member '", $call concat (fld, "'")), n))
        ($if ($and $call needs_mut ($call T.tval (f.ty)) $call eq_str (tt.qual, ""))
             ($call err (cx, $call concat ("member '", $call concat (fld,
                 "' needs a mutable receiver, and this trait object is read-only (§4.10, §6)")),
                 n))
             ($call T.trait_member (tt, fld, tt)))
  }.ret,
  // §4.12: an added prop, or else whatever the base has.
  $case {$prop tag "with"} {
    $decl p   $call T.find_prop ($call T.props.val (tt.props), fld)
    $decl ret $if ($call eq_str (p.name, "")) ($call proj_one (cx, $call T.tval (tt.base), fld, n))
                  ($call T.tval (p.ty))
  }.ret,
  // The self-trait placeholder (design point 7): its members are the block's so far.
  $case {$prop tag "var"}
    $if ($call eq_int (tt.id, $call ival (cx.stid))) ($call proj_self (cx, fld, n))
        ($call err (cx, $call concat ("cannot project '.",
            $call concat (fld, $call concat ("' from ", $call T.show (tt)))), n)),
  $case tt ($call err (cx, $call concat ("cannot project '.",
                $call concat (fld, $call concat ("' from ", $call T.show (tt)))), n))
)

$decl is_block_node $func ($decl n Pa.proto_node)
  $match n ($case {$prop tag "block"} true, $case n false)

// §5.3a's owners (DEFER.md): a value projected out of a block literal that is discarded
// may not hold a place one of that block's fields owns. Below, beside the walk it uses.
$fwd owner_check

// §7.6: the root `allocator`'s members are §8's raw-memory intrinsics.
// §8's `$primitives`: the members a projection off the keyword may name, each typed as the
// root block's binding of that name — `root_env` itself, so no binding between here and the
// root stands in for it (§2.1: a keyword cannot be shadowed). Stage 0's
// `builtins.primitives` must list the same names, which a Zig test checks.
// The byte type and `view` are its own (`T.prim_extra`); the rest are the root's names.
$decl prim_members $call strs.cons ("concat", $call strs.cons ("concat_all",
    $call strs.cons ("to_str", $call strs.cons ("int_to_str", $call strs.cons ("from_code",
    $call strs.cons ("read_file", $call strs.cons ("u8", $call strs.cons ("to_u8",
    $call strs.cons ("of_u8", $call strs.cons ("view", $call strs.cons ("str_ptr",
    $call strs.cons ("str_from_ptr", $call strs.cons ("array_ptr", $call strs.cons ("box_ptr",
    $call strs.cons ("unbox", $call strs.cons ("raw_alloc", $call strs.cons ("raw_free",
    $call strs.cons ("array", $call strs.cons ("size_of", $call strs.cons ("array_view",
    $call strs.cons ("list_dir", strs.nil)))))))))))))))))))))
$decl prim_member $func ($decl xs strs.node, $decl n "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, n)) true ($call prim_member (xs.tail, n)),
  $case xs false
)
$decl is_primitives $func ($decl x Pa.proto_node) $match x (
  $case {$prop tag "form"} $call eq_str (x.keyword, "primitives"),
  $case x false
)
$decl infer_primitive $func ($decl cx proto_ctx, $decl n proto_projn) {
  $decl f   $call lookup (root_env, $call prim_key (n.field))
  $decl ret $if ($call prim_member (prim_members, n.field))
      ($if f.ok f.ty ($call T.prim_extra (n.field)).ty)
      ($call err (cx, $call concat ("'", $call concat (n.field,
          "' is not one of $primitives' members (§8)")), n))
}.ret

// `M.f` and `x.f` with a name to the left: the field recorded at its own column, the name's
// plus its length and the dot, with `f`'s site when `M` names a module (`mod_bind`). After a
// longer chain of names (`M.t.f`) the field is recorded with no site, and only in a typed
// index (hover's, signature help's): to `--uses` it stays a projection off something other
// than a name, which rename refuses rather than guess at.
$decl chain_end $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "name"} $call add (n.col, $call len (n.text)),
  $case {$prop tag "proj_name"} {
    $decl e    $call chain_end (n.target)
    $decl ret2 $if ($call lt (e, 0)) -1 ($call add (e, $call add (1, $call len (n.field))))
  }.ret2,
  $case n -1
)
// The site of `t`'s prop `f`, off a value: a prop not written as a literal is an identity in
// the type (`const_of`), and `psites` says where it is written. "" for anything else — a
// field, a literal prop, a member of a union or a trait object.
$decl prop_site $func ($decl cx proto_ctx, $decl t0 T.proto_ty, $decl f "") {
  $decl t   $call T.unroll (t0)
  $decl cv  $match t (
      $case {$prop tag "block"} ($call T.find_prop (t.props, f)).value,
      $case {$prop tag "with"}  ($call T.find_prop (t.props, f)).value,
      $case t $call T.cv_opaque (-1))
  $decl ret $match cv (
      $case {$prop tag "copaque"}
        $if ($call eq_int (cv.id, -1)) ""
            ($call find_pre ($call strs.val (cx.psites), $call psite_key (cv.id))),
      $case cv "")
}.ret
// `tt` is the target's type: a module's member is found by the module's path (`msites`),
// anything else's by its type (`prop_site`).
$decl note_field $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_projn,
                       $decl t T.proto_ty, $decl tt T.proto_ty) {
  $decl tg  n.target
  $decl ret $match tg (
      $case {$prop tag "name"} $if ($call wants (cx, tg.line)) {
        $decl path $call site_find (e, $call mod_pre (tg.text))
        $decl site $if ($call eq_str (path, "")) ($call prop_site (cx, tt, n.field))
                       ($call find_pre ($call strs.val (cx.msites),
                           $call msite_key (path, n.field)))
        $decl ret2 $call note_lc (cx, tg.line,
                       $call add (tg.col, $call add ($call len (tg.text), 1)), n.field, t, site)
      }.ret2 (),
      $case {$prop tag "proj_name"}
        $if ($and $call bval (cx.ityped) $call wants (cx, n.line)) {
          $decl ce   $call chain_end (tg)
          $decl ret2 $if ($call lt (ce, 0)) ()
                         ($call note_lc (cx, n.line, $call add (ce, 1), n.field, t,
                              $call prop_site (cx, tt, n.field)))
        }.ret2 (),
      $case tg ()
    )
}.ret

// ------------------------------------------------------------------ completion
//
// The language server writes `csent`, a name no program binds, where the cursor is; reading
// it records what could stand there instead (`comp_env`), and projecting it what the target
// has (`comp_members`) — each name once, the nearest binding's, and only those starting
// with the word typed so far. LSP's kinds: 2 a method, 3 a function, 5 a field, 6 a value.
$decl comp_on $func ($decl cx proto_ctx)
  $if ($call bval (cx.index))
      ($if ($call bval (cx.quiet)) false
           ($call eq_str ($call sval (cx.file), $call sval (cx.ientry))))
      false
$decl comp_fn $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll ($call deref_ty (t0))
  $decl ret $match t ($case {$prop tag "func"} true, $case {$prop tag "over"} true, $case t false)
}.ret
$decl comp_add $func ($decl cx proto_ctx, $decl nm "", $decl fk "", $decl vk "",
                      $decl t T.proto_ty)
  $if ($and $call starts_at (nm, $call sval (cx.cpre))
            $if ($or $call starts_at (nm, "$") $call eq_str (nm, $call sval (cx.csent))) false
                ($call eq_str ($call find_pre ($call strs.val (cx.comps),
                    $call concat (nm, "\t")), "")))
      ($do ($set cx.comps ($call strs.cons ($call concat (nm, $call concat ("\t", $call concat (
               $if ($call comp_fn (t)) fk vk, $call concat ("\t", $call use_ty (t))))),
               $call strs.val (cx.comps)))) ())
      ()
$decl comp_env $func ($decl cx proto_ctx, $decl e env.node) $match e (
  $case {$prop tag "cons"}
    $do ($call comp_add (cx, e.head.name, "3", "6", e.head.ty)) ($call comp_env (cx, e.tail)),
  $case e ()
)
$decl comp_fields $func ($decl cx proto_ctx, $decl fs T.fields.node) $match fs (
  $case {$prop tag "cons"}
    $do ($call comp_add (cx, fs.head.name, "2", "5", $call T.tval (fs.head.ty)))
        ($call comp_fields (cx, $call T.fields.val (fs.tail))),
  $case fs ()
)
$decl comp_props $func ($decl cx proto_ctx, $decl ps T.props.node) $match ps (
  $case {$prop tag "cons"}
    $do ($call comp_add (cx, ps.head.name, "2", "5", $call T.tval (ps.head.ty)))
        ($call comp_props (cx, $call T.props.val (ps.tail))),
  $case ps ()
)
$decl comp_members $func ($decl cx proto_ctx, $decl t0 T.proto_ty) {
  $decl t   $call T.unroll ($call deref_ty (t0))
  $decl ret $match t (
      $case {$prop tag "block"}
        $do ($call comp_fields (cx, $call T.fields.val (t.fields)))
            ($call comp_props (cx, $call T.props.val (t.props))),
      $case {$prop tag "with"}
        $do ($call comp_props (cx, $call T.props.val (t.props)))
            ($call comp_members (cx, $call T.tval (t.base))),
      $case {$prop tag "trait"} $call comp_fields (cx, $call T.fields.val (t.members)),
      $case t ()
    )
}.ret

$fwd infer_proj_rest
// A prop's value in a type, where `has_prop_t` finds it.
$decl prop_cv_t $func ($decl t T.proto_ty, $decl fld "") $match t (
  $case {$prop tag "block"} ($call T.find_prop (t.props, fld)).value,
  $case {$prop tag "with"} {
    $decl p   $call T.find_prop ($call T.props.val (t.props), fld)
    $decl ret $if ($call eq_str (p.name, "")) ($call prop_cv_t ($call T.tval (t.base), fld)) p.value
  }.ret,
  $case {$prop tag "rec"} $call prop_cv_t ($call T.unroll_struct (t, 0), fld),
  $case {$prop tag "ref"} $call prop_cv_t ($call deref_ty (t), fld),
  $case t ($call T.cv_opaque (-1))
)
// A projection reaching a `$prop` whose prototype read a shared generic (`gprotos`) is
// where lowering lowers that member and refuses the read, so the read is reported here —
// once, and only from code lowering always lowers: outside every shared body (whose members
// are lowered only when reached) and every type-only position.
$decl diag_in $func ($decl xs Pa.diags.node, $decl d Pa.proto_diag) $match xs (
  $case {$prop tag "cons"}
    $if ($and $and $call eq_int (xs.head.line, d.line)
              $and $call eq_int (xs.head.col, d.col) $call eq_str (xs.head.msg, d.msg)
              $call eq_str (xs.head.file, d.file))
        true ($call diag_in ($call Pa.diags.val (xs.tail), d)),
  $case xs false
)
$decl gp_say $func ($decl cx proto_ctx, $decl t T.proto_ty, $decl fld "") $match cx.gprotos (
  $case {$prop tag "cons"}
    $if ($and $call eq_int ($call ival (cx.gshare), 0) $call eq_int ($call ival (cx.tonly), 0)) {
      $decl id   $call opaque_id ($call prop_cv_t (t, fld))
      $decl g    $if ($call lt (-1, id)) ($call find_gp ($call gp_list.val (cx.gprotos), id))
                     proto_gp
      $decl ret2 $if ($and $call lt (-1, g.id) $call not ($call bval (cx.quiet)))
          ($if ($call diag_in ($call Pa.diags.val (cx.errs), g.d)) ()
               ($do ($set cx.errs ($call Pa.diags.cons (g.d, cx.errs))) ()))
          ()
    }.ret2 (),
  $case {} ()
)
$decl infer_proj_name $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_projn)
  $if ($call is_primitives (n.target)) ($call infer_primitive (cx, n))
      ($call infer_proj_rest (cx, e, n))
$decl infer_proj_rest $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_projn) {
  $decl pj  $if ($and $call is_blocklit (n.target) $call not ($call bval (cx.index)))
                ($do ($set cx.pjline n.target.line)
                ($do ($set cx.pjcol n.target.col) ($do ($set cx.pjfld n.field) ()))) ()
  $decl t   $call deref_ty ($call infer (cx, e, n.target))
  $decl pjx $set cx.pjline -1
  $decl oc  $call owner_check (cx, n)
  $decl ret $if ($call T.same (t, T.ffi_alloc))
      ($if ($call eq_str (n.field, "alloc")) ralloc_t
      ($if ($call eq_str (n.field, "free")) rfreen_t
      ($if ($call eq_str (n.field, "defer_at")) rdefer_t
           ($call err (cx, $call concat ("the root allocator has no member '",
                $call concat (n.field, "'; it has alloc, free and defer_at (§7.6)")), n)))))
      ($call proj_one (cx, t, n.field, n))
  $decl gp  $call gp_say (cx, t, n.field)
  $decl ix  $if ($call bval (cx.index))
                ($do ($call note_field (cx, e, n, ret, t))
                     ($if ($and $call eq_str (n.field, $call sval (cx.csent)) $call comp_on (cx))
                          ($call comp_members (cx, t)) ())) ()
}.ret

// §5.1's common prefix by position: each member's item, joined — a group joined with a
// shorter one keeps both (§3.6), and `.n` reads what both have.
$fwd index_of
$decl index_members $func ($decl cx proto_ctx, $decl ms T.tys.node, $decl n proto_proji,
                           $decl acc T.proto_ty) $match ms (
  $case {$prop tag "cons"}
    $call index_members (cx, $call T.tys.val (ms.tail), n,
        $call T.join (acc, $call index_of (cx, $call deref_ty ($call T.tval (ms.head)), n))),
  $case ms acc
)
$decl index_of $func ($decl cx proto_ctx, $decl tt T.proto_ty, $decl n proto_proji) $match tt (
  $case {$prop tag "group"}
    $if ($and $call lt (0, n.index) $call not ($call lt ($call T.tys.length (tt.items,
        0), n.index)))
        ($call T.tys.nth (tt.items, $call sub (n.index, 1)))
        ($call err (cx, "group index is out of range", n)),
  $case {$prop tag "union"} ($call index_members (cx, $call T.tys.val (tt.members), n, T.t_bot)),
  $case tt ($call err (cx, $call concat ("cannot index into ", $call T.show (tt)), n))
)

$decl infer_proj_index $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_proji) {
  $decl tt $call T.with_base ($call deref_ty ($call infer (cx, e, n.target)))
  $decl ret $match tt (
      $case {$prop tag "group"}
        $if ($and $call lt (0, n.index) $call not ($call lt ($call T.tys.length (tt.items,
            0), n.index)))
            ($call T.tys.nth (tt.items, $call sub (n.index, 1)))
            ($call err (cx, "group index is out of range", n)),
      // §4.8: an overload is its group of candidates, and `x.i` names one.
      $case {$prop tag "over"}
        $if ($and $call lt (0, n.index) $call not ($call lt ($call T.tys.length (tt.cands,
            0), n.index)))
            ($call T.tys.nth (tt.cands, $call sub (n.index, 1)))
            ($call err (cx, "overload index is out of range", n)),
      $case {$prop tag "union"} ($call index_of (cx, tt, n)),
      $case tt ($call err (cx, $call concat ("cannot index into ", $call T.show (tt)), n))
    )
}.ret

// §5.3a's closure clause: "A `$func` literal that captures a frame reference is
// itself frame-bound, so a closure cannot carry one out either (§7.3)."
//
// §7.3 keeps captures out of the function *type* — that is what makes every
// function value two words — so the fact has to be recorded on the type by
// hand, and `t_func`'s `frame` flag is where. What a literal captures is the
// free names of its body, less the names bound inside it and less its own
// parameters; `Pa.bound_names` is deliberately scope-blind, so a name both
// captured and shadowed deeper in is missed rather than wrongly reported.
$decl param_names $func ($decl ps Pa.nodes.node, $decl acc Pa.pstrs.node) $match ps (
  $case {$prop tag "cons"} {
    $decl nm $if ($call is_form (ps.head, "decl"))
                 ($call name_of ($call op (ps.head, 0))) ""
    $decl a2  $if ($call eq_str (nm, "")) acc ($call Pa.pstrs.cons (nm, acc))
    $decl ret $call param_names ($call Pa.nodes.val (ps.tail), a2)
  }.ret,
  $case ps acc
)

$decl caps_frame $func ($decl cx proto_ctx, $decl e env.node, $decl ns Pa.pstrs.node,
                        $decl skip Pa.pstrs.node) $match ns (
  $case {$prop tag "cons"} {
    // A global is no capture: it is read where it is, a static, and holding one of its places
    // holds nothing that can end (A0 is about age).
    $decl f       $if ($call Pa.mem_pstr (skip, ns.head)) ($call found (false, T.t_bot))
                      ($call lookup_local (e, ns.head))
    $decl hit     $if f.ok ($call T.frame_bound (f.ty, 0)) false
    $decl ret     $if hit true ($call caps_frame (cx, e, $call Pa.pstrs.val (ns.tail), skip))
  }.ret,
  $case ns false
)

// §4.16 rule 2: "C callbacks must be capture-free." §7.3 keeps captures out of
// the type, so the rule is stated on the *expression* in the argument position —
// it "holds when the compiler can see which `$func` literal the value came from,
// and a closure arriving through a mutable function slot is rejected because it
// cannot be seen". Everything below is that sentence made mechanical.
$decl in_strs $func ($decl xs strs.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head, n)) true ($call in_strs (xs.tail, n)),
  $case xs false
)

// §4.13: `$traitsof e` makes a trait object referring to `e`, or — when `e` is not a name
// or a reference — to fresh frame storage holding its value, as `$new e` would. Its type is
// `e`'s props' signatures with `e`'s own type abstracted as `Self`.
// Whether the object made is frame-bound (§5.3a): a reference has its own kind; a name
// bound in a function frame is frame — a global, one `is_glob` finds in scope, is not;
// anything else is `$new`'s frame storage there.
$decl traitsof_frame $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                            $decl t0 T.proto_ty) $match t0 (
  $case {$prop tag "ref"} ($call not ($call T.is_alloc (t0.kind))),
  $case t0 $if ($call eq_int ($call ival (cx.fdepth), 0)) false
      ($match x (
          $case {$prop tag "name"} ($call not ($call is_glob (e, x.text))),
          $case x true))
)

// §6's coercion makes a trait object referring to the value, so a value that is not
// already one must be referable — a name or a reference — since §5.4 never turns a value
// into storage implicitly. "" when the coercion is fine or is not one.
$decl coerce_why $func ($decl x Pa.proto_node, $decl raw T.proto_ty, $decl want T.proto_ty) {
  $decl v   $call deref_ty (raw)
  $decl ret $if ($and $call T.is_trait (want) $call not ($call T.is_trait (v)))
      ($match raw (
          $case {$prop tag "ref"} "",
          $case raw $match x (
              $case {$prop tag "name"} "",
              $case x "a trait object refers to its value, so this must be a name or a reference (§6); $traitsof makes one from an expression"
            )
        ))
      ""
}.ret

// Both below, beside the helpers they need.
$fwd infer_traitsof_of
$fwd infer_traitsof_ty

$decl self_trait_at $func ($decl cx proto_ctx, $decl x Pa.proto_node) $match x (
  $case {$prop tag "name"}
    $if ($call eq_str ($call sval (cx.stname), "")) false
        ($call eq_str (x.text, $call sval (cx.stname))),
  $case x false
)

$decl infer_traitsof $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form)
  $if ($call self_trait_at (cx, $call op (n, 0)))
      ($do ($set cx.stuse true) ($call T.t_var ($call ival (cx.stid))))
      ($call infer_traitsof_of (cx, e, n))

// Whether `id` is a specialisation's placeholder still in the memo, and the trait
// placeholder already recorded for it, or -1.
$decl memo_has_var $func ($decl xs memo_list.node, $decl id 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int ($call var_id (xs.head.ty), id)) true ($call memo_has_var (xs.tail, id)),
  $case xs false
)
$decl rt_for $func ($decl xs st_pairs.node, $decl ph 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.ph, ph)) xs.head.rt ($call rt_for (xs.tail, ph)),
  $case xs -1
)
$decl spec_self_trait $func ($decl cx proto_ctx, $decl ph 0) {
  $decl have $call rt_for ($call st_pairs.val (cx.strps), ph)
  $decl rt   $if ($call lt (-1, have)) have ($call fresh (cx))
  $decl put  $set cx.strps ($if ($call lt (-1, have)) ($call st_pairs.val (cx.strps))
                 ($call st_pairs.cons ($call st_pair (ph, rt), cx.strps)))
  $decl ret  $call T.t_var (rt)
}.ret

$decl infer_traitsof_of $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl x   $call op (n, 0)
  $decl t0  $call infer (cx, e, x)
  $decl t   $call deref_ty (t0)
  $decl pv  $call var_id (t)
  $decl ret $if ($and $call lt (-1, pv) $call memo_has_var ($call eval_memo (cx.memo), pv))
      ($call spec_self_trait (cx, pv)) ($call infer_traitsof_ty (cx, e, x, t0, t, n))
}.ret

$decl infer_traitsof_ty $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                               $decl t0 T.proto_ty, $decl t T.proto_ty, $decl n proto_form) {
  $decl fr  $call traitsof_frame (cx, e, x, t0)
  // §6: "one made from `$mut` storage is mutable".
  $decl tr  $call T.tval (t0)
  $decl q   $match tr ($case {$prop tag "ref"} ($if ($call eq_str (tr.qual, "mut")) "mut" ""),
                       $case tr "")
  $decl tt  $call T.trait_of (t, fr, q)
  $decl ret $if ($call T.is_trait (tt)) tt
      ($call err (cx, $call concat ("$traitsof needs a block, found ", $call T.show (t)), n))
}.ret

// §4.12: every member the trait describes, each at a subtype of the trait's member type.
// No defaults, so a missing member is an error.
$decl impl_members $func ($decl cx proto_ctx, $decl ms T.fields.node, $decl ps T.props.node,
    $decl tr T.proto_ty, $decl rt T.proto_ty, $decl n proto_form) $match ms (
  $case {$prop tag "cons"} {
    $decl nm   ms.head.name
    $decl p    $call T.find_prop (ps, nm)
    $decl want $call T.trait_member (tr, nm, tr)
    $decl chk  $if ($call eq_str (p.name, ""))
        ($call err (cx, $call concat ("this $impl does not implement '", $call concat (nm,
            "', and a trait has no defaults (§4.12)")), n))
        ($if ($call T.sub ($call T.tval (p.ty), want)) T.t_unit
             ($do ($call T.explain ($call T.tval (p.ty), want))
                  ($call err (cx, $call concat ("member '", $call concat (nm, $call concat (
                      "' of this $impl is ", $call concat ($call T.show ($call T.tval (p.ty)),
                      $call concat (", but the trait wants ", $call T.show (want)))))), n))))
    $decl ret  $call impl_members (cx, $call T.fields.val (ms.tail), ps, tr, rt, n)
  }.ret,
  $case ms T.t_unit
)

// ...and nothing else, and nothing the base already binds (§4.1).
$decl impl_extras $func ($decl cx proto_ctx, $decl ps T.props.node, $decl ms T.fields.node,
    $decl bt T.proto_ty, $decl n proto_form) $match ps (
  $case {$prop tag "cons"} {
    $decl nm   ps.head.name
    $decl chk  $if ($call T.binds_name (bt, nm))
        ($call err (cx, $call concat ("'", $call concat (nm,
            "' is already bound by the $impl's base, so this binds it twice (§4.1)")), n))
        ($if ($call eq_str (($call T.find_field (ms, nm)).name, ""))
             ($call err (cx, $call concat ("'", $call concat (nm,
                 "' is not a member of the trait this $impl implements (§4.12)")), n))
             T.t_unit)
    $decl ret  $call impl_extras (cx, $call T.props.val (ps.tail), ms, bt, n)
  }.ret,
  $case ps T.t_unit
)

// §4.12: `$impl x trait override` is `x`'s value at `x`'s type with `override`'s props
// added. `trait` is type-only (§5.7). The override's receiver is the result, which is why
// its block is told the base before it is typed.
//
// The trait may name the `$decl` in progress, F-bounded — `$prop eq $func ($decl o u)` in
// `$decl u $impl s ($traitsof { … }) { … }` — and there the name is still §5.5's placeholder,
// which nothing else solves before the members are checked against it. Its answer is the
// `$impl`'s own type, so the trait is checked with that in its place (`self_ph`).
$decl infer_impl $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl ov  $call op (n, 2)
  $decl sp  $call P.span_of (ov)
  // Read first: typing the base or the trait may claim a receiver of its own.
  $decl mine $and $call P.not ($call eq_str ($call sval (cx.rname), ""))
                 $and $call eq_int ($call ival (cx.rline), sp.line)
                  $call eq_int ($call ival (cx.rcol), sp.col)
  $decl self_ph $if mine
                    ($call var_id ($call T.tval (($call lookup (e, $call sval (cx.rname))).ty))) -1
  $decl bt  $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl tr0 $call T.tval ($call type_only (cx, e, $call op (n, 1)))
  $decl sb  $do ($set cx.rbase bt) ($do ($set cx.rbline sp.line)
                ($do ($set cx.rbcol sp.col) ($set cx.rbov false)))
  $decl ot  $call T.tval ($call infer (cx, e, ov))
  // An empty override is `{}`, a block with no props; `()` is taken as one too.
  $decl ok  $match ot (
      $case {$prop tag "block"} ($call T.fields.is_nil ($call T.fields.val (ot.fields))),
      $case {$prop tag "unit"}  true,
      $case ot false
    )
  $decl ps  $match ot ($case {$prop tag "block"} ($call T.props.val (ot.props)), $case ot T.props.nil)
  $decl rt  $call T.impl_ty (bt, ps)
  $decl tr  $if ($call lt (-1, self_ph)) ($call T.subst (tr0, self_ph, rt)) tr0
  $decl ret $if ($call not (ok))
      ($call err (cx, "an $impl's override is a block of props only (§4.12)", n))
      ($match tr (
          $case {$prop tag "trait"} {
            $decl ms   $call T.fields.val (tr.members)
            $decl a    $call impl_members (cx, ms, ps, tr, rt, n)
            $decl b    $call impl_extras (cx, ps, ms, bt, n)
            $decl ret2 rt
          }.ret2,
          $case tr ($call err (cx, $call concat ("an $impl implements a trait, and this is ",
              $call concat ($call T.show (tr), " — write $traitsof (§4.12)")), n))
        ))
}.ret

// The first name a `$func` literal captures, or "". A free name of the body is a
// capture unless the literal binds it — a parameter, or a `$decl` inside — or it
// is a **global**: a file top-level `$decl` in scope where the literal is written
// (`is_glob`), or a root-block intrinsic where it is read (`root_named`), which §7.3 reaches
// through a static rather than through the environment word.
$decl first_cap $func ($decl cx proto_ctx, $decl e env.node, $decl ns Pa.pstrs.node,
                       $decl skip Pa.pstrs.node) $match ns (
    $case {$prop tag "cons"} {
      $decl nm ns.head
      $decl ok $if ($or $call Pa.mem_pstr (skip, nm) $call is_glob (e, nm))
                   true
                   ($call root_named (e, nm))
      $decl ret  $if ok ($call first_cap (cx, e, $call Pa.pstrs.val (ns.tail), skip)) nm
    }.ret,
    $case ns ""
  )

$decl lit_caps $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node) {
  $decl ps   $call group_items ($call op (n, 0))
  $decl free $call Pa.free_names ($call op (n, 1), Pa.pstrs.nil)
  $decl shad $call Pa.bound_names ($call op (n, 1), $call param_names (ps, Pa.pstrs.nil))
  $decl ret  $call first_cap (cx, e, free, shad)
  $decl fr1  $call Pa.pstrs.free (free)
  $decl fr2  $call Pa.pstrs.free (shad)
}.ret

// "Can the compiler see which `$func` literal this came from?" A literal, yes. A
// name bound to one by a `$decl`, yes — `cffns` is that set. Anything else is no,
// and that is the whole of what rule 2 rejects: a call's result, a projection, a
// read through a `$mut` slot. There is no partial answer, which is the point —
// captures are by copy and static per literal, so seeing the literal is seeing
// the captured set.
$decl cb_ok $func ($decl cx proto_ctx, $decl e env.node, $decl a Pa.proto_node) $match a (
  $case {$prop tag "form"}
    $if ($call eq_str (a.keyword, "func")) ($call eq_str ($call lit_caps (cx, e, a), "")) false,
  $case {$prop tag "name"} {
    $decl f $call find_fnlit_id ($call fnlit_list.val (cx.cffns), $call cf_named (e, a.text))
    $decl ret $if ($call eq_str (f.name, "")) false
                ($call eq_str ($call lit_caps (cx, f.env, f.lit), ""))
  }.ret,
  $case a false
)

$decl cb_why $func ($decl cx proto_ctx, $decl e env.node, $decl a Pa.proto_node) $match a (
  $case {$prop tag "form"}
    $if ($call eq_str (a.keyword, "func"))
        ($call concat ("it captures ", $call lit_caps (cx, e, a)))
        "the compiler cannot see which $func literal it is",
  $case {$prop tag "name"} {
    $decl f $call find_fnlit_id ($call fnlit_list.val (cx.cffns), $call cf_named (e, a.text))
    $decl ret $if ($call eq_str (f.name, ""))
                ($call concat (a.text, " is not a $decl of a $func literal"))
                ($call concat (a.text, $call concat (" captures ",
                    $call lit_caps (cx, f.env, f.lit))))
  }.ret,
  $case a "the compiler cannot see which $func literal it is"
)

$decl is_fn_ty $func ($decl t T.proto_ty) $match t ($case {$prop tag "func"} true, $case t false)

$decl tys_head $func ($decl ts T.tys.node) $match ts (
  $case {$prop tag "cons"} ($call T.tval (ts.head)),
  $case ts T.t_bot
)

$decl tys_rest $func ($decl ts T.tys.node) $match ts (
  $case {$prop tag "cons"} ($call T.tys.val (ts.tail)),
  $case ts T.tys.nil
)

// Applied only where the callee is an extern, because it is only there that §7.3's
// pair has nowhere to go — an ordinary morphl call carries the environment word.
$decl chk_cbs $func ($decl cx proto_ctx, $decl e env.node, $decl ts T.tys.node,
                     $decl as Pa.nodes.node)
  $match as (
    $case {$prop tag "cons"} {
      $decl pt  $call deref_ty ($call tys_head (ts))
      $decl bad $if ($call is_fn_ty (pt)) ($call not ($call cb_ok (cx, e, as.head))) false
      $decl rep $if bad ($call err (cx,
                    $call concat ("a callback passed to C must be capture-free (§4.16 rule 2): ",
                        $call cb_why (cx, e, as.head)), as.head)) T.t_unit
      $decl ret   $call chk_cbs (cx, e, $call tys_rest (ts), $call Pa.nodes.val (as.tail))
    }.ret,
    $case as T.t_unit
  )

$decl extern_callee $func ($decl cx proto_ctx, $decl c Pa.proto_node) $match c (
  $case {$prop tag "name"} ($call in_strs ($call strs.val (cx.extnames), c.text)),
  $case {$prop tag "form"} ($call eq_str (c.keyword, "extern")),
  $case c false
)

// §5.3a: "A frame-bound type may not appear in a function's result, and a
// frame-bound value may not be written into storage that is not itself
// frame-bound." That is the whole rule — a structural check on types already
// inferred, with nothing to solve.
//
// The fix is always the same, so the message says it: make the storage
// `$alloc` (§4.2a). It cannot yet name the `$new` the reference came from,
// which §5.3a asks for; that needs provenance the type does not carry.
// A parameter's mark reaching an escape point is not an error here: it makes that
// parameter escape, and the caller is checked instead (§5.3a, `arg_escapes`).
// The marks a function's result carries: its parameters it borrows (§5.3a).
$decl note_borrows $func ($decl cx proto_ctx, $decl t T.proto_ty)
  $if ($call lt (0, $call ival (cx.nmark)))
      ($set cx.brwd ($call T.ci_union ($call T.marks_of (t, T.cints.nil),
          $call T.cints.val (cx.brwd))))
      ($call T.cints.val (cx.brwd))

$decl note_marks $func ($decl cx proto_ctx, $decl t T.proto_ty)
  $if ($call lt (0, $call ival (cx.nmark)))
      ($set cx.escd ($call T.ci_union ($call T.marks_of (t, T.cints.nil),
          $call T.cints.val (cx.escd))))
      ($call T.cints.val (cx.escd))

$decl escapes $func ($decl cx proto_ctx, $decl t T.proto_ty, $decl what "",
                     $decl n Pa.proto_node)
  $if ($call T.frame_bound (t, 0))
      ($call err (cx, $call concat (what, $call concat (" holds frame storage (",
           $call concat ($call T.show_frame ($call T.first_frame (t, 0)),
           "), which cannot outlive the scope its $new made it in. Write $alloc there instead (§4.2a, §5.3a)"))), n))
      ($do ($call note_marks (cx, t)) t)

// The mark of parameter `i` of the function whose body is at depth `d`.
$decl pmark $func ($decl d 0, $decl i 0) $call add ($call mul (d, 64), i)

$decl mres       $func ($decl en env.node, $decl k 0, $decl sr 0, $decl up 0, $decl fk "")
  { $decl env en  $decl n k  $decl ser sr  $decl outer up  $decl key fk }
$decl proto_mres $call mres (env.nil, 0, 0, 0, "")

$decl fn_key_of $func ($decl cx proto_ctx, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call Pa.site_key ($call sval (cx.file), sp.line, sp.col)
}.ret
// Whether `n`'s key is among `xs`, or is `k`, without making it (`Pa.site_is`).
$decl in_sites $func ($decl xs strs.node, $decl f "", $decl l 0, $decl c 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call Pa.site_is (xs.head, f, l, c)) true ($call in_sites (xs.tail, f, l, c)),
  $case xs false
)
$decl has_site $func ($decl cx proto_ctx, $decl xs strs.node, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call in_sites (xs, $call sval (cx.file), sp.line, sp.col)
}.ret
$decl site_of $func ($decl cx proto_ctx, $decl k "", $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call Pa.site_is (k, $call sval (cx.file), sp.line, sp.col)
}.ret

// A body starts: it takes the next serial and becomes the current one, and — only if it
// marked a parameter, since only then can a mark name it — joins the stack under its key.
$decl open_body $func ($decl cx proto_ctx, $decl e env.node, $decl k 0, $decl fn Pa.proto_node) {
  $decl up  $call ival (cx.curfn)
  $decl sr  $call add ($call ival (cx.fser), 1)
  $decl a   $set cx.fser sr
  $decl b   $set cx.curfn sr
  $decl fk  $if ($call lt (0, k)) ($call fn_key_of (cx, fn)) ""
  $decl c   $set cx.fstack ($if ($call lt (0, k))
                ($call fframes.cons ($call fframe (sr, $call add ($call ival (cx.fdepth), 1), fk),
                    cx.fstack))
                ($call fframes.val (cx.fstack)))
  $decl ret $call mres (e, k, sr, up, fk)
}.ret


// §5.3a: each parameter whose type can carry something frame-bound is rebound, for the
// body, at its type marked with the parameter (`T.mark_deep`). The function's own type
// keeps the unmarked ones.
$decl mark_params $func ($decl cx proto_ctx, $decl ps Pa.nodes.node, $decl ts T.tys.node,
    $decl e env.node, $decl i 0, $decl k 0, $decl fn Pa.proto_node) $match ps (
  $case {$prop tag "cons"} $match ts (
      $case {$prop tag "cons"} {
        $decl nm   $if ($call is_form (ps.head, "decl")) ($call name_of ($call op (ps.head, 0))) ""
        $decl t    $call T.tval (ts.head)
        $decl ok   $if ($call eq_str (nm, "")) false ($call T.markable (t))
        $decl e2   $if ok ($call bind (e, nm, $call T.mark_deep (t,
                       $call pmark ($call add ($call ival (cx.fdepth), 1), i)))) e
        $decl ret2 $call mark_params (cx, $call Pa.nodes.val (ps.tail), $call T.tys.val (ts.tail),
                       e2, $call add (i, 1), $if ok ($call add (k, 1)) k, fn)
      }.ret2,
      $case ts {
        $decl c    $set cx.nmark ($call add ($call ival (cx.nmark), k))
        $decl ret2 $call open_body (cx, e, k, fn)
      }.ret2
    ),
  $case ps {
    $decl c   $set cx.nmark ($call add ($call ival (cx.nmark), k))
    $decl ret $call open_body (cx, e, k, fn)
  }.ret
)

// This function's escaping parameters out of what has reached an escape point, removed
// from it: an outer function's marks stay for that function to take.
$decl esc_split $func ($decl xs T.cints.node, $decl d 0, $decl mine T.cints.node,
    $decl rest T.cints.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int ($call div (xs.head, 64), d))
        ($call esc_split ($call T.cints.val (xs.tail), d,
            $call T.cints.cons ($call sub (xs.head, $call mul (d, 64)), mine), rest))
        ($call esc_split ($call T.cints.val (xs.tail), d, mine,
            $call T.cints.cons (xs.head, rest))),
  $case xs { $decl own mine  $decl others rest }
)

// Borrows are kept in a function type's `esc` beside its escapes, as `64 + i` for "the
// result borrows parameter `i`": a mark's parameter index is below 64 (`pmark`), so
// nothing that asks whether `i` escapes can mistake one for the other.
$decl brw_take $func ($decl cx proto_ctx, $decl d 0) {
  $decl sp  $call esc_split ($call T.cints.val (cx.brwd), d, T.cints.nil, T.cints.nil)
  $decl put $set cx.brwd sp.others
  $decl ret sp.own
}.ret

$decl with_brw $func ($decl es T.cints.node, $decl bs T.cints.node) $match bs (
  $case {$prop tag "cons"}
    $call with_brw ($if ($call T.ci_mem (es, $call add (64, bs.head))) es
                        ($call T.cints.cons ($call add (64, bs.head), es)),
        $call T.cints.val (bs.tail)),
  $case bs ($call T.ci_sort (es, T.cints.nil))
)

$decl esc_take $func ($decl cx proto_ctx, $decl d 0) {
  $decl sp  $call esc_split ($call T.cints.val (cx.escd), d, T.cints.nil, T.cints.nil)
  $decl put $set cx.escd sp.others
  $decl ret $call T.ci_sort (sp.own, T.cints.nil)
}.ret

// What a `$func` literal's captures carry, by the same free-names walk as `caps_frame`.
$decl caps_marks $func ($decl cx proto_ctx, $decl e env.node, $decl ns Pa.pstrs.node,
                        $decl skip Pa.pstrs.node, $decl acc T.cints.node) $match ns (
  $case {$prop tag "cons"} {
    $decl skipped $call Pa.mem_pstr (skip, ns.head)
    $decl f       $if skipped ($call found (false, T.t_bot)) ($call lookup (e, ns.head))
    $decl a2      $if f.ok ($call T.marks_of ($call T.tval (f.ty), acc)) acc
    $decl ret     $call caps_marks (cx, e, $call Pa.pstrs.val (ns.tail), skip, a2)
  }.ret,
  $case ns acc
)

// §5.3a at the end of a `$func`, shared by the three places one is typed (`infer_func`,
// `infer_rec_func`, `infer_fwd_body`) — a rule put in only some of them has looked like a
// no-op here before. The result is an escape point; the parameters whose marks reached
// any escape point in the body are this function's `esc`; and its own marks are removed
// from what it hands on, or they would name whatever is typed at this depth next.
$fwd arg_escapes_at

// Whether passing this argument to an escaping parameter could matter: it is frame-bound,
// or it may carry a parameter's mark.
$decl may_escape $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
    $decl raw T.proto_ty, $decl want T.proto_ty)
  $if ($call T.frame_bound (raw, 0)) true
  ($if ($and $call T.is_trait (want) $call not ($call T.is_trait ($call deref_ty (raw))))
       ($call traitsof_frame (cx, e, x, raw))
  ($if ($call lt (0, $call ival (cx.nmark)))
       ($call not ($call T.cints.is_nil ($call T.marks_of (raw, T.cints.nil)))) false))

// The calls recorded against this function (its placeholder result `id`), checked now
// its escaping parameters are known. A call made in this body or one nested in it may
// make this function's own parameters escape, which can enlarge the set — so this runs
// to a fixed point, each call checked once. One made elsewhere — another `$fwd` member
// that has already closed — is still refused if frame-bound, but its parameters' marks
// have nobody left to attribute them to, so they are not noted.
// Whether the body with this serial is still open.
$decl ser_open $func ($decl xs fframes.node, $decl sr 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.ser, sr)) true ($call ser_open (xs.tail, sr)),
  $case xs false
)

$decl frame_at $func ($decl xs fframes.node, $decl d 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.depth, d)) xs.head ($call frame_at (xs.tail, d)),
  $case xs proto_fframe
)

$decl pop_frame $func ($decl xs fframes.node) $match xs (
  $case {$prop tag "cons"} ($call fframes.val (xs.tail)),
  $case xs xs
)

$decl in_prog $func ($decl xs hint_list.node, $decl nm "", $decl id 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.j, id) $call eq_str (xs.head.key, nm)) true
        ($call in_prog (xs.tail, nm, id)),
  $case xs false
)

$decl drop_prog $func ($decl xs hint_list.node, $decl id 0, $decl acc hint_list.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_prog (xs.tail, id,
        $if ($call eq_int (xs.head.j, id)) acc ($call hint_list.cons (xs.head, acc))),
  $case xs acc
)

$decl callee_name $func ($decl n Pa.proto_node) $match n ($case {$prop tag "name"} n.text, $case n "")

$decl has_hint $func ($decl xs hint_list.node, $decl k "", $decl j 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_str (xs.head.key, k) $call eq_int (xs.head.j, j)) true
        ($call has_hint (xs.tail, k, j)),
  $case xs false
)

// Each mark a deferred argument carries goes to its function: noted as usual while that
// body is open, or kept as a hint for the next typing of the block once it has closed —
// a `$fwd` member that called a later one, or a body nested in one.
$decl route_marks $func ($decl cx proto_ctx, $decl ms T.cints.node, $decl stk fframes.node)
    $match ms (
  $case {$prop tag "cons"} {
    $decl m    ms.head
    $decl dd   $call div (m, 64)
    $decl fr   $call frame_at (stk, dd)
    $decl j    $call sub (m, $call mul (dd, 64))
    $decl open $call ser_open ($call fframes.val (cx.fstack), fr.ser)
    $decl put  $if open ($set cx.escd ($call T.ci_union ($call T.cints.cons (m, T.cints.nil),
                   $call T.cints.val (cx.escd))))
                   ($call T.cints.val (cx.escd))
    $decl h    $set cx.hints ($if ($or $or open $call eq_str (fr.key, "")
                                       $call has_hint (cx.hints, fr.key, j))
                                  ($call hint_list.val (cx.hints))
                                  ($call hint_list.cons ($call hint_ent (fr.key, j), cx.hints)))
    $decl ret  $call route_marks (cx, $call T.cints.val (ms.tail), stk)
  }.ret,
  $case ms 0
)

// The calls recorded against this function (its placeholder result `id`), checked now
// its escaping parameters are known: a frame-bound argument to one is refused, and what
// the argument carries is routed (`route_marks`). That can enlarge the set — a self-call
// passing the function's own parameter on — so `pesc_fix` runs this to a fixed point,
// each call checked once.
$decl pesc_run $func ($decl cx proto_ctx, $decl xs pesc_list.node, $decl id 0,
    $decl mine T.cints.node, $decl keep pesc_list.node) $match xs (
  $case {$prop tag "cons"} {
    $decl x    xs.head
    $decl due  $if ($call eq_int (x.id, id)) ($call T.ci_mem (mine, x.i)) false
    $decl chk  $if due
                   ($call arg_escapes_at (cx, $call env.val (x.env), x.x, x.raw, x.want,
                       $call add (x.i, 1), false, -1))
                   x.raw
    $decl rt   $if due ($call route_marks (cx, $call T.marks_of (x.raw, T.cints.nil), x.stk)) 0
    $decl ret2 $call pesc_run (cx, $call pesc_list.val (xs.tail), id, mine,
                   $if due keep ($call pesc_list.cons (x, keep)))
  }.ret2,
  $case xs ($set cx.pesc keep)
)

// Whether any recorded call is due: `pesc_run` rebuilds the list it keeps, and most closing
// functions have none of it, so the rebuild re-made every pending call at every close —
// 28 MB of a self-emit, and 120 MB once its closure held `std/str` (PERF.md, 2026-11-29).
$decl pesc_any $func ($decl xs pesc_list.node, $decl id 0, $decl mine T.cints.node) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.id, id) $call T.ci_mem (mine, xs.head.i)) true
        ($call pesc_any ($call pesc_list.val (xs.tail), id, mine)),
  $case xs false
)

$decl pesc_fix $func ($decl cx proto_ctx, $decl id 0, $decl d 0, $decl mine T.cints.node) {
  $decl run  $if ($call pesc_any ($call pesc_list.val (cx.pesc), id, mine))
                 ($call pesc_run (cx, $call pesc_list.val (cx.pesc), id, mine, pesc_list.nil))
                 ($call pesc_list.val (cx.pesc))
  $decl more $call esc_take (cx, d)
  $decl all  $call T.ci_sort ($call T.ci_union (more, mine), T.cints.nil)
  $decl ret  $if ($call T.cints.is_nil (more)) mine ($call pesc_fix (cx, id, d, all))
}.ret

// What earlier typings of this block found about this function's parameters too late.
$decl hints_for $func ($decl xs hint_list.node, $decl k "", $decl acc T.cints.node) $match xs (
  $case {$prop tag "cons"}
    $call hints_for (xs.tail, k, $if ($call eq_str (xs.head.key, k))
        ($call T.ci_union ($call T.cints.cons (xs.head.j, T.cints.nil), acc)) acc),
  $case xs acc
)

// ------------------------------------------- §5.3a: own places, borrowed places
//
// A frame reference is a *place* (§7.6): storage in the activation that made it. A place
// that came in — through a parameter, a capture, or a name in an enclosing frame, the
// file's top level included — is **borrowed**; one this activation's own `$new` made is
// **own**. A function may return a borrowed place but not an own one, and a tail call,
// which ends the activation (§7.7), may not pass an own one.
//
// Which places are own is a question about the *source*, so it is answered by a walk over
// a function's body (`owns_x`) rather than by the type: a type says a value holds a place
// and not whose. The one type fact the walk needs — does this call's result, or this
// argument as passed, contain a place — is recorded by inference as it goes (`placed`).
// The walk errs one way only: anything it cannot see through counts as own, so it can
// refuse a valid program but never accept a dangling one.

$decl note_placed $func ($decl cx proto_ctx, $decl n Pa.proto_node, $decl t T.proto_ty)
  $if ($call T.frame_bound (t, 0))
      ($set cx.placed ($call strs.cons ($call fn_key_of (cx, n), $call strs.val (cx.placed))))
      ($call strs.val (cx.placed))

$decl placed_at $func ($decl cx proto_ctx, $decl n Pa.proto_node)
  $call has_site (cx, $call strs.val (cx.placed), n)

// What the walk knows about a name: whether this activation binds it, and whether it is a
// place this activation made.
$decl own_ent   $func ($decl n "", $decl o P.boolean) { $decl name n  $decl own o }
$decl proto_own $call own_ent ("", false)
$decl owns      $specialize P.slist proto_own

$decl own_of_name $func ($decl e owns.node, $decl n "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, n)) e.head.own ($call own_of_name (e.tail, n)),
  $case e false
)

$decl bound_here $func ($decl e owns.node, $decl n "") $match e (
  $case {$prop tag "cons"} $if ($call eq_str (e.head.name, n)) true ($call bound_here (e.tail, n)),
  $case e false
)

// A function's parameters: bound here, and borrowed.
$decl own_params $func ($decl xs Pa.pstrs.node, $decl acc owns.node) $match xs (
  $case {$prop tag "cons"}
    $call own_params ($call Pa.pstrs.val (xs.tail),
        $call owns.cons ($call own_ent (xs.head, false), acc)),
  $case xs acc
)

$decl node_val $func ($decl x Pa.proto_node) x

// Whether a type carries prop `fld`: §4.10 puts a prop's value in the type, so a projection
// onto one names its definition wherever the value came from — a parameter included.
$decl has_prop_t $func ($decl t T.proto_ty, $decl fld "") $match t (
  $case {$prop tag "block"}
    $call not ($call eq_str (($call T.find_prop (t.props, fld)).name, "")),
  $case {$prop tag "with"}
    $if ($call not ($call eq_str (($call T.find_prop ($call T.props.val (t.props), fld)).name,
        ""))) true ($call has_prop_t ($call T.tval (t.base), fld)),
  $case {$prop tag "rec"} $call has_prop_t ($call T.unroll_struct (t, 0), fld),
  $case {$prop tag "ref"} $call has_prop_t ($call deref_ty (t), fld),
  $case t false
)

// §3.4: whether a callee names a definition, which a short call takes its omitted defaults
// from (`bind_def`): a name so bound, or a projection onto a prop or off such a name — a
// module's member. A function *value* — a parameter, a field, storage, a call's result —
// has none, since §7.3's pair carries no defaults. A projection's target is read by name
// only, so typing it again costs nothing and reports nothing.
$decl names_def $func ($decl e env.node, $decl n Pa.proto_node) $match n (
  $case {$prop tag "name"} $call def_named (e, n.text, $call def_mark (n.text)),
  $case {$prop tag "proj_name"} {
    $decl tg  $call node_val (n.target)
    $decl ret $if ($call names_def (e, tg)) true
        ($match tg (
            $case {$prop tag "name"}
              ($call has_prop_t (($call lookup (e, tg.text)).ty, n.field)),
            $case tg false))
  }.ret,
  $case n false
)

$fwd owns_x

$decl owns_any $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call owns_x (cx, e, xs.head)) true ($call owns_any (cx, e, $call Pa.nodes.val (xs.tail))),
  $case xs false
)

// An argument, as passed. One coerced to a trait object (`slotref`) refers to its own
// storage: a name's slot, own when the name is bound here, or fresh frame storage, always
// own. Anything else is what it holds.
$decl owns_arg $func ($decl cx proto_ctx, $decl e owns.node, $decl x Pa.proto_node)
  $if ($call has_site (cx, $call strs.val (cx.slotref), x))
      ($match x ($case {$prop tag "name"} ($call bound_here (e, x.text)), $case x true))
      ($call owns_x (cx, e, x))

$decl owns_args $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call owns_arg (cx, e, xs.head)) true
        ($call owns_args (cx, e, $call Pa.nodes.val (xs.tail))),
  $case xs false
)

$decl owns_arms $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call owns_x (cx, e, $call op (xs.head, 1))) true
        ($call owns_arms (cx, e, $call Pa.nodes.val (xs.tail))),
  $case xs false
)

// A block's items, in order: each `$decl` adds its name, own when its initializer is. A
// `$fwd` counts as own until its completion is seen, which is the conservative direction.
$decl blk_res $func ($decl en owns.node, $decl o P.boolean) { $decl env en  $decl own o }

$decl owns_items $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node,
                        $decl o P.boolean) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "decl")) {
      $decl ow  $call owns_x (cx, e, $call op (xs.head, 1))
      $decl ret $call owns_items (cx,
          $call owns.cons ($call own_ent ($call name_of ($call op (xs.head, 0)), ow), e),
          $call Pa.nodes.val (xs.tail), $if o true ow)
    }.ret
    ($if ($call is_form (xs.head, "fwd"))
        ($call owns_items (cx,
            $call owns.cons ($call own_ent ($call name_of ($call op (xs.head, 0)), true), e),
            $call Pa.nodes.val (xs.tail), o))
        ($call owns_items (cx, e, $call Pa.nodes.val (xs.tail), o))),
  $case xs ($call blk_res (e, o))
)

// A `$func` literal holds a place when it captures one, and captures are copies (§7.3), so
// what it holds is exactly the places its free names are bound to here.
$decl owns_names $func ($decl e owns.node, $decl xs Pa.pstrs.node, $decl skip Pa.pstrs.node)
  $match xs (
    $case {$prop tag "cons"}
      $if ($if ($call Pa.mem_pstr (skip, xs.head)) false ($call own_of_name (e, xs.head))) true
          ($call owns_names (e, $call Pa.pstrs.val (xs.tail), skip)),
    $case xs false
  )

$decl owns_func $func ($decl e owns.node, $decl x Pa.proto_node) {
  $decl ps   $call group_items ($call op (x, 0))
  $decl free $call Pa.free_names ($call op (x, 1), Pa.pstrs.nil)
  $decl shad $call Pa.bound_names ($call op (x, 1), $call param_names (ps, Pa.pstrs.nil))
  $decl ret  $call owns_names (e, free, shad)
  $decl fr1  $call Pa.pstrs.free (free)
  $decl fr2  $call Pa.pstrs.free (shad)
}.ret

$decl owns_form $func ($decl cx proto_ctx, $decl e owns.node, $decl x Pa.proto_node) {
  $decl k   $match x ($case {$prop tag "form"} x.keyword, $case x "")
  $decl ret $if ($call eq_str (k, "new")) true
      ($if ($call eq_str (k, "alloc")) false
      // §4.13: `$traitsof` of a name refers to that name's storage, which is this frame's
      // if the name is bound here; of anything else, to fresh frame storage.
      ($if ($call eq_str (k, "traitsof")) {
         $decl a    $call node_val ($call op (x, 0))
         $decl ret2 $match a ($case {$prop tag "name"} ($call bound_here (e, a.text)), $case a true)
       }.ret2
      // A call's result holds a place only if its type says so (`placed`), and then it is
      // own if the callee or an argument is: §R makes a callee's result places borrowed
      // from what it was given, never its own.
      ($if ($call eq_str (k, "call"))
          ($if ($call has_site (cx, $call strs.val (cx.ctorcalls), x)) true
          ($if ($call placed_at (cx, x))
               ($if ($call owns_x (cx, e, $call op (x, 0))) true
                    ($call owns_args (cx, e, $call group_items ($call op (x, 1)))))
               false))
      ($if ($call eq_str (k, "if"))
          ($if ($call owns_x (cx, e, $call op (x, 1))) true ($call owns_x (cx, e, $call op (x, 2))))
      ($if ($call eq_str (k, "do")) ($call owns_x (cx, e, $call op (x, 1)))
      ($if ($call eq_str (k, "match")) ($call owns_arms (cx, e, $call group_items ($call op (x, 1))))
      ($if ($call eq_str (k, "set")) ($call owns_x (cx, e, $call op (x, 1)))
      ($if ($or $call eq_str (k, "try") $or $call eq_str (k, "mut")
               $or $call eq_str (k, "const") $or $call eq_str (k, "impl")
                $call eq_str (k, "override"))
          ($call owns_x (cx, e, $call op (x, 0)))
      ($if ($call eq_str (k, "union"))
          ($call owns_any (cx, e, $call group_items ($call op (x, 0))))
      ($if ($call eq_str (k, "func")) ($call owns_func (e, x))
      // §4.9: an instance's `$new` is this frame's storage. Counted own whenever the
      // instance holds a place at all — a body handing back a borrowed argument is refused
      // too, which is the safe direction.
      ($if ($call eq_str (k, "specialize")) ($call placed_at (cx, x))
           false)))))))))))
}.ret

$decl owns_x $func ($decl cx proto_ctx, $decl e owns.node, $decl x Pa.proto_node) $match x (
  $case {$prop tag "name"}  ($call own_of_name (e, x.text)),
  $case {$prop tag "group"} ($call owns_any (cx, e, $call Pa.nodes.val (x.items))),
  $case {$prop tag "block"} {
    $decl r   $call owns_items (cx, e, $call Pa.nodes.val (x.items), false)
    $decl ret r.own
  }.ret,
  // `{ … $decl ret e }.ret` is how a value is returned (§3.3), so a projection off a block
  // literal looks at the one field it reads.
  $case {$prop tag "proj_name"} {
    $decl tg   $call node_val (x.target)
    $decl ret  $match tg (
        $case {$prop tag "block"} {
          $decl r    $call owns_items (cx, e, $call Pa.nodes.val (tg.items), false)
          $decl ret2 $call own_of_name (r.env, x.field)
        }.ret2,
        $case tg ($call owns_x (cx, e, tg))
      )
  }.ret,
  $case {$prop tag "proj_index"} ($call owns_x (cx, e, $call node_val (x.target))),
  $case {$prop tag "form"} ($call owns_form (cx, e, x)),
  $case x false
)

// The record a projection reads from is discarded there, and with it the places its
// fields own: a projected value holding one would alias a place whose owner has ended.
// The walk starts with nothing bound outside the block, so "own" means made in it.
// A function's body is left to R2, which reports it in its own terms.
$decl owner_check $func ($decl cx proto_ctx, $decl n proto_projn) {
  $decl tg  $call node_val (n.target)
  $decl ret $match tg (
      $case {$prop tag "block"}
        $if ($call site_of (cx, $call sval (cx.fbody), n)) ()
        {
          $decl r    $call owns_items (cx, owns.nil, $call Pa.nodes.val (tg.items), false)
          $decl ret2 $if ($call own_of_name (r.env, n.field))
              ($do ($call err (cx, $call concat ("'", $call concat (n.field,
                  "' holds a place owned by this block, which ends here: an alias may not outlive its owner (§5.3a)")), n)) ())
              ()
        }.ret2,
      $case tg ()
    )
}.ret

// §7.7's tail positions: a function's body, the arms of an `$if` or a `$match` in one, and
// the second operand of a `$do`. A block is never one — a call inside a block is not in
// tail position — so the only names a tail position binds are `$match`'s narrowings,
// which are the scrutinee's.
$decl tail_arg_err $func ($decl cx proto_ctx, $decl x Pa.proto_node)
  $do ($call err (cx, "this tail call passes $new storage made in this call, and a tail call ends the call (§7.7): allocate it with $alloc and release it when done, or make the call non-tail", x)) ()

// §6's coercion makes a trait object referring to the argument's own storage, which a
// tail call ends just as it ends a `$new`'s.
$decl tail_obj_err $func ($decl cx proto_ctx, $decl x Pa.proto_node)
  $do ($call err (cx, "this tail call makes a trait object referring to storage of this call (§6), and a tail call ends the call (§7.7): pass a reference the caller lent, or $alloc storage, or make the call non-tail", x)) ()

$decl tail_args $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($and $call placed_at (cx, xs.head) $call owns_arg (cx, e, xs.head))
             ($if ($call has_site (cx, $call strs.val (cx.slotref), xs.head))
                  ($call tail_obj_err (cx, xs.head)) ($call tail_arg_err (cx, xs.head))) ())
        ($call tail_args (cx, e, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)

$fwd tail_check

$decl tail_arms $func ($decl cx proto_ctx, $decl ie env.node, $decl e owns.node,
                       $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call tail_check (cx, ie, e, $call op (xs.head, 1)))
        ($call tail_arms (cx, ie, e, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)

// An `$extern` is C (§4.16) and an intrinsic is inline: neither is an activation that
// replaces this one, so a place passed to either outlives the call as any argument does.
// An intrinsic is a name that resolves to the root block's own binding: not rebound in
// this body, and bound outside it at the root's type.
$decl tail_callee_ok $func ($decl cx proto_ctx, $decl ie env.node, $decl e owns.node,
                            $decl c Pa.proto_node) {
  $decl nm  $call callee_name (c)
  $decl ret $if ($call extern_callee (cx, c)) true
      ($if ($or $call eq_str (nm, "") $call bound_here (e, nm)) false {
         $decl f    $call lookup (ie, nm)
         $decl r    $call lookup ($call eval_env (root_env), $call Pa.ov_plain (nm))
         $decl ret2 $if ($and f.ok r.ok) ($call T.same (f.ty, r.ty)) false
       }.ret2)
}.ret

$decl tail_check $func ($decl cx proto_ctx, $decl ie env.node, $decl e owns.node,
                        $decl x Pa.proto_node)
  $if ($call is_form (x, "call"))
      ($if ($call tail_callee_ok (cx, ie, e, $call op (x, 0))) ()
           ($call tail_args (cx, e, $call group_items ($call op (x, 1)))))
  ($if ($call is_form (x, "if"))
      ($do ($call tail_check (cx, ie, e, $call op (x, 1)))
           ($call tail_check (cx, ie, e, $call op (x, 2))))
  ($if ($call is_form (x, "do")) ($call tail_check (cx, ie, e, $call op (x, 1)))
  ($if ($call is_form (x, "match"))
       ($call tail_arms (cx, ie, e, $call group_items ($call op (x, 1))))
       ())))

// §5.3a's A0 at a `$set` into frame storage (`note_set`): storage holds no place that may end
// before it. Decided with provenance, which is known here: the target must be storage this
// call made — a name bound to a `$new` or a constructing call (`fresh`) — and every place the
// value holds must have been lent to this call, so it outlives every storage this call makes.
// An own place may be younger than the storage, in an inner block, and is refused; so is any
// place stored through a parameter, a projection or a call, whose age is unknown. A nested
// `$func` is its own close's; a `$match` narrowing has its scrutinee's provenance.
$decl fresh_x $func ($decl cx proto_ctx, $decl x Pa.proto_node)
  $if ($call is_form (x, "new")) true
  ($if ($or $call is_form (x, "mut") $call is_form (x, "const"))
       ($call fresh_x (cx, $call op (x, 0)))
  ($if ($call is_form (x, "call"))
       ($call has_site (cx, $call strs.val (cx.ctorcalls), x))
       false))
$decl set_err $func ($decl cx proto_ctx, $decl x Pa.proto_node, $decl what "")
  $do ($call err (cx, $call concat ("storage cannot hold a place that may end before it: ", $call concat (what,
      " — $set stores a place only into storage this call made, and only a place lent to this call (§5.3a)")), x)) ()
$decl set_check $func ($decl cx proto_ctx, $decl e owns.node, $decl f owns.node,
                       $decl x Pa.proto_node) {
  $decl tg  $call op (x, 0)
  $decl v   $call op (x, 1)
  $decl fr  $match tg ($case {$prop tag "name"} ($call own_of_name (f, tg.text)), $case tg false)
  $decl ret $if ($call has_site (cx, $call strs.val (cx.setchk), x))
      ($if ($call not (fr)) ($call set_err (cx, x, "this storage is not one this call made"))
      ($if ($call owns_x (cx, e, v)) ($call set_err (cx, x, "this value holds a place made in this call"))
           ()))
      ($if ($call has_site (cx, $call strs.val (cx.settrait), v))
           ($if ($call not (fr))
                ($call set_err (cx, v, "this trait object refers to frame storage, and the storage is not one this call made"))
           ($if ($call owns_arg (cx, e, v))
                ($call set_err (cx, v, "this trait object refers to storage made in this call"))
                ()))
           ())
}.ret

$fwd set_walk
$decl set_all $func ($decl cx proto_ctx, $decl e owns.node, $decl f owns.node,
                     $decl xs Pa.nodes.node) $match xs (
    $case {$prop tag "cons"}
      $do ($call set_walk (cx, e, f, xs.head))
          ($call set_all (cx, e, f, $call Pa.nodes.val (xs.tail))),
    $case xs ()
  )
// A block's items in order, each `$decl` binding its name as `owns_items` does and, in `f`,
// as fresh storage or not.
$decl set_items $func ($decl cx proto_ctx, $decl e owns.node, $decl f owns.node,
                       $decl xs Pa.nodes.node) $match xs (
    $case {$prop tag "cons"}
      $if ($or $call is_form (xs.head, "decl") $call is_form (xs.head, "fwd")) {
        $decl nm   $call name_of ($call op (xs.head, 0))
        $decl dc   $call is_form (xs.head, "decl")
        $decl i    $if dc ($call op (xs.head, 1)) ($call Pa.n_unit (0, 0))
        $decl w    $if dc ($call set_walk (cx, e, f, i)) ()
        $decl ow   $if dc ($call owns_x (cx, e, i)) true
        $decl fs   $if dc ($call fresh_x (cx, i)) false
        $decl ret2 $call set_items (cx, $call owns.cons ($call own_ent (nm, ow), e),
                       $call owns.cons ($call own_ent (nm, fs), f), $call Pa.nodes.val (xs.tail))
      }.ret2
      ($do ($call set_walk (cx, e, f, xs.head))
           ($call set_items (cx, e, f, $call Pa.nodes.val (xs.tail)))),
    $case xs ()
  )
$decl set_arms $func ($decl cx proto_ctx, $decl e owns.node, $decl f owns.node, $decl so P.boolean,
                      $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl pt   $call op (xs.head, 0)
    $decl nm   $call name_of (pt)
    $decl e2   $if ($call eq_str (nm, "")) e ($call owns.cons ($call own_ent (nm, so), e))
    $decl f2   $if ($call eq_str (nm, "")) f ($call owns.cons ($call own_ent (nm, false), f))
    $decl ret  $do ($call set_walk (cx, e2, f2, $call op (xs.head, 1)))
                   ($call set_arms (cx, e, f, so, $call Pa.nodes.val (xs.tail)))
  }.ret,
  $case xs ()
)
$decl set_walk $func ($decl cx proto_ctx, $decl e owns.node, $decl f owns.node,
                      $decl x Pa.proto_node) $match x (
    $case {$prop tag "group"} ($call set_all (cx, e, f, $call Pa.nodes.val (x.items))),
    $case {$prop tag "block"} ($call set_items (cx, e, f, $call Pa.nodes.val (x.items))),
    $case {$prop tag "proj_name"} ($call set_walk (cx, e, f, $call node_val (x.target))),
    $case {$prop tag "proj_index"} ($call set_walk (cx, e, f, $call node_val (x.target))),
    $case {$prop tag "form"} {
      $decl k   x.keyword
      $decl ret $if ($or $call eq_str (k, "func") $call eq_str (k, "template")) ()
          ($if ($call eq_str (k, "union"))
               ($call set_walk (cx, e, f,
                    $call Pa.nodes.nth ($call group_items ($call op (x, 0)), 0)))
          ($if ($call eq_str (k, "match")) {
             $decl sc   $call op (x, 0)
             $decl ret2 $do ($call set_walk (cx, e, f, sc))
                            ($call set_arms (cx, e, f, $call owns_x (cx, e, sc),
                                 $call group_items ($call op (x, 1))))
           }.ret2
          ($if ($call eq_str (k, "set"))
               ($do ($call set_all (cx, e, f, $call Pa.nodes.val (x.operands)))
                    ($call set_check (cx, e, f, x)))
               ($call set_all (cx, e, f, $call Pa.nodes.val (x.operands))))))
    }.ret,
    $case x ()
  )

// DEFER.md: this function's parameters it frees, as `128 + i`, from the names `note_freed`
// recorded at its depth — which it takes, so a sibling at the same depth starts clean. Only
// through the root: which allocator is not in the type, and a caller must be able to check
// its argument came from the same one. A name that is not a parameter was this function's
// own storage, whose routing `infer_free` checked.
$decl freed_idx $func ($decl ps Pa.pstrs.node, $decl nm "", $decl i 0) $match ps (
  $case {$prop tag "cons"}
    $if ($call eq_str (ps.head, nm)) i
        ($call freed_idx ($call Pa.pstrs.val (ps.tail), nm, $call add (i, 1))),
  $case ps -1
)
$decl freed_go $func ($decl cx proto_ctx, $decl xs strs.node, $decl pre "", $decl ps Pa.pstrs.node,
                      $decl n Pa.proto_node, $decl keep strs.node, $decl acc T.cints.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl h    xs.head
    $decl mine $if ($call lt ($call len (pre), $call len (h)))
                   ($call eq_str ($call slice (h, 0, $call len (pre)), pre)) false
    $decl rest $if mine ($call slice (h, $call len (pre), $call len (h))) ""
    $decl bang $if mine ($call lt (1, $call len (rest))) false
    $decl tl   $if bang ($call slice (rest, $call sub ($call len (rest), 2), $call len (rest))) ""
    $decl nonr $call eq_str (tl, "|!")
    $decl nm   $if nonr ($call slice (rest, 0, $call sub ($call len (rest), 2))) rest
    $decl ix   $if mine ($call freed_idx (ps, nm, 0)) -1
    $decl e    $if ($and nonr $call lt (-1, ix))
        ($do ($call err (cx, $call concat ("this function frees its parameter '", $call concat (nm,
            "' through an allocator other than the root's, which a caller cannot check yet (DEFER.md)")), n)) ())
        ()
    $decl have $call T.ci_mem (acc, $call add (128, ix))
    $decl a2   $if ($and $call lt (-1, ix) $call not (have))
                   ($call T.cints.cons ($call add (128, ix), acc)) acc
    $decl ret  $call freed_go (cx, $call strs.val (xs.tail), pre, ps, n,
                   $if mine keep ($call strs.cons (h, keep)), a2)
  }.ret,
  $case xs ($do ($set cx.freed ($call strs.reverse (keep, strs.nil))) acc)
)
$decl freed_take $func ($decl cx proto_ctx, $decl d 0, $decl ps Pa.nodes.node,
                        $decl n Pa.proto_node)
  $call T.ci_sort ($call freed_go (cx, $call strs.val (cx.freed),
      $call concat ($call int_to_str (d), "|"),
      $call Pa.pstrs.rev_free ($call param_names (ps, Pa.pstrs.nil), Pa.pstrs.nil), n, strs.nil,
      T.cints.nil), T.cints.nil)

// DEFER.md: `1000` in a function's type says its result may be storage from an allocator
// other than the root's — so a caller cannot route a `$free` of it to the root. Stated as
// the lack of a guarantee, not as one, because fewer entries make a subtype: a function
// that does guarantee root storage must be usable where one that does not is expected.
// Only a result that is itself allocated storage asks, and the answer is "root" only when
// the source shows it: an `$alloc` from the root, a call whose callee guarantees it, an
// `$if` of two such, or the field of a block projected on the spot that is one.
$fwd root_res
$decl root_item $func ($decl xs Pa.nodes.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_form (xs.head, "decl")
              $call eq_str ($call name_of ($call op (xs.head, 0)), nm))
        ($call op (xs.head, 1)) ($call root_item ($call Pa.nodes.val (xs.tail), nm)),
  $case xs ($call Pa.n_err ("", 0, 0))
)
$decl is_err_node $func ($decl n Pa.proto_node) $match n ($case {$prop tag "error"} true, $case n false)
$decl binds_alloc $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_form (xs.head, "decl")
              $call eq_str ($call name_of ($call op (xs.head, 0)), "allocator"))
        true ($call binds_alloc ($call Pa.nodes.val (xs.tail))),
  $case xs false
)
$decl root_res $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node,
                      $decl rb P.boolean, $decl ds Pa.nodes.node) $match n (
  $case {$prop tag "form"}
    $if ($call eq_str (n.keyword, "alloc")) {
      $decl f    $call lookup (e, "allocator")
      $decl ret2 $if rb false ($if f.ok ($call T.same (f.ty, T.ffi_alloc)) true)
    }.ret2
    ($if ($or $call eq_str (n.keyword, "mut") $call eq_str (n.keyword, "const"))
         ($call root_res (cx, e, $call op (n, 0), rb, ds))
    ($if ($call eq_str (n.keyword, "if"))
         ($if ($call root_res (cx, e, $call op (n, 1), rb, ds))
              ($call root_res (cx, e, $call op (n, 2), rb, ds)) false)
    ($if ($call eq_str (n.keyword, "call"))
         ($call not ($call has_site (cx, $call strs.val (cx.nonroot), n)))
         false))),
  $case {$prop tag "proj_name"} {
    $decl tg   $call node_val (n.target)
    $decl ret2 $match tg (
        $case {$prop tag "block"} {
          $decl its  $call Pa.nodes.val (tg.items)
          $decl init $call root_item (its, n.field)
          $decl ret3 $if ($call is_err_node (init)) false
              ($call root_res (cx, e, init, $if rb true ($call binds_alloc (its)), its))
        }.ret3,
        $case tg false
      )
  }.ret2,
  $case {$prop tag "name"} {
    $decl init $call root_item (ds, n.text)
    $decl ret2 $if ($call is_err_node (init)) false ($call root_res (cx, e, init, rb, ds))
  }.ret2,
  $case n false
)
$decl nonroot_res $func ($decl cx proto_ctx, $decl e env.node, $decl res T.proto_ty,
                         $decl body Pa.proto_node) {
  $decl r   $call tval (res)
  $decl al  $call T.alloc_res (r)
  $decl ret $if al ($if ($call root_res (cx, e, body, false, Pa.nodes.nil)) T.cints.nil
                        ($call T.cints.cons (1000, T.cints.nil)))
                T.cints.nil
}.ret

// A callee as written, when it names a definition the way a constructing call must (§3.4):
// a name, or a module's member. Anything else is "".
$decl callee_text $func ($decl c Pa.proto_node) $match c (
  $case {$prop tag "name"} c.text,
  $case {$prop tag "proj_name"} {
    $decl t    $call node_val (c.target)
    $decl ret2 $match t (
        $case {$prop tag "name"} ($call concat (t.text, $call concat (".", c.field))),
        $case t "")
  }.ret2,
  $case c ""
)
// `$decl h mk` names what `mk` names: a hidden `$al:h=<target>` entry after `h`, the target
// already followed through any alias it is, which the first of the two a walk meets answers
// — as `$k:` does, so a binding of `h` in between hides it. A module's member is followed
// only in its own module, so `U.h` and `U.mk` stay two.
$decl alias_mark $func ($decl nm "", $decl tg "") $call concat ("$al:", $call concat (nm,
    $call concat ("=", tg)))
// `nm`'s target when it is the hidden `$al:<tx>=<target>` entry, or "". A helper, so that
// `alias_of` recurses in tail position: the walk is as long as the environment.
$decl alias_hit $func ($decl nm "", $decl tx "") {
  $decl k    $call add (5, $call len (tx))
  $decl hit  $and $call lt (k, $call add ($call len (nm), 1))
                  $and $call eq_str ($call slice (nm, 0, 4), "$al:")
                  $and $call eq_str ($call slice (nm, 4, $call sub (k, 1)), tx)
                       $call eq_int ($call byte (nm, $call sub (k, 1)), 61)
  $decl ret  $if hit ($call slice (nm, k, $call len (nm))) ""
}.ret
$decl alias_of $func ($decl e env.node, $decl tx "") $match e (
  $case {$prop tag "cons"}
    $if ($call eq_str (e.head.name, tx)) tx
        ($if ($call eq_str ($call alias_hit (e.head.name, tx), "")) ($call alias_of (e.tail, tx))
             ($call alias_hit (e.head.name, tx))),
  $case e tx
)
// The constructor a body forwards to, as its callee is written with any alias followed
// (`alias_of`), or "": a constructing call
// (`ctorcalls`), or an `$if` or `$match` every arm of which forwards to the same one — so the
// caller's storage holds that constructor's block whichever arm ran, and its deferrals are
// that constructor's (STORAGE.md R3). A `$match` whose scrutinee is the callee's name would
// rebind it in the arms, so it is not the same.
$fwd same_ctor
$decl same_ctor_arms $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.nodes.node,
    $decl k "", $decl sn "")
    $match xs (
  $case {$prop tag "cons"} {
    $decl a    $call same_ctor (cx, e, $call op (xs.head, 1))
    $decl ok   $if ($or $call eq_str (a, "") $call eq_str (a, sn)) false
              ($if ($call eq_str (k, "")) true ($call eq_str (a, k)))
    $decl ret2 $if ok ($call same_ctor_arms (cx, e, $call Pa.nodes.val (xs.tail), a, sn)) ""
  }.ret2,
  $case xs k
)
$decl same_ctor $func ($decl cx proto_ctx, $decl e env.node, $decl b Pa.proto_node)
  $if ($call is_form (b, "if")) {
    $decl a    $call same_ctor (cx, e, $call op (b, 1))
    $decl ret2 $if ($call eq_str (a, $call same_ctor (cx, e, $call op (b, 2)))) a ""
  }.ret2
  ($if ($call is_form (b, "match")) {
    // The arms rebind the scrutinee's name, so an alias of that name is not followed there.
    $decl sn   $call callee_text ($call node_val ($call op (b, 0)))
    $decl ea   $if ($call eq_str (sn, "")) e ($call bind (e, sn, T.t_unit))
    $decl ret2 $call same_ctor_arms (cx, ea, $call group_items ($call op (b, 1)), "", sn)
  }.ret2
  ($if ($and $call is_form (b, "call")
             $call has_site (cx, $call strs.val (cx.ctorcalls), b))
       ($call alias_of (e, $call callee_text ($call node_val ($call op (b, 0))))) ""))

// §5.3a: a body that constructs — a `$new` of frame kind, through `$mut` or `$const`, or a
// call that constructs (`ctorcalls`), which hands its caller's storage on, or arms that each
// call the same one (`same_ctor`).
$decl ctor_body $func ($decl cx proto_ctx, $decl e env.node, $decl b Pa.proto_node)
  $if ($call is_form (b, "new")) true
  ($if ($or $call is_form (b, "mut") $call is_form (b, "const"))
       ($call is_form ($call op (b, 0), "new"))
  ($if ($call is_form (b, "call"))
       ($call has_site (cx, $call strs.val (cx.ctorcalls), b))
  ($if ($or $call is_form (b, "if") $call is_form (b, "match"))
       ($call not ($call eq_str ($call same_ctor (cx, e, b), "")))
       false)))

// An `$if` or `$match` some arm of which constructs, and not all of them through one
// constructor: refused with its own message rather than R2's, since what is wrong is the
// choice and not the construction.
$decl ctor_arms $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.nodes.node)
    $match xs (
  $case {$prop tag "cons"}
    $if ($call ctor_body (cx, e, $call op (xs.head, 1))) true
        ($call ctor_arms (cx, e, $call Pa.nodes.val (xs.tail))),
  $case xs false
)
$decl ctor_choice $func ($decl cx proto_ctx, $decl e env.node, $decl b Pa.proto_node)
  $if ($call is_form (b, "if"))
      ($if ($call ctor_body (cx, e, $call op (b, 1))) true
           ($call ctor_body (cx, e, $call op (b, 2))))
  ($if ($call is_form (b, "match")) ($call ctor_arms (cx, e, $call group_items ($call op (b, 1))))
       false)

// The block a constructing `$new` builds, when it is a literal; anything else is a copy,
// which carries no deferral (§4.15a).
$decl ctor_new $func ($decl b Pa.proto_node)
  $if ($call is_form (b, "new")) ($call op (b, 0))
  ($if ($or $call is_form (b, "mut") $call is_form (b, "const"))
       ($call ctor_new ($call op (b, 0))) ($call Pa.n_unit (0, 0)))

// §4.15a: a constructed block's deferrals run after the constructor has returned, so a name
// one reads must be the block's own, a file's top level, a `$prop` (`is_prop`: a template's,
// as `std/vec`'s `bytes`) or the root block's — never a parameter, nor a binding of an
// enclosing function's frame.
$decl dfr_names $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.pstrs.node,
                       $decl own Pa.pstrs.node, $decl ps Pa.pstrs.node, $decl at Pa.proto_node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl nm  xs.head
    $decl ok  $if ($call Pa.mem_pstr (own, nm)) true
                  ($if ($call Pa.mem_pstr (ps, nm)) false
                  ($if ($or $call is_glob (e, nm) $call is_prop (e, nm))
                       true
                       ($call root_named (e, nm))))
    $decl r   $if ok ()
        ($do ($call err (cx, $call concat ("this constructor's deferral reads '", $call concat (nm,
            "', which ends when the constructor returns, before the deferral runs; keep what it needs as a field of the block (§4.15a)")), at)) ())
    $decl ret $call dfr_names (cx, e, $call Pa.pstrs.val (xs.tail), own, ps, at)
  }.ret,
  $case xs ()
)
$decl item_names $func ($decl xs Pa.nodes.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call item_names ($call Pa.nodes.val (xs.tail),
        $if ($or $call is_form (xs.head, "decl") $call is_form (xs.head, "fwd"))
            ($call Pa.pstrs.cons ($call name_of ($call op (xs.head, 0)), acc)) acc),
  $case xs acc
)
$decl ctor_dfrs $func ($decl cx proto_ctx, $decl e env.node, $decl xs Pa.nodes.node,
                       $decl own Pa.pstrs.node, $decl ps Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call is_form (xs.head, "defer"))
             ($call dfr_names (cx, e, $call Pa.free_names ($call op (xs.head, 0), Pa.pstrs.nil),
                 own, ps, xs.head)) ())
        ($call ctor_dfrs (cx, e, $call Pa.nodes.val (xs.tail), own, ps)),
  $case xs ()
)
// §5.3a's A0 for a constructed block, which is its caller's storage: a place the caller lent
// was there before the call and outlives it, so a field may keep one. So may storage this
// call makes with a frame `$new` or a constructing call (`fresh_x`): composition builds it in
// place in the caller's frame, beside the block, and it ends with it. Any other place this
// call made — a `$traitsof` over a local value, say — is this call's and ends when the
// constructor returns.
$decl ctor_place_err $func ($decl cx proto_ctx, $decl x Pa.proto_node, $decl nm "")
  $do ($call err (cx, $call concat ("this constructor's block would keep a place made in its own call",
      $call concat ($if ($call eq_str (nm, "")) "" ($call concat (" ('", $call concat (nm, "')"))),
      ", which ends when the constructor returns: a constructed block keeps the places its caller lent, and the storage its own $new and constructing calls make (§5.3a)")), x)) ()
$decl ctor_places $func ($decl cx proto_ctx, $decl e owns.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "decl")) {
      $decl nm   $call name_of ($call op (xs.head, 0))
      $decl x    $call op (xs.head, 1)
      $decl ow   $if ($call fresh_x (cx, x)) false ($call owns_x (cx, e, x))
      $decl r    $if ow ($call ctor_place_err (cx, xs.head, nm)) ()
      $decl ret2 $call ctor_places (cx, $call owns.cons ($call own_ent (nm, ow), e),
                     $call Pa.nodes.val (xs.tail))
    }.ret2
    ($if ($call is_form (xs.head, "fwd"))
         ($call ctor_places (cx, $call owns.cons ($call own_ent (
              $call name_of ($call op (xs.head, 0)), true), e), $call Pa.nodes.val (xs.tail)))
         ($call ctor_places (cx, e, $call Pa.nodes.val (xs.tail)))),
  $case xs ()
)
$decl ctor_check $func ($decl cx proto_ctx, $decl e env.node, $decl ps Pa.nodes.node,
                        $decl b Pa.proto_node) {
  $decl blk $call ctor_new (b)
  $decl own $call own_params ($call param_names (ps, Pa.pstrs.nil), owns.nil)
  $decl ret $match blk (
      $case {$prop tag "block"} {
        $decl its  $call Pa.nodes.val (blk.items)
        $decl pl   $call ctor_places (cx, own, its)
        $decl ret2 $call ctor_dfrs (cx, e, its, $call item_names (its, Pa.pstrs.nil),
                       $call param_names (ps, Pa.pstrs.nil))
      }.ret2,
      // A unit answer: no literal (a forwarding constructor, checked where it forwards to).
      $case {$prop tag "unit"} (),
      $case blk $if ($call owns_x (cx, own, blk)) ($call ctor_place_err (cx, b, "")) ()
    )
}.ret

$decl func_close $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node,
    $decl ps Pa.nodes.node, $decl tys T.tys.node, $decl res0 T.proto_ty, $decl mr proto_mres,
    $decl id -1) {
  $decl mk   mr.n
  $decl d    $call add ($call ival (cx.fdepth), 1)
  $decl lim  $call mul (d, 64)
  // §5.3a with §R's borrowing: a result may hold a place only if this call did not make
  // it, and (A4) a tail call may not pass one it did. Both read the body's provenance,
  // with the parameters bound here and borrowed.
  // The name lists here are read and given back (`Pa.pstrs.free`): nothing they answer
  // holds a cell of one, and a function's are a body's worth of names.
  $decl pn0  $call param_names (ps, Pa.pstrs.nil)
  $decl own0 $call own_params (pn0, owns.nil)
  $decl frp  $call Pa.pstrs.free (pn0)
  // A function whose body is a `$new`, or a call to a constructor, constructs (§5.3a): its
  // result is a place its caller provides, so R2 does not ask and the type says so.
  $decl ctor $call ctor_body (cx, e, $call op (n, 1))
  $decl cchk $if ctor ($call ctor_check (cx, e, ps, $call op (n, 1))) ()
  $decl cpnd $if ($and $and ctor $call lt (-1, id)
                       $call T.ci_mem ($call T.cints.val (cx.ctorpend), id))
                 ($do ($call err (cx, "this constructor is called before its type is known — through a $fwd, or from its own body — so that call cannot know it constructs; define it above its callers (§5.3a)", n)) ())
                 ()
  $decl esc  $if ctor res0
             ($if ($and $call T.frame_bound (res0, 0) $call owns_x (cx, own0, $call op (n, 1)))
                  ($if ($call ctor_choice (cx, e, $call op (n, 1)))
                       ($call err (cx, "this function chooses between constructions, so its caller could not know whose deferrals to run; construct once and branch inside the block's fields, or call one constructor in every arm (§5.3a)", n))
                  ($call err (cx, $call concat ("this function's result holds frame storage made in this call (",
                       $call concat ($call T.show_frame ($call T.first_frame (res0, 0)),
                       "), which ends when it returns; return a place the caller passed in, or $alloc storage (§5.3a)")), n)))
                  ($do ($call note_borrows (cx, res0)) res0))
  $decl tc   $call tail_check (cx, e, own0, $call op (n, 1))
  $decl sw   $call set_walk (cx, own0, own0, $call op (n, 1))
  // ...and its closure clause: a literal that captured frame storage is itself
  // frame-bound, so returning *it* is an escape too — caught one level out.
  $decl free $call Pa.free_names ($call op (n, 1), Pa.pstrs.nil)
  $decl shad $call Pa.bound_names ($call op (n, 1), $call param_names (ps, Pa.pstrs.nil))
  $decl capf $call caps_frame (cx, e, free, shad)
  $decl on   $call lt (0, $call ival (cx.nmark))
  $decl capm $if on ($call caps_marks (cx, e, free, shad, T.cints.nil)) T.cints.nil
  $decl frf  $call Pa.pstrs.free (free)
  $decl frs  $call Pa.pstrs.free (shad)
  $decl took  $call esc_take (cx, d)
  $decl mine0 $if ($call lt (0, mk))
                  ($call T.ci_sort ($call hints_for ($call hint_list.val (cx.hints), mr.key, took),
                      T.cints.nil))
                  took
  $decl mine $if ($call lt (id, 0)) mine0 ($call pesc_fix (cx, id, d, mine0))
  $decl res  $if on ($call T.unmark (res0, lim)) res0
  $decl off  $set cx.nmark ($call sub ($call ival (cx.nmark), mk))
  $decl back $set cx.curfn mr.outer
  $decl pop  $set cx.fstack ($if ($call lt (0, mk))
                  ($call pop_frame ($call fframes.val (cx.fstack))) ($call fframes.val (cx.fstack)))
  // A parameter whose marks reached only the result is borrowed: the caller gets it back,
  // owned by whoever owned the argument (`infer_call`), rather than losing it (§5.3a).
  $decl brws $call brw_take (cx, d)
  $decl frd  $call freed_take (cx, d, ps, n)
  $decl nrr  $call nonroot_res (cx, e, res, $call op (n, 1))
  $decl cfl  $if ctor ($call T.cints.cons (2000, T.cints.nil)) T.cints.nil
  $decl all  $call T.ci_sort ($call T.ci_union (cfl, $call T.ci_union (frd,
                 $call T.ci_union (nrr, mine))), T.cints.nil)
  $decl ret  $call T.t_func_esc (tys, res, capf, $call with_brw (all, brws),
                 $call T.keep_below (capm, lim, T.cints.nil))
}.ret

// A call passing an argument to a parameter the callee lets escape (§5.3a): refused if
// the argument is frame-bound, and an escape of the caller's own parameter if it carries
// one's mark. A trait object made at the call is frame-bound as `$traitsof` would be.
$decl arg_escapes $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
    $decl raw T.proto_ty, $decl want T.proto_ty, $decl i 0)
  $call arg_escapes_at (cx, e, x, raw, want, i, true, -1)

// `marks` false: refuse a frame-bound argument and note nothing. `lim` keeps only marks
// below it, for a deferred check whose nested bodies have already closed.
$decl arg_escapes_at $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
    $decl raw T.proto_ty, $decl want T.proto_ty, $decl i 0, $decl marks P.boolean, $decl lim 0) {
  $decl v   $call deref_ty (raw)
  $decl fb  $if ($call T.frame_bound (raw, 0)) true
                ($if ($and $call T.is_trait (want) $call not ($call T.is_trait (v)))
                     ($call traitsof_frame (cx, e, x, raw)) false)
  $decl ret $if fb
      ($call err (cx, $call concat ("argument ", $call concat ($call int_to_str (i),
           " refers to frame storage, and this function lets that parameter escape (§5.3a); pass $alloc storage instead")), x))
      ($if marks
           ($do ($if ($call lt (lim, 0)) ($call note_marks (cx, raw))
                     ($call note_marks (cx, $call T.unmark (raw, lim)))) raw)
           raw)
}.ret

// §4.3: `$mut` requires a reference.
// §4.3: `$mut` and `$const` make a view of storage at their qualifier.
$decl infer_mut $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form, $decl q "") {
  $decl t $call T.tval ($call infer (cx, e, $call op (n, 0)))
  $decl ret $match t (
      // §5.3: a view preserves the kind — `$mut` of allocated storage is
      // still allocated.
      $case {$prop tag "ref"} $call T.t_ref_k (q, t.inner, t.kind),
      // §8: an array is a view of its elements, and `$const` makes it a read-only one,
      // `const [T]` — which a function that only reads takes, so `args ()` passes too.
      // `$mut` of one would undo that, so it is refused like any other value.
      $case {$prop tag "array"}
        $if ($call eq_str (q, "const")) ($call T.t_array_q ($call T.tval (t.elem), "const"))
            ($call err (cx, "$mut expects storage, found an array; an array's elements are written through at, and a const [T] stays one (§8)", n)),
      $case t ($call err (cx, $call concat ("$", $call concat (q, $call concat (" expects storage, found ",
                   $call concat ($call T.show (t), "; only $new creates storage")))), n))
    )
}.ret

// §4.4: writes *through* storage; the type is the written value's.
// A file's basename without `.mpl`. `prelude` is recognised by it (`cacheable`); a module
// is *named* by `key_name`, below, as lowering's `mod_name` names it.
$decl short_of $func ($decl path "") {
  $decl sl $call P.last_slash (path, 0, -1)
  $decl b  $if ($call lt (sl, 0)) path
               ($call slice (path, $call add (sl, 1), $call len (path)))
  $decl n  $call len (b)
  $decl ret  $if ($and $call lt (4, n) $call eq_str ($call slice (b, $call sub (n, 4), n), ".mpl"))
                 ($call slice (b, 0, $call sub (n, 4))) b
}.ret
// A module's name (`Pa.mod_name`): from its path under the entry's directory and the roots,
// as lowering names it, so the two passes key a position the same way and mint one
// identity for it. Two modules sharing a basename in different directories are two names.
$decl key_name $func ($decl cx proto_ctx, $decl path "")
  $call Pa.mod_name (path, $call sval (cx.base), $call strs.val (cx.roots))
$decl file_name $func ($decl cx proto_ctx) $call key_name (cx, $call sval (cx.file))

// §7.6: `$alloc` draws from the `allocator` in lexical scope. The root's needs nothing; any
// other must have an `alloc` member taking a size and answering an address (§8's raw
// memory, as `raw_alloc` does), which is all `$alloc` asks of it.
$decl alloc_conforms $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl f   $call lookup (e, "allocator")
  $decl ret $if ($or $call not (f.ok) $call T.same (f.ty, T.ffi_alloc)) T.t_unit {
     $decl sp   $call P.span_of (n)
     $decl key  $call concat ($call file_name (cx), $call concat (":",
                    $call concat ($call int_to_str (sp.line), $call concat (":",
                    $call int_to_str (sp.col)))))
     $decl rec  $set cx.ualloc ($call strs.cons (key, $call strs.val (cx.ualloc)))
     $decl m    $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "alloc",
                    sp.line, sp.col)
     $decl mt   $call deref_ty ($call infer (cx, e, m))
     $decl ret2 $if ($call T.sub (mt, ralloc_t)) T.t_unit
         ($call err (cx, $call concat ("the allocator in scope cannot serve $alloc: its alloc is ",
              $call concat ($call T.show (mt), ", which must take a size and answer an address (§7.6)")), n))
   }.ret2
}.ret

// §4.15a: the first `$defer` among a block's items, or the empty node.
$decl first_defer $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_form (xs.head, "defer")) xs.head ($call first_defer ($call Pa.nodes.val (xs.tail))),
  $case xs Pa.proto_node
)
$decl defers_in $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} ($call first_defer ($call Pa.nodes.val (n.items))),
  $case n Pa.proto_node
)
$decl is_defer $func ($decl n Pa.proto_node) $call is_form (n, "defer")

// A block evaluated *into* storage runs its deferrals when the storage's owner dies
// (DEFER.md step 3, which lowering and stage 0 decide) — or, for `$alloc`, when it is freed
// (step 4): `$alloc` hands them to the allocator, `allocator.defer_at (addr, fin)`, and the
// allocator's `free` runs them. So the allocator in scope must have a `defer_at`, which the
// root's has not yet (DEFER.md, open question 1), and the deferrals — run at `$free`, long
// after this frame — may name only the block's own fields and what is global, as a member
// may (§4.10).
// The names a block's `$defer`s read.
$decl dfr_free_go $func ($decl xs Pa.nodes.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call dfr_free_go ($call Pa.nodes.val (xs.tail),
        $if ($call is_form (xs.head, "defer")) ($call Pa.free_names ($call op (xs.head, 0), acc)) acc),
  $case xs acc
)
$decl dfr_free $func ($decl b Pa.proto_node) $match b (
  $case {$prop tag "block"} ($call dfr_free_go ($call Pa.nodes.val (b.items), Pa.pstrs.nil)),
  $case b Pa.pstrs.nil
)

// Whether a member is a function of two parameters, as `free` and `defer_at` must be.
$decl two_params $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "func"} ($call eq_int ($call T.tys.length ($call T.tys.val (t.params), 0), 2)),
  $case t false
)

// An `$alloc` block's deferrals run at `$free`, after the frame that wrote them is gone.
$decl alloc_caps $func ($decl cx proto_ctx, $decl e env.node, $decl b Pa.proto_node,
                        $decl d Pa.proto_node) {
  $decl cap $call first_cap (cx, e, $call dfr_free (b), $call Pa.bound_names (b, Pa.pstrs.nil))
  $decl ret $if ($call eq_str (cap, "")) ()
      ($do ($call err (cx, $call concat ("an $alloc block's deferral runs at $free, after this frame is gone: it may name only the block's fields and globals (§4.10), not '",
           $call concat (cap, "'")), d)) ())
}.ret

$decl alloc_defer $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form,
                         $decl d Pa.proto_node) {
  $decl f   $call lookup (e, "allocator")
  $decl b   $call op (n, 0)
  $decl root $if f.ok ($call T.same (f.ty, T.ffi_alloc)) true
  $decl ret $if root ($call alloc_caps (cx, e, $call op (n, 0), d))
      {
        $decl sp   $call P.span_of (n)
        $decl m    $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "defer_at",
                       sp.line, sp.col)
        $decl mt   $call deref_ty ($call infer (cx, e, m))
        $decl ok   $call two_params (mt)
        $decl e1   $if ok ()
            ($do ($call err (cx, $call concat ("the allocator in scope cannot run an $alloc block's deferrals: its defer_at is ",
                 $call concat ($call T.show (mt), ", which must take an address and a function (DEFER.md)")), d)) ())
        $decl ret2 $call alloc_caps (cx, e, b, d)
      }.ret2
}.ret


$decl storage_defer $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl d   $call defers_in ($call op (n, 0))
  $decl ret $if ($and $call is_defer (d) $call eq_str (n.keyword, "alloc"))
      ($call alloc_defer (cx, e, n, d)) ()
}.ret

// Where storage `x` (of type `t`) came from, as `alloc_at` names it: an `$alloc` (or a view
// of one) from the allocator in scope; a call, from the root when its callee guarantees it
// (not in `nonroot`) and is one lowering can ask (`root_callee`); a local, from its mark.
$decl is_alloc_init $func ($decl n Pa.proto_node)
  $if ($call is_form (n, "alloc")) true
      ($if ($or $call is_form (n, "mut") $call is_form (n, "const"))
           ($call is_form ($call op (n, 0), "alloc")) false)
// A callee whose facts lowering reads (`call_root`): a global, or a member of a module —
// `M.f`, or `f` inside its module, which is a global there. A local function's type is
// lowering's own and carries none, so its result is of unknown provenance.
$decl root_callee $func ($decl e env.node, $decl c Pa.proto_node) $match c (
  $case {$prop tag "name"} $call is_glob (e, c.text),
  $case {$prop tag "proj_name"} {
    $decl tg   $call node_val (c.target)
    $decl ret2 $match tg (
        $case {$prop tag "name"} $call def_named (e, tg.text, $call def_mark (tg.text)),
        $case tg false
      )
  }.ret2,
  $case c false
)
$decl prov_of $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                     $decl t T.proto_ty)
  $if ($call is_alloc_init (x)) ($call alloc_at (e))
  ($if ($call not ($call alloc_ref (t))) -2
  // What survives a `$try` is its operand's (§4.15), so it came from where that did — how a
  // fallible constructor's allocated block, `<&^T, none>`, is named to be freed.
  ($if ($call is_form (x, "try")) ($call prov_of (cx, e, $call op (x, 0), t))
  ($if ($call is_form (x, "call"))
       ($if ($call has_site (cx, $call strs.val (cx.nonroot), x)) -2
            ($if ($call root_callee (e, $call op (x, 0))) -1 -2))
  ($match x (
      $case {$prop tag "name"} ($call prov_named (e, x.text, $call ival (cx.fdepth))),
      $case x -2
    )))))
// A name freed here, for `func_close` to find among this function's parameters.
$decl note_freed $func ($decl cx proto_ctx, $decl x Pa.proto_node, $decl root P.boolean)
  $match x (
    $case {$prop tag "name"}
      $do ($set cx.freed ($call strs.cons ($call concat ($call int_to_str ($call ival (cx.fdepth)),
               $call concat ("|", $call concat (x.text, $if root "" "|!"))),
               $call strs.val (cx.freed))))
          (),
    $case x ()
  )

// A callee frees this argument, through the root (DEFER.md): it must be known to be the
// root's — and this function frees it too, when it is a parameter.
$decl free_arg $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                      $decl t T.proto_ty) {
  $decl pv  $call prov_of (cx, e, x, t)
  $decl ret $if ($call eq_int (pv, -2))
      ($do ($call err (cx, "the callee frees this argument, so where it came from must be known here: pass a name bound from an $alloc, or an $alloc (DEFER.md)", x)) ())
      ($if ($call eq_int (pv, -1)) ($call note_freed (cx, x, true))
           ($do ($call err (cx, "the callee frees this argument through the root allocator, but it came from another (DEFER.md)", x)) ()))
}.ret

// What a borrowed argument lends the call's result: its marks, and whether it is
// frame-bound — directly, or as the trait object §6's coercion makes over frame storage.
$decl note_barg $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                       $decl raw T.proto_ty, $decl p T.proto_ty) {
  $decl m   $set cx.bmarks ($call T.ci_union ($call T.marks_of (raw, T.cints.nil),
                $call T.cints.val (cx.bmarks)))
  $decl fb  $if ($call T.frame_bound (raw, 0)) true
                ($if ($call T.is_trait (p))
                     ($if ($call T.is_trait ($call deref_ty (raw))) false
                          ($call traitsof_frame (cx, e, x, raw)))
                     false)
  $decl ret $if fb ($set cx.bframe true) false
}.ret

$decl mark_all $func ($decl t T.proto_ty, $decl ms T.cints.node) $match ms (
  $case {$prop tag "cons"} $call mark_all ($call T.mark_deep (t, ms.head), $call T.cints.val (ms.tail)),
  $case ms t
)

// `T.join`, keeping both sides' parameter marks (§5.3a): of two equal types it keeps one
// whole, and a mark only the other carried would be a parameter's flow lost — `bigger`
// returning `$if c b a` would borrow one parameter instead of both. Only while marks are
// being tracked, since walking for them costs a pass over each type.
$decl join_m $func ($decl cx proto_ctx, $decl a T.proto_ty, $decl b T.proto_ty) {
  $decl r   $call T.join (a, b)
  $decl ret $if ($call lt (0, $call ival (cx.nmark)))
      ($call mark_all (r, $call T.ci_union ($call T.marks_of (a, T.cints.nil),
          $call T.marks_of (b, T.cints.nil))))
      r
}.ret

// §5.3a's A0: storage holds no place that may end before it does. A place used where a value
// is wanted is read through (§5.4), so `$new $new 0` is one cell and `$set p loc` copies;
// what is at stake is a place carried *inside* a value — in a field, or captured by a
// closure. A frame `$new` needs no check: every place it can name already exists, in its
// scope or an outer one, so it outlives the new storage. A `$set` into frame storage is
// decided at the function's close (`set_walk`), and a constructor's block there too
// (`ctor_places`). What is left here is storage that is not a frame's, or whose age against
// the place is unknown: an array's elements, C's memory, and a `$set` at the top level.
$decl no_place $func ($decl cx proto_ctx, $decl v T.proto_ty, $decl n Pa.proto_node)
  $if ($call T.frame_bound (v, 0))
      ($call err (cx, $call concat ("storage cannot hold a place: this value holds frame storage (",
           $call concat ($call T.show_frame ($call T.first_frame (v, 0)),
           "), and only a pointer value may be stored (§5.3a); store $alloc storage instead")), n))
      v

$decl infer_new $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl v   $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl ret $call T.t_ref ("", v)
}.ret

// A `$set` into frame storage whose value holds a place, recorded for `set_walk`; at the top
// level, where there is no close to decide it at, refused as before.
$decl note_set $func ($decl cx proto_ctx, $decl v T.proto_ty, $decl n Pa.proto_node)
  $if ($call T.frame_bound (v, 0))
      ($if ($call eq_int ($call ival (cx.fdepth), 0)) ($do ($call no_place (cx, v, n)) ())
           ($do ($set cx.setchk ($call strs.cons ($call fn_key_of (cx, n),
                    $call strs.val (cx.setchk)))) ()))
      ()

$decl infer_set $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl tgt $call T.tval ($call infer (cx, e, $call op (n, 0)))
  $decl x   $call op (n, 1)
  $decl raw $call infer (cx, e, x)
  $decl val $call deref_ty (raw)
  $decl ret $match tgt (
      $case {$prop tag "ref"} {
        // §6: storing into trait storage makes a trait object referring to the value — so it
        // must be referable, and storage that outlives its frame (§5.3a) cannot hold one that
        // refers to frame storage.
        $decl cw   $call coerce_why (x, raw, tgt.inner)
        $decl fr   $and $call P.not ($call T.is_trait (val))
                       $call traitsof_frame (cx, e, x, raw)
        // §5.3a's A0: a trait object referring to frame storage is a place. Allocated
        // storage outlives every frame, and at the top level there is no close to decide it
        // at, so both refuse it here; into a frame's storage it is `set_walk`'s question.
        $decl tf   $and $call T.is_trait (tgt.inner) fr
        $decl late $if tf ($if ($call T.is_alloc (tgt.kind)) false
                              ($call lt (0, $call ival (cx.fdepth)))) false
        $decl rec  $if late ($set cx.settrait ($call strs.cons ($call fn_key_of (cx, x),
                       $call strs.val (cx.settrait)))) ($call strs.val (cx.settrait))
        // A value, not a reference, is coerced to an object over its own slot (`owns_arg`).
        $decl slot $if ($and late $call not ($call is_ref ($call T.unroll (raw))))
                       ($set cx.slotref ($call strs.cons ($call fn_key_of (cx, x),
                           $call strs.val (cx.slotref)))) ($call strs.val (cx.slotref))
        $decl ret2 $if ($call not ($call eq_str (cw, ""))) ($call err (cx, cw, x))
            ($if ($and tf $call not (late))
                 ($if ($call T.is_alloc (tgt.kind))
                      ($call err (cx, "this trait object would refer to frame storage, which allocated storage outlives (§5.3a); store a reference to $alloc storage instead", x))
                      ($call err (cx, "storage cannot hold a place: this trait object would refer to frame storage (§6, §5.3a); store a reference to $alloc storage instead", x)))
        // §5.3: `&const T` is a read-only view, so nothing writes through it. Nothing in
        // stage 1 did — `$const` is outside the bootstrap subset — until §4.10 made a
        // member's receiver one, which is what makes a member that writes need `$mut`.
        $if ($call eq_str (tgt.qual, "const"))
            ($call err (cx, "$set through a read-only reference (§5.3)", n))
        ($do ($if ($call T.is_alloc (tgt.kind))
                 ($call escapes (cx, val, "this value", n)) ($call note_set (cx, val, n)))
        ($if ($call T.sub ($if ($call T.is_trait (tgt.inner)) raw val, tgt.inner)) val
            ($if ($or $call has_free_var (val) $call has_free_var (tgt.inner))
                ($do ($call defer_check (cx, val, tgt.inner, "cannot write ", n)) val)
                ($call err (cx, $call concat ("cannot write ", $call concat ($call T.show (val),
                             $call concat (" into storage of ", $call T.show (tgt.inner)))), n))))))
      }.ret2,
      $case tgt ($call err (cx, $call concat ("$set needs storage on the left, found ",
                     $call T.show (tgt)), n))
    )
}.ret

$decl pres       $func ($decl ts T.tys.node, $decl en env.node) { $decl tys ts  $decl env en }
$decl proto_pres $call pres (T.tys.nil, env.nil)

// §3.4: "each default fixes the parameter's type."
// §4.1: a name is bound once in a block.
//
// Two items binding one name are not shadowing — they are two *fields*, and
// the block answers for them differently depending on where you stand: §7.2
// makes the slots the layout, so a name inside the block resolves to the last
// slot binding it while §4.6's projection finds the first. §4.11 already says
// "exactly one" `$decl` completes a `$fwd`; this is the same rule everywhere
// else. Shadowing across *nested* blocks is untouched.
$decl binder_name $func ($decl n Pa.proto_node)
  $if ($or $call is_form (n, "decl") $or $call is_form (n, "fwd") $call is_form (n, "prop"))
      ($call name_of ($call op (n, 0)))
      ""

$decl binder_kind $func ($decl n Pa.proto_node)
  $if ($call is_form (n, "decl")) "decl"
  ($if ($call is_form (n, "fwd"))  "fwd"
  ($if ($call is_form (n, "prop")) "prop"
       ""))

// Does anything *before* this item already bind `nm`? The one legal repeat is
// a `$fwd` completed by a `$decl` (§4.11), so that pair — and only that pair —
// is skipped. Asking at the later item reports each offender once, where
// scanning forwards from the earlier one reports `$fwd x  $decl x  $fwd x`
// twice for the same position. What came before is a name trie whose `pos` holds two
// bits: 1, a `$fwd` bound the name; 2, something else did. Scanning the earlier items
// at each one was quadratic in a block, and a file's top level is one.
$decl seen_bits $func ($decl seen ixtrie, $decl nm "") {
  $decl p   ($call ix_find (seen, nm)).pos
  $decl ret $if ($call lt (p, 0)) 0 p
}.ret
$decl has_earlier $func ($decl nm "", $decl k "", $decl seen ixtrie) {
  $decl b   $call seen_bits (seen, nm)
  $decl ret $if ($call lt (1, b)) true
                ($if ($call eq_int (b, 1)) ($call not ($call eq_str (k, "decl"))) false)
}.ret
$decl seen_add $func ($decl seen ixtrie, $decl nm "", $decl k "") {
  $decl b   $call seen_bits (seen, nm)
  $decl bit $if ($call eq_str (k, "fwd")) 1 2
  $decl ret $call set_put (seen, nm, $call bor (b, bit))
}.ret

$decl check_unique $func ($decl cx proto_ctx, $decl items Pa.nodes.node,
                          $decl seen ixtrie, $decl what "") $match items (
  $case {$prop tag "cons"} {
    $decl it items.head
    $decl nm $call binder_name (it)
    $decl k  $call binder_kind (it)
    $decl said $if ($call eq_str (nm, "")) T.t_bot
        ($if ($call has_earlier (nm, k, seen))
             ($call err (cx, $call concat ("'", $call concat (nm,
                 $call concat ("' is already ",
                 $call concat (what, "; a name is bound once (4.1) - rename one of them")))), it))
             T.t_bot)
    $decl next $if ($call eq_str (nm, "")) seen ($call seen_add (seen, nm, k))
    $decl ret  $call check_unique (cx, items.tail, next, what)
  }.ret,
  $case items ($call set_free (seen))
)

// §4.11: "References to `name` before its completing `$decl` are allowed only
// inside a `$func` or `$template` body." A `$fwd` reserves a slot and nothing
// fills it until the completing `$decl` runs (§4.10's source order), so this is
// a rule about *evaluation*, and the syntactic reading of it is not enough: the
// read can be inside a `$func` body that an initializer between the two *calls*.
//
//   $fwd f
//   $decl g $func () $call f ()
//   $decl x $call g ()        // runs g, which reads f's empty slot
//   $decl f $func () 7
//
// Stage 0 refuses that at run time ("'f' is not initialized yet"). Nothing here
// did, and the compiled backend answered 7 — it emits a `$decl` of a `$func` as a
// plain C function, so there is no empty slot to read — while the value case
// read a static assigned at the `$fwd`'s position. One program, two meanings.
//
// So each item between a `$fwd` and its completing `$decl`, the completing one
// included, is walked for what *evaluating* it reads: everything but the bodies
// of the forms that defer (`fwd_lazy`), and through every direct call to a
// `$func` literal this block binds by name, transitively. A read of a pending
// name anywhere on that walk is reported at the item.
//
// It errs permissive, the direction `ctnames` and §5.3a's `bound_names` already
// take: a call through anything but a name bound in this block — a parameter, a
// projection, a function in storage — is not followed, and a name bound anywhere
// inside the walked expression is not counted, without regard to nesting. A
// missed report, never a rejected valid program. Control flow is *not* modelled:
// an `$if` arm that would read the slot is reported whether or not it is taken,
// which is exactly how the syntactic half of the rule already treats a direct
// reference, so the two halves agree.
$decl fwd_hit $func ($decl n "", $decl v "") { $decl name n  $decl via v }
$decl no_hit  $call fwd_hit ("", "")
// One walk's visited set, so a call graph with a cycle or a diamond is walked
// once per function rather than once per path.
$decl fwd_st       $func () { $decl seen $mut $alloc Pa.pstrs.node }
$decl proto_fwd_st $call fwd_st ()

// Forms whose operands do not run when the form is evaluated: a `$func` body
// runs when called, a `$template` when specialized, and the rest are
// compile-time or type-only (§5.7). `$import` is here because §4.14 lowers a
// module against the root block alone, so it cannot name an importer's slot.
$decl fwd_lazy $func ($decl k "")
  $if ($or $call eq_str (k, "func")
       $or $call eq_str (k, "template")
       $or $call eq_str (k, "specialize")
       $or $call eq_str (k, "prop")
       $or $call eq_str (k, "fwd")
       $or $call eq_str (k, "impl")
       $or $call eq_str (k, "override")
       $or $call eq_str (k, "traitsof") $call eq_str (k, "extern")) true
 ($call eq_str (k, "import"))

// §4.8a evaluates a `$union` to its first member; the rest are type-only (§5.7)
// and may name a declaration in progress.
$decl union_first $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "group"}
    $if ($call eq_int ($call Pa.nodes.length (n.items, 0), 0)) ($call Pa.n_err ("", 0, 0))
        ($call Pa.nodes.nth (n.items, 0)),
  $case n n
)

// While the walk's group is solved its results are §5.5 placeholders, and
// projecting `.name` off one fails; an identity at the intended type defers it.
$decl hit_val $func ($decl h no_hit) h

$fwd fwd_reach

$decl fwd_reach_list $func ($decl xs Pa.nodes.node, $decl pend Pa.pstrs.node,
    $decl fns fnlit_list.node,
                            $decl bound Pa.pstrs.node, $decl st proto_fwd_st, $decl via "")
                                $match xs (
  $case {$prop tag "cons"} {
    $decl h   $call hit_val ($call fwd_reach (xs.head, pend, fns, bound, st, via))
    $decl ret $if ($call eq_str (h.name, ""))
        ($call fwd_reach_list (xs.tail, pend, fns, bound, st, via)) h
  }.ret,
  $case xs no_hit
)

// The callee of a `$call` runs its body now. A `$func` literal in callee
// position is followed as it stands; a name is followed when this block binds
// it to a literal and nothing inside the walk rebinds it.
$decl fwd_follow $func ($decl c Pa.proto_node, $decl pend Pa.pstrs.node, $decl fns fnlit_list.node,
                        $decl bound Pa.pstrs.node, $decl st proto_fwd_st, $decl via "")
  $if ($call is_form (c, "func"))
      ($call fwd_reach ($call op (c, 1), pend, fns, $call Pa.bound_names (c, bound), st, via)) {
        $decl nm $call name_of (c)
        $decl f  $call find_fnlit (fns, nm)
        $decl go $and $call not ($call eq_str (f.name, ""))
                 $and $call not ($call Pa.mem_pstr (bound, nm))
                      $call not ($call Pa.mem_pstr (st.seen, nm))
        $decl ret $if go
            ($do ($set st.seen ($call Pa.pstrs.cons (nm, st.seen)))
                 ($call fwd_reach ($call op (f.lit, 1), pend, fns,
                                   $call Pa.bound_names (f.lit, Pa.pstrs.nil), st, nm)))
            no_hit
      }.ret

$decl fwd_reach_call $func ($decl c Pa.proto_node, $decl ops Pa.nodes.node,
    $decl pend Pa.pstrs.node,
                            $decl fns fnlit_list.node, $decl bound Pa.pstrs.node,
                            $decl st  proto_fwd_st, $decl via "") {
  $decl h   $call hit_val ($call fwd_reach_list (ops, pend, fns, bound, st, via))
  $decl ret $if ($call eq_str (h.name, "")) ($call fwd_follow (c, pend, fns, bound, st, via)) h
}.ret

$decl fwd_reach $func ($decl n Pa.proto_node, $decl pend Pa.pstrs.node, $decl fns fnlit_list.node,
                       $decl bound Pa.pstrs.node, $decl st proto_fwd_st, $decl via "") $match n (
  $case {$prop tag "name"}
    $if ($and $call Pa.mem_pstr (pend, n.text) $call not ($call Pa.mem_pstr (bound,
        n.text)))
        ($call fwd_hit (n.text, via)) no_hit,
  $case {$prop tag "group"}      ($call fwd_reach_list (n.items, pend, fns, bound, st, via)),
  $case {$prop tag "block"}      ($call fwd_reach_list (n.items, pend, fns, bound, st, via)),
  $case {$prop tag "proj_name"}  ($call fwd_reach (n.target, pend, fns, bound, st, via)),
  $case {$prop tag "proj_index"} ($call fwd_reach (n.target, pend, fns, bound, st, via)),
  $case {$prop tag "form"}
    $if ($call fwd_lazy (n.keyword)) no_hit
    // A `$case` pattern is type-only (§5.7); only the arm runs.
    ($if ($call eq_str (n.keyword, "case"))
         ($call fwd_reach ($call Pa.nodes.nth (n.operands, 1), pend, fns, bound, st, via))
    ($if ($call eq_str (n.keyword, "union"))
         ($call fwd_reach ($call union_first ($call Pa.nodes.nth (n.operands, 0)), pend, fns, bound,
             st, via))
    ($if ($call eq_str (n.keyword, "call"))
         ($call fwd_reach_call ($call Pa.nodes.nth (n.operands, 0), n.operands, pend, fns, bound,
             st, via))
         ($call fwd_reach_list (n.operands, pend, fns, bound, st, via))))),
  $case n no_hit
)

$decl fwd_msg $func ($decl h no_hit)
  $if ($call eq_str (h.via, ""))
      ($call concat ("'", $call concat (h.name,
          "' is read before the $decl completing its $fwd has run (§4.11); until then only a $func or $template body may name it")))
      ($call concat ("'", $call concat (h.name,
          $call concat ("' is read before the $decl completing its $fwd has run (§4.11): this runs first and reaches a call to '",
          $call concat (h.via, "', whose body reads it")))))

// Every `$decl name $func …` in the block: the bodies a call by name can reach.
$decl decl_fns $func ($decl items Pa.nodes.node, $decl acc fnlit_list.node) $match items (
  $case {$prop tag "cons"}
    $call decl_fns (items.tail,
      // Nested, not `and`: `and` is strict and `op` on a `$fwd` has no operand 1.
      $if ($and $call is_form (items.head, "decl")
                $call is_form ($call op (items.head, 1), "func"))
          ($call fnlit_list.cons ($call fnlit_ent ($call name_of ($call op (items.head, 0)),
                                                   $call op (items.head, 1)), acc))
          acc),
  $case items acc
)

$decl fwd_drop $func ($decl xs Pa.pstrs.node, $decl nm "", $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call fwd_drop (xs.tail, nm, $if ($call eq_str (xs.head, nm)) acc ($call Pa.pstrs.cons (xs.head,
        acc))),
  $case xs acc
)

$decl has_fwd $func ($decl items Pa.nodes.node) $match items (
  $case {$prop tag "cons"} $if ($call is_form (items.head, "fwd")) true ($call has_fwd (items.tail)),
  $case items false
)

// `pend` is the `$fwd` names seen and not yet completed. A `$prop` is skipped:
// it is compile-time and sees only props (§4.10), never an ordered slot.
$decl check_fwd_go $func ($decl cx proto_ctx, $decl items Pa.nodes.node, $decl fns fnlit_list.node,
                          $decl pend Pa.pstrs.node) $match items (
  $case {$prop tag "cons"} {
    $decl it items.head
    $decl nm $call binder_name (it)
    $decl k  $call binder_kind (it)
    // A `$defer` runs when the block is done (§4.15a), after every completion in it.
    $decl live $and $call not ($call eq_str (k, "fwd"))
               $and $call not ($call eq_str (k, "prop"))
               $and $call not ($call is_form (it, "defer"))
                    $call lt (0, $call Pa.pstrs.length (pend, 0))
    $decl e    $if ($call eq_str (k, "decl")) ($call op (it, 1)) it
    $decl h    $if live
        ($call fwd_reach (e, pend, fns, $call Pa.bound_names (e, Pa.pstrs.nil), $call fwd_st (),
            ""))
        no_hit
    $decl said $if ($call eq_str (h.name, "")) T.t_bot ($call err (cx, $call fwd_msg (h), it))
    $decl p2   $if ($call eq_str (k, "fwd")) ($call Pa.pstrs.cons (nm, pend))
                   ($if ($call eq_str (k, "decl")) ($call fwd_drop (pend, nm, Pa.pstrs.nil)) pend)
    $decl ret  $call check_fwd_go (cx, items.tail, fns, p2)
  }.ret,
  $case items ()
)

// Most blocks have no `$fwd`, and those cost one scan.
$decl check_fwd_reads $func ($decl cx proto_ctx, $decl items Pa.nodes.node)
  $if ($call has_fwd (items))
      ($call check_fwd_go (cx, items, $call decl_fns (items, fnlit_list.nil), Pa.pstrs.nil))
      ()

$decl infer_params_go $func ($decl cx proto_ctx, $decl e env.node, $decl ps Pa.nodes.node,
                             $decl acc T.tys.node, $decl inner env.node) $match ps (
  $case {$prop tag "cons"} {
    $decl d  ps.head
    $decl ok $call is_form (d, "decl")
    $decl nm $if ok ($call name_of ($call op (d, 0))) ""
    $decl ty $if ok ($call type_only (cx, e, $call op (d, 1)))
                    ($call err (cx, "$func parameters must each be a $decl", d))
    // DEFER.md: allocated storage passed in is the allocator's in scope where the function is
    // written — the root's, when its type says it frees it (`freed_take`).
    $decl pv $if ($call alloc_ref (ty)) ($call alloc_at (e)) -2
    $decl nn  $if ok ($call op (d, 0)) d
    $decl ix  $if ($and ok $call bval (cx.index)) ($call note_def (cx, nn, nm, ty)) ()
    $decl ret $call infer_params_go (cx, e, ps.tail,
                  $call T.tys.cons (ty, acc), $call bind_prov ($call site_bind (cx,
                      $call bind (inner, nm, ty), nm, nn), nm, pv,
                      $call add ($call ival (cx.fdepth), 1)))
  }.ret,
  $case ps ($call pres ($call T.tys.rev_free (acc, T.tys.nil), inner))
)

// §3.4 makes the parameter list a group of `$decl`s, so §4.1's one binding per
// name reaches it: two parameters of one name take two frame slots (§7.2) and
// the second hides the first, so the argument passed for the first can never
// be read. The check lives here rather than at the call sites because a `$func`
// is typed in three places (`infer_func`, `infer_rec_func`, `infer_fwd_body`)
// and putting a rule in only one of them has looked like a no-op twice before.
$decl infer_params $func ($decl cx proto_ctx, $decl e env.node, $decl ps Pa.nodes.node,
                          $decl acc T.tys.node, $decl inner env.node) {
  $decl uniq $call check_unique (cx, ps, ix_nil, "a parameter of this $func")
  $decl ret  $call infer_params_go (cx, e, ps, acc, inner)
}.ret

// §5.5 for a function that names itself.
//
// A bare placeholder `R` cannot be called, so binding the name to `R` and
// typing the body would report "not callable" instead of tying the knot. But
// §3.4 gives the parameter types *before* the body is typed, so the only
// unknown is the result: bind the name to `[params] -> R`, type the body, and
// close `R` over it. §5.5's own example then comes out exactly as the spec
// states it — the μ binds the *return* type, giving a list type.
//
// `pe` is where the parameter defaults are typed, when that differs from `e`: a
// member's (§4.10, `recv_one`), whose defaults see the declaring name as the block's
// type and whose body sees it as the receiver. Empty means `e`.
$decl infer_rec_func $func ($decl cx proto_ctx, $decl e env.node, $decl nm "",
    $decl n Pa.proto_node, $decl pe env.node) {
  $decl ps       $call group_items ($call op (n, 0))
  $decl id       $call fresh (cx)
  $decl penv     $if ($call env.is_nil (pe)) e pe
  $decl r        $call infer_params (cx, penv, ps, T.tys.nil, e)
  $decl mr       $call mark_params (cx, ps, r.tys, r.env, 0, 0, n)
  $decl self     $call T.t_func (r.tys, $call T.t_var (id))
  $decl benv     $call bind_glob ($call bind_def (mr.env, nm, self), nm, $call bval (cx.atfile))
  $decl going    $set cx.inprog ($call hint_list.cons ($call hint_ent (nm, id), cx.inprog))
  $decl saved    $call tval (cx.tryset)
  $decl cleared  $set cx.tryset T.t_bot
  $decl din      $set cx.fdepth ($call add ($call ival (cx.fdepth), 1))
  // §5.3a's owner rule leaves this body's own projection to R2 (`owner_check`).
  $decl fb0      $call sval (cx.fbody)
  $decl fb1      $set cx.fbody ($call fn_key_of (cx, $call op (n, 1)))
  $decl body     $call fn_body (cx, benv, $call op (n, 1))
  $decl fb2      $set cx.fbody fb0
  $decl dout     $set cx.fdepth ($call sub ($call ival (cx.fdepth), 1))
  $decl tries    $call tval (cx.tryset)
  $decl restored $set cx.tryset saved
  $decl res0     $call join_m (cx, body, tries)
  $decl gone     $set cx.inprog ($call drop_prog ($call hint_list.val (cx.inprog), id,
                     hint_list.nil))
  // `μR.R` is uninhabited: a function whose only result is its own recursive
  // call never returns, so its result type is ⊥ (§3.6).
  $decl res  $if ($call T.ty_eq (res0, $call T.t_var (id))) T.t_bot ($call close_rec (cx, res0, id,
      n))
  // §5.3a — see `func_close`. A top-level `$decl` of a `$func` is typed here rather than
  // in `infer_func`, because its own name has to be bound while its body is typed (§5.5).
  $decl ret  $call func_close (cx, e, n, ps, r.tys, res, mr, id)
}.ret

$decl infer_func $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl ps $call group_items ($call op (n, 0))
  $decl r  $call infer_params (cx, e, ps, T.tys.nil, e)
  $decl mr $call mark_params (cx, ps, r.tys, r.env, 0, 0, n)
  // Each `$func` has its own error set (§4.15); save and restore the
  // enclosing one, since `$try` targets the *nearest* function.
  $decl saved    $call tval (cx.tryset)
  $decl cleared  $set cx.tryset T.t_bot
  $decl din      $set cx.fdepth ($call add ($call ival (cx.fdepth), 1))
  // §5.3a's owner rule leaves this body's own projection to R2 (`owner_check`).
  $decl fb0      $call sval (cx.fbody)
  $decl fb1      $set cx.fbody ($call fn_key_of (cx, $call op (n, 1)))
  $decl body     $call fn_body (cx, mr.env, $call op (n, 1))
  $decl fb2      $set cx.fbody fb0
  $decl dout     $set cx.fdepth ($call sub ($call ival (cx.fdepth), 1))
  $decl tries    $call tval (cx.tryset)
  $decl restored $set cx.tryset saved
  // §4.15: "The enclosing function's inferred return type gains
  // `type(e) & pat` as union members." Joining with ⊥ is the identity, so a
  // function with no `$try` is unaffected.
  $decl res  $call join_m (cx, body, tries)
  // §5.3a's first clause — the frame this `$func` returns to is gone by the time the
  // caller has the value — and the rest of it, in `func_close`.
  $decl ret  $call func_close (cx, e, n, ps, r.tys, res, mr, -1)
}.ret

// ----------------------------------------------------------------- §4.8 overloads

$decl is_over $func ($decl t T.proto_ty) $match t ($case {$prop tag "over"} true, $case t false)

// An argument as a parameter of type `p` sees it: storage where `p` wants storage or a
// trait object (§5.4, §6), a value everywhere else.
// §5.4 reads a reference through where a value is expected, and a parameter that is
// storage does not expect one — `&T`, or a union with a storage member, which is what a
// constructor that can fail answers (`<&T, none>`): read through, it was `<T, none>`,
// and the parameter its own type describes refused it.
$decl takes_ref $func ($decl p0 T.proto_ty) {
  $decl p   $call T.unroll (p0)
  $decl ret $match p ($case {$prop tag "ref"} true,
                      $case {$prop tag "union"} ($call refm_any ($call T.tys.val (p.members))),
                      $case p false)
}.ret
$decl arg_as $func ($decl p T.proto_ty, $decl raw T.proto_ty)
  $if ($or $call takes_ref (p) $call T.is_trait (p)) raw ($call deref_ty (raw))

$fwd over_fits

// §4.8: whether an argument fits a parameter — an overload argument fits when one of its
// candidates does, and §5.5 lets an argument still holding a placeholder fit anything
// (it resolves "as if it were ⊥", and the constraint is checked once the knot is tied).
$decl arg_fits $func ($decl p T.proto_ty, $decl raw T.proto_ty) {
  $decl a   $call arg_as (p, raw)
  $decl ret $if ($or $call has_free_var (a) $call T.sub (a, p)) true
           ($if ($and $call is_over (a) $call not ($call is_over (p)))
                ($call over_fits (p, a)) false)
}.ret

// The first candidate of overload `o` that parameter `p` accepts, or ⊥ (§4.8).
$decl cand_for $func ($decl cs T.tys.node, $decl p T.proto_ty) $match cs (
  $case {$prop tag "cons"}
    $if ($call T.sub ($call T.tval (cs.head), p)) ($call T.tval (cs.head))
        ($call cand_for ($call T.tys.val (cs.tail), p)),
  $case cs T.t_bot
)

$decl over_fits $func ($decl p T.proto_ty, $decl o T.proto_ty) $match o (
  $case {$prop tag "over"}
    $call not ($call T.same ($call cand_for ($call T.tys.val (o.cands), p), T.t_bot)),
  $case o false
)

// Every argument fits its parameter, and there are no more arguments than parameters
// (fewer is fine: the defaults fill in, §3.4).
$decl args_fit $func ($decl ps T.tys.node, $decl rs T.tys.node) $match rs (
  $case {$prop tag "cons"} $match ps (
      $case {$prop tag "cons"}
        $if ($call arg_fits ($call T.tval (ps.head), $call T.tval (rs.head)))
            ($call args_fit ($call T.tys.val (ps.tail), $call T.tys.val (rs.tail))) false,
      $case ps false),
  $case rs true
)

// §4.8: the **first** candidate whose parameters accept the arguments, left to right; a
// candidate that is itself an overload fits if any of its own do. ⊥ when none does.
$decl pick_cand $func ($decl cs T.tys.node, $decl rs T.tys.node) $match cs (
  $case {$prop tag "cons"} {
    $decl c   $call T.unroll ($call deref_ty ($call T.tval (cs.head)))
    $decl hit $match c (
        $case {$prop tag "func"} $if ($call args_fit ($call T.tys.val (c.params), rs)) c T.t_bot,
        $case {$prop tag "over"} ($call pick_cand ($call T.tys.val (c.cands), rs)),
        $case c T.t_bot
      )
    $decl ret $if ($call T.same (hit, T.t_bot)) ($call pick_cand ($call T.tys.val (cs.tail), rs))
                  hit
  }.ret,
  $case cs T.t_bot
)

// Each argument's type, as written, typed once: an overloaded call chooses its candidate
// from these and `check_typed` checks them against it.
$decl arg_types $func ($decl cx proto_ctx, $decl e env.node, $decl as Pa.nodes.node,
    $decl acc T.tys.node) $match as (
  $case {$prop tag "cons"}
    $call arg_types (cx, e, $call Pa.nodes.val (as.tail),
        $call T.tys.cons ($call infer (cx, e, as.head), acc)),
  $case as ($call T.tys.rev_free (acc, T.tys.nil))
)

// §4.8's lint: a candidate whose parameters are a subtype of an earlier one's is never
// chosen, since first fit takes the earlier one for every argument it accepts.
$decl covers $func ($decl a T.tys.node, $decl b T.tys.node) $match b (
  $case {$prop tag "cons"} $match a (
      $case {$prop tag "cons"}
        $if ($call T.sub ($call T.tval (b.head), $call T.tval (a.head)))
            ($call covers ($call T.tys.val (a.tail), $call T.tys.val (b.tail))) false,
      $case a false),
  $case b ($call T.tys.is_nil (a))
)

$decl shadowed_by $func ($decl earlier T.tys.node, $decl c T.proto_ty) $match earlier (
  $case {$prop tag "cons"} {
    $decl x   $call T.unroll ($call T.tval (earlier.head))
    $decl y   $call T.unroll (c)
    $decl hit $match x (
        $case {$prop tag "func"} $match y (
            $case {$prop tag "func"}
              ($call covers ($call T.tys.val (x.params), $call T.tys.val (y.params))),
            $case y false),
        $case x false
      )
    $decl ret $if hit true ($call shadowed_by ($call T.tys.val (earlier.tail), c))
  }.ret,
  $case earlier false
)

$decl lint_cands $func ($decl cx proto_ctx, $decl ns Pa.nodes.node, $decl ts T.tys.node,
    $decl seen T.tys.node) $match ns (
  $case {$prop tag "cons"} $match ts (
      $case {$prop tag "cons"} {
        $decl t   $call T.tval (ts.head)
        $decl chk $if ($call shadowed_by ($call T.tys.reverse (seen, T.tys.nil), t))
            ($call err (cx, "this candidate is never chosen: an earlier one accepts every argument it does, and §4.8 is first fit", ns.head))
            T.t_unit
        $decl ret $call lint_cands (cx, $call Pa.nodes.val (ns.tail), $call T.tys.val (ts.tail),
                      $call T.tys.cons (t, seen))
      }.ret,
      $case ts ()),
  $case ns ()
)

$decl ts_rest $func ($decl xs T.tys.node) $match xs (
  $case {$prop tag "cons"} ($call T.tys.val (xs.tail)),
  $case xs xs
)

// §3.6: a value enters a union as its most specific member, and one that is a subtype of
// two members neither of which is below the other has none — refused here, at the argument,
// rather than only by the backend, which has no position to give (`T.inject_slot`). A union
// argument is re-tagged member by member, so each of its members is asked.
$decl amb_members $func ($decl cx proto_ctx, $decl ms T.tys.node, $decl ws T.tys.node,
                         $decl p T.proto_ty, $decl x Pa.proto_node) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_int ($call T.inject_slot (ws, $call T.tval (ms.head)), -2))
        ($do ($call err (cx, $call concat ("ambiguous: ", $call concat ($call T.show (ms.head),
              $call concat (" is a subtype of two members of ", $call concat ($call T.show (p),
              " and neither is below the other (§3.6)")))), x)) ())
        ($call amb_members (cx, $call T.tys.val (ms.tail), ws, p, x)),
  $case ms ()
)
$decl inject_check $func ($decl cx proto_ctx, $decl a T.proto_ty, $decl p T.proto_ty,
                          $decl x Pa.proto_node) {
  $decl pu  $call T.unroll ($call deref_ty (p))
  $decl au  $call T.unroll ($call deref_ty (a))
  // ⊥ is a subtype of every member and enters none — the code is unreachable (§7.8).
  $decl ret $if ($or $call has_free_var (a)
                $or $call has_free_var (p) $call T.same (au, T.t_bot)) () ($match pu (
      $case {$prop tag "union"} $match au (
          $case {$prop tag "union"}
            $call amb_members (cx, $call T.tys.val (au.members), $call T.tys.val (pu.members),
                p, x),
          $case au $call amb_members (cx, $call T.tys.cons (au, T.tys.nil),
                       $call T.tys.val (pu.members), p, x)),
      $case pu ()))
}.ret

// One argument against its parameter: §6's coercion, §5.3a's escape, a deferred call
// against a function still being typed, §4.8's overload resolution, and the subtype check
// — or §5.5's deferral of it while a knot is open. False on an error.
// What a refused or deferred argument check says first: made only where it is said, since
// §7.1 builds a `$decl`'s value whether or not anything reads it.
$decl arg_why $func ($decl i 0)
  $call concat ("argument ", $call concat ($call int_to_str (i), " is "))
$decl check_one $func ($decl cx proto_ctx, $decl e env.node, $decl p T.proto_ty,
                       $decl x Pa.proto_node, $decl raw T.proto_ty, $decl i 0,
                       $decl es T.cints.node, $decl pd -1) {
  $decl at0 $call arg_as (p, raw)
  // §4.8: an overload passed where one type is expected resolves to the first
  // candidate the parameter accepts; passed to an overload parameter it stays one.
  $decl at  $if ($and $call is_over (at0) $call not ($call is_over (p)))
                ($match at0 (
                    $case {$prop tag "over"} ($call cand_for ($call T.tys.val (at0.cands), p)),
                    $case at0 at0))
                at0
  // What is passed holds a place when the parameter takes storage and the argument is
  // one, or when the value read through it holds one (§5.4) — recorded for `owns_x`.
  // A value coerced to a trait object passes the object, which refers to the value's own
  // storage (`tobj_of`): frame-bound as `traitsof_frame` says, and own as `owns_arg` says.
  $decl tco $if ($call T.is_trait (p))
                ($and $call not ($call T.is_trait ($call deref_ty (raw)))
                      $match raw ($case {$prop tag "ref"} false, $case raw true))
                false
  $decl pl  $if tco
                ($if ($call traitsof_frame (cx, e, x, raw))
                     ($set cx.placed ($call strs.cons ($call fn_key_of (cx, x),
                          $call strs.val (cx.placed))))
                     ($call strs.val (cx.placed)))
                ($call note_placed (cx, x, $if ($call takes_ref (p)) raw ($call deref_ty (raw))))
  $decl sr  $if tco ($set cx.slotref ($call strs.cons ($call fn_key_of (cx, x),
                                                        $call strs.val (cx.slotref))))
                ($call strs.val (cx.slotref))
  $decl cw  $call coerce_why (x, raw, p)
  $decl ia  $call inject_check (cx, at, p, x)
  // Both as the parameter takes the argument (`arg_as`): a reference passed where a value
  // is wanted is read through (§5.4), and the copy holds nothing of where it was read from.
  // Asked of the raw type, a `$call cons ($call at (a, i), acc)` lent its result the
  // array's frame and refused passing it on. A trait object read out of storage is a copy
  // too (§6 makes one over storage only of what is not one already, as `note_barg` asks).
  $decl as  $if ($and $call T.is_trait (p) $call T.is_trait ($call deref_ty (raw)))
                ($call deref_ty (raw)) ($call arg_as (p, raw))
  $decl ae  $if ($call T.ci_mem (es, $call sub (i, 1)))
                ($call arg_escapes (cx, e, x, as, p, i)) raw
  // §5.3a's borrowing: an argument whose parameter the callee's result borrows lends what
  // it carries to the result — and for a callee still being typed, whose borrows are not
  // known yet, every function- or trait-typed argument does, which can only be stricter.
  $decl bw  $if ($or $call T.ci_mem (es, $call add (63, i))
                     $and $call lt (-1, pd) $call T.markable (p))
                ($call note_barg (cx, e, x, as, p)) ()
  // DEFER.md: the callee frees this parameter (through the root), so a name passed here
  // is freed by this function too.
  $decl fr  $if ($call T.ci_mem (es, $call add (127, i))) ($call free_arg (cx, e, x, raw)) ()
  // A callee still being typed: its escaping parameters come later (`func_close`).
  // Only an argument that could be refused or could carry a mark is worth keeping,
  // and nearly none is — keeping every one made each closing function rescan them.
  $decl rec $set cx.pesc ($if ($or $call lt (pd, 0)
                                   $call not ($call may_escape (cx, e, x, raw, p)))
                              ($call pesc_list.val (cx.pesc))
                ($call pesc_list.cons ($call pesc_ent (pd, $call sub (i, 1), x, raw,
                    p, $call ival (cx.curfn), $call fframes.val (cx.fstack), e), cx.pesc)))
  $decl ret $if ($call not ($call eq_str (cw, "")))
      ($do ($call err (cx, cw, x)) false)
      ($if ($call T.sub (at, p)) true
      // §5.5: a constraint on an unresolved `R` is checked after the knot is tied, not
      // now — otherwise every call inside a recursive group would fail against its own
      // placeholder.
      ($if ($or $call has_free_var (at) $call has_free_var (p))
          ($do ($call defer_check (cx, at, p, $call arg_why (i), x)) true)
          ($do ($call T.explain (at, p))
               ($do ($call err (cx, $call concat ($call arg_why (i),
                         $call concat ($call T.show (at),
                         $call concat (", expected ", $call concat ($call T.show (p),
                             $call T.why_not (at, p))))), x))
                    false))))
}.ret

$decl check_args $func ($decl cx proto_ctx, $decl e env.node, $decl ps T.tys.node,
                        $decl as Pa.nodes.node, $decl n Pa.proto_node, $decl i 1,
                        $decl es T.cints.node, $decl pd -1) $match as (
  $case {$prop tag "cons"} $match ps (
      $case {$prop tag "cons"}
        $if ($call check_one (cx, e, ps.head, as.head, $call infer (cx, e, as.head), i, es, pd))
            ($call check_args (cx, e, ps.tail, as.tail, n, $call add (i, 1), es, pd)) false,
      $case ps ($do ($call err (cx, "too many arguments", n)) false)
    ),
  // Fewer arguments than parameters is fine: the defaults fill in (§3.4).
  $case as true
)

// The same, against types already inferred — an overloaded call types its arguments
// once, to choose a candidate (§4.8), and checks them against it without typing again.
$decl check_typed $func ($decl cx proto_ctx, $decl e env.node, $decl ps T.tys.node,
                         $decl as Pa.nodes.node, $decl rs T.tys.node, $decl n Pa.proto_node,
                         $decl i 1, $decl es T.cints.node) $match as (
  $case {$prop tag "cons"} $match ps (
      $case {$prop tag "cons"}
        $if ($call check_one (cx, e, ps.head, as.head, $call T.tys.nth (rs, 0), i, es, -1))
            ($call check_typed (cx, e, ps.tail, as.tail, $call ts_rest (rs), n, $call add (i, 1),
                es)) false,
      $case ps ($do ($call err (cx, "too many arguments", n)) false)
    ),
  $case as true
)

// §3.4: a call leaving off trailing arguments takes their defaults from the callee's
// definition, so its callee must name one (`names_def`); through a function value the
// arguments are all passed. Stage 0 carries a function's defaults with its value and runs
// such a call, so this is the compiler's rule: lowering has no definition to read them
// from, and a §7.3 pair has no room for them.
// The `$func` prop a callee names, as `dfr_ent`: through its name's mark, or off a named
// target's type. Anything else is not one, or not one `prop_ty` recorded.
$decl callee_dfr $func ($decl cx proto_ctx, $decl e env.node, $decl f Pa.proto_node) {
  $decl id $match f (
      $case {$prop tag "name"} ($call dfr_named (e, f.text, $call dfr_mark (f.text))),
      $case {$prop tag "proj_name"} {
        $decl tg   $call node_val (f.target)
        $decl ret2 $match tg (
            $case {$prop tag "name"}
              ($call opaque_id ($call prop_cv_t (($call lookup (e, tg.text)).ty, f.field))),
            $case tg -1)
      }.ret2,
      $case f -1)
  $decl ret $if ($call lt (id, 0)) proto_dfr ($call find_dfr ($call dfr_list.val (cx.dfrs), id))
}.ret
$decl short_ok $func ($decl cx proto_ctx, $decl e env.node, $decl f Pa.proto_node,
                      $decl ps T.tys.node, $decl as Pa.nodes.node, $decl n Pa.proto_node) {
  $decl k   $call Pa.nodes.length (as, 0)
  $decl ret $if ($call lt (k, $call T.tys.length (ps, 0)))
      ($if ($call names_def (e, f)) {
           // Lowering's `build_wrap`: the omitted defaults are evaluated in a wrapper.
           $decl d    $call callee_dfr (cx, e, f)
           $decl ret2 $if ($call lt (k, d.need))
               ($do ($call err (cx, $call concat ("an omitted argument's default reads ",
                        $call concat (d.name,
                            ", a binding of the frame its function is written in, and a short call evaluates it in a wrapper of its own, which has no such frame (§3.4): pass every argument")),
                        n)) false)
               true
         }.ret2
           ($do ($call err (cx,
                    "an omitted argument needs its default, and this callee is a function value whose definition is not known here (§3.4): pass every argument",
                    n)) false))
      true
}.ret

// Below `specialize_with`, which it needs.
$fwd infer_apply

// An overload's choice (§4.8): the candidate's type, its position as a path through nested
// overloads (`"1/0"`), and whether a template was chosen, which is when lowering needs the
// choice handed across (`note_over`). ⊥ when nothing fits.
$decl pick_res $func ($decl t T.proto_ty, $decl p "", $decl tm P.boolean)
  { $decl ty t  $decl path p  $decl tmpl tm }
$decl pick_none $call pick_res (T.t_bot, "", false)
// The identity at `pick_res`: `pick_cx` is `$fwd`'d, so above its completion its result is
// §5.5's placeholder, and projecting off one fails.
$decl pick_val  $func ($decl x pick_none) x
// Below `infer_apply`, whose pieces it shares.
$fwd pick_cx
$fwd note_over
// §5.3a: a call that constructs, handed to lowering as "c:<sctx>|<file>:<line>:<col>". A
// top-level item holding one is the program's to own (lowering's `ctor_in`), and when the
// callee is a value lowering has no type to ask until it lowers the item.
$decl note_ctor $func ($decl cx proto_ctx, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl key $call concat ("c:", $call concat ($call sval (cx.sctx), $call concat ("|",
                $call concat ($call file_name (cx), $call concat (":",
                $call concat ($call int_to_str (sp.line), $call concat (":",
                $call int_to_str (sp.col))))))))
  $decl ret $set cx.ualloc ($call strs.cons (key, $call strs.val (cx.ualloc)))
}.ret

$decl infer_call_std $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl ft   $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl args $call group_items ($call op (n, 1))
  $decl ret $match ft (
      $case {$prop tag "func"} {
        $decl rv $call T.tval (ft.result)
        $decl pd $match rv (
            $case {$prop tag "var"}
              $if ($call in_prog ($call hint_list.val (cx.inprog),
                       $call callee_name ($call op (n, 0)), rv.id)) rv.id -1,
            $case rv -1)
        $decl ok $call check_args (cx, e, ft.params, args, n, 1, $call T.cints.val (ft.esc), pd)
        $decl cp $if ($call lt (-1, pd))
            ($do ($set cx.ctorpend ($call T.cints.cons (pd, $call T.cints.val (cx.ctorpend)))) ())
            ()
        $decl sh $call short_ok (cx, e, $call op (n, 0), $call T.tys.val (ft.params), args, n)
        // DEFER.md: a callee still being typed has no answer yet, which counts as "may".
        $decl nr0 $call T.ci_mem ($call T.cints.val (ft.esc), 1000)
        $decl nr $if ($or nr0 $call lt (-1, pd))
                     ($do ($set cx.nonroot ($call strs.cons ($call fn_key_of (cx, n),
                              $call strs.val (cx.nonroot))))
                          ()) ()
        // §5.3a: a constructing call is the caller's `$new`, whether it names the definition
        // or goes through a value — the value answers the deferrals beside the block.
        $decl ct $if ($call T.ci_mem ($call T.cints.val (ft.esc), 2000))
            ($do ($set cx.ctorcalls ($call strs.cons ($call fn_key_of (cx, n),
                     $call strs.val (cx.ctorcalls)))) ($do ($call note_ctor (cx, n)) ()))
            ()
        $decl cb $if ($call extern_callee (cx, $call op (n, 0)))
            ($call chk_cbs (cx, e, $call T.tys.val (ft.params), args)) T.t_unit
        // A `$decl` initializer keeps a reference (§5.4), and `result` is
        // storage now, so the type has to be taken out of it here.
        $decl ret2  $if ok ($call T.tval (ft.result)) T.t_bot
      }.ret2,
      // §4.8: the first candidate accepting the arguments, then checked as an ordinary call.
      // A template candidate is applied (§4.9) to see whether it fits (STDLIB.md, P7).
      $case {$prop tag "over"} {
        $decl rs   $call arg_types (cx, e, args, T.tys.nil)
        $decl pk   $call pick_val ($call pick_cx (cx, e, $call T.tys.val (ft.cands), rs, n, 0))
        $decl nt   $if pk.tmpl ($call note_over (cx, n, pk.path)) ()
        $decl c    $call T.tval (pk.ty)
        $decl ret2 $match c (
            $case {$prop tag "func"} {
              $decl ok   $call check_typed (cx, e, $call T.tys.val (c.params), args, rs, n, 1,
                             $call T.cints.val (c.esc))
              // §3.4: an overload's candidates are values (§4.8), so no definition is
              // named — the empty environment says so. A template candidate is
              // specialised, and its instance is a definition.
              $decl sh   $if pk.tmpl true
                  ($call short_ok (cx, env.nil, $call op (n, 0), $call T.tys.val (c.params),
                      args, n))
              // §5.3a: a constructor candidate is called through the group's value.
              $decl ct   $if ($call T.ci_mem ($call T.cints.val (c.esc), 2000))
                  ($do ($set cx.ctorcalls ($call strs.cons ($call fn_key_of (cx, n),
                           $call strs.val (cx.ctorcalls)))) ($do ($call note_ctor (cx, n)) ()))
                  ()
              $decl ret3 $if ok ($call T.tval (c.result)) T.t_bot
            }.ret3,
            $case c ($call err (cx, $call concat ("no candidate of ", $call concat ($call T.show (ft),
                " accepts these arguments (§4.8)")), n))
          )
      }.ret2,
      // §3.6: a call on ⊥ stays ⊥ rather than reporting a second error.
      $case {$prop tag "bottom"} T.t_bot,
      // §4.9: application infers the generics from the argument shapes. Stage 0 does
      // not (BOOTSTRAP.md §1.1 keeps it out of the subset), and stage 1 never relies on it.
      $case {$prop tag "tmpl"} ($call infer_apply (cx, e, ft.id, args, n)),
      $case ft ($call err (cx, $call concat ($call T.show (ft), " is not callable"), n))
    )
}.ret

// §2.2: `$if c a b` is sugar for `$match c ($case true a, $case false b)`.

// §8's `box_ptr`, `unbox` and arrays, which the root block binds at marker types because
// it cannot say "for any T" (`T.ffi_box`). A name is the intrinsic when its type is the
// marker, so a user's own `unbox` shadows it as it shadows any other name; `$primitives.unbox`
// and the others are the intrinsic wherever they are written (§2.1).
$decl ffi_member $func ($decl nm "")
  $if ($or $or $call eq_str (nm, "box_ptr")
               $or $call eq_str (nm, "unbox") $call eq_str (nm, "array_ptr")
           $or $call eq_str (nm, "array")
              $or $call eq_str (nm, "size_of")
                  $call eq_str (nm, "array_view")) nm ""
// The intrinsic a marker type stands for, or "".
$decl ffi_marker $func ($decl t T.proto_ty)
  $if ($call T.same (t, T.ffi_box)) "box_ptr"
  ($if ($call T.same (t, T.ffi_unbox)) "unbox"
  ($if ($call T.same (t, T.ffi_array)) "array"
  ($if ($call T.same (t, T.ffi_at)) "at"
  ($if ($call T.same (t, T.ffi_alen)) "alen"
  ($if ($call T.same (t, T.ffi_aptr)) "array_ptr"
  ($if ($call T.same (t, T.ffi_size)) "size_of"
  ($if ($call T.same (t, T.ffi_aview)) "array_view" "")))))))
$decl ffi_named $func ($decl e env.node, $decl c Pa.proto_node) {
  $decl f   $call lookup (e, $call callee_name (c))
  // By the marker alone, as lowering's `ffi_l` does: an alias of the intrinsic is the
  // intrinsic, whatever it is called, and a user's own `unbox` has no marker type.
  $decl ret $if ($call not (f.ok)) "" ($call ffi_marker (f.ty))
}.ret
// A module's alias, `M.unbox`: a name's block holding the member at a marker type.
$decl ffi_field $func ($decl e env.node, $decl c proto_projn) {
  $decl f   $call lookup (e, $call callee_name (c.target))
  $decl t   $call T.unroll ($call deref_ty (f.ty))
  $decl ret $if ($call not (f.ok)) "" ($match t (
      $case {$prop tag "block"} {
        $decl fd   $call T.find_field (t.fields, c.field)
        $decl pr   $call T.find_prop (t.props, c.field)
        $decl ret2 $if ($call not ($call eq_str (fd.name, ""))) ($call ffi_marker (fd.ty))
                       ($if ($call not ($call eq_str (pr.name, ""))) ($call ffi_marker (pr.ty)) "")
      }.ret2,
      $case t ""))
}.ret
$decl ffi_which $func ($decl e env.node, $decl c Pa.proto_node) $match c (
  $case {$prop tag "proj_name"}
    $if ($call is_primitives (c.target)) ($call ffi_member (c.field)) ($call ffi_field (e, c)),
  $case c ($call ffi_named (e, c))
)

$decl is_bot_ty $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "bottom"} true,
  $case t false
)

// What `at` answers through an array of type `t`: `&mut T`, or `&const T` through a
// `const [T]` (§8).
$decl arr_ref_q $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "array"} $if ($call eq_str (t.qual, "const")) "const" "mut",
                      $case t "mut")
}.ret

// The element type of an array argument, or ⊥ after reporting what it was instead.
$decl arr_elem $func ($decl cx proto_ctx, $decl t T.proto_ty, $decl w "", $decl n Pa.proto_node) {
  $decl u   $call T.unroll (t)
  $decl ret $match u (
      $case {$prop tag "array"} ($call T.tval (u.elem)),
      $case {$prop tag "bottom"} T.t_bot,
      $case u ($call err (cx, $call concat (w, $call concat (" takes an array, found ",
                  $call T.show (u))), n)))
}.ret

$decl want_int $func ($decl cx proto_ctx, $decl t T.proto_ty, $decl what "", $decl n Pa.proto_node)
  $if ($call T.sub (t, T.t_int)) true
      ($do ($call err (cx, $call concat (what, $call concat (" is ", $call concat ($call T.show (t),
               ", expected Int"))), n)) false)

// §8's arrays: `array (n, example)` is `n` copies of the example, `[T]` at its type, and
// what it holds is storage — so A0 holds for it as for `$alloc` (§5.3a): no place inside.
// `at (a, i)` is the element's storage, `&mut T`; `alen (a)` and `array_ptr (a)` are `Int`.
$decl infer_arr $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form, $decl w "",
                       $decl args Pa.nodes.node, $decl na 0) {
  $decl need $if ($or $call eq_str (w, "array") $call eq_str (w, "at")) 2 1
  $decl ret  $if ($call not ($call eq_int (na, need)))
      ($call err (cx, $call concat (w, $call concat (" takes ", $call concat ($call int_to_str (need),
          $if ($call eq_int (need, 1)) " argument" " arguments"))), n))
      ($if ($call eq_str (w, "array")) {
         $decl k    $call want_int (cx, $call deref_ty ($call infer (cx, e,
                        $call Pa.nodes.nth (args, 0))), "array's length", n)
         $decl v    $call deref_ty ($call infer (cx, e, $call Pa.nodes.nth (args, 1)))
         $decl np   $call no_place (cx, v, n)
         $decl ret2 $if k ($call T.t_array (v)) T.t_bot
       }.ret2 {
         $decl el   $call arr_elem (cx, $call deref_ty ($call infer (cx, e,
                        $call Pa.nodes.nth (args, 0))), w, n)
         $decl ok   $if ($call eq_str (w, "at"))
                        ($call want_int (cx, $call deref_ty ($call infer (cx, e,
                             $call Pa.nodes.nth (args, 1))), "at's index", n)) true
         $decl ret2 $if ($call is_bot_ty (el)) T.t_bot
                        ($if ($call eq_str (w, "at"))
                             ($if ok ($call T.t_ref ($call arr_ref_q ($call deref_ty (
                                  $call infer (cx, e, $call Pa.nodes.nth (args, 0)))), el))
                                  T.t_bot)
                             T.t_int)
       }.ret2)
}.ret

// TEXT.md step 7: `size_of (example)` is an `Int`, the example evaluated and only its type
// used; `array_view (addr, n, example)` is the `[T]` of `n` elements at an address, typed by
// the example, and like `unbox`'s memory what it names is storage, so A0 holds for it.
$decl infer_aview $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form, $decl w "",
                         $decl args Pa.nodes.node, $decl na 0)
  $if ($call eq_str (w, "size_of"))
      ($if ($call eq_int (na, 1)) {
         $decl v    $call type_only (cx, e, $call Pa.nodes.nth (args, 0))
         $decl ret2 T.t_int
       }.ret2 ($call err (cx, "size_of takes one argument, an example", n)))
      ($if ($call eq_int (na, 3)) {
         $decl a    $call want_int (cx, $call deref_ty ($call infer (cx, e,
                        $call Pa.nodes.nth (args, 0))), "array_view's address", n)
         $decl k    $call want_int (cx, $call deref_ty ($call infer (cx, e,
                        $call Pa.nodes.nth (args, 1))), "array_view's length", n)
         $decl v    $call deref_ty ($call type_only (cx, e, $call Pa.nodes.nth (args, 2)))
         $decl np   $call no_place (cx, v, n)
         $decl ret2 $if ($and a k) ($call T.t_array (v)) T.t_bot
       }.ret2 ($call err (cx,
          "array_view takes three arguments, an address, a length and an example", n)))

// `box_ptr (r)`: the address of storage, so the argument must be a reference and is
// not read through. `unbox (addr, example)`: the reference at an address, typed by
// the example — allocated and writable, because what it points at is the C side's
// and outside every frame (§4.16 rule 1: unsafe by declaration).
$decl infer_ffi $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form, $decl w "") {
  $decl args $call group_items ($call op (n, 1))
  $decl na   $call Pa.nodes.length (args, 0)
  $decl ret  $if ($or $call eq_str (w, "size_of") $call eq_str (w, "array_view"))
      ($call infer_aview (cx, e, n, w, args, na))
      ($if ($if ($call eq_str (w, "box_ptr")) false ($call not ($call eq_str (w, "unbox"))))
      ($call infer_arr (cx, e, n, w, args, na))
      ($if ($call eq_str (w, "box_ptr"))
      ($if ($call eq_int (na, 1)) {
         $decl t    $call T.unroll ($call infer (cx, e, $call Pa.nodes.nth (args, 0)))
         $decl ret2 $match t (
             $case {$prop tag "ref"} T.t_int,
             $case t ($call err (cx, $call concat ("box_ptr takes storage, found ",
                 $call T.show (t)), n)))
       }.ret2 ($call err (cx, "box_ptr takes one argument, the storage", n)))
      ($if ($call eq_int (na, 2)) {
         $decl a    $call deref_ty ($call infer (cx, e, $call Pa.nodes.nth (args, 0)))
         $decl ok   $if ($call T.sub (a, T.t_int)) true
             ($do ($call err (cx, $call concat ("unbox's address is ", $call concat (
                  $call T.show (a), ", expected Int")), n)) false)
         $decl v    $call deref_ty ($call type_only (cx, e, $call Pa.nodes.nth (args, 1)))
         // §5.3a's A0 holds for C's memory too: what `unbox` names is storage.
         $decl np   $call no_place (cx, v, n)
         $decl ret2 $if ok ($call T.t_ref_k ("mut", v, T.k_alloc)) T.t_bot
       }.ret2 ($call err (cx, "unbox takes two arguments, an address and an example", n)))))
}.ret

$decl infer_call $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl w   $call ffi_which (e, $call op (n, 0))
  // This call's own borrow record, saved and restored around it so a call nested in an
  // argument keeps its own.
  $decl sm  $call T.cints.val (cx.bmarks)
  $decl sf  $call P.bval (cx.bframe)
  $decl z1  $set cx.bmarks T.cints.nil
  $decl z2  $set cx.bframe false
  $decl r0  $if ($call eq_str (w, "")) ($call infer_call_std (cx, e, n))
                ($call infer_ffi (cx, e, n, w))
  // A result that borrows a frame-bound argument is frame-bound, and carries what the
  // argument carried — so the caller's own §5.3a sees where it came from.
  $decl bm  $call T.cints.val (cx.bmarks)
  $decl r1  $if ($call P.bval (cx.bframe)) ($call T.make_frame (r0)) r0
  $decl r   $call mark_all (r1, bm)
  $decl b1  $set cx.bmarks sm
  $decl b2  $set cx.bframe sf
  $decl pl  $call note_placed (cx, n, r)
  $decl ret r
}.ret
$decl infer_if $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl c   $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl chk $if ($call T.sub (c, T.t_bool)) T.t_unit
            ($if ($call has_free_var (c))
                ($call defer_check (cx, c, T.t_bool, "$if condition is ", n))
                ($call err (cx, $call concat ("$if condition must be Bool, found ",
                                $call T.show (c)), n)))
  $decl a   $call infer (cx, e, $call op (n, 1))
  $decl b   $call infer (cx, e, $call op (n, 2))
  $decl ret $call join_m (cx, a, b)
}.ret

// §4.8a: the value is the first member; the type is the union of all of them.
// The members after the first are type-only (§5.7).
$decl infer_union $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl ms  $call group_items ($call op (n, 0))
  $decl ret $call T.t_union ($match ms (
      $case {$prop tag "cons"}
        $call T.tys.cons ($call infer (cx, e, ms.head),
            $call type_only_tys (cx, e, $call Pa.nodes.val (ms.tail), T.tys.nil)),
      $case ms T.tys.nil))
}.ret

// §4.7: "Inside an arm, `e` (by its name) is narrowed to `type(e) & P`."
// Narrowing needs a name to rebind, which is why §4.7 reaches fields "through
// the narrowed scrutinee".
$decl narrow $func ($decl e env.node, $decl scrut Pa.proto_node, $decl t T.proto_ty) $match scrut (
  $case {$prop tag "name"} $call bind (e, scrut.text, t),
  $case scrut e
)

// §4.7 is **first fit**, so an arm whose pattern covers the *whole* scrutinee type
// leaves every arm after it dead. That is worth reporting, because it is almost
// always one mistake: a pattern is a type-only position (§5.7) and there is no
// syntax for writing a type, so `$case 1` denotes the *type* of `1` — `Int` — and
// claims every integer. The intended `$match n ($case 1 …, $case n …)` then answers
// the first arm for every `n`, and nothing said so.
//
// The test is against the whole scrutinee, not against what earlier arms left, and
// that distinction is the whole design of the check. "This arm exhausts the
// remainder" is true of the *last meaningful* arm of every correct `$match` —
// §5.6 requires exhaustiveness and BOOTSTRAP §1.3 makes a trailing catch-all the
// idiom throughout stage 1, so a catch-all that the types say is unreachable is
// the normal shape of working code. Only an arm that covers everything *by itself*
// is evidence of the error, and no correct arm of a partitioning `$match` does.
//
// It therefore does not catch a merely duplicated arm (`$case A …, $case A …`).
// Reporting that needs "what the earlier arms left", which is exactly the test that
// fires on every catch-all — so it is left out rather than made noisy.
// An arm whose pattern no member of the scrutinee's union is of can never run (§4.7 picks
// an arm by the member the discriminator names). It is the other half of the check above,
// and as surely a mistake: usually a misspelt tag — `{$prop tag "err"}` against AST nodes
// tagged `"error"` compiled to a C `switch` arm with no `case`, which is how it was found.
// Only a union asks: a `$match` on anything else has no discriminator, and its first arm
// always wins. A type still holding §5.5's placeholder is not judged, since subtyping
// against one is provisional. A pattern naming storage — the `$case x` catch-all with `x`
// bound to a `$mut` cell — is read through, as the scrutinee is: a `$decl` keeps the
// reference (§5.4), and it was the reference type that made such an arm look dead.
$decl none_sub $func ($decl xs T.tys.node, $decl pt T.proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($call T.sub ($call T.tval (xs.head), pt)) false
        ($call none_sub ($call T.tys.val (xs.tail), pt)),
  $case xs true
)
$decl dead_arm $func ($decl st T.proto_ty, $decl pt T.proto_ty) {
  $decl u   $call T.unroll (st)
  $decl ret $if ($or $call has_free_var (st) $call has_free_var (pt)) false
      ($match u ($case {$prop tag "union"} ($call none_sub ($call T.tys.val (u.members), pt)),
                 $case u false))
}.ret

// Whether a pattern covers the whole scrutinee by itself: its very type, or a supertype of
// it — `$case ()` always, `$case {}` over blocks (§4.7). A type still holding §5.5's
// placeholder is judged by identity alone, since subtyping against one is provisional.
$decl covers_all $func ($decl st T.proto_ty, $decl pt T.proto_ty)
  $if ($call T.same (pt, st)) true
      ($if ($or $call has_free_var (st) $call has_free_var (pt)) false
           ($call T.sub (st, pt)))

$decl infer_arms $func ($decl cx proto_ctx, $decl e env.node, $decl scrut Pa.proto_node,
                        $decl st T.proto_ty, $decl arms Pa.nodes.node, $decl acc T.proto_ty)
                            $match arms (
  $case {$prop tag "cons"} {
    $decl a  arms.head
    // A pattern is a type-only position (§5.7): never evaluated, only its
    // type used — which is exactly what `infer` returns.
    $decl pt   $call type_only (cx, e, $call op (a, 0))
    $decl rest $call Pa.nodes.val (arms.tail)
    // A trait object's wider arm has its own message below; its very type is this one's.
    $decl dead $if ($call Pa.nodes.is_nil (rest)) 0
        ($if ($if ($call T.is_trait (st)) ($call T.same (pt, st))
                  ($call covers_all (st, $call deref_ty (pt))))
             ($do ($call err (cx, "this arm's pattern covers the whole scrutinee type, so the arms after it cannot be reached (§4.7 is first fit). A pattern is a *type* (§5.7): `$case 1` means Int, not the value 1", a)) 0)
             0)
    // §4.7: "A trait object is not inspected." Its referent's type is erased, so an arm is
    // decided here: a supertype of the trait always matches and leaves nothing for the arms
    // after it, and anything else never matches. Either way the arm sees the trait object.
    $decl tro $call T.is_trait (st)
    $decl nom $if tro 0
        ($if ($call dead_arm (st, $call deref_ty (pt)))
             ($do ($call err (cx, $call concat ("this arm's pattern, ", $call concat ($call T.show (pt),
                  ", is no member of the scrutinee's type, so the arm can never run (§4.7) — is a tag misspelt?")), a)) 0)
             0)
    $decl tok $if tro ($call T.sub (st, pt)) false
    $decl tck $if tro
        ($if tok
             ($if ($or $call Pa.nodes.is_nil (rest) $call T.same (pt, st)) 0
                  ($do ($call err (cx, "this arm always matches a trait object (§4.7), so the arms after it cannot be reached", a)) 0))
             ($do ($call err (cx, "a trait object is not inspected (§4.7): this pattern is not a supertype of its trait, so the arm can never match; match on a union holding it, or ask it through a member", a)) 0))
        0
    // §4.7: narrowed to `type(e) & P` — as a selection, not an intersection.
    $decl e2  $call narrow (e, scrut, $if tro st ($call T.restrict (st, pt)))
    $decl bt  $call infer (cx, e2, $call op (a, 1))
    $decl ret $call infer_arms (cx, e, scrut, st, rest, $call join_m (cx, acc, bt))
  }.ret,
  $case arms acc
)

$decl infer_match $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl sn   $call op (n, 0)
  $decl st   $call deref_ty ($call infer (cx, e, sn))
  $decl arms $call group_items ($call op (n, 1))
  $decl ret  $call infer_arms (cx, e, sn, st, arms, T.t_bot)
}.ret

// §4.15. The error set is inferred, not declared.
$decl infer_try $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  // §4.15: "Outside a `$func` (file top level, prop initializer) it is a compile
  // error." `$try` returns from the nearest enclosing `$func`, and there is none
  // — so nothing rejected it, and such a program was refused only *incidentally*,
  // by the backend failing to coerce the matched member into the thunk's result
  // type. That message named the symptom and not the rule.
  $decl here $if ($call lt (0, $call ival (cx.fdepth))) T.t_bot
      ($call err (cx, "$try is only valid inside a $func: it returns from the nearest enclosing one, and a file's top level or a $prop initializer has none (§4.15)", n))
  $decl vt $call infer (cx, e, $call op (n, 0))
  $decl pt $call infer (cx, e, $call op (n, 1))
  $decl added $set cx.tryset
      ($call T.join (cx.tryset, $call T.restrict ($call deref_ty (vt), pt)))
  // §4.15: "otherwise the expression's value is `e`, narrowed to
  // `type(e) & ¬pat`." For a union of tag shapes — which is what every
  // fallible result is — that is exactly dropping the covered members.
  $decl ret $call T.minus (vt, pt)
}.ret

// ------------------------------------------------ $template and $specialize

$fwd generic_names_list

$decl generic_names $func ($decl n Pa.proto_node, $decl acc strs.node) $match n (
  $case {$prop tag "name"}  $call strs.cons (n.text, acc),
  $case {$prop tag "group"} $call generic_names_list (n.items, acc),
  // `($decl K bound)`, one bounded generic (§4.9).
  $case {$prop tag "form"}  $call strs.cons ($call Pa.generic_name (n), acc),
  $case n acc
)

$decl generic_names_list $func ($decl xs Pa.nodes.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call generic_names_list (xs.tail, $call strs.cons ($call Pa.generic_name (xs.head), acc)),
  $case xs ($call strs.reverse (acc, strs.nil))
)

// **A compile-time identity is a function of where it is written, not of a counter.**
// `fresh (cx)` hands out positions in load order, so a template id and a prop's
// `cv_opaque` id both moved when anything ahead of them changed — and both end up in
// a module's *interface* (`list:Tmpl9`, `{box=o4,}`), which makes a serialised
// interface unstable across programs and a per-module cache unable to hit. This is
// the same correction lowering's `const_of` took; inference's was missed because the
// two are separate functions of the same name.
//
// A tag per kind keeps the two spaces apart, and the hash is wide (§9.3's `hmod`), so
// a collision between two distinct constructs is not a practical concern — and would
// be loud rather than silent, since `find_tmpl` looks a template up by id.
// The file's **short** name, not `cx.file`. §4.14 makes every import of one file the
// same module, but the path a module is reached by is the importer's business —
// `src/prelude.mpl` and `./src/prelude.mpl` are the same file, and hashing the
// spelling gave them different ids, so an interface would have depended on where its
// importer sat. The first cut of this did exactly that: the load-order dependency was
// gone and a path-spelling one had replaced it.
//
// It names a module as lowering does (`key_name`, `Pa.mod_name`): by its path under the
// entry's directory and the roots, so two modules sharing a basename are two names.

$decl ct_id $func ($decl cx proto_ctx, $decl tag 0, $decl n Pa.proto_node) {
  $decl sp $call P.span_of (n)
  $decl h0 $call T.hash_ctx ($call sval (cx.sctx), $call file_name (cx), tag)
  $decl ret  $call T.hmix ($call T.hmix (h0, sp.line), sp.col)
}.ret

$decl is_var_ty $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "var"} true,
  $case t false
)

// §4.9's self-specialisation: `$decl list $template T { … $specialize list T … }`.
// A `$decl`'s name inside its own initializer is §5.5's placeholder `R` — and the
// template's body is typed only at specialisation, in the environment recorded
// here, so `list` in it was still `R` then and `$specialize` refused it ("expects a
// template, found v1"). But a template's identity is where it is written
// (`ct_id`, tag 7), not anything its body determines, so it is known before the
// body is recorded: the name is bound to the template itself, and the knot is
// tied by §4.9's memo, which hands back the in-progress entry's `R`. Marked as the
// definition at `nn` for the index (`site_bind`), as every binder is: unmarked, the name in
// the body was another's to rename, and renaming the template left it behind.
$decl self_tmpl_env $func ($decl cx proto_ctx, $decl e env.node, $decl nm "",
    $decl init Pa.proto_node, $decl nn Pa.proto_node)
  $call site_bind (cx, $call bind (e, nm, $call T.t_tmpl ($call ct_id (cx, 7, init))), nm, nn)

$decl find_tmpl $func ($decl xs tmpl_list.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.id, i)) xs.head ($call find_tmpl (xs.tail, i)),
  $case xs ($call tmpl_rec (-1, strs.nil, Pa.proto_node, env.nil, ""))
)

// §4.9's other lint. A one-generic template takes the whole operand, and §5.1 makes a group a
// subtype of its first item — so under first fit a one-generic candidate written before a
// template of more generics claims every argument group whose first item its bound accepts,
// and the later one is chosen only for the rest. Reported when that can happen at all: the
// one bound and the other's first are comparable, an unbounded generic being `()`. A bound
// this cannot type — it names a generic, the F-bounded form — is not judged, so this can
// miss a case and never reports a wrong one. Nested overloads are read through, in order.
$decl tmpl_cands $func ($decl cx proto_ctx, $decl ts T.tys.node, $decl acc T.tys.node) $match ts (
  $case {$prop tag "cons"} {
    $decl t   $call T.unroll ($call deref_ty ($call T.tval (ts.head)))
    $decl a2  $match t (
        $case {$prop tag "tmpl"} ($call T.tys.cons (t, acc)),
        $case {$prop tag "over"} ($call tmpl_cands (cx, $call T.tys.val (t.cands), acc)),
        $case t acc)
    $decl ret $call tmpl_cands (cx, $call T.tys.val (ts.tail), a2)
  }.ret,
  $case ts acc
)

// The first `k` of `xs`, in order, in front of `ys`: what a memo gained over a shorter one
// is its first entries, since every change conses on or rolls back to an earlier list.
$decl memo_take_go $func ($decl xs memo_list.node, $decl k 0, $decl acc memo_list.node)
  $if ($call lt (0, k)) ($match xs (
      $case {$prop tag "cons"}
        $call memo_take_go ($call memo_list.val (xs.tail), $call sub (k, 1),
            $call memo_list.cons (xs.head, acc)),
      $case xs acc))
      acc
$decl memo_take $func ($decl xs memo_list.node, $decl k 0, $decl ys memo_list.node)
  $call memo_list.reverse ($call memo_take_go (xs, k, memo_list.nil), ys)
$decl memo_since $func ($decl xs memo_list.node, $decl x0 memo_list.node, $decl ys memo_list.node)
  $call memo_take (xs, $call sub ($call memo_list.length (xs, 0), $call memo_list.length (x0, 0)),
      ys)

// §4.9's memo after a typing whose diagnostics are dropped — a quiet one, or a trial rolled
// back with `errs_back` — as `infer_block`'s quiet pass leaves it: nothing but what loading a
// module made (`load_module` types it aloud). A specialisation memoised there is a hit for the
// typing after it, which then types nothing and reports nothing, so an error in a body first
// reached from a `$specialize`'s target, a bound, an overload's candidate, a member naming its
// receiver or a self-reaching body's first pass was lost (`quiet_memo.mpl`). Inside a quiet
// typing the memo is that one's to put back, and repeats still hit.
$decl memo_back $func ($decl cx proto_ctx, $decl q0 P.boolean, $decl mm0 memo_list.node,
                       $decl lq0 memo_list.node)
  $if q0 ($call eval_memo (cx.memo)) ($call memo_since ($call eval_memo (cx.lmemo), lq0, mm0))
// What a typing notes of places for §5.3a's walk at each function's close (`placed`, `slotref`,
// `setchk`, `settrait`), saved and put back around a typing whose errors are dropped: typed
// against a placeholder, a call to a later sibling or a self-reaching body's own instance is ⊥,
// which reads as a value coerced to a trait object over its own slot, and the typing after it
// only adds, so a valid program was refused (`prop_places.mpl`, `quiet_notes.mpl`).
$decl notes_of $func ($decl cx proto_ctx) {
  $decl pl $call strs.val (cx.placed)
  $decl sr $call strs.val (cx.slotref)
  $decl sc $call strs.val (cx.setchk)
  $decl st $call strs.val (cx.settrait)
}
$decl notes_put $func ($decl cx proto_ctx, $decl n $call notes_of (proto_ctx))
  $do ($set cx.placed n.pl) ($do ($set cx.slotref n.sr)
      ($do ($set cx.setchk n.sc) ($set cx.settrait n.st)))

// The retry of a body that reached itself keeps the first pass's specialisations that reached
// an in-progress entry, since their answers were typed against its placeholder and are what
// the second pass is typed against, and those a module's load made. One that reached nothing
// is the same typed again, so it goes with its errors (`quiet_memo.mpl`).
$decl memo_has $func ($decl xs memo_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) true ($call memo_has ($call memo_list.val (xs.tail), k)),
  $case xs false
)
$decl memo_reached $func ($decl xs memo_list.node, $decl k 0, $decl ls memo_list.node,
                          $decl acc memo_list.node)
  $if ($call lt (0, k)) ($match xs (
      $case {$prop tag "cons"}
        $call memo_reached ($call memo_list.val (xs.tail), $call sub (k, 1), ls,
            $if ($or $call bval (xs.head.rch) $call memo_has (ls, xs.head.key))
                ($call memo_list.cons (xs.head, acc)) acc),
      $case xs acc))
      acc
$decl memo_retry $func ($decl cx proto_ctx, $decl mb0 memo_list.node, $decl lb0 memo_list.node) {
  $decl xs  $call eval_memo (cx.memo)
  $decl ls  $call memo_since ($call eval_memo (cx.lmemo), lb0, memo_list.nil)
  $decl k   $call sub ($call memo_list.length (xs, 0), $call memo_list.length (mb0, 0))
  $decl ret $call memo_list.reverse ($call memo_reached (xs, k, ls, memo_list.nil), mb0)
}.ret
$decl quiet_ty $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node) {
  $decl q0   $call bval (cx.quiet)
  $decl mm0  $call eval_memo (cx.memo)
  $decl lq0  $call eval_memo (cx.lmemo)
  $decl nt0  $call notes_of (cx)
  $decl hush $set cx.quiet true
  $decl ret  $call infer (cx, e, x)
  $decl back $do ($set cx.quiet q0) ($do ($call notes_put (cx, nt0))
                 ($set cx.memo ($call memo_back (cx, q0, mm0, lq0))))
}.ret

// The first generic's bound, as a type: `()` when it has none, ⊥ when it cannot be typed here.
// One generic's bound as a type: `()` when it has none, ⊥ when it cannot be typed here.
$decl bound_of $func ($decl cx proto_ctx, $decl r proto_tmpl, $decl b Pa.proto_node)
  $if ($call Pa.is_unit_node (b)) T.t_unit {
    $decl e0   $call Pa.diags.val (cx.errs)
    $decl k0   $call Pa.diags.val (cx.kept)
    $decl bt   $call deref_ty ($call quiet_ty (cx, r.env, b))
    $decl back $call errs_back (cx, e0, k0)
    $decl ret  $if ($call has_free_var (bt)) T.t_bot bt
  }.ret
$decl first_bound_of $func ($decl cx proto_ctx, $decl r proto_tmpl, $decl bs Pa.nodes.node)
  $match bs (
    $case {$prop tag "cons"} $call bound_of (cx, r, bs.head),
    $case bs T.t_unit
  )
$decl first_bound $func ($decl cx proto_ctx, $decl r proto_tmpl)
  $call first_bound_of (cx, r, $call Pa.nodes.val (r.bounds))
$decl rec_of $func ($decl cx proto_ctx, $decl t T.proto_ty)
  $match t ($case {$prop tag "tmpl"} ($call find_tmpl (cx.tmpls, t.id)), $case t proto_tmpl)
$decl arity_msg $func ($decl k 0)
  $call concat ("this candidate takes ", $call concat ($call int_to_str (k),
      " generics, but a one-generic candidate before it takes a whole argument group whose first item it accepts (§4.9, §5.1), and §4.8 is first fit — write this one first"))
$decl lint_arity_one $func ($decl cx proto_ctx, $decl ones T.tys.node, $decl r proto_tmpl,
                            $decl n Pa.proto_node) $match ones (
  $case {$prop tag "cons"} {
    $decl b1   $call first_bound (cx, $call rec_of (cx, $call T.tval (ones.head)))
    $decl b2   $call first_bound (cx, r)
    $decl kn   $call P.not ($or $call T.same (b1, T.t_bot) $call T.same (b2, T.t_bot))
    $decl hit  $if kn ($or $call T.sub (b1, b2) $call T.sub (b2, b1)) false
    $decl ret  $if hit ($call err (cx, $call arity_msg ($call strs.length (r.generics, 0)), n))
                   ($call lint_arity_one (cx, $call T.tys.val (ones.tail), r, n))
  }.ret,
  $case ones ()
)
// Each candidate in turn, against the one-generic templates of the candidates *before* it:
// a nested overload's own pairs were reported when it was typed, so they are not again.
$decl ones_of $func ($decl cx proto_ctx, $decl xs T.tys.node, $decl acc T.tys.node) $match xs (
  $case {$prop tag "cons"}
    $call ones_of (cx, $call T.tys.val (xs.tail),
        $if ($call eq_int ($call strs.length (($call rec_of (cx, $call T.tval (xs.head))).generics,
                 0), 1))
            ($call T.tys.cons ($call T.tval (xs.head), acc)) acc),
  $case xs acc
)
$decl lint_multis $func ($decl cx proto_ctx, $decl xs T.tys.node, $decl ones T.tys.node,
                         $decl n Pa.proto_node) $match xs (
  $case {$prop tag "cons"} {
    $decl r   $call rec_of (cx, $call T.tval (xs.head))
    $decl chk $if ($call lt (1, $call strs.length (r.generics, 0)))
                  ($call lint_arity_one (cx, ones, r, n)) ()
    $decl ret $call lint_multis (cx, $call T.tys.val (xs.tail), ones, n)
  }.ret,
  $case xs ()
)
// Reported at the candidate as written — a nested overload, when the later one is inside it.
$decl lint_arity $func ($decl cx proto_ctx, $decl ns Pa.nodes.node, $decl ts T.tys.node,
                        $decl ones T.tys.node) $match ts (
  $case {$prop tag "cons"} $match ns (
      $case {$prop tag "cons"} {
        $decl fl  $call T.tys.reverse ($call tmpl_cands (cx, $call T.tys.cons (ts.head, T.tys.nil),
                      T.tys.nil), T.tys.nil)
        $decl chk $call lint_multis (cx, fl, ones, ns.head)
        $decl ret $call lint_arity (cx, $call Pa.nodes.val (ns.tail), $call T.tys.val (ts.tail),
                      $call ones_of (cx, fl, ones))
      }.ret,
      $case ns ()),
  $case ts ()
)

// §4.8's lint for templates, beside `lint_cands`' for functions: a template candidate is
// never chosen when an earlier one takes as many generics and each of its bounds is a
// supertype of this one's — an unbounded generic is `()` — since every argument group this
// one accepts the earlier one accepts first. A bound that cannot be typed (it names a
// generic) is not judged. Compared across an overload's positions, nested ones read
// through, as `lint_arity` is.
//
// Only a candidate reached by `$specialize` alone is judged: one whose body is not a
// `$func`, or that has a compile-time generic, which application never infers (§4.9). A
// `$func` template can also be chosen by `$call`, which skips an earlier candidate whose
// generics it cannot infer — `overload_tmpl.mpl`'s `uninfer` before `twice_int` — so bounds
// alone do not decide it.
$decl spec_only $func ($decl r proto_tmpl)
  $if ($call is_form (r.body, "func")) ($call not ($call Pa.ctgs.is_nil (r.ctg))) true
$decl bounds_cover $func ($decl cx proto_ctx, $decl a proto_tmpl, $decl b proto_tmpl,
                          $decl xs Pa.nodes.node, $decl ys Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"} {
        $decl ta   $call bound_of (cx, a, xs.head)
        $decl tb   $call bound_of (cx, b, ys.head)
        $decl ret2 $if ($or $call T.same (ta, T.t_bot) $call T.same (tb, T.t_bot)) false
            ($if ($call T.sub (tb, ta))
                 ($call bounds_cover (cx, a, b, $call Pa.nodes.val (xs.tail),
                      $call Pa.nodes.val (ys.tail)))
                 false)
      }.ret2,
      $case ys false),
  $case xs ($call Pa.nodes.is_nil (ys))
)
$decl covered_by $func ($decl cx proto_ctx, $decl es T.tys.node, $decl r proto_tmpl) $match es (
  $case {$prop tag "cons"} {
    $decl e    $call rec_of (cx, $call T.tval (es.head))
    $decl same $call eq_int ($call strs.length (e.generics, 0), $call strs.length (r.generics, 0))
    $decl hit  $if same ($call bounds_cover (cx, e, r, $call Pa.nodes.val (e.bounds),
                                             $call Pa.nodes.val (r.bounds))) false
    $decl ret  $if hit true ($call covered_by (cx, $call T.tys.val (es.tail), r))
  }.ret,
  $case es false
)
$decl lint_shadow_in $func ($decl cx proto_ctx, $decl xs T.tys.node, $decl es T.tys.node,
                            $decl n Pa.proto_node) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($and $call spec_only ($call rec_of (cx, $call T.tval (xs.head)))
                   $call covered_by (cx, es, $call rec_of (cx, $call T.tval (xs.head))))
             ($call err (cx, "this candidate is never chosen: an earlier template takes as many generics and its bounds accept every argument this one's do, and §4.8 is first fit", n))
             T.t_unit)
        ($call lint_shadow_in (cx, $call T.tys.val (xs.tail), es, n)),
  $case xs ()
)
$decl lint_shadow $func ($decl cx proto_ctx, $decl ns Pa.nodes.node, $decl ts T.tys.node,
                         $decl es T.tys.node) $match ts (
  $case {$prop tag "cons"} $match ns (
      $case {$prop tag "cons"} {
        $decl fl  $call T.tys.reverse ($call tmpl_cands (cx, $call T.tys.cons (ts.head, T.tys.nil),
                      T.tys.nil), T.tys.nil)
        $decl chk $call lint_shadow_in (cx, fl, es, ns.head)
        $decl ret $call lint_shadow (cx, $call Pa.nodes.val (ns.tail), $call T.tys.val (ts.tail),
                      $call T.tys.reverse ($call T.tys.reverse (es, T.tys.nil), fl))
      }.ret,
      $case ns ()),
  $case ts ()
)

// §4.8: `$overload cands` is the group at run time, and its type marks it an overload set,
// ordered as written.
$decl infer_overload $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl cs  $call group_items ($call op (n, 0))
  $decl ts  $call arg_types (cx, e, cs, T.tys.nil)
  $decl lnt $call lint_cands (cx, cs, ts, T.tys.nil)
  $decl lna $call lint_arity (cx, cs, ts, T.tys.nil)
  $decl lns $call lint_shadow (cx, cs, ts, T.tys.nil)
  $decl ret $call T.t_over (ts)
}.ret


// The compile-time generics of the template a `$specialize`'s target names, by
// position — the resolver `Pa.ct_generics` asks for. The target is typed quietly:
// this runs at the declaration, and the `$specialize` will be typed, and report,
// at specialisation. The template being declared answers from `cur`, the fixpoint's
// current guess, since its record does not exist yet.
$decl ctg_target $func ($decl cx proto_ctx, $decl e env.node, $decl own 0, $decl gs strs.node,
                        $decl cur Pa.ctgs.node, $decl x Pa.proto_node) {
  $decl tt   $call deref_ty ($call quiet_ty (cx, e, x))
  $decl ret $match tt (
      $case {$prop tag "tmpl"}
        $if ($call eq_int (tt.id, own)) ($call Pa.ctg_mask (gs, cur, Pa.pstrs.nil)) {
          $decl r    $call find_tmpl (cx.tmpls, tt.id)
          $decl ret2 $call Pa.ctg_mask (r.generics, r.ctg, Pa.pstrs.nil)
        }.ret2,
      $case tt Pa.pstrs.nil
    )
}.ret

// A self-specialising template passes its own generics to itself, so whether one
// is compile-time can depend on whether another is: iterate until the set stops
// growing. It only grows, and it has at most one entry per generic.
$decl ctg_fix $func ($decl cx proto_ctx, $decl e env.node, $decl own 0, $decl gs strs.node,
                     $decl body Pa.proto_node, $decl cur Pa.ctgs.node, $decl k 0) {
  $decl rs $func ($decl x Pa.proto_node) $call ctg_target (cx, e, own, gs, cur, x)
  $decl nx $call Pa.ct_generics (body, gs, rs)
  $decl ret $if ($or $call eq_int ($call Pa.ctgs.length (nx, 0), $call Pa.ctgs.length (cur,
      0))
                     $call lt (k, 1))
      nx ($call ctg_fix (cx, e, own, gs, body, nx, $call sub (k, 1)))
}.ret

// A generic's site, `<file>\t<line>\t<col>`; each binder is recorded as its own definition
// where the template is declared, and marked wherever its generics are bound (`bind_gens`).
$decl gen_site $func ($decl gf "", $decl l 0, $decl c 0)
  $call concat (gf, $call concat ("\t", $call concat ($call int_to_str (l),
      $call concat ("\t", $call int_to_str (c)))))
$fwd note_gens_list
$decl note_gen $func ($decl cx proto_ctx, $decl h Pa.proto_node) $match h (
  $case {$prop tag "name"}
    $call note_lc (cx, h.line, h.col, h.text, $call T.tag_block ("generic", h.text),
        $call gen_site ($call sval (cx.file), h.line, h.col)),
  $case {$prop tag "form"} $call note_gen (cx, $call op (h, 0)),
  $case h ()
)
$decl note_gens $func ($decl cx proto_ctx, $decl gn Pa.proto_node) $match gn (
  $case {$prop tag "group"} $call note_gens_list (cx, $call Pa.nodes.val (gn.items)),
  $case gn $call note_gen (cx, gn)
)
$decl note_gens_list $func ($decl cx proto_ctx, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} $do ($call note_gen (cx, xs.head))
                               ($call note_gens_list (cx, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)

// §4.9: the declaration itself checks nothing. It records what specialization
// will need and hands back an identity.
$decl infer_template $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl gs    $call generic_names ($call op (n, 0), strs.nil)
  // A generic a prop reads is compile-time by definition (§4.9), and every
  // `$specialize` of this template is held to a constant argument for it — so in
  // the body, reading one is reading a constant, and `ct_init` may say so.
  $decl ctg $set cx.ctnames ($call join_strs (gs, cx.ctnames))
  $decl cts $set cx.ctset ($call ix_set (gs, $call ix_val (cx.ctset)))
  $decl id  $call ct_id (cx, 7, n)
  $decl cg    $call ctg_fix (cx, e, id, gs, $call op (n, 1), Pa.ctgs.nil,
                  $call strs.length (gs, 0))
  $decl rec   $call tmpl_rec_c (id, gs, $call op (n, 1), e, $call sval (cx.file), cg,
                  $call Pa.generic_bounds ($call op (n, 0)), "", $call op (n, 0),
                  $call sval (cx.file))
  $decl added $set cx.tmpls ($call tmpl_list.cons (rec, cx.tmpls))
  $decl noted $call note_gens (cx, $call op (n, 0))
  $decl ret   $call T.t_tmpl (id)
}.ret

// ----------------------------------------------------------- §4.12a `$override`
//
// The mirror of `$impl`: each prop of the override must be one the base already has, at a
// subtype of that one's type, and replaces it in place — so every trait the base conforms
// to, the result does, and the result is a distinct type (§5.1 compares props by value).
// The base's own members keep calling the base's (binding is static); the override's
// receiver is the result, which is why its block is told the base first, as `$impl`'s is.
$decl override_members $func ($decl cx proto_ctx, $decl ps T.props.node, $decl bps T.props.node,
    $decl bt T.proto_ty, $decl n proto_form) $match ps (
  $case {$prop tag "cons"} {
    $decl nm   ps.head.name
    $decl bp   $call T.find_prop (bps, nm)
    $decl got  $call T.tval (ps.head.ty)
    $decl want $call T.tval (bp.ty)
    $decl chk  $if ($call eq_str (bp.name, ""))
        ($if ($call T.binds_name (bt, nm))
             ($call err (cx, $call concat ("'", $call concat (nm,
                 "' is a field of the $override's base, and only a prop is replaced (§4.12a)")), n))
             ($call err (cx, $call concat ("'", $call concat (nm,
                 "' is not a prop of the $override's base, and an $override only replaces (§4.12a)")),
                 n)))
        ($if ($call T.sub (got, want)) T.t_unit
             ($do ($call T.explain (got, want))
                  ($call err (cx, $call concat ("member '", $call concat (nm, $call concat (
                      "' of this $override is ", $call concat ($call T.show (got),
                      $call concat (", which is no subtype of the ", $call concat ($call T.show (want),
                      " it replaces (§4.12a)")))))), n))))
    $decl ret  $call override_members (cx, $call T.props.val (ps.tail), bps, bt, n)
  }.ret,
  $case ps T.t_unit
)

$decl override_val $func ($decl cx proto_ctx, $decl e env.node, $decl bt T.proto_ty,
                          $decl n proto_form) {
  $decl ov  $call op (n, 1)
  $decl sp  $call P.span_of (ov)
  $decl sb  $do ($set cx.rbase bt) ($do ($set cx.rbline sp.line)
                ($do ($set cx.rbcol sp.col) ($set cx.rbov true)))
  $decl ot  $call T.tval ($call infer (cx, e, ov))
  // An empty override is `{}`, a block with no props; `()` is taken as one too.
  $decl ok  $match ot (
      $case {$prop tag "block"} ($call T.fields.is_nil ($call T.fields.val (ot.fields))),
      $case {$prop tag "unit"}  true,
      $case ot false
    )
  $decl ps  $match ot ($case {$prop tag "block"} ($call T.props.val (ot.props)), $case ot T.props.nil)
  $decl ret $if ($call not (ok))
      ($call err (cx, "an $override's override is a block of props only (§4.12a)", n)) {
        $decl chk  $call override_members (cx, ps, $call T.props_of (bt), bt, n)
        $decl ret2 $call T.override_ty (bt, ps)
      }.ret2
}.ret

// The template case splices (`Pa.ov_splice`): a template with the base's generics and
// bounds whose body is the base's with the override's props in place of the ones they
// name, typed only at specialisation, so a replaced member is never typed at an argument it
// was not written for. The override's names are renamed (`Pa.ov_rename`) and bound here to
// what they mean where the `$override` is written; the body's resolve where the template is.
// There is no subtype check, because the member replaced is never typed to compare against.
$decl ov_block_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} ($call Pa.nodes.val (n.items)),
  $case n Pa.nodes.nil
)
$decl ov_is_block $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} true,
  $case {$prop tag "unit"}  true,
  $case n false
)
$decl ov_all_props $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call is_form (xs.head, "prop")) ($call ov_all_props (xs.tail)) false,
  $case xs true
)
// The first prop of `ov` that is not a prop of `body`, or "".
$decl ov_missing $func ($decl ov Pa.nodes.node, $decl body Pa.nodes.node) $match ov (
  $case {$prop tag "cons"} {
    $decl nm  $call name_of ($call op (ov.head, 0))
    $decl ret $if ($call Pa.is_unit_node ($call Pa.prop_item (body, nm))) nm
                  ($call ov_missing (ov.tail, body))
  }.ret,
  $case ov ""
)

// Each renamed name bound to what it is where the `$override` is written. A compile-time
// or top-level name stays one, since §4.10 and §4.16 ask by name.
$decl hide_names $func ($decl cx proto_ctx, $decl e env.node, $decl ns Pa.pstrs.node,
                        $decl acc env.node, $decl d 1) $match ns (
  $case {$prop tag "cons"} {
    $decl nm  ns.head
    $decl hn  $call Pa.ov_hidden_at (nm, d)
    $decl f   $call lookup (e, nm)
    $decl cn  $call strs.val (cx.ctnames)
    $decl hit $call ct_has (cx, nm)
    $decl ct  $set cx.ctnames ($if hit ($call strs.cons (hn, cn)) cn)
    $decl cs  $if hit ($set cx.ctset ($call set_put ($call ix_val (cx.ctset), hn, 1)))
                  ($call ix_val (cx.ctset))
    $decl ci  $call cf_named (e, nm)
    $decl b   $call bind_glob ($call bind_if (acc, hn, f.ty,
                  $call def_named (e, nm, $call def_mark (nm))), hn, $call is_glob (e, nm))
    $decl b2  $call bind_cf ($call bind_root (b, hn, $call root_named (e, nm)),
                  hn, $call not ($call eq_int (ci, -1)), ci)
    $decl ret $call hide_names (cx, e, $call Pa.pstrs.val (ns.tail), $if f.ok b2 acc, d)
  }.ret,
  $case ns acc
)

$decl override_tmpl $func ($decl cx proto_ctx, $decl e env.node, $decl id 0, $decl n proto_form) {
  $decl r   $call find_tmpl (cx.tmpls, id)
  $decl ov  $call op (n, 1)
  $decl ois $call ov_block_items (ov)
  $decl bis $call ov_block_items (r.body)
  $decl mis $call ov_missing (ois, bis)
  $decl ret $if ($call not ($call ov_is_block (ov)))
      ($call err (cx, "an $override of a template takes its props as a block written in place, which is spliced into the template's body (§4.12a)", n))
    ($if ($call not ($call Pa.is_block (r.body)))
      ($call err (cx, "this template's body is not a block, so it has no props to override (§4.12a)", n))
    ($if ($call not ($call ov_all_props (ois)))
      ($call err (cx, "an $override's override is a block of props only (§4.12a)", n))
    ($if ($call not ($call eq_str (mis, "")))
      ($call err (cx, $call concat ("'", $call concat (mis,
          "' is not a prop of this template's body, and an $override only replaces (§4.12a)")), n))
    {
      // A template made by an `$override` is overridden at the next level: its body shifted
      // again and the new names hidden one level deeper (`Pa.ov_hidden_at`), and the file
      // it was written in added to the front of its chain.
      $decl d    $call add (1, $call Pa.ov_levels (r.bfile))
      $decl ns   $call Pa.ov_names (bis, ois)
      $decl body $call Pa.ov_body (r.body, ois, ns, d)
      $decl en   $call hide_names (cx, e, ns, r.env, d)
      $decl nid  $call ct_id (cx, 7, n)
      $decl cg   $call ctg_fix (cx, en, nid, r.generics, body, Pa.ctgs.nil,
                     $call strs.length (r.generics, 0))
      $decl rec  $call tmpl_rec_c (nid, r.generics, body, en, $call sval (cx.file), cg, r.bounds,
                     $call Pa.ov_chain (r.file, r.bfile), r.gnode, r.gfile)
      $decl add  $set cx.tmpls ($call tmpl_list.cons (rec, cx.tmpls))
      $decl ret2 $call T.t_tmpl (nid)
    }.ret2)))
}.ret

$decl infer_override $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl x0  $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl xt  $call T.tval (x0)
  $decl ret $match xt (
      $case {$prop tag "tmpl"} ($call override_tmpl (cx, e, xt.id, n)),
      $case xt ($call override_val (cx, e, x0, n))
    )
}.ret

$decl memo_find $func ($decl xs memo_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) ($call found (true, xs.head.ty)) ($call memo_find (xs.tail,
        k)),
  $case xs ($call found (false, T.t_bot))
)

$decl memo_key $func ($decl i 0, $decl ats T.tys.node, $decl acc "") $match ats (
  $case {$prop tag "cons"}
    // `show_key`, not `show`: lowering builds this key from its own types (`infer_key`).
    $call memo_key (i, ats.tail,
        $call concat (acc, $call concat ("|", $call T.show_key (ats.head)))),
  $case ats ($call concat ($call int_to_str (i), acc))
)

// §4.9: "binds it to the corresponding generic name, as if `$decl T arg` were
// prepended to `body`". At the type level that is binding the name to the
// argument's type.
$decl bind_generics $func ($decl e env.node, $decl gs strs.node, $decl ats T.tys.node) $match gs (
  $case {$prop tag "cons"} $match ats (
      $case {$prop tag "cons"}
        // §3.4: a generic is bound at each use to what was passed, so a short call
        // through one is left to lowering, which knows when that is a definition.
        $call bind_generics ($call bind_def (e, gs.head, ats.head), gs.tail, ats.tail),
      $case ats e
    ),
  $case gs e
)
// The index's mark for each generic of `gn`, written in `gf`, at its binder (`site_bind`'s):
// unmarked, a generic read in the body named no definition.
$fwd gen_marks_list
$decl gen_mark $func ($decl cx proto_ctx, $decl e env.node, $decl gf "", $decl h Pa.proto_node)
    $match h (
  $case {$prop tag "name"}
    $call bind (e, $call site_pre (h.text), $call site_ty ($call gen_site (gf, h.line, h.col))),
  $case {$prop tag "form"} $call gen_mark (cx, e, gf, $call op (h, 0)),
  $case h e
)
$decl gen_marks $func ($decl cx proto_ctx, $decl e env.node, $decl gf "", $decl gn Pa.proto_node)
  $if ($call bval (cx.index)) ($match gn (
      $case {$prop tag "group"} $call gen_marks_list (cx, e, gf, $call Pa.nodes.val (gn.items)),
      $case gn $call gen_mark (cx, e, gf, gn)))
      e
$decl gen_marks_list $func ($decl cx proto_ctx, $decl e env.node, $decl gf "",
                            $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call gen_marks_list (cx, $call gen_mark (cx, e, gf, xs.head), gf,
        $call Pa.nodes.val (xs.tail)),
  $case xs e
)
$decl bind_gens $func ($decl cx proto_ctx, $decl r proto_tmpl, $decl ats T.tys.node)
  $call gen_marks (cx, $call bind_generics (r.env, r.generics, ats), r.gfile, r.gnode)

// §4.11: each reserves its layout slot here and is completed by exactly one
// later `$decl`. Without them these are plain forward references — they work
// at run time, because the slot is filled long before the call, but §4.10 is
// strictly source order and the checker is right to refuse them.
$fwd infer_fwd_body
$fwd infer_block

// §4.9: "its value joins the argument types in the memo key." A literal is keyed by
// its text; any other constant by where it is written, which can split two equal
// constants into two types but never merge two different ones. Lowering builds the
// same string (`lower.mpl`'s `spec_vals`), because the key is what every identity
// in the body is minted from.
$decl ct_vals $func ($decl cx proto_ctx, $decl gs strs.node, $decl args Pa.nodes.node,
                     $decl cg Pa.ctgs.node, $decl acc "") $match gs (
  $case {$prop tag "cons"} $match args (
    $case {$prop tag "cons"} {
      $decl p  $call Pa.ctg_prop (cg, gs.head)
      $decl lk $call Pa.lit_key (args.head)
      $decl v  $if ($call eq_str (p, "")) ""
                   ($if ($call eq_str (lk, ""))
                        ($call concat ("=@", $call int_to_str ($call ct_id (cx, 3, args.head))))
                        ($call concat ("=", lk)))
      $decl ret  $call ct_vals (cx, gs.tail, $call Pa.nodes.val (args.tail), cg, $call concat (acc,
          v))
    }.ret,
    $case args acc),
  $case gs acc
)

// A compile-time generic bound to a literal is replaced by it (`Pa.subst_lit`), so
// the value is in the props — and so in the type.
$decl subst_ct $func ($decl body Pa.proto_node, $decl gs strs.node, $decl args Pa.nodes.node,
                      $decl cg Pa.ctgs.node) $match gs (
  $case {$prop tag "cons"} $match args (
    $case {$prop tag "cons"}
      $call subst_ct (
          $if ($and $call not ($call eq_str ($call Pa.ctg_prop (cg, gs.head), ""))
                    $call not ($call eq_str ($call Pa.lit_key (args.head), "")))
              ($call Pa.subst_lit (body, gs.head, args.head)) body,
          gs.tail, $call Pa.nodes.val (args.tail), cg),
    $case args body),
  $case gs body
)

// Defined below `ct_init`, which it needs.
$fwd ct_args_check

// The template `id` at argument types `ats`. `args` are the argument expressions an
// explicit `$specialize` wrote, which its compile-time generics are read from; an
// application (§4.9, `infer_apply`) has none and infers no compile-time generic, so it
// passes the empty list and every use of `args` below is the identity on it.
// Design point 7's closing step: `μ. trait_of (t)` with the placeholder bound, and the
// placeholder replaced by it throughout `t`'s props.
$decl close_self $func ($decl t T.proto_ty, $decl id 0) {
  $decl tr  $call T.trait_of (t, false, "")
  $decl mu  $call T.t_rec ($call T.remap (tr, $call T.rop_abs (id), 0))
  $decl ret $call T.remap (t, $call T.rop_var (id, mu), 0)
}.ret

// §4.9: "At specialization, `type(arg) <: type(bound)` is checked first and reported as
// such." Each bound is typed with the generics bound to the arguments, which is what makes
// an F-bound work — `$decl K $traitsof ($specialize ord_proto K)` names `K` itself — and in
// the template's own environment, where it was written. Not checked while a placeholder is
// involved (§5.5): the check would be against a type not yet solved. Answers whether every
// bound held; when one did not, the body is not typed, so the bound is what is reported.
$decl is_unit_node $func ($decl b Pa.proto_node) $match b ($case {$prop tag "unit"} true, $case b false)

$decl check_bounds $func ($decl cx proto_ctx, $decl benv env.node, $decl gs strs.node,
                          $decl bs Pa.nodes.node, $decl ats T.tys.node, $decl n Pa.proto_node)
    $match gs (
  $case {$prop tag "cons"} $match bs (
    $case {$prop tag "cons"} $match ats (
      $case {$prop tag "cons"} {
        $decl b    bs.head
        $decl bt   $if ($call is_unit_node (b)) T.t_bot
                       ($call deref_ty ($call type_only (cx, benv, b)))
        $decl live $if ($call is_unit_node (b)) false
                       ($call not ($or $call has_free_var (ats.head)
                                       $call has_free_var (bt)))
        $decl ok   $if live ($call T.sub (ats.head, bt)) true
        $decl say  $if ok T.t_unit
            ($do ($call T.explain (ats.head, bt))
                 ($call err (cx, $call concat ("the argument for '", $call concat (gs.head,
                     $call concat ("' does not satisfy its bound: ", $call concat ($call T.show (ats.head),
                     $call concat (" is not ", $call concat ($call T.show (bt), " (§4.9)")))))), n)))
        $decl rest $call check_bounds (cx, benv, gs.tail, $call Pa.nodes.val (bs.tail), ats.tail, n)
        $decl ret  $if ok rest false
      }.ret,
      $case ats true),
    $case bs true),
  $case gs true
)

// A memo hit's keys again, where a module's are being recorded for the cache.
$decl skey_hit $func ($decl cx proto_ctx, $decl key "")
  $if ($call eq_str ($call sval (cx.cdir), "")) ()
      ($do ($set cx.ualloc ($call keys_cat ($call skey_find ($call skey_list.val (cx.skeys), key),
           $call strs.val (cx.ualloc)))) ())

$decl props_only $func ($decl items Pa.nodes.node) $match items (
  $case {$prop tag "cons"}
    $if ($call is_form (items.head, "prop")) ($call props_only ($call Pa.nodes.val (items.tail)))
        false,
  $case items true
)

// §4.9: whether `b`'s instances share one value — props only, or a `$func` — so that its
// generics are read only as types.
$decl shared_body $func ($decl b Pa.proto_node) $match b (
  $case {$prop tag "block"} $call props_only ($call Pa.nodes.val (b.items)),
  $case b ($call is_form (b, "func"))
)
// The `$gv:` mark after each generic of a shared body (`gen_read`), but one that is
// compile-time (§4.10, `r.ctg`) or whose argument is a template (keyed by its identity).
$decl gen_shared $func ($decl e env.node, $decl gs strs.node, $decl ats T.tys.node,
                        $decl cg Pa.ctgs.node) $match gs (
  $case {$prop tag "cons"} $match ats (
    $case {$prop tag "cons"} {
      $decl at  $call T.unroll ($call deref_ty (ats.head))
      $decl tm  $match at (
          $case {$prop tag "tmpl"} true,
          $case {$prop tag "over"} true,
          $case at false)
      $decl ct  $call not ($call eq_str ($call Pa.ctg_prop (cg, gs.head), ""))
      $decl e2  $if ($or tm ct) e ($call bind (e, $call gv_mark (gs.head), T.t_unit))
      $decl ret $call gen_shared (e2, gs.tail, ats.tail, cg)
    }.ret,
    $case ats e),
  $case gs e
)

// The first `k` of `xs`, in order, and `xs` in front of `ys`.
$decl specialize_at $func ($decl cx proto_ctx, $decl e env.node, $decl id 0,
                           $decl args Pa.nodes.node, $decl ats T.tys.node,
                           $decl n Pa.proto_node) {
  $decl r  $call find_tmpl (cx.tmpls, id)
  $decl bc $call check_bounds (cx, $call bind_gens (cx, r, ats), r.generics,
               r.bounds, ats, n)
  $decl ret $if ($call not (bc)) T.t_bot {
        $decl chk  $call ct_args_check (cx, e, r.generics, args, r.ctg)
        $decl key  $call concat ($call memo_key (id, ats, ""), $call ct_vals (cx, r.generics, args,
            r.ctg, ""))
        $decl hit  $call memo_find (cx.memo, key)
        $decl deep $call lt (63, $call ival (cx.sdepth))
        $decl ret2 $if hit.ok
            ($do ($set cx.sreach ($if ($call is_var_ty (hit.ty))
                      ($call add ($call ival (cx.sreach), 1)) ($call ival (cx.sreach))))
                 ($do ($call skey_hit (cx, key)) hit.ty))
            ($if deep
            ($call err (cx, "$specialize: the instantiation depth limit (64) is exceeded — a chain of distinct argument types (§4.9)", n)) {
              $decl din  $set cx.sdepth ($call add ($call ival (cx.sdepth), 1))
              $decl shr  $call shared_body (r.body)
              $decl benv $if shr ($call gen_shared ($call bind_gens (cx, r, ats), r.generics,
                                      ats, r.ctg))
                             ($call bind_gens (cx, r, ats))
              $decl gin  $if shr ($set cx.gshare ($call add ($call ival (cx.gshare), 1))) 0
              // The body's spans are the template's file, not this one.
              $decl outer   $call sval (cx.file)
              $decl entered $set cx.file r.file
              $decl bouter  $call sval (cx.bfile)
              $decl bent    $set cx.bfile r.bfile
              // The body's compile-time identities belong to *this* instantiation.
              $decl souter $call sval (cx.sctx)
              $decl sent   $set cx.sctx key
              // Memoised *before* the body is typed, with a placeholder, so a
              // template that reaches itself terminates — §4.9: "hitting an
              // in-progress entry returns its `R`."
              $decl ph  $call T.t_var ($call fresh (cx))
              $decl mb0 $call eval_memo (cx.memo)
              $decl lb0 $call eval_memo (cx.lmemo)
              $decl m0  $set cx.memo ($call memo_list.cons ($call memo_ent (key, ph, false),
                  $call eval_memo (cx.memo)))
              // What the body adds to `ualloc` is collected apart, for `skeys`.
              $decl ua0 $call strs.val (cx.ualloc)
              $decl uz  $set cx.ualloc strs.nil
              $decl r0 $call ival (cx.sreach)
              // A value, not the cell: `$decl` keeps a reference (§5.4), and
              // restoring the cell to itself would keep the first pass's errors.
              $decl e0   $call Pa.diags.val (cx.errs)
              $decl k0   $call Pa.diags.val (cx.kept)
              $decl nt0  $call notes_of (cx)
              $decl body $call subst_ct (r.body, r.generics, args, r.ctg)
              $decl ty0  $call infer (cx, benv, body)
              // §5.5 discharges the placeholder if the body reached back.
              $decl ty1r $call close_rec (cx, ty0, $call var_id (ph), n)
              // And a `$traitsof` of this specialisation inside its own body (design
              // point 7) is closed the same way, into the trait of what it became.
              $decl rtv  $call rt_for ($call st_pairs.val (cx.strps), $call var_id (ph))
              $decl ty1  $if ($call lt (-1, rtv)) ($call close_self (ty1r, rtv)) ty1r
              // A body that reached itself saw `R` there, and `R` cannot be
              // projected from — `($specialize box T).mk` inside `box` failed. So it
              // is typed once more against the first pass's answer, which is what a
              // block's props do (`infer_block`'s two passes), and only the second
              // pass speaks. One that did not reach itself is typed once.
              $decl again $call lt (r0, $call ival (cx.sreach))
              $decl ty $if again {
                // What the first pass specialised and reached nothing goes with its errors.
                $decl back $do ($call errs_back (cx, e0, k0)) ($call notes_put (cx, nt0))
                $decl m2   $set cx.memo ($call memo_list.cons ($call memo_ent (key, ty1, false),
                               $call memo_retry (cx, mb0, lb0)))
                $decl ret4   $call infer (cx, benv, body)
              }.ret4
                  ty1
              $decl gout  $if shr ($set cx.gshare ($call sub ($call ival (cx.gshare), 1))) 0
              $decl left  $set cx.file outer
              $decl bleft $set cx.bfile bouter
              $decl sleft $set cx.sctx souter
              $decl m1    $set cx.memo ($call memo_list.cons ($call memo_ent (key, ty, again),
                  $call eval_memo (cx.memo)))
              $decl uk    $call strs.val (cx.ualloc)
              $decl sk    $set cx.skeys ($call skey_list.cons ($call skey_ent (key, uk),
                              $call skey_list.val (cx.skeys)))
              $decl ub    $set cx.ualloc ($call keys_cat (uk, ua0))
              $decl dout $set cx.sdepth ($call sub ($call ival (cx.sdepth), 1))
              $decl ret3 ty
            }.ret3)
      }.ret2
}.ret

$decl specialize_with $func ($decl cx proto_ctx, $decl e env.node, $decl id 0,
                             $decl argn Pa.proto_node, $decl n Pa.proto_node) {
  $decl r  $call find_tmpl (cx.tmpls, id)
  $decl ng $call strs.length (r.generics, 0)
  // §2.3 again: with one generic the whole operand is the argument; with
  // several it has to be a group.
  $decl args $if ($call eq_int (ng, 1))
      ($call Pa.nodes.cons (argn, Pa.nodes.nil))
      ($call group_items (argn))
  $decl na  $call Pa.nodes.length (args, 0)
  // An argument of a shared body is read for its type, an instance's bound in it (§4.9).
  $decl ats $if ($call shared_body (r.body)) ($call type_only_tys (cx, e, args, T.tys.nil))
                ($call infer_tys (cx, e, args, T.tys.nil))
  $decl ret $if ($call not ($call eq_int (ng, na)))
      ($call err (cx, $call concat ("this template has ", $call concat ($call int_to_str (ng),
          $call concat (" generic parameters, found ", $call int_to_str (na)))), n))
      ($call specialize_at (cx, e, id, args, ats, n))
}.ret

// §4.9: "If a template's body is a `$func`, then `$call t args` means `$call
// ($specialize t inferred) args`." Each generic is read off the argument types where
// `Pa.app_sources` says, the template is specialised at those exactly as an explicit
// `$specialize` would be — so the two share a memo entry — and the call is then checked
// against the specialised signature, with the arguments typed once, as an overloaded
// call does. "Application never infers a compile-time generic."
$decl app_ty $func ($decl cx proto_ctx, $decl s Pa.proto_app_src, $decl rs T.tys.node,
                    $decl g "", $decl n Pa.proto_node) {
  $decl at  $if ($and $call lt (-1, s.arg) $call lt (s.arg, $call T.tys.length (rs, 0)))
                ($call T.tys.nth (rs, s.arg))
                T.t_bot
  $decl ft  $call T.unroll ($call deref_ty (at))
  // `kind` 3: a field of the argument's union members (`Pa.app_src`).
  $decl mf  $if ($call eq_int (s.kind, 3)) ($call T.member_field ($call deref_ty (at), s.fld))
                T.proto_mfield
  $decl got $if ($call eq_int (s.kind, 0)) at
      ($if ($call eq_int (s.kind, 3)) ($if ($call eq_int (mf.n, 1)) mf.ty T.t_bot)
      ($match ft (
        $case {$prop tag "func"}
          $if ($call eq_int (s.kind, 2)) ($call T.tval (ft.result))
              ($if ($call lt (s.pos, $call T.tys.length ($call T.tys.val (ft.params), 0)))
                   ($call T.tys.nth ($call T.tys.val (ft.params), s.pos)) T.t_bot),
        $case ft T.t_bot)))
  $decl why $if ($call lt (s.arg, 0)) "no parameter default is shaped by it"
                ($if ($call not ($call lt (s.arg, $call T.tys.length (rs, 0))))
                     "its argument is not passed"
                ($if ($call eq_int (s.kind, 3))
                     ($if ($call eq_int (mf.n, 2))
                          ($call concat ("its argument's members disagree on the type of field '",
                               $call concat (s.fld, "', so it is ambiguous")))
                          ($call concat ("no member of its argument has the field '",
                               $call concat (s.fld, "'"))))
                     "its argument is not a function of that shape"))
  $decl ret $if ($call is_bot_ty (got))
      ($call err (cx, $call concat ("cannot infer '", $call concat (g, $call concat ("' from this call: ",
          $call concat (why, "; write the $specialize (§4.9)")))), n))
      got
}.ret

$decl app_tys $func ($decl cx proto_ctx, $decl ss Pa.app_srcs.node, $decl rs T.tys.node,
                     $decl gs strs.node, $decl n Pa.proto_node, $decl acc T.tys.node) $match ss (
  $case {$prop tag "cons"} $match gs (
    $case {$prop tag "cons"}
      $call app_tys (cx, $call Pa.app_srcs.val (ss.tail), rs, gs.tail, n,
          $call T.tys.cons ($call app_ty (cx, ss.head, rs, gs.head, n), acc)),
    $case gs ($call T.tys.reverse (acc, T.tys.nil))),
  $case ss ($call T.tys.reverse (acc, T.tys.nil))
)

$decl has_bot $func ($decl ts T.tys.node) $match ts (
  $case {$prop tag "cons"} $if ($call is_bot_ty (ts.head)) true ($call has_bot (ts.tail)),
  $case ts false
)

$decl infer_apply $func ($decl cx proto_ctx, $decl e env.node, $decl id 0,
                         $decl args Pa.nodes.node, $decl n Pa.proto_node) {
  $decl r   $call find_tmpl (cx.tmpls, id)
  $decl rs  $call arg_types (cx, e, args, T.tys.nil)
  $decl ret $if ($call not ($call is_form (r.body, "func")))
      ($call err (cx, "$call on a template needs its body to be a $func, which §4.9 infers its generics from; write the $specialize", n))
      ($if ($call not ($call Pa.ctgs.is_nil (r.ctg)))
      ($call err (cx, "this template has a compile-time generic, which application never infers; write the $specialize (§4.9)", n)) {
        $decl ats  $call app_tys (cx, $call Pa.app_sources (r.body, r.generics, Pa.app_srcs.nil),
                       rs, r.generics, n, T.tys.nil)
        $decl ft   $if ($call has_bot (ats)) T.t_bot
                       ($call deref_ty ($call specialize_at (cx, e, id, Pa.nodes.nil, ats, n)))
        $decl ret2 $match ft (
            $case {$prop tag "func"} {
              $decl ok   $call check_typed (cx, e, $call T.tys.val (ft.params), args, rs, n, 1,
                             $call T.cints.val (ft.esc))
              $decl ret3 $if ok ($call T.tval (ft.result)) T.t_bot
            }.ret3,
            $case ft T.t_bot)
      }.ret2)
}.ret

// ----------------------------------------------- an overload of templates (STDLIB.md, P7)
//
// §4.8's rule with a template's bounds standing where a function's parameter types stand:
// **the first candidate whose bounds accept the arguments**, a nested overload looked into.
// For `$specialize` the arguments are the ones written; for `$call` they are inferred by
// application (§4.9), and the specialised `$func` must then accept the call's arguments as
// a function candidate must. Both questions are asked quietly — a candidate that does not
// fit is not an error — but a candidate that fits is specialised as ever, so an error in
// its body is reported: §4.9's bound is a precondition, not a proof.
//
// Lowering derives its types and has no bounds to check, so it does not choose again:
// inference records the choice for a site that chose a template (`note_over`), keyed as
// `ct_id` keys an identity — the specialisation context, the file's short name and the
// span — so a site inside a template body chooses per instance.
$decl over_key $func ($decl cx proto_ctx, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ("o:", $call concat ($call sval (cx.sctx), $call concat ("|",
                $call concat ($call file_name (cx), $call concat (":",
                $call concat ($call int_to_str (sp.line), $call concat (":",
                $call concat ($call int_to_str (sp.col), "="))))))))
}.ret
$decl note_over $func ($decl cx proto_ctx, $decl n Pa.proto_node, $decl path "")
  $do ($set cx.ualloc ($call strs.cons ($call concat ($call over_key (cx, n), path),
                                        $call strs.val (cx.ualloc))))
      ()

// Whether every bound accepts `ats`, asked without reporting.
$decl bounds_fit $func ($decl cx proto_ctx, $decl r proto_tmpl, $decl ats T.tys.node,
                        $decl n Pa.proto_node) {
  $decl e0  $call Pa.diags.val (cx.errs)
  $decl k0  $call Pa.diags.val (cx.kept)
  $decl mm0 $call eval_memo (cx.memo)
  $decl lq0 $call eval_memo (cx.lmemo)
  $decl nt0 $call notes_of (cx)
  $decl ok  $call check_bounds (cx, $call bind_gens (cx, r, ats), r.generics,
                r.bounds, ats, n)
  $decl bk  $do ($call errs_back (cx, e0, k0)) ($do ($call notes_put (cx, nt0))
                ($set cx.memo ($call memo_back (cx, $call bval (cx.quiet), mm0, lq0))))
  $decl ret ok
}.ret

// A template candidate of a call: its generics inferred from `rs` quietly, its bounds asked,
// and only then specialised. ⊥ when it does not fit.
$decl apply_fit $func ($decl cx proto_ctx, $decl e env.node, $decl id 0, $decl rs T.tys.node,
                       $decl n Pa.proto_node) {
  $decl r   $call find_tmpl (cx.tmpls, id)
  $decl ret $if ($or $call not ($call is_form (r.body, "func"))
                     $call not ($call Pa.ctgs.is_nil (r.ctg))) T.t_bot {
    $decl e0   $call Pa.diags.val (cx.errs)
    $decl k0   $call Pa.diags.val (cx.kept)
    $decl ats  $call app_tys (cx, $call Pa.app_sources (r.body, r.generics, Pa.app_srcs.nil),
                   rs, r.generics, n, T.tys.nil)
    $decl bk   $call errs_back (cx, e0, k0)
    $decl ok   $if ($call has_bot (ats)) false ($call bounds_fit (cx, r, ats, n))
    $decl ft   $if ok ($call deref_ty ($call specialize_at (cx, e, id, Pa.nodes.nil, ats, n)))
                   T.t_bot
    $decl ret2 $match ft (
        $case {$prop tag "func"}
          $if ($call args_fit ($call T.tys.val (ft.params), rs)) ft T.t_bot,
        $case ft T.t_bot)
  }.ret2
}.ret

$decl pick_cx $func ($decl cx proto_ctx, $decl e env.node, $decl cs T.tys.node,
                     $decl rs T.tys.node, $decl n Pa.proto_node, $decl i 0) $match cs (
  $case {$prop tag "cons"} {
    $decl c   $call T.unroll ($call deref_ty ($call T.tval (cs.head)))
    $decl ix  $call int_to_str (i)
    $decl hit $match c (
        $case {$prop tag "func"}
          $if ($call args_fit ($call T.tys.val (c.params), rs)) ($call pick_res (c, ix, false))
              pick_none,
        $case {$prop tag "over"} {
          $decl in   $call pick_val ($call pick_cx (cx, e, $call T.tys.val (c.cands), rs, n, 0))
          $decl ret2 $call pick_res (in.ty, $call concat (ix, $call concat ("/", in.path)), in.tmpl)
        }.ret2,
        $case {$prop tag "tmpl"} $call pick_res ($call apply_fit (cx, e, c.id, rs, n), ix, true),
        $case c pick_none
      )
    $decl ret $if ($call is_bot_ty (hit.ty))
                  ($call pick_val ($call pick_cx (cx, e, $call T.tys.val (cs.tail), rs, n,
                       $call add (i, 1))))
                  hit
  }.ret,
  $case cs pick_none
)

// `$specialize` on an overload: the candidate and the arguments it takes. A template of
// one generic takes the whole operand (§2.3), so its type is the items' as a group.
$decl spec_pick_res $func ($decl i -1, $decl p "", $decl a Pa.nodes.node, $decl t T.tys.node)
  { $decl id i  $decl path p  $decl args a  $decl ats t }
$decl spec_pick_none $call spec_pick_res (-1, "", Pa.nodes.nil, T.tys.nil)
// The identity at `spec_pick_res`, for `spec_pick`'s result inside its own body (§5.5).
$decl spec_pick_val  $func ($decl x spec_pick_none) x

$decl spec_pick $func ($decl cx proto_ctx, $decl cs T.tys.node, $decl argn Pa.proto_node,
                       $decl items Pa.nodes.node, $decl its T.tys.node, $decl wt T.proto_ty,
                       $decl n Pa.proto_node, $decl i 0) $match cs (
  $case {$prop tag "cons"} {
    $decl c   $call T.unroll ($call deref_ty ($call T.tval (cs.head)))
    $decl ix  $call int_to_str (i)
    $decl hit $match c (
        $case {$prop tag "tmpl"} {
          $decl r    $call find_tmpl (cx.tmpls, c.id)
          $decl one  $call eq_int ($call strs.length (r.generics, 0), 1)
          $decl as   $if one ($call Pa.nodes.cons (argn, Pa.nodes.nil)) items
          $decl ts   $if one ($call T.tys.cons (wt, T.tys.nil)) its
          $decl ok   $if ($call eq_int ($call strs.length (r.generics, 0),
                                       $call Pa.nodes.length (as, 0)))
                         ($call bounds_fit (cx, r, ts, n)) false
          $decl ret2 $if ok ($call spec_pick_res (c.id, ix, as, ts)) spec_pick_none
        }.ret2,
        $case {$prop tag "over"} {
          $decl in   $call spec_pick_val ($call spec_pick (cx, $call T.tys.val (c.cands), argn,
                         items, its, wt, n, 0))
          $decl ret2 $if ($call lt (in.id, 0)) spec_pick_none
                         ($call spec_pick_res (in.id, $call concat (ix, $call concat ("/", in.path)),
                              in.args, in.ats))
        }.ret2,
        $case c spec_pick_none
      )
    $decl ret $if ($call lt (hit.id, 0))
                  ($call spec_pick_val ($call spec_pick (cx, $call T.tys.val (cs.tail), argn,
                       items, its, wt, n, $call add (i, 1))))
                  hit
  }.ret,
  $case cs spec_pick_none
)

$decl specialize_over $func ($decl cx proto_ctx, $decl e env.node, $decl tt T.proto_ty,
                             $decl cs T.tys.node, $decl argn Pa.proto_node, $decl n Pa.proto_node) {
  $decl items $call group_items (argn)
  $decl its   $call type_only_tys (cx, e, items, T.tys.nil)
  $decl ni    $call T.tys.length (its, 0)
  $decl wt    $if ($call eq_int (ni, 1)) ($call T.tys.nth (its, 0))
                  ($if ($call eq_int (ni, 0)) T.t_unit ($call T.t_group (its)))
  $decl pk    $call spec_pick (cx, cs, argn, items, its, wt, n, 0)
  $decl ret   $if ($call lt (pk.id, 0))
      ($call err (cx, $call concat ("no candidate of ", $call concat ($call T.show (tt),
          " accepts these arguments: none is a template whose bounds hold (§4.8, §4.9)")), n))
      ($do ($call note_over (cx, n, pk.path))
           ($call specialize_at (cx, e, pk.id, pk.args, pk.ats, n)))
}.ret

// §4.9 steps 2 and 3: type the substituted expression with ordinary rules, and
// have exactly its type.
// Whether the instance holds a place is noted as a call's result is (`placed`): SPEC §4.9
// makes a `$new` in the body frame storage of the scope the `$specialize` stands in, and
// §5.3a's walk has to see it there, or an instance returned from that scope dangled.
$decl infer_specialize $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl tt $call deref_ty ($call infer (cx, e, $call op (n, 0)))
  $decl r  $match tt (
      $case {$prop tag "tmpl"}   $call specialize_with (cx, e, tt.id, $call op (n, 1), n),
      $case {$prop tag "over"}
        $call specialize_over (cx, e, tt, $call T.tys.val (tt.cands), $call op (n, 1), n),
      $case {$prop tag "bottom"} T.t_bot,
      $case tt ($call err (cx, $call concat ("$specialize expects a template, found ",
                    $call T.show (tt)), n))
    )
  $decl pl  $call note_placed (cx, n, r)
  $decl ret r
}.ret

// -------------------------------------------------------------- $import (§4.14)

// §8's `read_file` answers an option, and **flattening it to a string loses the one
// distinction that matters**: a file that could not be read and a file that is empty
// both became `""`, so importing an empty module reported "cannot read" for a file that
// was read perfectly well. §3.3 makes a file a block, so an empty file is the empty
// block `{}` — a valid empty module, not an error.
//
// Kept for the callers that only want the text and have already established the file is
// there; `load_module` matches the option itself.
$decl read_module $func ($decl path "") {
  $decl r $call read_file (path)
  $decl ret $match r (
      $case {$prop tag "some"} r.v,
      $case r ""
    )
}.ret

$decl mod_find $func ($decl xs mod_list.node, $decl k "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.key, k)) xs.head ($call mod_find (xs.tail, k)),
  $case xs ($call mod_ent ("", "", T.t_bot))
)

// ------------------------------------------------- the interface cache (§9)
//
// §3.3 makes a module's interface a **type** — `check_file` answers every top-level
// name with its solved type — and `tyio` writes one down and reads it back. So an
// unchanged module need not be inferred again: load its interface instead. Inference
// is ~80% of a compile and is **additive** across modules (per-module marginals sum to
// 26.8s against the whole closure's 26.85s), so this is where the time is.
//
// What makes it sound is that the interface is now a function of the module's source
// alone: linkage comes from the function, naming from the source, and inference's
// template and `cv_opaque` ids from where they are written. Before those, a stored
// interface moved with load order and no key could hit.
//
// `prelude` is the one module deliberately *not* cacheable — §10.7 checks a
// `$template`'s body at the specialization site, so a module exporting one exports its
// body rather than a type. It is also the cheapest module there is (0.07s), so the
// exception costs nothing.

// The names a file imports, at its top level: `$decl X $import "y"`, or a bare
// `$import` standing for effect. Found by scanning the parse, which is all that is
// needed: the imports have to be loaded before the importer's key can be computed, and
// loading one from its interface file is cheap.
$decl import_of $func ($decl n Pa.proto_node)
  $if ($call is_form (n, "import")) ($call str_of ($call op (n, 0)))
      ($if ($and $call is_form (n, "decl") $call is_form ($call op (n, 1), "import"))
           ($call str_of ($call op ($call op (n, 1), 0))) "")

$decl imports_of $func ($decl xs Pa.nodes.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl nm  $call import_of (xs.head)
    $decl a2  $if ($call eq_str (nm, "")) acc ($call strs.cons (nm, acc))
    $decl ret $call imports_of ($call Pa.nodes.val (xs.tail), a2)
  }.ret,
  $case xs ($call strs.reverse (acc, strs.nil))
)

// One file per (module, fingerprint), so a changed module simply misses rather than
// overwriting what another program still wants.
$decl iface_file $func ($decl cx proto_ctx, $decl key "", $decl h 0)
  $call concat ($call sval (cx.cdir), $call concat ("/",
      $call concat ($call key_name (cx, key), $call concat (".",
      $call concat ($call int_to_str (h), ".iface")))))

// A module's keys on disk beside its interface, each as its length, `:`, and itself: a
// key may hold any byte a rendered type can (a prop's string value), so no separator is
// safe. Newest first, as `ualloc` holds them.
$decl keys_file $func ($decl cx proto_ctx, $decl key "", $decl h 0)
  $call concat ($call iface_file (cx, key, h), ".keys")
$decl keys_enc $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call keys_enc (xs.tail, $call strs.cons (xs.head, $call strs.cons (":",
        $call strs.cons ($call int_to_str ($call len (xs.head)), acc)))),
  $case xs ($call P.join_chunks (acc))
)
$decl keys_dec $func ($decl s "", $decl i 0, $decl n 0, $decl acc strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 58))
           ($call keys_dec (s, $call add ($call add (i, 1), n), 0,
               $call strs.cons ($call slice (s, $call add (i, 1), $call add ($call add (i, 1), n)),
                   acc)))
           ($call keys_dec (s, $call add (i, 1),
               $call add ($call mul (n, 10), $call sub ($call byte (s, i), 48)), acc)))
      ($call strs.reverse (acc, strs.nil))

// A directory's entries as `list_dir` gives them, each followed by a NUL and a
// directory's with a `/` before it: the names, the `/` dropped, last first.
$decl bare_name $func ($decl n "")
  $if ($and $call lt (0, $call len (n))
            $call eq_int ($call byte (n, $call sub ($call len (n), 1)), 47))
      ($call slice (n, 0, $call sub ($call len (n), 1))) n
$decl dir_names $func ($decl s "", $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 0))
           ($call dir_names (s, $call add (i, 1), $call add (i, 1),
               $call strs.cons ($call bare_name ($call slice (s, from, i)), acc)))
           ($call dir_names (s, $call add (i, 1), from, acc)))
      acc

// Entries `xs` of directory `d` removed, a directory with what it holds, by one `rm`
// through BOOTSTRAP §2's `run` — no shell, so no name needs quoting. None runs nothing,
// and a failure is ignored: the cache is an optimisation.
$decl rm_fill $func ($decl a $call array (0, ""), $decl d "", $decl xs strs.node, $decl i 0)
  $match xs (
    $case {$prop tag "cons"}
      $do {
        $decl c   $call at (a, i)
        $decl w   $set c ($call concat (d, $call concat ("/", xs.head)))
        $decl ret ()
      }.ret ($call rm_fill (a, d, $call strs.val (xs.tail), $call add (i, 1))),
    $case xs ()
  )
$decl remove_in $func ($decl d "", $decl xs strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl a   $call array ($call add (3, $call strs.length (xs, 0)), "")
    $decl c0  $call at (a, 0)
    $decl w0  $set c0 "rm"
    $decl c1  $call at (a, 1)
    $decl w1  $set c1 "-rf"
    $decl c2  $call at (a, 2)
    $decl w2  $set c2 "--"
    $decl f   $call rm_fill (a, d, xs, 3)
    $decl r   $call run (a)
    $decl ret 0
  }.ret,
  $case xs 0
)

// `s` without the suffix `x`, or "" when it does not end so.
$decl less_suffix $func ($decl s "", $decl x "")
  $if ($call lt ($call len (s), $call len (x))) ""
      ($if ($call eq_str ($call slice (s, $call sub ($call len (s), $call len (x)), $call len (s)),
                          x))
           ($call slice (s, 0, $call sub ($call len (s), $call len (x)))) "")
$decl all_digits $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($or $call lt ($call byte (s, i), 48) $call lt (57, $call byte (s, i)))
           false
           ($call all_digits (s, $call add (i, 1))))
      ($call lt (0, $call len (s)))
// Whether entry `n` is module `kn`'s interface or keys at a fingerprint other than `h`:
// `kn.<digits>.iface` or `.iface.keys`. A module name holds no `.`, so another module's
// entry never reads as one.
$decl stale_entry $func ($decl kn "", $decl h "", $decl n "") {
  $decl kp  $call concat (kn, ".")
  $decl k   $call len (kp)
  $decl ret $if ($call lt ($call len (n), k)) false
      ($if ($call eq_str ($call slice (n, 0, k), kp)) {
          $decl rest $call slice (n, k, $call len (n))
          $decl a    $call less_suffix (rest, ".iface.keys")
          $decl mid  $if ($call eq_str (a, "")) ($call less_suffix (rest, ".iface")) a
          $decl ret2 $if ($call all_digits (mid, 0)) ($call not ($call eq_str (mid, h))) false
        }.ret2 false)
}.ret
$decl stale_of $func ($decl kn "", $decl h "", $decl xs strs.node, $decl acc strs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call stale_of (kn, h, $call strs.val (xs.tail),
          $if ($call stale_entry (kn, h, xs.head)) ($call strs.cons (xs.head, acc)) acc),
    $case xs acc
  )

$decl iface_write $func ($decl cx proto_ctx, $decl key "", $decl h 0, $decl str "",
                         $decl ks strs.node) {
  // The keys first: an interface without them is not a hit, so a write cut short between
  // the two leaves a miss rather than a module whose keys are lost.
  $decl wk $call write_file ($call keys_file (cx, key, h), $call keys_enc (ks, strs.nil))
  $decl w $call write_file ($call iface_file (cx, key, h), str)
  // The module's interfaces at other fingerprints go: it has changed since they were
  // stored, so only going back to that source would read one again, and a cache kept
  // across every edit grows without end.
  $decl dir $call sval (cx.cdir)
  $decl l   $call list_dir (dir)
  $decl pr  $match l (
      $case {$prop tag "some"} $call remove_in (dir, $call stale_of ($call key_name (cx, key),
                                   $call int_to_str (h), $call dir_names (l.v, 0, 0, strs.nil),
                                   strs.nil)),
      $case l 0)
  // A failed write is not an error: the cache is an optimisation, and a build that
  // cannot write one must still compile.
  $decl ret $match w ($case {$prop tag "err"} 0, $case w 0)
}.ret

// What a load produced: the type, the hash of its serialised interface, and whether it
// came from disk. The hash travels with it so that **`show_ty` is never called twice** —
// on a hit the string was just read, on a miss it was just written. Re-serialising to
// get the hash instead cost a `show_ty` per module per run and took the warm whole-
// closure run from 8.5s to 24.1s, which is the entire saving.
// `keys` are what typing the module added to `ualloc`, which lowering needs: a hit
// replays them, since it types nothing.
$decl ires_k $func ($decl t T.proto_ty, $decl h 0, $decl ok P.boolean, $decl ks strs.node)
  { $decl ty t  $decl ifh h  $decl hit ok  $decl keys $alloc ks }
$decl ires $func ($decl t T.proto_ty, $decl h 0, $decl ok P.boolean)
  $call ires_k (t, h, ok, strs.nil)
$decl proto_ires $call ires (T.t_bot, 0, false)

// A hit needs both files: an interface stored without its keys (by a compiler before they
// were kept) is typed again.
$decl iface_read $func ($decl cx proto_ctx, $decl key "", $decl h 0) {
  $decl rf $call read_file ($call iface_file (cx, key, h))
  $decl rk $call read_file ($call keys_file (cx, key, h))
  $decl ret $match rf (
      $case {$prop tag "some"} $match rk (
        $case {$prop tag "some"}
          ($call ires_k ($call T.tval (($call Y.read_ty (rf.v, 0)).val),
               $call T.hmix (19, $call T.key_hash (rf.v)), true,
               $call keys_dec (rk.v, 0, 0, strs.nil))),
        $case rk proto_ires),
      $case rf proto_ires
    )
}.ret

// §10.7 makes a `$template`'s body part of its module's interface, and a type cannot
// carry a body — so a module holding one anywhere is never cached, nor one with an
// `$override`, which splices one. `prelude` was the only such module in stage 1; `std/`
// has more — `std/list`, `std/vec`, `std/map` — and a cached `std/vec` lost `vec`'s body,
// and `$specialize V.vec 0` with it. Asked of the syntax, which a load parses anyway:
// the compiler's own modules write `$template` in comments and in strings they parse.
$fwd tmpl_in
$decl tmpl_in_all $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call tmpl_in (xs.head)) true ($call tmpl_in_all ($call Pa.nodes.val (xs.tail))),
  $case xs false
)
$decl tmpl_in $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "template") $call eq_str (n.keyword, "override"))
        true ($call tmpl_in_all ($call Pa.nodes.val (n.operands))),
  $case {$prop tag "group"}      $call tmpl_in_all ($call Pa.nodes.val (n.items)),
  $case {$prop tag "block"}      $call tmpl_in_all ($call Pa.nodes.val (n.items)),
  $case {$prop tag "proj_name"}  $call tmpl_in (n.target),
  $case {$prop tag "proj_index"} $call tmpl_in (n.target),
  $case n false
)
$decl cacheable $func ($decl key "", $decl xs Pa.nodes.node)
  $if ($call eq_str ($call short_of (key), "prelude")) false ($call not ($call tmpl_in_all (xs)))

$decl cache_on $func ($decl cx proto_ctx)
  $call not ($call eq_str ($call sval (cx.cdir), ""))

// A module's syntax errors are its own: they keep their line and column and
// carry its path, rather than being folded into a message against the import.
$decl note_mod_errs $func ($decl cx proto_ctx, $decl xs Pa.diags.node, $decl path "",
    $decl n Pa.proto_node) $match xs (
  $case {$prop tag "cons"} {
    $decl noted $set cx.errs ($call Pa.diags.cons (
        $call Pa.diag (xs.head.msg, xs.head.line, xs.head.col, path), $call eval_diags (cx.errs)))
    $decl ret   $call note_mod_errs (cx, xs.tail, path, n)
  }.ret,
  $case xs T.t_bot
)

$fwd need_module

// Each import loaded, and its interface hash mixed in. This is what the importer's
// cache key is made of, and the imports have to be loaded first for it to exist — which
// costs nothing on a warm run, since loading one is reading a few KB.
// `from` is the importing module's directory, which `cx.file` is not yet.
$decl key_imports $func ($decl cx proto_ctx, $decl from "", $decl ns strs.node,
                         $decl n Pa.proto_node, $decl acc 0) $match ns (
  $case {$prop tag "cons"} {
    $decl k   $call Pa.resolve_from (from, $call sval (cx.base), $call strs.val (cx.roots),
                  ns.head)
    $decl ld  $call need_module (cx, k, ns.head, n)
    $decl h   ($call mod_find ($call eval_mods (cx.mods), k)).ifh
    $decl ret $call key_imports (cx, from, $call strs.val (ns.tail), n, $call T.hmix (acc, h))
  }.ret,
  $case ns acc
)

// A module's top-level names and where they are written, from its syntax alone, for a
// module whose type came from the interface cache and so was never typed here.
$decl binder_form $func ($decl it Pa.proto_node)
  $if ($or $call is_form (it, "decl") $call is_form (it, "fwd")) true ($call is_form (it, "prop"))
$decl syn_site $func ($decl key "", $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ($call msite_key (key, $call name_of (n)), $call concat (key,
                $call concat ("\t", $call concat ($call int_to_str (sp.line), $call concat ("\t",
                $call int_to_str (sp.col))))))
}.ret
$decl note_members_syn $func ($decl cx proto_ctx, $decl key "", $decl xs Pa.nodes.node)
    $match xs (
  $case {$prop tag "cons"}
    $do ($if ($and $call bval (cx.index) $call binder_form (xs.head))
             ($do ($set cx.msites ($call strs.cons ($call syn_site (key, $call op (xs.head, 0)),
                      $call strs.val (cx.msites)))) ())
             ())
        ($call note_members_syn (cx, key, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)

// And its props' sites by identity (`psites`), which typing would have noted: every `$prop`
// not in a template's body, whose identity is its file and span alone (`ct_id`), and whose
// initializer is not a literal, which `const_of` would make a value rather than an identity.
$decl lit_node $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "int"} true, $case {$prop tag "str"} true, $case {$prop tag "bool"} true,
  $case {$prop tag "unit"} true, $case n false
)
$fwd psites_syn
$decl psites_list $func ($decl cx proto_ctx, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call psites_syn (cx, xs.head)) ($call psites_list (cx, $call Pa.nodes.val (xs.tail))),
  $case xs ()
)
$decl psites_syn $func ($decl cx proto_ctx, $decl n Pa.proto_node) $match n (
  $case {$prop tag "form"}
    $if ($call is_form (n, "template")) ()
        ($do ($if ($and $call is_form (n, "prop") $call not ($call lit_node ($call op (n, 1))))
                  ($call note_psite (cx, $call ct_id (cx, 3, $call op (n, 1)), $call op (n, 0)))
                  ())
             ($call psites_list (cx, $call Pa.nodes.val (n.operands)))),
  $case {$prop tag "group"}     $call psites_list (cx, $call Pa.nodes.val (n.items)),
  $case {$prop tag "block"}     $call psites_list (cx, $call Pa.nodes.val (n.items)),
  $case {$prop tag "proj_name"} $call psites_syn (cx, n.target),
  $case n ()
)
$decl psites_of $func ($decl cx proto_ctx, $decl key "", $decl xs Pa.nodes.node) {
  $decl f0  $call sval (cx.file)
  $decl in  $set cx.file key
  $decl w   $call psites_list (cx, xs)
  $decl ret $do ($set cx.file f0) ()
}.ret

$decl load_go $func ($decl cx proto_ctx, $decl key "", $decl nm "", $decl n Pa.proto_node) {
  $decl marked $set cx.mods
      ($call mod_list.cons ($call mod_ent (key, "loading", T.t_bot), $call eval_mods (cx.mods)))
  $decl rf $call read_file (key)
  // On the option, not on the text: an empty file is a valid empty module (§3.3).
  // Matched on `some` rather than on a catch-all, because §4.7's catch-all pattern is
  // a *name* and so denotes the whole scrutinee — it does not narrow, and `rf.v` is
  // not reachable through it.
  $decl ty $match rf (
      $case {$prop tag "some"} {
        $decl src rf.v
        $decl p   $call Pa.parse (src)
        $decl kp  $set cx.msrcs ($call Pa.srcs.cons ($call Pa.src_ent (key,
                      $call Pa.nodes.val (p.exprs)), $call Pa.srcs.val (cx.msrcs)))
        // A module's own syntax errors are reported against the import site,
        // tagged with the module's path: the diagnostic type carries a line
        // and column but not a file.
        $decl r $if ($call Pa.diags.is_nil (p.errs)) {
          // §4.14: "A file sees the root block plus what it imports,
          // nothing else" — so the module is typed in the root
          // environment, never in the importer's.
          //
          // Or not typed at all: with the cache on, a fingerprint that names an
          // interface already on disk is loaded instead, and this module's body is
          // never inferred. A miss infers it and writes the interface for next
          // time. `cacheable` excludes `prelude`, whose `$template` makes its
          // interface its body (§10.7).
          $decl ok  $and $call cache_on (cx)
                        $call cacheable (key, $call Pa.nodes.val (p.exprs))
          // The imports first, whether or not this module is cacheable: they are
          // what the key is made of, and inferring this body would load them
          // anyway.
          $decl ih  $if ($call cache_on (cx))
                        ($call key_imports (cx, $call P.dirname (key),
                             $call imports_of (p.exprs, strs.nil), n,
                             $call T.hmix (17, $call T.key_hash (src))))
                        0
          $decl got $if ok ($call iface_read (cx, key, ih)) proto_ires
          $decl cnt $if got.hit ($set cx.nhit ($call add ($call ival (cx.nhit), 1)))
                        ($if ok ($set cx.nmiss ($call add ($call ival (cx.nmiss), 1))) 0)
          // A hit types nothing, so the index's sites for `M.f` are read off the syntax, and
          // the keys its typing gave lowering are replayed.
          $decl syn $if got.hit
                        ($do ($call note_members_syn (cx, key, $call Pa.nodes.val (p.exprs)))
                             ($if ($call bval (cx.index))
                                  ($call psites_of (cx, key, $call Pa.nodes.val (p.exprs))) ()))
                        ()
          $decl rk  $if got.hit ($set cx.ualloc ($call keys_cat ($call strs.val (got.keys),
                        $call strs.val (cx.ualloc)))) ($call strs.val (cx.ualloc))
          $decl res $if got.hit got {
            $decl ne0     $call Pa.diags.length (cx.errs, 0)
            $decl outer   $call sval (cx.file)
            $decl entered $set cx.file key
            // What typing it adds to `ualloc`, collected apart to be stored beside it. Its
            // imports are loaded already (`key_imports`), so their keys are not among them.
            $decl ua0     $call strs.val (cx.ualloc)
            $decl uz      $set cx.ualloc strs.nil
            $decl t       $call infer_block (cx, root_env, p.exprs, P.proto_span)
            $decl uk      $call strs.val (cx.ualloc)
            $decl ub      $set cx.ualloc ($call keys_cat (uk, ua0))
            $decl left    $set cx.file outer
            // Only a module that typed clean is stored: a hit loads the type alone, so a
            // stored module's errors would never be reported again.
            $decl clean   $call eq_int ($call Pa.diags.length (cx.errs, 0), ne0)
            // Serialised once: written if this module is cacheable, and hashed
            // either way, because an importer's key needs the hash even for a
            // module whose interface is not stored. A module that is not
            // cacheable falls back to its *source* hash, which is
            // conservative — a comment in `prelude` invalidates everything —
            // and right, since §10.7 makes a prelude change whole-program.
            $decl str   $if ok ($call Y.show_ty (t)) ""
            $decl wrote $if ($and ok clean) ($call iface_write (cx, key, ih, str, uk)) 0
            // Read only by an importer's key (`key_imports`), so with the cache off it is
            // not made: hashing every module's source was 5% of inference. `T.key_hash`, not
            // `hash_str`, whose scrambling is for struct names.
            $decl h       $if ok ($call T.hmix (19, $call T.key_hash (str)))
                              ($if ($call cache_on (cx)) ($call T.hmix (23, $call T.key_hash (src)))
                                   0)
            $decl ret4       $call ires (t, h, false)
          }.ret4
          $decl ret3 res
        }.ret3 {
          $decl e    $call note_mod_errs (cx, p.errs, key, n)
          $decl ret3 $call ires ($call T.tval (e), 0, false)
        }.ret3
        $decl ret2 r
      }.ret2,
      $case rf {
        $decl e $call err (cx, $call concat ("cannot read the file for $import \"",
            $call concat (nm, $call concat ("\" (", $call concat (key, ")")))), n)
        $decl ret2 $call ires ($call T.tval (e), 0, false)
      }.ret2
    )
  $decl done $set cx.mods
      ($call mod_list.cons ($call mod_ent_h (key, "done", $call T.tval (ty.ty), ty.ifh),
           $call eval_mods (cx.mods)))
  $decl ret $call T.tval (ty.ty)
}.ret

// A module, loaded, and what that reported kept (`cx.kept`): the whole of it, the modules it
// loaded included, in place of what they kept. A file typed again for §5.3a's hints does
// not load again what its first typing did, so rolling its diagnostics back to where it
// began lost every error in such a module: beside `std/mem`, whose hint retypes its
// importer, a module binding a name twice compiled without a word, exit 0. And the
// specialisations it made (`cx.lmemo`), which that typing keeps too.
//
// Typed aloud, whatever the importer is in: §4.14 types a module on its own, once, so a
// module first reached by a quiet typing — the provisional pass over a block's props, an
// overload's candidate asked about — is never typed again by the one that reports. Loaded
// quietly, a `$prop` member's `$import` of a module with a type error checked clean (and
// stored its interface), and of one that could not be read said only "cannot project".
$decl load_module $func ($decl cx proto_ctx, $decl key "", $decl nm "", $decl n Pa.proto_node) {
  $decl e0  $call Pa.diags.val (cx.errs)
  $decl k0  $call Pa.diags.val (cx.kept)
  $decl m0  $call eval_memo (cx.memo)
  $decl l0  $call eval_memo (cx.lmemo)
  $decl q0  $call bval (cx.quiet)
  $decl lq  $set cx.quiet false
  $decl t   $call load_go (cx, key, nm, n)
  $decl bq  $set cx.quiet q0
  $decl kp  $set cx.kept ($call diags_cat ($call diags_since ($call Pa.diags.val (cx.errs), e0),
                k0))
  $decl lm  $set cx.lmemo ($call memo_since ($call eval_memo (cx.memo), m0, l0))
  $decl ret t
}.ret

// §4.14: "Loads a source file as a block ... the type is that block's type."
// Loaded once, keyed on the resolved path (§4.14). Shared by the import expression and
// by `key_imports`, which needs an import's interface before the importer has a key.
$decl need_module $func ($decl cx proto_ctx, $decl key "", $decl nm "", $decl n Pa.proto_node) {
  $decl hit $call mod_find ($call eval_mods (cx.mods), key)
  $decl ret $if ($call eq_str (hit.state, "done")) ($call T.tval (hit.ty))
           ($if ($call eq_str (hit.state, "loading"))
                ($call err (cx, $call concat ("import cycle: \"", $call concat (nm,
                    "\" is already being loaded; make one module a $template over the other")), n))
                ($call load_module (cx, key, nm, n)))
}.ret

// The import's path (§4.14, `Pa.resolve_from`): from the file being typed, which inside a
// specialisation is the template's (`specialize_at`), where the `$import` is written.
$decl import_key $func ($decl cx proto_ctx, $decl nm "")
  $call Pa.resolve_from ($call P.dirname ($call sval (cx.file)), $call sval (cx.base),
      $call strs.val (cx.roots), nm)
$decl infer_import $func ($decl cx proto_ctx, $decl n proto_form) {
  $decl nm  $call str_of ($call op (n, 0))
  $decl key $call import_key (cx, nm)
  $decl ret $call need_module (cx, key, nm, n)
}.ret

// ------------------------------------------------------------------- blocks

$decl bst $func ($decl e0 env.node, $decl k "") {
  $decl env  $mut $alloc e0
  // The one field a projected block's type needs (`pjfld`), or "" for all of them.
  $decl keep k
  $decl flds $mut $alloc T.fields.node
  $decl prps $mut $alloc T.props.node
  // §5.5: "`$fwd` slots share one system of equations."
  $decl fwds $mut $alloc fwd_list.node
  $decl res  $mut $alloc res_list.node
  // How many of `res`, from its far end, `solve_early` has solved and put into `env`.
  $decl nres $mut $alloc 0
}

$decl proto_bst $call bst (env.nil)

// Reserved here rather than with the others above: a `$fwd` slot is typed where
// the `$fwd` stands (§4.11), so the completing `$decl`'s parameters can only
// name what is already in scope at *that* point — and this one takes a `bst`.
$fwd prebind_one

$decl eval_flds $func ($decl x T.fields.node) x
$decl eval_prps $func ($decl x T.props.node) x

$decl has_field $func ($decl xs T.fields.node, $decl nm "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.name, nm)) true ($call has_field (xs.tail, nm)),
  $case xs false
)

$decl upd_field $func ($decl xs T.fields.node, $decl nm "", $decl ty T.proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, nm))
        ($call T.fields.cons ($call T.field (nm, ty), xs.tail))
        ($call T.fields.cons (xs.head, $call upd_field (xs.tail, nm, ty))),
  $case xs xs
)

$decl put_field $func ($decl xs T.fields.node, $decl nm "", $decl ty T.proto_ty)
  $if ($call has_field (xs, nm)) ($call upd_field (xs, nm, ty))
      ($call T.fields.cons ($call T.field (nm, ty), xs))

// §4.10: a prop's *value* is part of the enclosing block's type. Only a literal
// initializer yields an exact value; anything else is opaque but still carries
// its type, which is what projection needs.
$decl const_of $func ($decl cx proto_ctx, $decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}  $call T.cv_int (n.value),
  $case {$prop tag "str"}  $call T.cv_str (n.text),
  $case {$prop tag "bool"} $call T.cv_bool (n.value),
  $case {$prop tag "unit"} T.cv_unit,
  // Where it is written, and in which specialisation — see `ct_id`.
  $case n ($call T.cv_opaque ($call ct_id (cx, 3, n)))
)

// §4.10: props are visible throughout their block regardless of order, so every
// prop name is bound before any of them is typed. Each starts as a recursion
// placeholder, discharged when its own initializer has been typed.
$decl prebind_props $func ($decl cx proto_ctx, $decl items Pa.nodes.node,
    $decl acc env.node) $match items (
  $case {$prop tag "cons"} {
    $decl it items.head
    $decl nm $call name_of ($call op (it, 0))
    $decl ct $if ($and $call is_form (it, "prop") $call not ($call ct_has (cx, nm)))
        ($do ($set cx.ctnames ($call strs.cons (nm, cx.ctnames)))
             ($do ($set cx.ctset ($call set_put ($call ix_val (cx.ctset), nm, 1))) ())) ()
    $decl e2 $if ($call is_form (it, "prop"))
        ($call bind_prop ($call bind_def (acc, nm, $call T.t_var ($call fresh (cx))), nm))
        acc
    $decl ret $call prebind_props (cx, items.tail, e2)
  }.ret,
  $case items acc
)


$decl recv_save $func ($decl n "", $decl q "", $decl l 0, $decl c 0)
  { $decl name n  $decl qual q  $decl line l  $decl col c }

$decl proto_recv $call recv_save ("", "", -1, -1)

$decl recv_set $func ($decl cx proto_ctx, $decl r proto_recv) {
  $decl a   $set cx.rname r.name
  $decl b   $set cx.rqual r.qual
  $decl c   $set cx.rline r.line
  $decl ret $set cx.rcol r.col
}.ret

$decl recv_of $func ($decl nm "", $decl init Pa.proto_node) {
  $decl b   $call Pa.recv_target (init)
  $decl sp  $call P.span_of (b)
  $decl ret $if ($call is_block_node (b))
                ($call recv_save (nm, $call Pa.recv_qual (init), sp.line, sp.col)) proto_recv
}.ret

// DEFER.md: a function a file declares at its top level carries `free(i)` and `nonroot` in
// its type (`func_close`). Lowering rebuilds a module member's type from its body, without
// them, so they are handed across beside `ualloc`'s keys: "p:<file>:<name>:<i>" for each
// parameter it frees, and "r:<file>:<name>:root" or ":nonroot" when its result is
// allocated storage. Every file records them; lowering needs them for members.
$decl member_frees $func ($decl key "", $decl xs T.cints.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call member_frees (key, $call T.cints.val (xs.tail),
        $if ($and $call lt (127, xs.head) $call lt (xs.head, 1000))
            ($call strs.cons ($call concat ("p:", $call concat (key, $call concat (":",
                $call int_to_str ($call sub (xs.head, 128))))), acc))
            acc),
  $case xs acc
)
$decl member_facts $func ($decl cx proto_ctx, $decl nm "", $decl t T.proto_ty,
                          $decl acc strs.node) $match t (
  $case {$prop tag "func"} {
    $decl key  $call concat ($call file_name (cx), $call concat (":", nm))
    $decl es   $call T.cints.val (t.esc)
    $decl a2   $call member_frees (key, es, acc)
    $decl r    $call T.tval (t.result)
    $decl al   $call T.alloc_res (r)
    $decl ret2 $if al
        ($call strs.cons ($call concat ("r:", $call concat (key,
            $if ($call T.ci_mem (es, 1000)) ":nonroot" ":root")), a2))
        a2
  }.ret2,
  $case t acc
)

// Solving the system. Each equation is substituted into the others — never into
// itself, which `close_rec` handles instead — and one round per equation is
// enough to resolve a cycle of that length.
// The solution applied: every equation substituted, in order. `vs` is `compose_res`'s,
// which turns the sequence into one simultaneous substitution — `v_k` replaced by its type
// with the equations after it already applied — so a type is rebuilt once rather than once
// per equation whose placeholder occurs in it (PERF.md).
$decl subst_all $func ($decl t T.proto_ty, $decl vs T.vsubs.node) $call T.subst_many (t, vs)

$decl compose_go $func ($decl rs res_list.node, $decl acc T.vsubs.node) $match rs (
  $case {$prop tag "cons"}
    $call compose_go (rs.tail, $call T.vsubs.cons ($call T.vsub (rs.head.id,
        $call T.subst_many (rs.head.ty, acc)), acc)),
  $case rs acc
)
$decl compose_res $func ($decl rs res_list.node)
  $call compose_go ($call res_list.reverse (rs, res_list.nil), T.vsubs.nil)

$decl subst_others $func ($decl t T.proto_ty, $decl rs res_list.node, $decl self 0) $match rs (
  $case {$prop tag "cons"}
    $call subst_others ($if ($call eq_int (rs.head.id, self)) t ($call T.subst (t, rs.head.id,
        rs.head.ty)),
                        rs.tail, self),
  $case rs t
)

$decl solve_once $func ($decl cx proto_ctx, $decl rs res_list.node, $decl all res_list.node,
                        $decl acc res_list.node, $decl x P.proto_span, $decl tl res_list.node)
  $match rs (
  $case {$prop tag "cons"} {
    // An answer with no placeholder anywhere (`pa`, props' types included) is final: no
    // substitution changes it and `close_rec` has nothing to tie. A file's top level keeps
    // every group it solved (`solve_early`), so this is most of them.
    $decl t2  $if ($call T.has_pa (rs.head.ty, 0))
                  ($call close_rec (cx, $call subst_others ($call subst_others (rs.head.ty, all,
                      rs.head.id), tl, rs.head.id), rs.head.id, x))
                  rs.head.ty
    $decl ret $call solve_once (cx, rs.tail, all, $call res_list.cons ($call res_ent (rs.head.id,
        t2), acc), x, tl)
  }.ret,
  $case rs ($call res_list.rev_free (acc, res_list.nil))
)

// Each round's answers are the next round's input and nothing else's, so a round after the
// first gives the list it read back (`mine`); the caller's own list is left alone.
$fwd solve_next
// `tl`: answers solved already, which the ones solved here may name and are not solved again.
$decl solve_go $func ($decl cx proto_ctx, $decl rs res_list.node, $decl n 0,
                      $decl x P.proto_span, $decl mine P.boolean, $decl tl res_list.node)
  $if ($call eq_int (n, 0)) rs
      ($call solve_next (cx, $call solve_once (cx, rs, rs, res_list.nil, x, tl), rs, n, x, mine,
           tl))
$decl solve_next $func ($decl cx proto_ctx, $decl nx res_list.node, $decl old res_list.node,
                        $decl n 0, $decl x P.proto_span, $decl mine P.boolean,
                        $decl tl res_list.node)
  $do ($if mine ($call res_list.free (old)) ())
      ($call solve_go (cx, nx, $call sub (n, 1), x, true, tl))
$decl solve $func ($decl cx proto_ctx, $decl rs res_list.node, $decl n 0, $decl x P.proto_span)
  $call solve_go (cx, rs, n, x, false, res_list.nil)

// A sibling typed against the group's placeholders, with the answers in — which writes a
// `μ` beside its own unrolling, so it is written once again (`T.canon`).
// `rv`: the answers holding a `μ` (`T.rec_subs`), the only ones that write one twice.
$decl solved_ty $func ($decl t T.proto_ty, $decl rs T.vsubs.node, $decl rv T.vsubs.node)
  $if ($call T.occurs_some (t, rs))
      ($if ($call T.occurs_some (t, rv)) ($call T.canon ($call subst_all (t, rs)))
           ($call subst_all (t, rs)))
      t

// `fs` newest first, as a block's state holds its fields, so the answer comes out in order.
// A field a `$fwd` reserved takes its completing `$decl`'s type (`fwd_done`).
$decl fwd_ty $func ($decl fw fwd_list.node, $decl nm "", $decl t T.proto_ty) $match fw (
  $case {$prop tag "cons"} {
    $decl d   $call fwd_done (fw, nm)
    $decl ret $if ($call lt (-1, d.id)) d.ty t
  }.ret,
  $case fw t
)
$decl apply_res_fields $func ($decl fs T.fields.node, $decl rs T.vsubs.node,
    $decl rv T.vsubs.node, $decl acc T.fields.node, $decl fw fwd_list.node) $match fs (
  $case {$prop tag "cons"}
    $call apply_res_fields (fs.tail, rs, rv,
        $call T.fields.cons ($call T.field (fs.head.name,
            $call solved_ty ($call fwd_ty (fw, fs.head.name, fs.head.ty), rs, rv)), acc), fw),
  $case fs acc
)

// §5.5's system, solved as soon as it can be: when no equation so far mentions a `$fwd`
// still to be completed. The block's type has the answers substituted at its end, but an
// item after the group reads the group's names now — `($call f (5)).v` was a projection off
// `g`'s placeholder — so they go into the environment as well, and the equations are kept
// solved, which the end's solve then leaves as they are.
$decl res_has $func ($decl rs res_list.node, $decl i 0) $match rs (
  $case {$prop tag "cons"} $if ($call eq_int (rs.head.id, i)) true ($call res_has (rs.tail, i)),
  $case rs false
)
$decl res_mention $func ($decl rs res_list.node, $decl i 0) $match rs (
  $case {$prop tag "cons"} $if ($call occurs (rs.head.ty, i)) true ($call res_mention (rs.tail, i)),
  $case rs false
)
$decl res_open $func ($decl fs fwd_list.node, $decl rs res_list.node) $match fs (
  $case {$prop tag "cons"}
    $if ($if ($call res_has (rs, fs.head.id)) false ($call res_mention (rs, fs.head.id))) true
        ($call res_open (fs.tail, rs)),
  $case fs false
)
// The entries up to the last one the answers change, rebuilt; the rest shared. An index entry
// copied would answer for the old entries below it, so it is renamed out of use (`ix_dead`).
$decl env_last $func ($decl e env.node, $decl vs T.vsubs.node, $decl i 0, $decl k -1) $match e (
  $case {$prop tag "cons"}
    $call env_last (e.tail, vs, $call add (i, 1), $if ($call T.occurs_some (e.head.ty, vs)) i k),
  $case e k
)
$decl env_take $func ($decl e env.node, $decl vs T.vsubs.node, $decl rv T.vsubs.node,
                      $decl n 0, $decl acc env.node)
  $if ($call lt (n, 0)) ($call env.rev_free (acc, e)) ($match e (
      $case {$prop tag "cons"}
        $call env_take (e.tail, vs, rv, $call sub (n, 1),
            $call env.cons ($call binding ($if ($call eq_str (e.head.name, ix_mark)) ix_dead
                                               e.head.name, $call solved_ty (e.head.ty, vs, rv)),
                acc)),
      $case e ($call env.rev_free (acc, e))))
// The first `k` of `rs`, newest first as `rs` holds them, and what follows them.
$decl res_first $func ($decl rs res_list.node, $decl k 0, $decl acc res_list.node)
  $if ($call eq_int (k, 0)) ($call res_list.rev_free (acc, res_list.nil)) ($match rs (
      $case {$prop tag "cons"}
        $call res_first (rs.tail, $call sub (k, 1), $call res_list.cons (rs.head, acc)),
      $case rs ($call res_list.rev_free (acc, res_list.nil))))
$decl res_after $func ($decl rs res_list.node, $decl k 0)
  $if ($call eq_int (k, 0)) rs ($match rs (
      $case {$prop tag "cons"} $call res_after (rs.tail, $call sub (k, 1)),
      $case rs rs))
// Only the answers added since the last early solve are solved, in as many rounds as there are
// of them: those before are final — closed then, and naming no `$fwd` completed since, or
// `res_open` would have stopped that solve — so solving them again changed nothing, and it
// rebuilt the whole list once per round, n² cells per solve (24 MB over a self-emit).
$decl solve_early $func ($decl cx proto_ctx, $decl s proto_bst, $decl x P.proto_span) {
  $decl rs  $call eval_res (s.res)
  $decl ret $if ($call res_open ($call eval_fwds (s.fwds), rs)) () {
    $decl n      $call res_list.length (rs, 0)
    $decl k      $call sub (n, $call ival (s.nres))
    $decl tl     $call res_after (rs, k)
    $decl solved $call solve_go (cx, $call res_first (rs, k, res_list.nil), k, x, false, tl)
    $decl vs     $call compose_res (solved)
    $decl e      $call eval_env (s.env)
    $decl put    $set s.env ($call env_take (e, vs, $call T.rec_subs (vs, T.vsubs.nil),
                     $call env_last (e, vs, 0, -1), env.nil))
    $decl kept   $set s.res ($call res_list.rev_free ($call res_list.reverse (solved,
                     res_list.nil), tl))
    $decl nk     $set s.nres n
    $decl ret2   ()
  }.ret2
}.ret

$decl infer_decl_item $func ($decl cx proto_ctx, $decl s proto_bst, $decl it Pa.proto_node) {
  $decl nm   $call name_of ($call op (it, 0))
  $decl init $call op (it, 1)
  // §4.1: the name is in scope inside its own initializer, standing for
  // §5.5's placeholder `R`. A `$func` initializer gets the sharper treatment
  // in `infer_rec_func`, because a bare `R` is not callable.
  // A `$fwd` for this name already bound it to `[params] -> R` (§5.5), so the
  // body is typed against that placeholder and its resolution recorded as one
  // equation of the group's system.
  $decl fe $call find_fwd (s.fwds, nm)
  // For the index, the name is this definition inside its own initializer (`site_bind`):
  // a recursive call, the block's receiver, a constructor's. Unmarked, each read as no
  // definition's, and a rename left it behind.
  $decl se $call site_bind (cx, s.env, nm, $call op (it, 0))
  // §4.10: a constructor's members name their receiver by the constructor's own name, so
  // the block its body makes claims it while the function is typed.
  $decl cr $if ($call is_form (init, "func"))
               ($call recv_save ($call sval (cx.rname), $call sval (cx.rqual),
                    $call ival (cx.rline), $call ival (cx.rcol))) proto_recv
  $decl cs $if ($call is_form (init, "func")) ($call recv_set (cx, $call recv_of (nm, init))) 0
  $decl ty $if ($call lt (-1, fe.id))
      ($call infer_fwd_body (cx, se, init, fe.id))
      ($if ($call is_form (init, "func"))
          ($call infer_rec_func (cx, se, nm, init, env.nil))
      ($if ($call is_form (init, "template"))
          ($call infer (cx, $call self_tmpl_env (cx, se, nm, init, $call op (it, 0)), init)) {
            $decl id  $call fresh (cx)
            $decl e1  $call bind_glob ($call bind (se, nm, $call T.t_var (id)), nm,
                          $call bval (cx.atfile))
            // §4.10: if the initializer is a block, its members' receiver is `nm`.
            $decl old $call recv_save ($call sval (cx.rname), $call sval (cx.rqual),
                          $call ival (cx.rline), $call ival (cx.rcol))
            $decl set $call recv_set (cx, $call recv_of (nm, init))
            $decl raw $call infer (cx, e1, init)
            $decl put $call recv_set (cx, old)
            // An initializer whose type is its own placeholder can only have read the slot
            // it is filling — `$decl a a`, typically meaning an enclosing `a` (§4.1). Said
            // so, rather than as `μX.X`'s missing layout.
            $decl ret $if ($call T.same (raw, $call T.t_var (id))) {
                $decl noted $call err (cx, $call concat ("'", $call concat (nm,
                    "' is initialised from itself: its initializer reads the slot it is filling (§4.1). Rename the outer binding it means")),
                    it)
                $decl ret2  T.t_bot
              }.ret2
                ($call close_rec (cx, raw, id, it))
          }.ret))
  $decl cp $if ($call is_form (init, "func")) ($call recv_set (cx, cr)) 0
  $decl done $set cx.inprog ($if ($call lt (-1, fe.id))
                ($call drop_prog ($call hint_list.val (cx.inprog), fe.id, hint_list.nil))
                ($call hint_list.val (cx.inprog)))
  $decl eqn $if ($call lt (-1, fe.id))
      ($set s.res ($call res_list.cons ($call res_ent (fe.id, $call result_of (ty)),
                                        $call eval_res (s.res))))
      ()
  $decl early $if ($call lt (-1, fe.id)) ($call solve_early (cx, s, it)) ()
  $decl mbr $set cx.ualloc ($if ($call bval (cx.atfile))
                ($call member_facts (cx, nm, $call T.tval (ty), $call strs.val (cx.ualloc)))
                ($call strs.val (cx.ualloc)))
  // §4.16 rule 2's two sets — see `ctx`. A literal's environment has its own name
  // marked global when it is one (`bind_glob`), so a top-level callback naming itself
  // is no capture.
  //
  // The condition is inside the `$set`, not around it, and that is not a style
  // choice. `$if c ($set …) ()` has arms of two *different* types, so §3.6 joins
  // them into a union and §7.5 gives the slot a discriminator and a payload — for
  // a value nothing reads, since these three exist only for the store. Worse, the
  // block copies every slot into its result, so the unit path copies a payload it
  // never wrote: `cc -Wall` reports exactly that, and it was the only warning in
  // the compiler's own C. Storing unconditionally — the same list back when the
  // test fails — makes both arms one type, and the union, the tag and the copy
  // all go away.
  $decl xn $set cx.extnames ($if ($call is_form (init, "extern"))
      ($call strs.cons (nm, cx.extnames)) ($call strs.val (cx.extnames)))
  $decl cfi $call next_fnlit ($call fnlit_list.val (cx.cffns))
  $decl cf  $set cx.cffns ($if ($call is_form (init, "func"))
      ($call fnlit_list.cons ($call fnlit_ent (nm, init,
          $call bind_glob (s.env, nm, $call bval (cx.atfile)), cfi), cx.cffns))
      ($call fnlit_list.val (cx.cffns)))
  // §3.4: a `$func`, a module, or another name for a definition (`names_def`).
  $decl isd $if ($or $call is_form (init, "func") $call is_form (init, "import"))
                true
                ($call names_def (s.env, init))
  // DEFER.md: where a local's storage came from, for `$free` (`prov_of`).
  $decl pv    $if ($call bval (cx.atfile)) -2 ($call prov_of (cx, s.env, init, ty))
  // Another name for a global or an intrinsic is that one, as lowering binds it
  // (`lower_item0`): no capture, and a call's result through a global is root storage.
  $decl an    $call name_of (init)
  $decl glob  $if ($call bval (cx.atfile)) true
                  ($if ($call eq_str (an, "")) false ($call is_glob (s.env, an)))
  $decl rt    $if ($call eq_str (an, "")) false ($call root_named (s.env, an))
  // §5.3a: another name for a definition is followed when arms are compared (`same_ctor`).
  $decl atx   $if isd ($call callee_text ($call node_val (init))) ""
  $decl e1    $call bind_if (s.env, nm, ty, isd)
  $decl e2    $if ($call eq_str (atx, "")) e1
                  ($call bind (e1, $call alias_mark (nm, $call alias_of (s.env, atx)), T.t_unit))
  $decl bound $set s.env ($call bind_cf ($call bind_prov ($call bind_glob ($call bind_root (
                 e2, nm, rt), nm, glob), nm, pv,
                 $call ival (cx.fdepth)), nm, $call is_form (init, "func"), cfi))
  $decl sited $if ($call bval (cx.index)) {
    $decl d0   $call note_def (cx, $call op (it, 0), nm, ty)
    $decl d1   $call note_member (cx, nm, $call op (it, 0))
    $decl mp   $if ($call is_form (init, "import"))
                   ($call import_key (cx, $call str_of ($call op (init, 0)))) ""
    $decl e3   $call site_bind (cx, $call eval_env (s.env), nm, $call op (it, 0))
    $decl ret2 $set s.env ($if ($call eq_str (mp, "")) e3 ($call mod_bind (cx, e3, nm, mp)))
  }.ret2 ()
  // A `$fwd` already reserved this slot at its own position (§4.11): its type goes on the
  // `$fwd`'s list, which `apply_res_fields` reads, rather than into a rebuilt field list.
  $decl added $if ($call lt (-1, fe.id))
      ($set s.fwds ($call fwd_list.cons ($call fwd_ent_d (nm, fe.id, true, ty),
          $call eval_fwds (s.fwds))))
      ($set s.fwds ($call eval_fwds (s.fwds)))
  $decl kept  $set s.flds ($if ($and $call P.not ($call lt (-1, fe.id))
                                $or $call eq_str (s.keep, "") $call eq_str (s.keep, nm))
                  ($call put_field (s.flds, nm, ty))
                  ($call T.fields.val (s.flds)))
}

$decl mem_str $func ($decl xs strs.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head, n)) true ($call mem_str (xs.tail, n)),
  $case xs false
)

// §4.10's list of what a prop initializer may be, made real.
//
// The section says two things that cannot both hold: `e` "must be **fully
// evaluable by the compiler** … Never `$new`, never `$call`", and an initializer
// "may reference other props and **enclosing scopes**". A parameter is an
// enclosing scope and is not evaluable by the compiler.
//
// "Fully evaluable" has to win, because the section's central claim rests on it:
// "a prop's value is part of the enclosing block's type", and §5.1 matches props
// by *value equality* — so a prop naming a parameter would give its block a
// different type per call, which is not a type. So the enclosing-scope clause is
// read as *enclosing compile-time* bindings, which `cx.ctnames` tracks.
//
// Nothing enforced this before. `$prop bad $call f ()` type-checked and stage 0
// evaluated the call at run time; `$prop tag x` over a parameter type-checked,
// ran as a per-call field in stage 0, and was refused by lowering at each *use*
// with a message about the backend's difficulty rather than about the rule.
// "a block made only of props" — one with a `$decl` has a layout, so it is a
// runtime value and cannot be a compile-time constant.
// §4.10's "never a block with a `$decl`", applied through a `$specialize`: the
// template's body, if the target names one. Asked quietly, like `ctg_target` — the
// `$specialize` itself is typed, and reports, as the prop's initializer.
$decl spec_runtime_body $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node) {
  $decl tt   $call deref_ty ($call quiet_ty (cx, e, x))
  $decl ret $match tt (
      $case {$prop tag "tmpl"} {
        $decl r $call find_tmpl (cx.tmpls, tt.id)
        $decl b r.body
        $decl ret2 $match b (
            $case {$prop tag "block"} ($call not ($call props_only ($call Pa.nodes.val (b.items)))),
            $case b false
          )
      }.ret2,
      $case tt false
    )
}.ret

// §4.10's constant expressions, as a reason: "" when `n` is one, and otherwise what
// to say it is not. Judged after specialisation, so a `$specialize` is constant when
// its arguments are and its body is made only of props.
$fwd ct_why

$decl ct_why_list $func ($decl cx proto_ctx, $decl pe env.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl w   $call ct_why (cx, pe, xs.head)
    $decl ret $if ($call eq_str (w, "")) ($call ct_why_list (cx, pe,
        $call Pa.nodes.val (xs.tail))) w
  }.ret,
  $case xs ""
)

// "Each argument of a `$specialize` inside a constant expression is evaluated, so it
// must be a name or a constant expression." A name of any binding: reading one does
// nothing, and its value cannot reach the prop unless the generic it is passed to is
// compile-time — and then that `$specialize`'s own check holds it to a constant.
$decl ct_args_why $func ($decl cx proto_ctx, $decl pe env.node, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl x xs.head
    $decl w $match x ($case {$prop tag "name"} "", $case x ($call ct_why (cx, pe, x)))
    $decl ret $if ($call eq_str (w, "")) ($call ct_args_why (cx, pe,
        $call Pa.nodes.val (xs.tail))) w
  }.ret,
  $case xs ""
)

$decl ct_form_why $func ($decl cx proto_ctx, $decl pe env.node, $decl n proto_form) {
  $decl k n.keyword
  $decl ret $if ($or $call eq_str (k, "func") $call eq_str (k, "template")) ""
    // §4.8a: the first member is the value; the rest are type-only (§5.7).
    ($if ($call eq_str (k, "union"))
         ($call ct_why (cx, pe, $call Pa.nodes.nth ($call Pa.group_list ($call op (n, 0)), 0)))
    ($if ($call eq_str (k, "overload"))
         ($call ct_why_list (cx, pe, $call Pa.group_list ($call op (n, 0))))
    ($if ($call eq_str (k, "specialize"))
         ($if ($call spec_runtime_body (cx, pe, $call op (n, 0)))
              "a $specialize of a template whose body has a $decl"
              ($call ct_args_why (cx, pe, $call Pa.group_list ($call op (n, 1)))))
    // §4.10: `$impl` is constant when its base and override are — it is the base's
    // value with props added (§4.12), and its trait is type-only. `$traitsof` never is:
    // it makes a trait object, which is a reference to a value (§6).
    ($if ($call eq_str (k, "impl"))
         ($call ct_why_list (cx, pe, $call Pa.nodes.cons ($call op (n, 0),
             $call Pa.nodes.cons ($call op (n, 2), Pa.nodes.nil))))
    // §4.12a: so is `$override`, for the same reason.
    ($if ($call eq_str (k, "override"))
         ($call ct_why_list (cx, pe, $call Pa.nodes.cons ($call op (n, 0),
             $call Pa.nodes.cons ($call op (n, 1), Pa.nodes.nil))))
    ($if ($call eq_str (k, "traitsof"))
         "$traitsof, which makes a trait object (§6),"
         ($call concat ("$", k))))))))
}.ret

$decl ct_why $func ($decl cx proto_ctx, $decl pe env.node, $decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}   "",
  $case {$prop tag "float"} "",
  $case {$prop tag "str"}   "",
  $case {$prop tag "bool"}  "",
  $case {$prop tag "unit"}  "",
  // §4.10 allows "projection of a prop", and the target is held to the same
  // rule — so `math.inner.two` is in and a projection off a parameter is out.
  $case {$prop tag "proj_name"}  ($call ct_why (cx, pe, n.target)),
  $case {$prop tag "proj_index"} ($call ct_why (cx, pe, n.target)),
  // A name that is not in scope here at all is §4.10's *other* rule — an
  // ordered sibling, which the prop-only environment already excludes — so it is
  // left to inference's ordinary "unknown name", which says the more useful
  // thing. This reports only a name that resolves and is not compile-time.
  $case {$prop tag "name"}
    $if ($or $call not ($call lookup (pe, n.text)).ok $call ct_has (cx, n.text)) ""
        ($call concat ("'", $call concat (n.text, "'"))),
  $case {$prop tag "block"} ($if ($call props_only (n.items)) "" "a block with a $decl in it"),
  $case {$prop tag "form"}  ($call ct_form_why (cx, pe, n)),
  $case n "this"
)

$decl ct_init $func ($decl cx proto_ctx, $decl pe env.node, $decl n Pa.proto_node)
  $call eq_str ($call ct_why (cx, pe, n), "")

// §4.9: a compile-time generic's "argument must be a constant expression". Asked at
// every `$specialize`, memo hit or not, and reported at the argument, naming the prop
// the generic reaches — the place a reader has to look to see why.
$decl ct_args_check $func ($decl cx proto_ctx, $decl e env.node, $decl gs strs.node,
                           $decl args Pa.nodes.node, $decl cg Pa.ctgs.node) $match gs (
  $case {$prop tag "cons"} $match args (
    $case {$prop tag "cons"} {
      $decl p $call Pa.ctg_prop (cg, gs.head)
      $decl w $if ($call eq_str (p, "")) "" ($call ct_why (cx, e, args.head))
      $decl rp $if ($call eq_str (w, "")) T.t_bot
          ($call err (cx, $call concat ("'", $call concat (gs.head, $call concat ("' reaches $prop ",
              $call concat (p, $call concat (", so its argument must be a constant expression (§4.9), and ",
              $call concat (w, " is not")))))), args.head))
      $decl ret  $call ct_args_check (cx, e, gs.tail, $call Pa.nodes.val (args.tail), cg)
    }.ret,
    $case args 0),
  $case gs 0
)

// §4.10 on a `$func` that is a prop's value. The literal is constant and its body is not
// evaluated here — but what it captures is, each time the block is, so a capture would be a
// runtime value in what §4.10 makes part of the block's type: `{ $prop f $func () base }`
// over a parameter would be one type behaving differently per call. A free name of the
// body is no capture when the literal binds it, it is global (`first_cap`'s rule), it is
// compile-time (`ctnames`), it is the receiver, or it names a template — whose body is then
// read the same way, in the environment it was written in, since a `$specialize` of it
// evaluates that body where the member runs. Lowering refused all of these already, at the
// prop ("a $prop's value may not capture"), after the checker had accepted them. Scope-blind
// like `lit_caps`, so it can miss a capture, which lowering still refuses, and never invent
// one. The answer is "" or what to name: `'base'`, or `'base', read by template 'w'`.
$fwd prop_caps_in
$decl prop_cap_name $func ($decl cx proto_ctx, $decl e env.node, $decl ns Pa.pstrs.node,
                           $decl skip ixtrie, $decl rn "", $decl seen strs.node,
                           $decl via "") $match ns (
  $case {$prop tag "cons"} {
    $decl nm   ns.head
    // An `$override`'s hidden name is the plain name where the text matters (`Pa.ov_plain`).
    $decl pn   $call Pa.ov_plain (nm)
    $decl kept $if ($or $call ix_has (skip, nm)
                    $or $call is_glob (e, nm) $or $call ct_has (cx, nm) $call eq_str (nm, rn))
                   true
                   ($call root_named (e, nm))
    $decl f    $if kept ($call found (false, T.t_bot)) ($call lookup (e, nm))
    $decl t    $if ($if kept false f.ok) ($call deref_ty (f.ty)) T.t_unit
    $decl here $if ($or kept $call not (f.ok)) "" $match t (
        $case {$prop tag "tmpl"}
          $if ($call in_strs (seen, $call int_to_str (t.id))) ""
              ($call prop_caps_in (cx, $call find_tmpl ($call tmpl_list.val (cx.tmpls), t.id), rn,
                   $call strs.cons ($call int_to_str (t.id), seen), nm)),
        $case t ($if ($call eq_str (via, "")) ($call concat ("'", $call concat (pn, "'")))
                     ($call concat ("'", $call concat (pn, $call concat ("', read by template '",
                         $call concat (via, "'")))))))
    $decl ret  $if ($call eq_str (here, ""))
                   ($call prop_cap_name (cx, e, $call Pa.pstrs.val (ns.tail), skip, rn, seen, via))
                   here
  }.ret,
  $case ns ""
)
$decl prop_caps_in $func ($decl cx proto_ctx, $decl r proto_tmpl, $decl rn "",
                          $decl seen strs.node, $decl via "") {
  // `strs` and `Pa.pstrs` are one specialisation of `P.list`, so one type (§4.9).
  $decl gs   $call strs.val (r.generics)
  $decl free $call Pa.free_names (r.body, Pa.pstrs.nil)
  $decl sk   $call ix_set ($call Pa.bound_names (r.body, gs), ix_nil)
  $decl ret  $call prop_cap_name (cx, $call env.val (r.env), free, sk, rn, seen, via)
  $decl fr   $call set_free (sk)
  $decl frf  $call Pa.pstrs.free (free)
}.ret
// The parameters whose default reads a binding of the frame (`dfr_ent`): a frame read is what
// would be a capture, so `prop_cap_name` answers. A default sees no parameter (§3.4), so none
// is skipped.
$decl dfr_need $func ($decl cx proto_ctx, $decl pe env.node, $decl ps Pa.nodes.node, $decl i 0,
                      $decl acc proto_dfr) $match ps (
  $case {$prop tag "cons"} {
    $decl p   ps.head
    $decl c   $if ($call is_form (p, "decl")) {
                  $decl fn   $call Pa.free_names ($call op (p, 1), Pa.pstrs.nil)
                  $decl ret2 $call prop_cap_name (cx, pe, fn, ix_nil, "", strs.nil, "")
                  $decl frf  $call Pa.pstrs.free (fn)
                }.ret2 ""
    $decl ret $call dfr_need (cx, pe, $call Pa.nodes.val (ps.tail), $call add (i, 1),
                  $if ($call eq_str (c, "")) acc ($call dfr_ent (acc.id, $call add (i, 1), c)))
  }.ret,
  $case ps acc
)
$decl prop_fn_cap $func ($decl cx proto_ctx, $decl pe env.node, $decl n Pa.proto_node,
                         $decl rn "") {
  $decl ps   $call group_items ($call op (n, 0))
  $decl free $call Pa.free_names ($call op (n, 1), Pa.pstrs.nil)
  $decl shad $call Pa.bound_names ($call op (n, 1), $call param_names (ps, Pa.pstrs.nil))
  $decl sk   $call ix_set (shad, ix_nil)
  $decl ret  $call prop_cap_name (cx, pe, free, sk, rn, strs.nil, "")
  $decl fr   $call set_free (sk)
  $decl frf  $call Pa.pstrs.free (free)
  $decl frs  $call Pa.pstrs.free (shad)
}.ret
// The `$func` literals a constant expression evaluates, as `ct_form_why` walks it: an
// `$overload`'s every candidate, a `$union`'s first member alone (§4.8a; the rest are
// type-only, §5.7), an `$impl`'s base and override and an `$override`'s. A `$func` in one
// of those is the prop's value as much as one written alone — and lowering lowers such a
// value afresh at each projection against the block's environment, so a capture there was
// read out of whatever frame the projection stood in: from a nested `$func`, the wrong one.
$fwd prop_val_cap
$decl prop_vals_cap $func ($decl cx proto_ctx, $decl pe env.node, $decl xs Pa.nodes.node,
                           $decl rn "") $match xs (
  $case {$prop tag "cons"} {
    $decl c   $call prop_val_cap (cx, pe, xs.head, rn)
    $decl ret $if ($call eq_str (c, "")) ($call prop_vals_cap (cx, pe, xs.tail, rn)) c
  }.ret,
  $case xs ""
)
$decl prop_val_cap $func ($decl cx proto_ctx, $decl pe env.node, $decl n Pa.proto_node,
                          $decl rn "") $match n (
  $case {$prop tag "form"} {
    $decl k   n.keyword
    $decl ret $if ($call eq_str (k, "func")) ($call prop_fn_cap (cx, pe, n, rn))
      ($if ($call eq_str (k, "overload"))
           ($call prop_vals_cap (cx, pe, $call Pa.group_list ($call op (n, 0)), rn))
      ($if ($call eq_str (k, "union"))
           ($call prop_val_cap (cx, pe,
               $call Pa.nodes.nth ($call Pa.group_list ($call op (n, 0)), 0), rn))
      ($if ($call eq_str (k, "impl"))
           ($call prop_vals_cap (cx, pe, $call Pa.nodes.cons ($call op (n, 0),
               $call Pa.nodes.cons ($call op (n, 2), Pa.nodes.nil)), rn))
      ($if ($call eq_str (k, "override"))
           ($call prop_vals_cap (cx, pe, $call Pa.nodes.cons ($call op (n, 0),
               $call Pa.nodes.cons ($call op (n, 1), Pa.nodes.nil)), rn))
           ""))))
  }.ret,
  $case n ""
)

// A prototype's kept read under the prop's identity (`gprotos`).
$decl gp_keep $func ($decl cx proto_ctx, $decl id 0, $decl ds Pa.diags.node) $match ds (
  $case {$prop tag "cons"}
    $do ($set cx.gprotos ($call gp_list.cons ($call gp_ent (id, ds.head), cx.gprotos)))
        ($do ($set cx.gpend Pa.diags.nil) ()),
  $case ds ()
)

// §4.10: a member is a prop whose value is a `$func`, or an `$overload` of them — each
// candidate a `$func` that names the receiver as a lone member does, the overload resolved
// at the call and the receiver passed to the candidate it chose.
$decl is_member_init $func ($decl n Pa.proto_node)
  $or $call is_form (n, "func") $call is_form (n, "overload")

// The type of one prop. §4.10: the initializer sees other props and enclosing
// scopes, but *not* ordered siblings — hence the prop-only environment.
$decl prop_ty $func ($decl cx proto_ctx, $decl pe env.node, $decl nm "", $decl it Pa.proto_node,
    $decl rn "") {
  $decl init $call op (it, 1)
  // Reported here, at the `$prop`, with its span — not at each projection that
  // later fails to reach the value. `err` is quiet during the first of the two
  // prop passes, so this is said once.
  $decl why  $call ct_why (cx, pe, init)
  $decl ct   $if ($call eq_str (why, "")) T.t_bot
      ($call err (cx, $call concat ("a $prop must be a constant expression (§4.10), and ",
          $call concat (why, " is not")), it))
  $decl cap  $if ($call eq_str (why, "")) ($call prop_val_cap (cx, pe, init, rn)) ""
  $decl cr   $if ($call eq_str (cap, "")) T.t_bot
      ($call err (cx, $call concat ("a $prop's $func may not capture ", $call concat (cap,
          ": a prop is compile-time and its value part of the block's type (§4.10), and a capture is a runtime value")),
          it))
  $decl dfr  $if ($call is_form (init, "func"))
                 ($call dfr_need (cx, pe, $call group_items ($call op (init, 0)), 0,
                     $call dfr_ent ($call ct_id (cx, 3, init), 0, "")))
                 proto_dfr
  $decl dfa  $set cx.dfrs ($if ($call lt (0, dfr.need)) ($call dfr_list.cons (dfr, cx.dfrs))
                 ($call dfr_list.val (cx.dfrs)))
  $decl id   $call var_id ($call lookup (pe, nm)).ty
  // A member that names its receiver is typed here only for a provisional type, and
  // quietly: the receiver's block is not typed yet. `infer_block` types it for real
  // once it is (§4.10). What the provisional typing notes of its places goes with it: an
  // argument read off the untyped receiver is ⊥, which `check_one` takes for a value
  // coerced to a trait object, and the real typing has nothing to overwrite that with; a
  // `$set` of trait storage from one is noted for `set_check` the same way (`quiet_notes.mpl`).
  $decl rcv  $if ($call is_member_init (init)) ($call Pa.names_recv (init, rn)) false
  $decl q0   $call bval (cx.quiet)
  $decl nt0  $call notes_of (cx)
  $decl mm0  $call eval_memo (cx.memo)
  $decl lq0  $call eval_memo (cx.lmemo)
  $decl qq   $set cx.quiet ($if rcv true q0)
  // §4.10: a constructor's members name their receiver by its own name, a prop's as a
  // `$decl`'s (`infer_decl_item`), so the block its body makes claims it while it is typed.
  // Unclaimed, `new.n` in `$prop new $func () $new { … }` read the prop itself: ⊥, silently.
  $decl rsv  $if ($call is_form (init, "func"))
                 ($call recv_save ($call sval (cx.rname), $call sval (cx.rqual),
                      $call ival (cx.rline), $call ival (cx.rcol))) proto_recv
  $decl rst  $if ($call is_form (init, "func")) ($call recv_set (cx, $call recv_of (nm, init))) 0
  // Marked as this definition inside its own initializer, as `infer_decl_item`'s is.
  $decl ppe  $call site_bind (cx, pe, nm, $call op (it, 0))
  $decl gp0  $set cx.gpend Pa.diags.nil
  $decl pt0  $set cx.ptop ($call is_form (init, "func"))
  $decl ret0 $if ($call is_form (init, "func"))
      ($call infer_rec_func (cx, ppe, nm, init, env.nil)) {
        $decl raw $call infer (cx, $if ($call is_form (init, "template"))
                                        ($call self_tmpl_env (cx, ppe, nm, init, $call op (it, 0)))
                                        ppe, init)
        $decl ret2   $if ($call lt (-1, id)) ($call close_rec (cx, raw, id, it)) raw
      }.ret2
  $decl rbk  $if ($call is_form (init, "func")) ($call recv_set (cx, rsv)) 0
  $decl pt1  $set cx.ptop false
  $decl gpk  $call gp_keep (cx, $call ct_id (cx, 3, init), $call Pa.diags.val (cx.gpend))
  $decl back $set cx.quiet q0
  $decl bmm  $set cx.memo ($if rcv ($call memo_back (cx, q0, mm0, lq0))
                 ($call eval_memo (cx.memo)))
  $decl bnt  $if rcv ($call notes_put (cx, nt0)) ()
  $decl ret  ret0
}.ret

// §4.10 says props are "typed together as one system", which is the one place
// the subset genuinely needs a fixpoint: a prop may name a *later* prop, so one
// left-to-right pass would leave that reference as a placeholder. Two passes
// resolve it — the first computes types with placeholders, the second retypes
// with the first pass's answers in scope. Each prop is still typed with its own
// name bound to its placeholder, so self-recursion still closes with μ (§5.5).
// One item's binding, apart from `prop_pass` so that the walk over a block's items is a tail
// call (§7.7): inside its block, every item of a file held a frame.
$decl prop_step $func ($decl cx proto_ctx, $decl pe0 env.node, $decl it Pa.proto_node,
    $decl acc env.node, $decl rn "") {
  $decl nm  $call name_of ($call op (it, 0))
  $decl ret $if ($call is_form (it, "prop"))
      ($call bind_prop ($call site_bind (cx, $call bind_dfr ($call bind_def (acc, nm,
          $call prop_ty (cx, $call bind_def (acc, nm, ($call lookup (pe0, nm)).ty), nm, it,
              rn)), nm, $call is_form ($call op (it, 1), "func"),
          $call ct_id (cx, 3, $call op (it, 1))), nm, $call op (it, 0)), nm))
      acc
}.ret
$decl prop_pass $func ($decl cx proto_ctx, $decl pe0 env.node, $decl items Pa.nodes.node,
    $decl acc env.node, $decl rn "") $match items (
  $case {$prop tag "cons"}
    $call prop_pass (cx, pe0, items.tail, $call prop_step (cx, pe0, items.head, acc, rn), rn),
  $case items acc
)

// By the time this runs the prop's type is already resolved, so it only records
// the entry — §4.10's value for identity, plus the type for projection.
$decl infer_prop_item $func ($decl cx proto_ctx, $decl s proto_bst, $decl pe env.node,
    $decl it Pa.proto_node) {
  $decl nm $call name_of ($call op (it, 0))
  $decl f  $call lookup (pe, nm)
  $decl cv $call const_of (cx, $call op (it, 1))
  $decl added $set s.prps ($call T.props.cons ($call T.prop_typed (nm, cv, f.ty),
      $call eval_prps (s.prps)))
  $decl bound $set s.env ($call bind_prop ($call site_bind (cx, $call bind_dfr ($call bind_def (
                 s.env, nm, f.ty), nm, $call is_form ($call op (it, 1), "func"),
                 $call ct_id (cx, 3, $call op (it, 1))), nm, $call op (it, 0)), nm))
  $decl noted $do ($call note_def (cx, $call op (it, 0), nm, f.ty))
                   ($call note_member (cx, nm, $call op (it, 0)))
  $decl psite $match cv ($case {$prop tag "copaque"} $call note_psite (cx, cv.id, $call op (it, 0)),
                         $case cv ())
}

// §4.11: reserves an ordered slot *at this position*. The type was decided by
// `prebind_fwds` before the block was walked, so this only claims the slot —
// which is what keeps the layout position at the `$fwd`, not at the `$decl`.
$decl infer_fwd_item $func ($decl cx proto_ctx, $decl s proto_bst, $decl all Pa.nodes.node,
    $decl it Pa.proto_node) {
  $decl bound $call prebind_one (cx, s, all, it)
  $decl nm    $call name_of ($call op (it, 0))
  $decl f     $call lookup (s.env, nm)
  $decl added $set s.flds ($call put_field (s.flds, nm, f.ty))
}


$decl find_completing $func ($decl items Pa.nodes.node, $decl nm "") $match items (
  $case {$prop tag "cons"}
    $if ($and $call is_form (items.head, "decl")
              $call eq_str ($call name_of ($call op (items.head, 0)), nm))
        items.head
        ($call find_completing (items.tail, nm)),
  $case items Pa.proto_node
)

// Bind every `$fwd` name before the block is walked.
//
// §5.5 says the slots "share one system of equations", which needs each name to
// stand for something callable while the others are typed. §3.4 supplies it: a
// parameter's default fixes its type and no default depends on a body, so the
// whole group's *signatures* are knowable up front. Each name is bound to
// `[params] -> R`, leaving only the results unknown — the same shape that makes
// self-recursion work in `infer_rec_func`.
$decl prebind_one $func ($decl cx proto_ctx, $decl s proto_bst,
                         $decl all Pa.nodes.node, $decl it Pa.proto_node) {
  $decl pe   $call eval_env (s.env)
  $decl nm   $call name_of ($call op (it, 0))
  $decl comp $call find_completing (all, nm)
  $decl id   $call fresh (cx)
  $decl init $if ($call is_form (comp, "decl")) ($call op (comp, 1)) comp
  $decl ty $if ($call is_form (init, "func"))
      ($call T.t_func (($call infer_params (cx, pe, $call group_items ($call op (init, 0)),
                                            T.tys.nil, pe)).tys,
                       $call T.t_var (id)))
      ($call T.t_var (id))
  // §3.4: what the completing `$decl` will say, for a short call before it (`bind_def`).
  $decl isd $if ($call is_form (init, "func")) true ($call names_def (pe, init))
  // The index's site is the completing `$decl`'s, as a read after it finds: one definition
  // for the uses on either side of it (find-references).
  $decl bound $set s.env ($call site_bind (cx, $call bind_glob ($call bind_if (s.env, nm, ty,
                 isd), nm, $call bval (cx.atfile)), nm,
                 $if ($call is_form (comp, "decl")) ($call op (comp, 0)) ($call op (it, 0))))
  $decl noted $set s.fwds ($call fwd_list.cons ($call fwd_ent (nm, id), $call eval_fwds (s.fwds)))
  $decl going $set cx.inprog ($if ($call is_form (init, "func"))
                  ($call hint_list.cons ($call hint_ent (nm, id), cx.inprog))
                  ($call hint_list.val (cx.inprog)))
  // §4.11: "A `$fwd` not completed by the end of its block is an error."
  $decl checked $if ($call is_form (comp, "decl")) T.t_unit
      ($call err (cx, $call concat ("$fwd '", $call concat (nm,
          "' is never completed by a $decl in this block")), it))
}

// The completing `$decl` for a `$fwd` name. The name is already bound to
// `[params] -> R` in `e`, so the body is typed without rebinding it, and `R` is
// closed over the result exactly as in `infer_rec_func`.
$decl infer_fwd_body $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node, $decl id 0)
  $if ($call not ($call is_form (n, "func")))
      ($call close_rec (cx, $call infer (cx, e, n), id, n)) {
        $decl ps       $call group_items ($call op (n, 0))
        $decl r        $call infer_params (cx, e, ps, T.tys.nil, e)
        $decl mr       $call mark_params (cx, ps, r.tys, r.env, 0, 0, n)
        $decl saved    $call tval (cx.tryset)
        $decl cleared  $set cx.tryset T.t_bot
        $decl din      $set cx.fdepth ($call add ($call ival (cx.fdepth), 1))
        // §5.3a's owner rule leaves this body's own projection to R2 (`owner_check`).
        $decl fb0      $call sval (cx.fbody)
        $decl fb1      $set cx.fbody ($call fn_key_of (cx, $call op (n, 1)))
        $decl body     $call fn_body (cx, mr.env, $call op (n, 1))
        $decl fb2      $set cx.fbody fb0
        $decl dout     $set cx.fdepth ($call sub ($call ival (cx.fdepth), 1))
        $decl tries    $call tval (cx.tryset)
        $decl restored $set cx.tryset saved
        $decl res0     $call join_m (cx, body, tries)
        $decl res      $if ($call T.same (res0, $call T.t_var (id))) T.t_bot ($call close_rec (cx,
            res0, id, n))
        // §5.3a, for a `$fwd`-completing `$decl` — see `func_close`.
        $decl ret  $call func_close (cx, e, n, ps, r.tys, res, mr, id)
      }.ret


$decl infer_item $func ($decl cx proto_ctx, $decl s proto_bst, $decl pe env.node,
                        $decl all Pa.nodes.node, $decl it Pa.proto_node)
  $if ($call is_form (it, "prop")) ($call infer_prop_item (cx, s, pe, it))
  ($if ($call is_form (it, "fwd")) ($call infer_fwd_item (cx, s, all, it))
  ($if ($call is_form (it, "decl")) ($call infer_decl_item (cx, s, it))
  // §4.15a: typed where it stands — it may name only what precedes it — and run when
  // the block is done; its value is discarded, as an effect's is.
  ($if ($call is_form (it, "defer")) ($do ($call infer (cx, s.env, $call op (it, 0))) ())
       // §3.3: other expressions run for effect and are discarded.
       ($do ($call infer (cx, s.env, it)) ()))))

// A file's top level indexes its environment as it goes (`ix_after`). After every block's
// items cost more than the lookups saved, and after a long block's saved nothing.
$decl infer_items $func ($decl cx proto_ctx, $decl s proto_bst, $decl pe env.node,
                         $decl all Pa.nodes.node, $decl items Pa.nodes.node) $match items (
  $case {$prop tag "cons"}
    $do ($call infer_item (cx, s, pe, all, items.head))
        ($do ($if ($call bval (cx.atfile))
                  ($do ($set s.env ($call ix_after ($call eval_env (s.env)))) ()) ())
             ($call infer_items (cx, s, pe, all, items.tail))),
  $case items ()
)

$decl recheck_one $func ($decl cx proto_ctx, $decl d proto_def, $decl rs T.vsubs.node) {
  $decl a $call subst_all (d.sub, rs)
  $decl b $call subst_all (d.sup, rs)
  $decl ret $if ($or $call has_free_var (a) $call has_free_var (b))
      // Still unresolved: it belongs to an enclosing knot, so hand it on.
      ($set cx.defer ($call def_list.cons ($call def_ent (d.line, d.col, d.msg, a, b),
                                           $call eval_defer (cx.defer))))
      ($if ($call T.sub (a, b)) T.t_unit
           ($do ($call T.explain (a, b))
                ($call err (cx, $call concat (d.msg, $call concat ($call T.show (a),
                     $call concat (", expected ", $call concat ($call T.show (b),
                         $call T.why_not (a, b))))), d))))
}.ret

$decl recheck_list $func ($decl cx proto_ctx, $decl ds def_list.node,
    $decl rs T.vsubs.node) $match ds (
  $case {$prop tag "cons"} $do ($call recheck_one (cx, ds.head, rs)) ($call recheck_list (cx,
      ds.tail, rs)),
  $case ds ()
)

// A block's answers bind only placeholders it made, so it rechecks only the checks parked
// while it was typed (`infer_block` starts `cx.defer` empty) and hands those still unresolved
// to the enclosing block, in their order, ahead of the ones that were already pending
// (`outer`). Rechecking those too re-parked each check once per block nested inside its
// knot: 590 checks 428,344 times in a self-emit (PERF.md, 2026-11-28).
$decl recheck_defers $func ($decl cx proto_ctx, $decl rs res_list.node,
    $decl outer def_list.node) {
  $decl ds      $call eval_defer (cx.defer)
  $decl cleared $set cx.defer def_list.nil
  $decl chk     $call recheck_list (cx, ds, $call compose_res (rs))
  // The re-parked checks are this recheck's own cells, newest first.
  $decl ret     $set cx.defer ($call def_list.rev_free ($call eval_defer (cx.defer), outer))
}.ret

// §3.3: a block's type is the ordered list of its `$decl` slots plus its props.
$decl replace_prop_ty $func ($decl xs T.props.node, $decl nm "", $decl t T.proto_ty,
    $decl acc T.props.node) $match xs (
  $case {$prop tag "cons"}
    $call replace_prop_ty ($call T.props.val (xs.tail), nm, t, $call T.props.cons (
        $if ($call eq_str (xs.head.name, nm)) ($call T.prop_typed (nm, xs.head.value, t)) xs.head,
        acc)),
  $case xs ($call T.props.reverse (acc, T.props.nil))
)

// An overload member's candidates, typed as members: a `$func` with the receiver bound and
// the defaults seeing the block (`recv_one`), anything else as written. A candidate is
// typed under a name no source can write, since the member's own name is the overload's.
// A default naming the receiver is refused: lowering types a candidate's defaults where
// the projection stands, with no block to see.
$decl recv_cands_ty $func ($decl cx proto_ctx, $decl e env.node, $decl cs Pa.nodes.node,
    $decl pe env.node, $decl rn "", $decl acc T.tys.node) $match cs (
  $case {$prop tag "cons"} {
    $decl c   cs.head
    $decl fn  $call is_form (c, "func")
    $decl bad $if fn ($call Pa.names_recv ($call op (c, 0), rn)) false
    $decl rep $if bad ($call err (cx, $call concat ("a parameter default of an $overload's candidate may not name the receiver '",
                  $call concat (rn, "' (§4.10)")), c)) T.t_bot
    $decl t   $if fn ($call infer_rec_func (cx, e, "$ov", c, pe)) ($call infer (cx, e, c))
    $decl ret $call recv_cands_ty (cx, e, $call Pa.nodes.val (cs.tail), pe, rn,
                  $call T.tys.cons (t, acc))
  }.ret,
  $case cs $call T.tys.reverse (acc, T.tys.nil)
)

// A member's type with the receiver bound: a `$func`'s, or an overload of its candidates'.
$decl recv_init_ty $func ($decl cx proto_ctx, $decl e env.node, $decl nm "",
    $decl n Pa.proto_node, $decl pe env.node, $decl rn "")
  $if ($call is_form (n, "overload")) {
    $decl cs  $call group_items ($call op (n, 0))
    $decl ts  $call recv_cands_ty (cx, e, cs, pe, rn, T.tys.nil)
    $decl lnt $call lint_cands (cx, cs, ts, T.tys.nil)
    $decl lna $call lint_arity (cx, cs, ts, T.tys.nil)
    $decl lns $call lint_shadow (cx, cs, ts, T.tys.nil)
    $decl ret $call T.t_over (ts)
  }.ret ($call infer_rec_func (cx, e, nm, n, pe))

// Marked as needing a mutable receiver: a member's function, or each of an overload's.
$decl rmut_tys $func ($decl ts T.tys.node, $decl acc T.tys.node) $match ts (
  $case {$prop tag "cons"}
    $call rmut_tys ($call T.tys.val (ts.tail), $call T.tys.cons ($call T.with_rmut (ts.head), acc)),
  $case ts $call T.tys.reverse (acc, T.tys.nil)
)
$decl rmut_all $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "over"} $call T.t_over ($call rmut_tys ($call T.tys.val (t.cands), T.tys.nil)),
  $case t $call T.with_rmut (t)
)

// §4.10: "a member that writes through its receiver needs a mutable one, which is part
// of the member's type." So a member is typed against a read-only receiver first. If that
// fails and the declaration is `$mut`, it is retyped against a mutable one and its type
// marked; otherwise the read-only typing stands, and so do its errors. The trial is loud
// with its diagnostics rolled back, because a quiet `err` records nothing to count.
//
// A parameter default is a type-only position (§5.7), where "the declaring name is the
// block's complete type, so a member takes another value of its own type as `$prop
// same_w $func ($decl other rect) …`" (§4.10). So the defaults see `rn` as the block and
// only the body sees it as the receiver.
$decl recv_one $func ($decl cx proto_ctx, $decl pe env.node, $decl it Pa.proto_node, $decl rn "",
    $decl bt T.proto_ty, $decl mutok P.boolean, $decl acc T.props.node) {
  $decl nm   $call name_of ($call op (it, 0))
  $decl init $call op (it, 1)
  $decl e0   $call Pa.diags.val (cx.errs)
  $decl k0   $call Pa.diags.val (cx.kept)
  $decl mm0  $call eval_memo (cx.memo)
  $decl lq0  $call eval_memo (cx.lmemo)
  $decl nt0  $call notes_of (cx)
  $decl dpe  $call bind (pe, rn, bt)
  $decl rpe  $call bind (pe, rn, $call T.t_ref ("const", bt))
  $decl ty0  $call recv_init_ty (cx, rpe, nm, init, dpe, rn)
  $decl bad  $call lt ($call Pa.diags.length (e0, 0), $call Pa.diags.length (cx.errs, 0))
  $decl ty   $if ($and bad mutok) {
    $decl back $do ($call errs_back (cx, e0, k0)) ($do ($call notes_put (cx, nt0))
                   ($set cx.memo ($call memo_back (cx, $call bval (cx.quiet), mm0, lq0))))
    $decl mpe  $call bind (pe, rn, $call T.t_ref ("mut", bt))
    $decl tm   $call recv_init_ty (cx, mpe, nm, init, dpe, rn)
    $decl ret2 $call rmut_all (tm)
  }.ret2 ty0
  $decl ret  $call replace_prop_ty (acc, nm, ty, T.props.nil)
}.ret

// §4.10's third pass: each member naming the receiver, typed with the receiver bound.
$decl recv_props $func ($decl cx proto_ctx, $decl pe env.node, $decl items Pa.nodes.node,
    $decl rn "", $decl bt T.proto_ty, $decl mutok P.boolean, $decl acc T.props.node) $match items (
  $case {$prop tag "cons"} {
    $decl it  items.head
    // Only a `$prop` has a second operand, and §7.1 makes a `$decl` strict, so each read
    // of one stays inside the test that it exists.
    $decl ok  $if ($and $call is_form (it, "prop") $call is_member_init ($call op (it, 1)))
                  ($call Pa.names_recv ($call op (it, 1), rn)) false
    $decl a2  $if ok ($call recv_one (cx, pe, it, rn, bt, mutok, acc)) acc
    $decl ret $call recv_props (cx, pe, $call Pa.nodes.val (items.tail), rn, bt, mutok, a2)
  }.ret,
  $case items acc
)

// §4.11 in a block, for lowering (`lower_fwd_item`): the type each `$fwd`'s name ends up
// with, solved, keyed like an overload choice — lowering needs it at the `$fwd`, before
// the body that decides it. Newest first, so a block typed again answers with its last.
// A file's top level lowers from `check_file`'s type instead, so it records nothing.
$decl fwd_key $func ($decl cx proto_ctx, $decl n Pa.proto_node) {
  $decl sp  $call P.span_of (n)
  $decl ret $call concat ("f:", $call concat ($call sval (cx.sctx), $call concat ("|",
                $call concat ($call file_name (cx), $call concat (":",
                $call concat ($call int_to_str (sp.line), $call concat (":",
                $call concat ($call int_to_str (sp.col), "="))))))))
}.ret
$decl note_fwds $func ($decl cx proto_ctx, $decl items Pa.nodes.node, $decl flds T.fields.node,
                       $decl acc strs.node) $match items (
  $case {$prop tag "cons"}
    $call note_fwds (cx, $call Pa.nodes.val (items.tail), flds,
        $if ($call is_form (items.head, "fwd"))
            ($call strs.cons ($call concat ($call fwd_key (cx, items.head),
                 $call Y.show_ty ($call T.tval (($call T.find_field (flds,
                     $call name_of ($call op (items.head, 0)))).ty))), acc))
            acc),
  $case items acc
)

$decl props_at_least $func ($decl xs Pa.nodes.node, $decl k 0)
  $if ($call lt (k, 1)) true ($match xs (
      $case {$prop tag "cons"}
        $call props_at_least ($call Pa.nodes.val (xs.tail),
            $if ($call is_form (xs.head, "prop")) ($call sub (k, 1)) k),
      $case xs false))
$decl infer_block $func ($decl cx proto_ctx, $decl e0 env.node, $decl items Pa.nodes.node,
                         $decl x P.proto_span) {
  // §5.3a's fixed point (see the end): what a second typing of a file starts from.
  $decl h0     $call hint_list.length (cx.hints, 0)
  $decl es0    $call Pa.diags.val (cx.errs)
  $decl us0    $call strs.val (cx.uses)
  $decl kp0    $call Pa.diags.val (cx.kept)
  $decl mf0    $call eval_memo (cx.memo)
  $decl lm0    $call eval_memo (cx.lmemo)
  $decl ds0    $call eval_defer (cx.defer)
  $decl dsn    $set cx.defer def_list.nil
  $decl pc0    $call pesc_list.val (cx.pesc)
  $decl uniq   $call check_unique (cx, items, ix_nil, "bound in this block")
  $decl fwdr   $call check_fwd_reads (cx, items)
  $decl oaf    $call bval (cx.atfile)
  $decl saf    $set cx.atfile ($and $call eq_int (x.line, 0) $call eq_int (x.col, 0))
  // A block of many props — a template's body — binds each with its marks before any item,
  // and every prop body reads past them, so they are indexed (`ix_after`) as a file is.
  $decl pe0    $if ($call props_at_least (items, 10))
                   ($call ix_after ($call prebind_props (cx, items, e0)))
                   ($call prebind_props (cx, items, e0))
  // §4.10: the block a `$decl` is declaring claims its receiver, and only that block —
  // a block nested inside it has a span of its own.
  $decl mine   $and $call P.not ($call eq_str ($call sval (cx.rname), ""))
                   $and $call eq_int ($call ival (cx.rline), x.line)
                    $call eq_int ($call ival (cx.rcol), x.col)
  $decl rn     $if mine ($call sval (cx.rname)) ""
  $decl rq     $call sval (cx.rqual)
  // Design point 7: this block's `$traitsof rn` is a placeholder until the block is done.
  $decl so_n   $call sval (cx.stname)
  $decl so_i   $call ival (cx.stid)
  $decl so_u   $call bval (cx.stuse)
  $decl so_b   $call T.tval (cx.stblk)
  $decl sid    $if ($call eq_str (rn, "")) so_i ($call fresh (cx))
  $decl sn1    $set cx.stname ($if ($call eq_str (rn, "")) so_n rn)
  $decl si1    $set cx.stid sid
  $decl su1    $set cx.stuse ($if ($call eq_str (rn, "")) so_u false)
  $decl sb1    $set cx.stblk ($if ($call eq_str (rn, "")) so_b T.t_bot)
  // Read now: typing the items may reach another `$impl`, which sets these afresh.
  $decl isimp  $and $call eq_int ($call ival (cx.rbline), x.line)
                   $call eq_int ($call ival (cx.rbcol), x.col)
  $decl rbase  $call T.tval (cx.rbase)
  $decl isov   $call bval (cx.rbov)
  // Projected and nothing else asks for the whole type: no receiver, no `$impl`, and no
  // `$fwd`, whose completion and `note_fwds` read every field.
  $decl pjm    $and $call eq_int ($call ival (cx.pjline), x.line)
                   $call eq_int ($call ival (cx.pjcol), x.col)
  $decl pjc    $set cx.pjline -1
  $decl keep   $if ($and pjm $and $call eq_str (rn, "") $and $call not (isimp)
                        $call not ($call has_fwd (items)))
                   ($call sval (cx.pjfld)) ""
  // Restored, not cleared: this block may itself sit inside a quiet pass — a member's
  // provisional typing (`prop_pass`), whose body is a `{ … }.ret` — and clearing the flag
  // made the rest of that pass report the placeholder errors it exists to swallow.
  //
  // And the quiet pass leaves no specialisation behind: §4.9's memo would hand the loud
  // pass an answer whose errors were swallowed — a body typed at a placeholder, or a
  // depth-limit chain — and the loud pass would never type it to report them. So the
  // outermost quiet pass puts the memo back as it found it; inside one, repeats still hit.
  //
  // Nor what it noted of places (§5.3a): typed against placeholders, a call to a later
  // sibling is ⊥, which `check_one` takes for a value coerced to a trait object over its
  // own slot, and the loud pass, which retypes every prop, has nothing to overwrite that
  // with — so a prop written above the one it calls was refused (`prop_places.mpl`).
  $decl q0     $call bval (cx.quiet)
  $decl mm0    $call eval_memo (cx.memo)
  $decl lq0    $call eval_memo (cx.lmemo)
  $decl nt0    $call notes_of (cx)
  $decl hushed $set cx.quiet true
  $decl peA    $call prop_pass (cx, pe0, items, pe0, rn)
  $decl heard  $set cx.quiet q0
  $decl unpl   $call notes_put (cx, nt0)
  // What loading a module specialised stays: that was typed aloud (`load_module`).
  $decl unmemo $set cx.memo ($call memo_back (cx, q0, mm0, lq0))
  $decl pe     $call prop_pass (cx, pe0, items, peA, rn)
  $decl s      $call bst (pe, keep)
  $decl walked $call infer_items (cx, s, pe, items, items)
  // §5.5: the group is solved as one system, then its answers are substituted
  // everywhere — a sibling typed before the group closed still mentions the
  // placeholders.
  $decl eqns   $call eval_res (s.res)
  $decl solved $call solve (cx, eqns, $call res_list.length (eqns, 0), x)
  $decl vsol   $call compose_res (solved)
  $decl flds   $call apply_res_fields ($call T.fields.val (s.flds), vsol,
                                       $call T.rec_subs (vsol, T.vsubs.nil), T.fields.nil,
                                       $call eval_fwds (s.fwds))
  $decl late $call recheck_defers (cx, solved, ds0)
  $decl fwt  $set cx.ualloc ($if ($if ($call bval (cx.atfile)) false ($call has_fwd (items)))
                 ($call note_fwds (cx, items, flds, $call strs.val (cx.ualloc)))
                 ($call strs.val (cx.ualloc)))
  // The members that name the receiver, typed for real: the block's type exists now,
  // and the receiver is a reference to it at the declaration's qualifier (§4.10). A
  // prop's `ty` is outside the block's identity (§5.1), so replacing it moves nothing.
  $decl bt0  $if isimp
                 ($if isov ($call T.override_ty (rbase, $call T.props.val (s.prps)))
                      ($call T.impl_ty (rbase, $call T.props.val (s.prps))))
                 ($call T.t_block (flds, s.prps))
  $decl sb2  $set cx.stblk ($if ($call eq_str (rn, "")) ($call T.tval (cx.stblk)) bt0)
  $decl prps $if ($call eq_str (rn, "")) ($call T.props.val (s.prps))
                 ($call recv_props (cx, pe, items, rn, bt0, $call eq_str (rq, "mut"),
                     $call T.props.val (s.prps)))
  $decl t1u  $if ($and $call eq_str (rn, "") $call not (isimp)) bt0 ($call T.t_block (flds, prps))
  // The placeholder closed: the trait of the finished block, with `stid` as the bound
  // variable of a μ around it, substituted back into the block's props (§5.5).
  $decl used $if ($call eq_str (rn, "")) false ($call bval (cx.stuse))
  $decl t1   $if used ($call close_self (t1u, sid)) t1u
  $decl sn2  $set cx.stname so_n
  $decl si2  $set cx.stid so_i
  $decl su2  $set cx.stuse ($if ($call eq_str (rn, "")) ($call bval (cx.stuse)) so_u)
  $decl sb3  $set cx.stblk so_b
  $decl raf  $set cx.atfile oaf
  // The block's state given back (RECLAIM.md): nothing typed from it keeps a cell — each is
  // read into a parameter — and the field list was copied in order by `apply_res_fields`.
  // `fwds` and `res` are scratch lists, released with the arena; their cells are the root's.
  $decl frl  $call T.fields.free ($call T.fields.val (s.flds))
  $decl fr1  $call raw_free ($call box_ptr (s.env))
  $decl fr2  $call raw_free ($call box_ptr (s.flds))
  $decl fr3  $call raw_free ($call box_ptr (s.prps))
  $decl fr4  $call raw_free ($call box_ptr (s.fwds))
  $decl fr5  $call raw_free ($call box_ptr (s.res))
  $decl fr6  $call raw_free ($call box_ptr (s.nres))
  // §5.3a, for mutual recursion: a parameter found to escape only after its function had
  // closed — a `$fwd` member passing its own to a later one, or a body nested in a
  // recursive one — leaves a hint, and everything typed after that function saw its
  // smaller set. So a file with a new hint is typed again, its diagnostics and deferred
  // checks rolled back, until none appears; hints only grow, so this ends, and a file that
  // finds none is typed once. At file level and not per block, because the retry has to
  // reach whatever the hinted function is nested in, and because a wrapper around this
  // function made lowering the compiler blow up (it is the centre of inference's largest
  // recursion; CLAUDE.md records the same symptom from an earlier attempt).
  $decl ret  $if ($and $call eq_int (x.line, 0)
                       $call lt (h0, $call hint_list.length (cx.hints, 0))) {
    // What this file's first typing loaded is not loaded again, so what it reported stays.
    $decl a    $set cx.errs ($call diags_cat ($call diags_since ($call Pa.diags.val (cx.kept), kp0),
                   es0))
    $decl b    $set cx.defer ds0
    $decl c    $set cx.pesc pc0
    $decl d    $set cx.uses us0
    // §4.9's memo keeps what loading modules specialised and drops what this file's typing
    // did: those were typed before the hint, so their errors and types may be stale, and
    // rolling the errors back while keeping the entry hid a template's type error — beside
    // `std/mem`, it compiled, exit 0.
    $decl m    $set cx.memo ($call memo_since ($call eval_memo (cx.lmemo), lm0, mf0))
    $decl ret2 $call infer_block (cx, e0, items, x)
  }.ret2 t1
}.ret

// A block of literal props and nothing else — a pattern's `{$prop tag "cons"}`, nearly
// always — has its type from its syntax: each prop's value (`const_of`) and base type (§3.1).
// Typed as `infer_block` would, with what that leaves behind (the name in `ctset`, a
// placeholder number per prop), but without its environment, passes and system, which were
// garbage held to the end of the run (RECLAIM.md). Not for the index, which notes sites.
$decl lit_ty $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "int"}  T.t_int,
  $case {$prop tag "str"}  T.t_str,
  $case {$prop tag "bool"} $if n.value T.t_true T.t_false,
  $case n T.t_unit
)
$decl name_after $func ($decl xs Pa.nodes.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call name_of ($call op (xs.head, 0)), nm)) true
        ($call name_after ($call Pa.nodes.val (xs.tail), nm)),
  $case xs false
)
$decl lit_items $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_form (xs.head, "prop")
         $and $call lit_node ($call op (xs.head, 1))
              $call not ($call name_after ($call Pa.nodes.val (xs.tail),
                  $call name_of ($call op (xs.head, 0)))))
        ($call lit_items ($call Pa.nodes.val (xs.tail))) false,
  $case xs true
)
// Not a block a `$decl` or an `$impl` claims (`infer_block`'s `mine`, `isimp`).
$decl lit_block $func ($decl cx proto_ctx, $decl items Pa.nodes.node, $decl x P.proto_span)
  $and $call not ($call bval (cx.index))
  $and $call not ($call Pa.nodes.is_nil (items))
  $and $call not ($and $call eq_int ($call ival (cx.rline), x.line)
                       $call eq_int ($call ival (cx.rcol), x.col))
  $and $call not ($and $call eq_int ($call ival (cx.rbline), x.line)
                       $call eq_int ($call ival (cx.rbcol), x.col))
       $call lit_items (items)
// What typing a literal prop leaves: its name in `ctset`, and one placeholder number.
$decl lit_note $func ($decl cx proto_ctx, $decl nm "") {
  $decl ct  $if ($call ct_has (cx, nm)) ()
                ($do ($set cx.ctnames ($call strs.cons (nm, cx.ctnames)))
                     ($do ($set cx.ctset ($call set_put ($call ix_val (cx.ctset), nm, 1))) ()))
  $decl v   $call fresh (cx)
}.v
$decl lit_prop $func ($decl cx proto_ctx, $decl it Pa.proto_node, $decl acc T.props.node) {
  $decl nm  $call name_of ($call op (it, 0))
  $decl v   $call lit_note (cx, nm)
  $decl ret $call T.props.cons ($call T.prop_typed (nm, $call const_of (cx, $call op (it, 1)),
                $call lit_ty ($call op (it, 1))), acc)
}.ret
$decl lit_props $func ($decl cx proto_ctx, $decl xs Pa.nodes.node, $decl acc T.props.node)
    $match xs (
  $case {$prop tag "cons"}
    $call lit_props (cx, $call Pa.nodes.val (xs.tail), $call lit_prop (cx, xs.head, acc)),
  $case xs acc
)
// A pattern's `{$prop tag "cons"}` is one type per tag text, so it is built once and kept
// (`tagc`), keyed by the text: a trie of its own generation, written in place and never
// released, since nothing about the type depends on the typing (`const_of` of a literal reads
// no context). Only that shape — one prop, named `tag`, a non-empty string — which is nearly
// every pattern. `lit_note` still runs, so `ctset` and placeholder numbers are as before.
$decl str_text $func ($decl n Pa.proto_node) $match n ($case {$prop tag "str"} n.text, $case n "")
$decl tag_text $func ($decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call Pa.nodes.is_nil ($call Pa.nodes.val (xs.tail))
              $call eq_str ($call name_of ($call op (xs.head, 0)), "tag"))
        ($call str_text ($call op (xs.head, 1))) "",
  $case xs ""
)
$decl tagc   $mut $alloc ixtrie
$decl tagc_g $call set_gen (ix_nil)
$decl lit_type $func ($decl cx proto_ctx, $decl xs Pa.nodes.node) {
  $decl k   $call tag_text (xs)
  $decl hit $if ($call eq_str (k, "")) proto_ixent ($call ix_find ($call ix_val (tagc), k))
  $decl ret $if ($call lt (-1, hit.pos)) ($do ($call lit_note (cx, "tag")) hit.ty) {
    $decl t    $call T.t_block (T.fields.nil, $call lit_props (cx, xs, T.props.nil))
    $decl w    $if ($call eq_str (k, "")) ()
                   ($do ($set tagc ($call ix_put ($call ix_val (tagc), k, 1, t, tagc_g))) ())
  }.t
}.ret

// §4.16: `$extern "symbol" sig` binds a C function and "evaluates to a callable
// value". `sig` is a type-only position (§5.7) whose type — an example `$func` —
// *is* the C signature, so the form's type is simply that, and §4.16's ABI
// mapping is a function of the type alone. The symbol is a string literal, which
// the parser has already required, and nothing here looks at it: the backend
// reads it off the AST.
//
// Rule 1 makes an extern call **unsafe by declaration** and says "the compiler
// treats every extern call as opaque", so there is nothing further to check on
// this side — the signature is taken on trust, exactly as a `$decl`'s parameter
// default is.
$decl infer_extern $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl t $call T.tval ($call type_only (cx, e, $call op (n, 1)))
  // §4.7's catch-all idiom needs a *name* to narrow, so the unrolling is bound
  // first — and it has to be unrolled at all because §5.5's `μ` would read as
  // opaque otherwise.
  $decl u $call T.unroll (t)
  $decl ret $match u (
      $case {$prop tag "func"} t,
      $case u ($call err (cx, $call concat (
          "$extern's signature must be an example $func (§4.16), found ",
          $call T.show (t)), n))
    )
}.ret

// ------------------------------------------------------------------ dispatch

// DEFER.md step 4: `$free r` releases allocated storage through the allocator in scope —
// `free (addr, size)`, the root's `raw_free (addr)` — which runs any deferrals registered
// for it first. Frame storage is released with its frame, and a `&const` view cannot end
// what it only reads. `r` must be a name this function bound from storage whose allocator
// is known (`prov_of`), and `allocator` here that one — lowering's rule (`lower_free`),
// which used to be the only one to say so. `unit`.
$decl infer_free $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl t   $call T.tval ($call infer (cx, e, $call op (n, 0)))
  $decl ok  $match t (
      $case {$prop tag "ref"}
        $if ($call T.is_alloc (t.kind)) ($call not ($call eq_str (t.qual, "const"))) false,
      $case t false
    )
  $decl e1  $if ok ()
      ($do ($call err (cx, $call concat ("$free needs allocated storage it may end, found ",
           $call concat ($call T.show (t), ": frame storage is released with its frame, and a $const view only reads (DEFER.md)")), n)) ())
  $decl f   $call lookup (e, "allocator")
  $decl root $if f.ok ($call T.same (f.ty, T.ffi_alloc)) true
  $decl x   $call op (n, 0)
  $decl pv  $match x (
      $case {$prop tag "name"} ($call prov_named (e, x.text, $call ival (cx.fdepth))),
      $case x -2
    )
  $decl rt  $if ($call not (ok)) false
      ($if ($call eq_int (pv, -2))
           ($do ($call err (cx, "$free needs a name this function bound from an $alloc: where else it came from, its allocator is not known here (DEFER.md)", n)) false)
      ($if ($call eq_int (pv, $call alloc_at (e))) true
           ($do ($call err (cx, "this storage came from another allocator than the one in scope here: $free it where the allocator that made it is (DEFER.md)", n)) false)))
  $decl rec $if rt ($call note_freed (cx, x, root)) ()
  $decl e2  $if root () {
    $decl sp   $call P.span_of (n)
    $decl m    $call Pa.n_projn ($call Pa.n_name ("allocator", sp.line, sp.col), "free",
                   sp.line, sp.col)
    $decl mt   $call deref_ty ($call infer (cx, e, m))
    $decl two  $call two_params (mt)
    $decl ret3 $if two ()
        ($do ($call err (cx, $call concat ("the allocator in scope cannot serve $free: its free is ",
             $call concat ($call T.show (mt), ", which must take an address and a size (DEFER.md)")), n)) ())
  }.ret3
  $decl ret T.t_unit
}.ret

// A call that constructs (§5.3a), as `infer_call` recorded it.
$decl alloc_ctor $func ($decl cx proto_ctx, $decl x Pa.proto_node)
  $if ($call is_form (x, "call"))
      ($call has_site (cx, $call strs.val (cx.ctorcalls), x)) false

// SPEC §5.3a, composition: `$alloc` of a constructing call allocates the block with the
// storage its own call makes, so a frame place in the block is refused only when one could
// have come in — an argument holding one (`placed`), or a callee that captured one.
$decl any_placed $func ($decl cx proto_ctx, $decl xs Pa.nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call placed_at (cx, xs.head)) true ($call any_placed (cx, $call Pa.nodes.val (xs.tail))),
  $case xs false
)
// A name, or a member projected off one (`S.text`): a callee typed again for its type alone.
$decl name_path $func ($decl c Pa.proto_node) $match c (
  $case {$prop tag "name"} true,
  $case {$prop tag "proj_name"} $call name_path ($call node_val (c.target)),
  $case c false
)
$decl alloc_lent $func ($decl cx proto_ctx, $decl e env.node, $decl x Pa.proto_node,
                        $decl v T.proto_ty, $decl n Pa.proto_node) {
  $decl c   $call op (x, 0)
  $decl ct  $if ($call name_path (c)) ($call T.unroll ($call infer (cx, e, c))) T.t_bot
  $decl cf  $match ct ($case {$prop tag "func"} ct.frame, $case ct true)
  $decl ret $if ($or cf $call any_placed (cx, $call group_items ($call op (x, 1))))
                ($call escapes (cx, v, "this value", n)) v
}.ret

// §8: `$array ()` has no first item to type the elements with (BUILD.md's B2).
$decl infer_array $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl xs  $call Pa.array_items ($call op (n, 0))
  $decl ret $match xs (
      $case {$prop tag "cons"} $call infer (cx, e, $call Pa.array_expand (n)),
      $case xs ($call err (cx, "$array () has no first item to type its elements with; an empty array is $call array (0, example) (§8)", n))
    )
}.ret

$decl infer_form $func ($decl cx proto_ctx, $decl e env.node, $decl n proto_form) {
  $decl k n.keyword
  $decl ret
    $if ($call eq_str (k, "decl"))  ($call infer (cx, e, $call op (n, 1)))
    ($if ($call eq_str (k, "new"))
         ($do ($call storage_defer (cx, e, n)) ($call infer_new (cx, e, n)))
    ($if ($call eq_str (k, "free"))  ($call infer_free (cx, e, n))
    // §4.2a: the same shape as `$new`, and the other storage kind (§3.5).
    // Where it comes from is the `allocator` in lexical scope (§7.6), which
    // is a runtime matter; the type records only that it outlives scopes.
    ($if ($call eq_str (k, "alloc")) {
      $decl sd $call storage_defer (cx, e, n)
      $decl ac $call alloc_conforms (cx, e, n)
      $decl r0 $call infer (cx, e, $call op (n, 0))
      $decl v  $call deref_ty (r0)
      // §5.3a again: allocated storage is exactly "storage that is not
      // itself frame-bound", so putting a frame reference in one escapes.
      $decl act  $call alloc_ctor (cx, $call op (n, 0))
      $decl esc  $if ($and act $call T.frame_bound (v, 0))
                     ($call alloc_lent (cx, e, $call op (n, 0), v, n))
                     ($call escapes (cx, v, "this value", n))
      // §5.3a: of a constructing call, the block it constructs is what is allocated, so the
      // answer is the call's own with its frame reference made allocated — `<&^T, none>` for
      // one that can fail, where storing what it reads through to would be `&^<T, none>`.
      $decl ret2 $if ($call alloc_ctor (cx, $call op (n, 0))) ($call T.to_alloc (r0))
                     ($call T.t_ref_k ("", v, T.k_alloc))
    }.ret2
    ($if ($or $call eq_str (k, "mut") $call eq_str (k, "const"))
                                     ($call infer_mut (cx, e, n, k))
    ($if ($call eq_str (k, "set"))   ($call infer_set (cx, e, n))
    ($if ($call eq_str (k, "func"))  ($call infer_func (cx, e, n))
    ($if ($call eq_str (k, "call"))  ($call infer_call (cx, e, n))
    ($if ($call eq_str (k, "if"))
         ($call infer_if (cx, e, n))
    ($if ($call eq_str (k, "do"))    ($do ($call infer (cx, e, $call op (n, 0)))
                                          ($call infer (cx, e, $call op (n, 1))))
    ($if ($call eq_str (k, "union")) ($call infer_union (cx, e, n))
    ($if ($call eq_str (k, "match"))
         ($call infer_match (cx, e, n))
    ($if ($call eq_str (k, "try"))   ($call infer_try (cx, e, n))
    ($if ($call eq_str (k, "template"))   ($call infer_template (cx, e, n))
    ($if ($call eq_str (k, "specialize")) ($call infer_specialize (cx, e, n))
    ($if ($call eq_str (k, "import"))     ($call infer_import (cx, n))
    ($if ($call eq_str (k, "extern"))     ($call infer_extern (cx, e, n))
    ($if ($call eq_str (k, "traitsof"))   ($call infer_traitsof (cx, e, n))
    ($if ($call eq_str (k, "impl"))       ($call infer_impl (cx, e, n))
    ($if ($call eq_str (k, "override"))   ($call infer_override (cx, e, n))
    ($if ($call eq_str (k, "overload"))   ($call infer_overload (cx, e, n))
    ($if ($call eq_str (k, "defer"))
         ($call err (cx, "$defer is a block item: it belongs directly in a block's items (§4.15a)", n))
    // §2.2: there is no value of the whole set, only its members.
    ($if ($call eq_str (k, "primitives"))
         ($call err (cx, "$primitives is only the target of a projection, as in $primitives.concat (§8)", n))
    // §8's `$array (e, …)`: what `Pa.array_expand` makes of it, which lowering lowers.
    ($if ($call eq_str (k, "array")) ($call infer_array (cx, e, n))
         ($call err (cx, $call concat ("typing $", $call concat (k, " is not implemented yet")), n)))
    ))))))))))))))))))))))
}.ret

$decl infer $func ($decl cx proto_ctx, $decl e env.node, $decl n Pa.proto_node) $match n (
  // §3.1: "Literals have their base type." There are no singleton literal types.
  $case {$prop tag "int"}   T.t_int,
  $case {$prop tag "float"} T.t_float,
  $case {$prop tag "str"}   T.t_str,
  // §3.2 is the exception: `true` and `false` are distinct nullary *tag* types,
  // so a boolean literal's type is narrower than Bool.
  $case {$prop tag "bool"}  $if n.value T.t_true T.t_false,
  $case {$prop tag "unit"}  T.t_unit,
  $case {$prop tag "name"} {
    $decl f $call lookup (e, n.text)
    $decl ret $if f.ok f.ty
        ($call err (cx, $call concat ("unknown name '", $call concat ($call Pa.ov_plain (n.text),
            "'")), n))
    $decl gr  $if f.ok ($call gen_read (cx, e, n, n.text)) ()
    $decl ix  $if ($call bval (cx.index))
                  ($do ($call note_use (cx, e, n, n.text, ret))
                       ($if ($and $call eq_str (n.text, $call sval (cx.csent)) $call comp_on (cx))
                            ($call comp_env (cx, e)) ())) ()
  }.ret,
  $case {$prop tag "group"} $call T.t_group ($call infer_tys (cx, e, n.items, T.tys.nil)),
  $case {$prop tag "block"} $if ($call lit_block (cx, n.items, n)) ($call lit_type (cx, n.items))
      ($call infer_block (cx, e, n.items, n)),
  $case {$prop tag "proj_name"}  $call infer_proj_name (cx, e, n),
  $case {$prop tag "proj_index"} $call infer_proj_index (cx, e, n),
  $case {$prop tag "form"}  $call infer_form (cx, e, n),
  // A parse error already reported; ⊥ keeps it from cascading.
  $case n T.t_bot
)

// ------------------------------------------------------------- the index's templates
//
// SPEC §10.7 types a `$template`'s body only where it is specialised, so the language
// server's index (lsp/README.md) recorded nothing in a template the file does not
// specialise — every one a library writes — and rename refused each name written there.
// So after the file, each template it writes has its body typed once more: each generic a
// marker block naming it, `{generic = "T"}`, which `T.pretty` renders as `T` — a placeholder
// told inference nothing more, and rendered `?` — or its bound's type where it has one
// (typed with the generics as markers, for an F-bound). Only the names it records are kept;
// its diagnostics are the markers' and are dropped. After the file, so a body specialised
// there is recorded first, at its argument types, which a hover reads. A template written
// inside one is typed in turn, and each body once, by its span: a template inside a
// specialised body is a record per specialisation.
$decl dry_vars $func ($decl cx proto_ctx, $decl gs strs.node, $decl acc T.tys.node) $match gs (
  $case {$prop tag "cons"}
    $call dry_vars (cx, gs.tail, $call T.tys.cons ($call T.tag_block ("generic", gs.head), acc)),
  $case gs ($call T.tys.reverse (acc, T.tys.nil))
)
$decl dry_bounds $func ($decl cx proto_ctx, $decl e env.node, $decl bs Pa.nodes.node,
                        $decl vs T.tys.node, $decl acc T.tys.node) $match bs (
  $case {$prop tag "cons"} $match vs (
    $case {$prop tag "cons"} {
      $decl b   bs.head
      $decl t   $if ($call is_unit_node (b)) vs.head ($call deref_ty ($call infer (cx, e, b)))
      $decl ret $call dry_bounds (cx, e, $call Pa.nodes.val (bs.tail), vs.tail,
                    $call T.tys.cons (t, acc))
    }.ret,
    $case vs ($call T.tys.reverse (acc, T.tys.nil))),
  $case bs ($call T.tys.reverse (acc, vs))
)
$decl dry_one $func ($decl cx proto_ctx, $decl r proto_tmpl) {
  $decl e0   $call Pa.diags.val (cx.errs)
  $decl vs   $call dry_vars (cx, r.generics, T.tys.nil)
  $decl ats  $call dry_bounds (cx, $call bind_gens (cx, r, vs), r.bounds, vs,
                 T.tys.nil)
  $decl bo   $call sval (cx.bfile)
  $decl b1   $set cx.bfile r.bfile
  $decl ty   $call infer (cx, $call bind_gens (cx, r, ats), r.body)
  $decl b2   $set cx.bfile bo
  $decl back $set cx.errs e0
  $decl ret  ()
}.ret
$decl dry_key $func ($decl r proto_tmpl) {
  $decl sp  $call P.span_of (r.body)
  $decl ret $call concat ($call int_to_str (sp.line), $call concat ("\t", $call int_to_str (sp.col)))
}.ret
$decl dry_scan $func ($decl cx proto_ctx, $decl xs tmpl_list.node, $decl seen Pa.pstrs.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl r   xs.head
    $decl k   $call dry_key (r)
    $decl ret $if ($and $call eq_str (r.file, $call sval (cx.ientry))
                        $call not ($call Pa.mem_pstr (seen, k)))
                  ($do ($call dry_one (cx, r))
                       ($call dry_scan (cx, $call eval_tmpls (cx.tmpls), $call Pa.pstrs.cons (k,
                           seen))))
                  ($call dry_scan (cx, xs.tail, seen))
  }.ret,
  $case xs ()
)
$decl dry_tmpls $func ($decl cx proto_ctx)
  $call dry_scan (cx, $call eval_tmpls (cx.tmpls), Pa.pstrs.nil)

// ---------------------------------------------------------------------- entry

$decl result $func ($decl t T.proto_ty, $decl ds Pa.diags.node, $decl ua strs.node,
                    $decl ms Pa.srcs.node)
  { $decl ty t  $decl errs ds  $decl ualloc ua  $decl srcs $alloc ms }

// The parser leaves `file` empty; this fills it in once the reader is known.
$decl stamp_file $func ($decl xs Pa.diags.node, $decl path "", $decl acc Pa.diags.node) $match xs (
  $case {$prop tag "cons"}
    $call stamp_file (xs.tail, path, $call Pa.diags.cons (
        $call Pa.diag (xs.head.msg, xs.head.line, xs.head.col, path), acc)),
  $case xs ($call Pa.diags.reverse (acc, Pa.diags.nil))
)

// §3.3: "A source file is a block."
// With §9's interface cache in `dir` when it is not "" (`check_cached`'s): a module whose
// interface is stored there for its source and imports is read, not typed.
// Each module this typing loaded and its type, by resolved path (`name` the path, `ty` the
// type), for lowering: a member's type there is what lowering's first pass is lowered
// against (`L.seed_ty`), so a recursive member need not be lowered twice. Root lists, read
// out of `cx.mods` before the typing's arena goes.
$decl mod_types $mut $alloc T.fields.node
$decl mods_done $func ($decl xs mod_list.node, $decl acc T.fields.node) $match xs (
  $case {$prop tag "cons"}
    $call mods_done (xs.tail, $if ($call eq_str (xs.head.state, "done"))
        ($call T.fields.cons ($call T.field (xs.head.key, $call T.tval (xs.head.ty)), acc)) acc),
  $case xs acc
)
$decl infer_file_c $func ($decl items Pa.nodes.node, $decl e0 env.node, $decl base "",
    $decl path "", $decl roots strs.node, $decl dir "") {
  $decl ix0    $call ival (ixnext)
  $decl sm0    $call P.scratch.mark ()
  $decl cx     $call ctx ()
  $decl rooted $set cx.base base
  $decl libs   $set cx.roots roots
  $decl named  $set cx.file path
  $decl cached $set cx.cdir dir
  $decl t      $call infer_block (cx, e0, items, P.proto_span)
  $decl ret    $call result (t, $call Pa.diags.reverse (cx.errs, Pa.diags.nil),
                   $call strs.val (cx.ualloc), $call Pa.srcs.val (cx.msrcs))
  $decl mt     $set mod_types ($call mods_done ($call eval_mods (cx.mods), T.fields.nil))
  $decl fr     $call ix_release (ix0)
  $decl sr     $call P.scratch.release (sm0)
}.ret

$decl infer_file $func ($decl items Pa.nodes.node, $decl e0 env.node, $decl base "",
    $decl path "", $decl roots strs.node)
  $call infer_file_c (items, e0, base, path, roots, "")

// `infer_file` with the language server's index on (lsp/README.md): the result has `uses`
// too, oldest first — every name read or bound on line `line` of the file `path` itself (on
// every line when it is 0), with its type and its definition's site. A request asks about one
// line, and rendering every name's type in a large file costs more than checking it.
$decl iresult $func ($decl t T.proto_ty, $decl ds Pa.diags.node, $decl us strs.node)
  { $decl ty t  $decl errs ds  $decl uses us }
$decl infer_file_index $func ($decl items Pa.nodes.node, $decl e0 env.node, $decl base "",
    $decl path "", $decl roots strs.node, $decl line 0, $decl dir "") {
  $decl ix0    $call ival (ixnext)
  $decl sm0    $call P.scratch.mark ()
  $decl cx     $call ctx ()
  $decl cached $set cx.cdir dir
  $decl rooted $set cx.base base
  $decl libs   $set cx.roots roots
  $decl named  $set cx.file path
  $decl on     $set cx.index true
  $decl here   $set cx.ientry path
  $decl only   $set cx.iline line
  $decl t      $call infer_block (cx, e0, items, P.proto_span)
  $decl dry    $call dry_tmpls (cx)
  $decl ret    $call iresult (t, $call Pa.diags.reverse (cx.errs, Pa.diags.nil),
                   $call strs.reverse ($call strs.val (cx.uses), strs.nil))
  $decl fr     $call ix_release (ix0)
  $decl sr     $call P.scratch.release (sm0)
}.ret

// Every name read or bound in the file `path`, as `infer_file_index` records them but with
// no type rendered, and the diagnostics: what find-references and rename ask, of every line,
// where rendering each type cost more than the check.
$decl infer_file_uses $func ($decl items Pa.nodes.node, $decl e0 env.node, $decl base "",
    $decl path "", $decl roots strs.node, $decl dir "") {
  $decl ix0    $call ival (ixnext)
  $decl sm0    $call P.scratch.mark ()
  $decl cx     $call ctx ()
  $decl cached $set cx.cdir dir
  $decl rooted $set cx.base base
  $decl libs   $set cx.roots roots
  $decl named  $set cx.file path
  $decl on     $set cx.index true
  $decl here   $set cx.ientry path
  $decl bare   $set cx.ityped false
  $decl t      $call infer_block (cx, e0, items, P.proto_span)
  $decl dry    $call dry_tmpls (cx)
  $decl ret    $call iresult (t, $call Pa.diags.reverse (cx.errs, Pa.diags.nil),
                   $call strs.reverse ($call strs.val (cx.uses), strs.nil))
  $decl fr     $call ix_release (ix0)
  $decl sr     $call P.scratch.release (sm0)
}.ret

// `infer_file` with the cursor standing as `sent` (lsp/README.md): the names that could take
// its place, each `<name>\t<kind>\t<type>`, starting with `pre`, nearest binding first.
$decl infer_file_complete $func ($decl items Pa.nodes.node, $decl e0 env.node, $decl base "",
    $decl path "", $decl roots strs.node, $decl sent "", $decl pre "", $decl dir "") {
  $decl ix0    $call ival (ixnext)
  $decl sm0    $call P.scratch.mark ()
  $decl cx     $call ctx ()
  $decl cached $set cx.cdir dir
  $decl rooted $set cx.base base
  $decl libs   $set cx.roots roots
  $decl named  $set cx.file path
  $decl on     $set cx.index true
  $decl here   $set cx.ientry path
  $decl none   $set cx.iline -1
  $decl s1     $set cx.csent sent
  $decl s2     $set cx.cpre pre
  $decl t      $call infer_block (cx, e0, items, P.proto_span)
  $decl dry    $call dry_tmpls (cx)
  $decl ret    $call strs.reverse ($call strs.val (cx.comps), strs.nil)
  $decl fr     $call ix_release (ix0)
  $decl sr     $call P.scratch.release (sm0)
}.ret

// `base` is the directory `$import` resolves from; it defaults to the working
// directory so that existing single-file callers are unaffected (§3.4).
// `check_source` with the §9 interface cache on, answering the hit and miss counts
// beside the type so a build can see whether its cache is working. A separate entry
// point rather than a fourth parameter on `check_source`: §3.4 makes a short call an
// arity error, so widening a function every caller uses is the expensive change this
// codebase keeps a second constructor for.
$decl cached_res $func ($decl t T.proto_ty, $decl ds Pa.diags.node, $decl h 0, $decl m 0)
  { $decl ty t  $decl errs ds  $decl hits h  $decl misses m }

$decl check_cached $func ($decl src "", $decl base "", $decl path "", $decl dir "") {
  $decl p $call Pa.parse (src)
  $decl ret $if ($call Pa.diags.is_nil (p.errs)) {
    $decl cx     $call ctx ()
    $decl rooted $set cx.base base
    $decl named  $set cx.file path
    $decl cached $set cx.cdir dir
    $decl t      $call infer_block (cx, root_env, p.exprs, P.proto_span)
    $decl ret2 $call cached_res (t, $call Pa.diags.reverse (cx.errs, Pa.diags.nil),
                $call ival (cx.nhit), $call ival (cx.nmiss))
  }.ret2
      ($call cached_res (T.t_bot, $call stamp_file (p.errs, path, Pa.diags.nil), 0, 0))
}.ret

$decl check_source $func ($decl src "", $decl base "", $decl path "") {
  $decl p $call Pa.parse (src)
  $decl ret $if ($call Pa.diags.is_nil (p.errs))
      ($call infer_file (p.exprs, root_env, base, path))
      ($call result (T.t_bot, $call stamp_file (p.errs, path, Pa.diags.nil)))
}.ret

// Imports resolve relative to the entry file, so that a module's imports mean
// the same thing however the checker was invoked.
$decl check_file $func ($decl path "") {
  $decl src $call read_module (path)
  $decl ret $call check_source (src, $call P.dirname (path), path)
}.ret
