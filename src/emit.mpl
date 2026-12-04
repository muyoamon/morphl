// Typed tree → C (BOOTSTRAP.md stage 1, the last piece).
//
// **Statements, not expressions.** A morphl `$if` is an expression and C's is a
// statement, so every node is emitted as statements that assign into a
// destination variable the caller declared. Emitting expressions instead would
// work until §7.7: a tail call has to become `continue`, which is a statement
// and cannot sit inside a `?:`.
//
// **§6a's self and mutual cases are both emitted.** A direct self tail call
// becomes `while (1)` with `continue`, and the parameters are updated *in
// parallel* — every new argument into a temporary first, then assigned — or
// `$call f (b, a)` would clobber `b` before reading it. A mutually
// tail-recursive group is contified: one function, a state variable, one
// dispatch loop, and a wrapper per member keeping its name. There are two
// contification paths, and `same_sig` is all that chooses between them — the
// fast one shares a parameter list and a `ret` across the members, the general
// one gives each member parameter variables of its own and returns through an
// out-parameter, because a C function has one return type and the members can
// have several. The **indirect** case is the one still missing: a tail call
// through a function *value* is emitted as a plain call carrying a marker, since
// the trampoline it calls for needs a whole-program calling convention this
// backend does not have.
//
// **Coverage is everything the bootstrap subset uses.** `Int`, the booleans and
// unit as `int64_t`; §3.1's `Str`; blocks as structs in §7.2 layout order;
// unions as §7.5's tag and payload; §4.2's storage as a thin pointer; §7.3's
// two-word closures; §4.15's `$try`; §4.9's specialisations, already
// monomorphic by the time lowering is done; §4.14's imports; §8's intrinsics,
// arrays included. What is refused by name rather than mis-emitted is `Float`
// (BOOTSTRAP §1.2 drops float arithmetic) and `write_file`; `emit_errs` is not
// empty when that happens, and the C is not worth compiling.

$decl P  $import "prelude"
$decl T  $import "types"
$decl Pa $import "parser"
$decl IR $import "ir"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl array      $primitives.array
// §8's raw memory, for giving back the lists and arrays emit makes for one join or one sort.
$decl raw_free   $primitives.raw_free
$decl array_ptr  $primitives.array_ptr
$decl box_ptr    $primitives.box_ptr
$decl str_ptr    $primitives.str_ptr

$decl not P.not

$decl strs $specialize P.list ""

// A global and what it really names. §4.10 puts it here because `estate` below
// holds a list of these, and the functions that build and read them are down
// with `is_thunk`, where the reason they exist is written out.
$decl fnal $func ($decl f 0, $decl t 0, $decl pn "", $decl xn "")
  { $decl from f  $decl to t  $decl prim pn  $decl xsym xn }
$decl proto_fnal $call fnal (0, 0, "", "")
$decl fnals      $specialize P.list proto_fnal

// Each thunk's `fnal`, resolved (`thunk_ix`), by its index: `from` the thunk, `to` what
// `res_fn` answers, `prim` and `xsym` what `alias_prim` and `alias_xsym` do. They are asked
// at every global callee, and each was a scan of every thunk and a walk along the alias
// chain: 10% of a warm `mplc build` (PERF.md).
$decl fatrie $union (
  { $prop tag "leaf"   $decl items $alloc fnals.node },
  { $prop tag "branch" $decl lo $alloc fatrie  $decl hi $alloc fatrie }
)
$decl fa_leaf   $func ($decl xs fnals.node) { $prop tag "leaf" $decl items $alloc xs }
$decl fa_branch $func ($decl l fatrie, $decl h fatrie) {
  $prop tag "branch" $decl lo $alloc l  $decl hi $alloc h
}
$decl fa_val   $func ($decl x fatrie) x
$decl fa_items $func ($decl tr fatrie)
    $match tr ($case {$prop tag "leaf"} ($call fnals.val (tr.items)), $case tr fnals.nil)
$decl fa_nil $call fa_leaf (fnals.nil)
$decl fa_kid $func ($decl tr fatrie, $decl hi P.boolean) $match tr (
  $case {$prop tag "branch"} ($call fa_val ($if hi tr.hi tr.lo)),
  $case tr fa_nil
)
$decl fa_add $func ($decl tr fatrie, $decl b 0, $decl d 0, $decl e proto_fnal)
  $if ($call not ($call lt (d, 10))) ($call fa_leaf ($call fnals.cons (e, $call fa_items (tr)))) {
    $decl lo  $call fa_kid (tr, false)
    $decl hi  $call fa_kid (tr, true)
    $decl ret $if ($call eq_int ($call mod (b, 2), 0))
        ($call fa_branch ($call fa_add (lo, $call div (b, 2), $call add (d, 1), e), hi))
        ($call fa_branch (lo, $call fa_add (hi, $call div (b, 2), $call add (d, 1), e)))
  }.ret
$decl fa_scan $func ($decl xs fnals.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head.from, i)) xs.head ($call fa_scan ($call fnals.val (xs.tail), i)),
  $case xs ($call fnal (-1, -1, "", ""))
)
$decl fa_go $func ($decl tr fatrie, $decl b 0, $decl i 0) $match tr (
  $case {$prop tag "branch"}
    $if ($call eq_int ($call mod (b, 2), 0))
        ($call fa_go ($call fa_val (tr.lo), $call div (b, 2), i))
        ($call fa_go ($call fa_val (tr.hi), $call div (b, 2), i)),
  $case tr ($call fa_scan ($call fa_items (tr), i))
)
// Thunk `i`'s entry, or one whose `from` is -1 when `i` is no thunk.
$decl fa_find $func ($decl tr fatrie, $decl i 0) $call fa_go (tr, $call mod (i, 1021), i)

// A §7.4 function adapter: the coercion of a function value from type `from` to type
// `want` (interned indices) whose C signatures differ, and the shim that makes it. Held
// on `estate` per output file; `adapt_fn` below says why one is needed at all.
// `slot` is -1 for that adapter, whose environment is the original pair; 0 or more for a
// re-table thunk (`emit_retable`), whose environment is the original trait object and whose
// callee is that object's table entry `slot`.
// `slot` -2 is an intrinsic's wrapper rather than an adapter (`prim_value`): `prim` names it,
// and `from` and `want` are both its function type.
$decl adent $func ($decl f 0, $decl w 0, $decl n "", $decl s -1, $decl p "")
  { $decl from f  $decl want w  $decl name n  $decl slot s  $decl prim p }
$decl proto_adent $call adent (0, 0, "", -1)
$decl adents      $specialize P.list proto_adent
// A re-tabled object's table: the target trait's, made of thunks over the source object's.
$decl rtent $func ($decl f 0, $decl w 0, $decl n "", $decl es strs.node)
  { $decl from f  $decl want w  $decl name n  $decl entries es }
$decl proto_rtent $call rtent (0, 0, "", strs.nil)
$decl rtents      $specialize P.list proto_rtent

// One declaration of the program's, as `mark` cut it: what each output is given only if it
// names one of `names` (BUILD.md's B7, "outputs" below). `kind` 0 declares exactly `names`
// (an `$extern`'s C symbol among them, which `xsyms` finds); 1 is given to every output
// (whatever the header said and did not cut); 2 declares whatever `mpl_` name it holds that
// no earlier declaration or the runtime does (no producer today).
$decl chunk $func ($decl k "", $decl ns strs.node, $decl t "", $decl kd 0)
  { $decl key k  $decl names ns  $decl text t  $decl kind kd }
$decl proto_chunk $call chunk ("", strs.nil, "", 0)
$decl chunks      $specialize P.list proto_chunk

// ------------------------------------------------------------------- state

// A module's outputs as an earlier emit of the same closure produced them (`hits`).
$decl ehit     $func ($decl m "", $decl fs IR.ofiles.node) { $decl mod m  $decl files $alloc fs }
$decl proto_eh $call ehit ("", IR.ofiles.nil)
$decl ehits    $specialize P.list proto_eh
$decl find_hit $func ($decl xs ehits.node, $decl m "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.mod, m)) xs ($call find_hit (xs.tail, m)),
  $case xs xs
)

$decl estate $func () {
  // The output, as the chunks `say` appended, newest first. Not one growing
  // `Str`: `concat` copies both operands, so appending n chunks totalling L
  // bytes that way copies O(L n) — 590 MB to produce the 350 KB of C that
  // `types.mpl` emits, which was 80% of everything an emit run allocated.
  // `out_of` joins them in one balanced pass instead.
  $decl out  $mut $alloc strs.node
  $decl ntmp $mut $alloc 0
  // The name of the §6a group being emitted. A group function is `static`, so its
  // name need only be unique within its output — but it used to be numbered by the
  // group's **position in the whole program's** group list, so adding a group
  // anywhere renamed it. Named from its first member instead, which is a stable
  // identity (§4.14 keeps a tail-call cycle inside one module, so the member is
  // this module's). Held here rather than passed, because the wrapper emitter is
  // reached after the member list has been walked away — the same reason `grp`,
  // `gen` and `retc` live here.
  $decl grpn $mut $alloc ""
  // The result type of the function being emitted. §4.15 returns from it
  // from arbitrary depth, so the type has to be reachable from anywhere in
  // the body rather than threaded through every node.
  $decl fnres $mut $alloc 0
  // The group being emitted, if any: §6a merges a mutually tail-recursive
  // set into one function, so a tail call to a member is a state change
  // rather than a call.
  $decl grp   $mut $alloc IR.ints.node
  // §6a's general case: a group whose members do *not* share a signature
  // becomes one function with an out-parameter, because there is no single C
  // return type to give it and no single parameter list to receive them. Two
  // things then differ from the shared-signature path, and both have to be
  // reachable from anywhere in a body: `retc` is the C type `retp` points at
  // (empty when the function simply returns), and `gen` says that a tail call
  // to a member assigns that member's own parameter variables rather than the
  // shared slots.
  $decl retc  $mut $alloc ""
  // `$union (false, true)`, not `P.boolean`: §4.8a makes a `$union` evaluate to
  // its *first* member, and `P.boolean` is `$union (true, false)` — so storage
  // typed with it starts out **true**. This one has to start false, and getting
  // it wrong made every ordinary function take the general path's naming, which
  // `cc` caught as `q-2_0` (the fast path's "this very function" marker run
  // through a name only a general group has).
  $decl gen   $mut $alloc $union (false, true)
  // Which globals are thunks. A thunk's index names a *static* holding a
  // value, not a function to call — so naming one is reading `mpl_g<i>`, and
  // calling one is an indirect call through the pair that static holds.
  $decl thunks $mut $alloc IR.ints.node
  // Which globals are aliases, and of what: a thunk whose body is one
  // `global` is a call to a compile-time-constant target, so it is direct
  // (§6a, and `res_fn` above says why).
  $decl aliases $mut $alloc fnals.node
  // Each thunk resolved, by index (`thunk_ix`).
  $decl thix $mut $alloc fatrie
  // §6a's indirect case. `reps` is the functions that *report* an indirect
  // tail call rather than make it, `tsigs` the callee types a driver has to be
  // able to call, and `inrep` whether the function being emitted right now is
  // one of the reporters — which is what its tail-call sites need to know.
  $decl reps  $mut $alloc IR.ints.node
  $decl tsigs $mut $alloc IR.ints.node
  $decl inrep $mut $alloc $union (false, true)
  // The struct definitions already written. A type is defined after
  // everything it contains *by value*, which is not index order — a `μ` is
  // interned before the members it embeds, because they name it.
  // An index, since a list made `emit_struct_at` quadratic (3% of a warm `mplc build`).
  $decl emitted $mut $alloc IR.proto_trie
  // The §4.16 function-pointer typedefs already written, by interned index.
  $decl fps $mut $alloc IR.ints.node
  // One C name per function, computed once from the table. §7.3's pair, §4.10's
  // statics and every direct call name a function from anywhere in the program, so
  // the name has to come from the function's own identity — `IR.fn`'s `mod` and
  // `rank` — and not from its table index, which every other module's contents
  // shift. Held here rather than threaded, because the expression emitter carries
  // `est` everywhere and the function table nowhere.
  $decl fnames $mut $alloc strs.node
  $decl errs   $mut $alloc Pa.diags.node
  // What is worth saying but does not make the C wrong — a library having no `main`.
  // Every `eerr` is the other kind: a construct emitted wrongly or not at all, which a
  // driver must not turn into an executable.
  $decl notes  $mut $alloc Pa.diags.node
  // The modules with an output, hence an `mpl_init_<mod>` an `$import` may call.
  $decl imods  $mut $alloc strs.node
  // The modules whose bodies are cut into several outputs (`emit_parts`). Every function
  // of one has external linkage, since a body in one part may call a function in another.
  $decl splits $mut $alloc strs.node
  // §7.4's function adapters for the output being emitted: the module it is named
  // after, every pair seen so far, and the ones whose shim is not written yet.
  $decl admod  $mut $alloc ""
  $decl ads    $mut $alloc adents.node
  $decl adq    $mut $alloc adents.node
  $decl rts    $mut $alloc rtents.node
  // The declarations `mark` has cut, newest first.
  $decl chs    $mut $alloc chunks.node
  // The frame-storage nodes of the function (or group member) being emitted, in order:
  // each one's C local is named by its position here (`new_local`), not by its node's
  // index, which every earlier function in the program moves.
  $decl newids $mut $alloc IR.ints.node
  // INCREMENTAL.md step 3c's first piece: modules whose outputs the caller already has, as
  // emitted for an unchanged closure (`ehit`), which are not emitted again; the paths of
  // those outputs, which `decls_all` leaves as they are; and the modules whose emission
  // raised a diagnostic or a note, which a caller must not keep, since a hit would drop it.
  $decl hits   $mut $alloc ehits.node
  $decl hitps  $mut $alloc strs.node
  $decl dirty  $mut $alloc strs.node
}

$decl proto_est $call estate ()

$decl eval_diags $func ($decl x Pa.diags.node) x

$decl emit_errs  $func ($decl st proto_est) $call eval_diags (st.errs)
$decl emit_notes $func ($decl st proto_est) $call eval_diags (st.notes)

// The chunks `say` appended, newest first, joined once by the prelude's `concat_all`
// (STRINGS.md). Folding pairs, which this replaced, copied the output once per pass — 18
// passes over a self-emit's 5.4 MB, 106 MB in all.
$decl out_of $func ($decl st proto_est) $call P.join_chunks ($call strs.val (st.out))

// Take what has been said so far and start a fresh output. §9.1 makes `emit` answer a
// *list* of files, and this is how one accumulator serves all of them: the chunks are
// joined once per file.
// The chunks' cells are given back once joined: `say` conses them and nothing else holds
// the list (the pieces themselves are kept, since a piece may be shared). `own` says the text
// is a new string, which it is when there were two pieces or more: one is answered as itself.
$decl cut_ownd $func ($decl st proto_est) {
  $decl cs  $call strs.val (st.out)
  $decl ow  $match cs ($case {$prop tag "cons"} ($call P.not ($call strs.is_nil (cs.tail))),
                       $case cs false)
  $decl t   $call P.join_chunks (cs)
  $decl fr  $call strs.free (cs)
  $decl c   $set st.out strs.nil
  $decl ret { $decl text t  $decl own ow }
}.ret
$decl cut_out $func ($decl st proto_est) ($call cut_ownd (st)).text
// A string this code made and nothing else holds, given back.
$decl str_free $func ($decl s "") $call raw_free ($call str_ptr (s))

// `mplc -g`'s source lines (`IR.program`'s `lines`), by node: `em_lnum`'s element `i` is the
// line of node `em_lbase + i` and `em_lfile`'s its file, 0 and "" where nothing was noted.
// Empty when the program has none, which is every program but one compiled with `-g`; then
// `em_lgo` is false and `say` writes what it is given. Otherwise `em_lnow` and `em_lfnow` are
// the line being emitted, 0 for none (`line_at`), and `say` writes `#line` for it in front of
// every line it starts — `em_bol` says whether the output stands at the start of one — so no
// C line runs on past it, as one would counting up from a single directive.
$decl em_lgo   $mut $alloc $union (false, true)
$decl em_lbase $mut $alloc 0
$decl em_lnum  $mut $alloc $call array (0, 0)
$decl em_lfile $mut $alloc $call array (0, "")
$decl em_lnow  $mut $alloc 0
$decl em_lfnow $mut $alloc ""
$decl em_bol   $mut $alloc $union (true, false)

// A path as `#line` spells it: as it is, or every byte escaped when one could end the string
// or is not printable.
$decl plain_at $func ($decl s "", $decl i 0)
  $if ($call not ($call lt (i, $call len (s)))) true {
    $decl b    $call byte (s, i)
    $decl ret2 $if ($or $or $call lt (b, 32) $call lt (126, b)
                        $or $call eq_int (b, 34) $call eq_int (b, 92))
                   false ($call plain_at (s, $call add (i, 1)))
  }.ret2
$fwd c_bytes
$decl line_path $func ($decl s "")
  $call concat ("\"", $call concat ($if ($call plain_at (s, 0)) s ($call c_bytes (s, 0, strs.nil)),
      "\""))
$decl say_lined $func ($decl st proto_est, $decl s "") {
  $decl n   $call len (s)
  $decl ln  $call P.ival (em_lnow)
  $decl d   $if ($and $and $call lt (0, ln) $call P.bval (em_bol)
                         $call lt (0, n))
                ($call concat ("#line ", $call concat ($call int_to_str (ln), $call concat (" ",
                    $call concat ($call line_path ($call P.sval (em_lfnow)), "\n"))))) ""
  // After a newline `s` starts with, which would take the directive's line itself.
  $decl nl  $if ($call eq_str (d, "")) false ($call eq_int ($call byte (s, 0), 10))
  $decl w   $set st.out $if ($call eq_str (d, "")) ($call strs.cons (s, st.out))
                ($if nl ($call strs.cons ($call slice (s, 1, n), $call strs.cons (d,
                            $call strs.cons ("\n", st.out))))
                     ($call strs.cons (s, $call strs.cons (d, st.out))))
  $decl b   $if ($call lt (0, n)) ($do ($set em_bol ($call eq_int ($call byte (s, $call sub (n, 1)),
                10))) ()) ()
  $decl ret ()
}.ret
$decl say $func ($decl st proto_est, $decl s "")
  $if ($call P.bval (em_lgo)) ($call say_lined (st, s)) {
    $decl w   $set st.out ($call strs.cons (s, st.out))
    $decl ret ()
  }.ret
// Pieces said in order, each a chunk of its own, so a line built of names and literals
// makes no string: `concat`ing them first made one per step, and kept every one for the
// run. Under `-g` they are joined first, so `say_lined` sees the one piece it always saw
// and no `#line` moves. The list's cells are given back either way, so it must be fresh.
$decl say_ps $func ($decl st proto_est, $decl xs strs.node)
  $if ($call P.bval (em_lgo)) {
    $decl d0  $call say_lined (st, $call P.join_strs (xs))
    $decl ret $call strs.free (xs)
  }.ret {
    $decl w   $set st.out ($call strs.rev_free (xs, $call strs.val (st.out)))
    $decl ret ()
  }.ret
// `;\n`, as the fresh last piece of a statement.
$decl semi $func () $call strs.cons (";\n", strs.nil)
// `  <type> <name>;`: a temporary's or a slot's declaration.
$decl say_decl $func ($decl st proto_est, $decl ty "", $decl nm "")
  $call say_ps (st, $call strs.cons ("  ", $call strs.cons (ty, $call strs.cons (" ",
      $call strs.cons (nm, $call semi ())))))
// §6a's driver after a call that may have left a chain pending.
$decl say_drive $func ($decl st proto_est, $decl dest "")
  $call say_ps (st, $call strs.cons ("  mpl_tcdrive(&", $call strs.cons (dest,
      $call strs.cons (");\n", strs.nil))))

// What has been said since the last mark, as one declaration of `kind` declaring `ns`,
// guarded by `key` (`chunk`). Nothing said, nothing kept.
$decl mark_k $func ($decl st proto_est, $decl key "", $decl ns strs.node, $decl kd 0) {
  $decl t   $call cut_out (st)
  $decl w   $set st.chs ($if ($call eq_str (t, "")) st.chs
                ($call chunks.cons ($call chunk (key, ns, t, kd), st.chs)))
  $decl ret ()
}.ret
// One name's declaration of one sort: `f` a struct's forward declaration, `d` its
// definition, `p` a prototype, `e` a capture struct, `g` a static, `i` a module's
// initialiser.
$decl mark $func ($decl st proto_est, $decl sort "", $decl nm "")
  $call mark_k (st, $call concat (sort, $call concat ("_", nm)), $call strs.cons (nm, strs.nil), 0)

// The chunks cut since there were `n0`, sorted by key (INCREMENTAL.md 3c). Shared prototypes,
// statics and module initialisers are cut in index order, which is load order, the program's:
// `std/vec`'s output declared `std/list`'s static before its own prototypes in one program
// and after them in another. Each depends only on the layouts cut before the phase,
// so within one any order is valid, and by key it is the module's own.
$decl key_lt $func ($decl a "", $decl b "", $decl i 0)
  $if ($call not ($call lt (i, $call len (a)))) ($call lt (i, $call len (b)))
      ($if ($call not ($call lt (i, $call len (b)))) false
           ($if ($call eq_int ($call byte (a, i), $call byte (b, i)))
                ($call key_lt (a, b, $call add (i, 1)))
                ($call lt ($call byte (a, i), $call byte (b, i)))))
// Sorted by key, stably, in arrays: a merge sort over lists copied each half at every
// level and kept every copy, 469k cells to sort a self-emit's 8,915 chunks. Bottom-up over
// two arrays of the chunks instead, each pair of runs of `w` merged into the other array,
// then one cell per chunk for the answer, and both arrays given back. A tie takes the left
// run, as the list sort did, so the order is the same.
$decl ch_arr $func ($decl a $call array (0, proto_chunk), $decl xs chunks.node, $decl i 0,
                    $decl n 0)
  $if ($call lt (i, n)) ($match xs (
      $case {$prop tag "cons"}
        $do ($set ($call at (a, i)) xs.head)
            ($call ch_arr (a, $call chunks.val (xs.tail), $call add (i, 1), n)),
      $case xs a)) a
$decl ch_mrg $func ($decl a $call array (0, proto_chunk), $decl b $call array (0, proto_chunk),
                    $decl i 0, $decl ie 0, $decl j 0, $decl je 0, $decl k 0)
  $if ($call lt (i, ie))
      ($if ($and $call lt (j, je) $call key_lt (($call at (a, j)).key, ($call at (a, i)).key, 0))
           ($do ($set ($call at (b, k)) ($call at (a, j)))
                ($call ch_mrg (a, b, i, ie, $call add (j, 1), je, $call add (k, 1))))
           ($do ($set ($call at (b, k)) ($call at (a, i)))
                ($call ch_mrg (a, b, $call add (i, 1), ie, j, je, $call add (k, 1)))))
      ($if ($call lt (j, je))
           ($do ($set ($call at (b, k)) ($call at (a, j)))
                ($call ch_mrg (a, b, i, ie, $call add (j, 1), je, $call add (k, 1))))
           ())
$decl imin $func ($decl a 0, $decl b 0) $if ($call lt (a, b)) a b
// The pair of runs of `w` at `lo`, out of `a` into `b`.
$decl ch_pass $func ($decl a $call array (0, proto_chunk), $decl b $call array (0, proto_chunk),
                     $decl n 0, $decl w 0, $decl lo 0) {
  $decl mid $call imin ($call add (lo, w), n)
  $decl ret $call ch_mrg (a, b, lo, mid, mid, $call imin ($call add (mid, w), n), lo)
}.ret
$decl ch_passes $func ($decl a $call array (0, proto_chunk), $decl b $call array (0, proto_chunk),
                       $decl n 0, $decl w 0, $decl lo 0)
  $if ($call lt (lo, n))
      ($do ($call ch_pass (a, b, n, w, lo))
           ($call ch_passes (a, b, n, w, $call add (lo, $call add (w, w)))))
      ()
// The array the sorted chunks end in.
$decl ch_runs $func ($decl a $call array (0, proto_chunk), $decl b $call array (0, proto_chunk),
                     $decl n 0, $decl w 1)
  $if ($call lt (w, n))
      ($do ($call ch_passes (a, b, n, w, 0)) ($call ch_runs (b, a, n, $call add (w, w))))
      a
// The sorted array onto `acc`: in order, consed from the far end, or reversed.
$decl ch_down $func ($decl a $call array (0, proto_chunk), $decl i 0, $decl acc chunks.node)
  $if ($call lt (i, 0)) acc
      ($call ch_down (a, $call sub (i, 1), $call chunks.cons ($call at (a, i), acc)))
$decl ch_up $func ($decl a $call array (0, proto_chunk), $decl i 0, $decl n 0,
                   $decl acc chunks.node)
  $if ($call lt (i, n))
      ($call ch_up (a, $call add (i, 1), n, $call chunks.cons ($call at (a, i), acc))) acc
// The first `n` of `xs` sorted, onto `rest`: in order, or reversed when `rev`.
$decl ch_sort_onto $func ($decl xs chunks.node, $decl n 0, $decl rest chunks.node,
                          $decl rev P.boolean) {
  $decl a   $call ch_arr ($call array (n, proto_chunk), xs, 0, n)
  $decl b   $call array (n, proto_chunk)
  $decl srt $call ch_runs (a, b, n, 1)
  $decl ret $if rev ($call ch_up (srt, 0, n, rest)) ($call ch_down (srt, $call sub (n, 1), rest))
  $decl fa  $call raw_free ($call array_ptr (a))
  $decl fb  $call raw_free ($call array_ptr (b))
}.ret
$decl ch_sort $func ($decl xs chunks.node, $decl n 0)
  $call ch_sort_onto (xs, n, chunks.nil, false)
$decl ch_skip $func ($decl xs chunks.node, $decl n 0)
  $if ($call eq_int (n, 0)) xs ($match xs (
      $case {$prop tag "cons"} ($call ch_skip ($call chunks.val (xs.tail), $call sub (n, 1))),
      $case xs xs))
// The cells holding the first `n` tails of `xs` given back, once `sort_new` has copied them.
$fwd ch_drop
$decl ch_drop_at $func ($decl xs chunks.node, $decl a 0, $decl n 0)
  $do ($call raw_free (a)) ($call ch_drop (xs, $call sub (n, 1)))
$decl ch_drop $func ($decl xs chunks.node, $decl n 0)
  $if ($call eq_int (n, 0)) () ($match xs (
      $case {$prop tag "cons"}
        $call ch_drop_at ($call chunks.val (xs.tail), $call box_ptr (xs.tail), n),
      $case xs ()))
// Nothing but `st.chs` holds the cells the new chunks were in.
$decl sort_new $func ($decl st proto_est, $decl n0 0) {
  $decl cs  $call chunks.val (st.chs)
  $decl m   $call sub ($call chunks.length (cs, 0), n0)
  $decl w   $set st.chs ($call ch_sort_onto (cs, m, $call ch_skip (cs, m), true))
  $decl fr  $call ch_drop (cs, m)
  $decl ret ()
}.ret

$decl eerr $func ($decl st proto_est, $decl m "") {
  $decl noted $set st.errs ($call Pa.diags.cons ($call Pa.diag (m, 0, 0, ""),
                                                 $call eval_diags (st.errs)))
  $decl ret ()
}.ret
// A note is a warning with a code (BUILD.md's B6), which `compiler.levelled` sets to off,
// a warning or an error; `note_codes` is every code emit raises, so a driver can refuse one
// that names nothing.
$decl enote $func ($decl st proto_est, $decl k "", $decl m "") {
  $decl noted $set st.notes ($call Pa.diags.cons ($call Pa.diag (m, 0, 0, "", k),
                                                  $call eval_diags (st.notes)))
  $decl ret ()
}.ret
$decl note_codes $call Pa.pstrs.cons ("group-first-item", $call Pa.pstrs.cons ("no-main",
    Pa.pstrs.nil))

// A temporary's and a slot's name, `t<k>` and `s<k>`, made once for the first `nm_cap` and
// shared: built at each use they were 430k strings of a self-emit, nearly all of them dead
// once said. Past the cap they are built as before.
$decl nm_cap 4096
$decl nm_fill $func ($decl a $call array (0, ""), $decl p "", $decl i 0)
  $if ($call lt (i, $call alen (a)))
      ($do ($set ($call at (a, i)) ($call concat (p, $call int_to_str (i))))
           ($call nm_fill (a, p, $call add (i, 1))))
      a
$decl tmp_nms  $call nm_fill ($call array (nm_cap, ""), "t", 0)
$decl slot_nms $call nm_fill ($call array (nm_cap, ""), "s", 0)
$decl nm_pick $func ($decl a $call array (0, ""), $decl p "", $decl i 0)
  $if ($and $call lt (-1, i) $call lt (i, $call alen (a))) ($call P.sval ($call at (a, i)))
      ($call concat (p, $call int_to_str (i)))

// A fresh C temporary. Declared where it is used, so it lives in the C block
// the value is produced in — which is the block its destination lives in too.
$decl fresh_tmp $func ($decl st proto_est) {
  $decl i   $call P.ival (st.ntmp)
  $decl n   $set st.ntmp ($call add (i, 1))
  $decl ret $call nm_pick (tmp_nms, "t", i)
}.ret

$decl slot_name $func ($decl i 0) $call nm_pick (slot_nms, "s", i)
// A member of a general §6a group has parameter variables of its own, named by
// the state it answers for — declared up here because the tail-call emitter
// names it long before the group emitter does, and §4.10 is source order.
$decl qpre $func ($decl si 0) $call concat ("q", $call concat ($call int_to_str (si), "_"))
// A member of a general §6a group has no C return type of its own — the group
// function is `void` and writes through `retp` — so every `return ret` in the
// backend goes through here. There are three: the end of an ordinary function,
// the end of a member's `case`, and §4.15's `$try`, which returns from
// arbitrary depth.
$decl emit_return $func ($decl st proto_est) {
  $decl c $call P.sval (st.retc)
  $decl ret $if ($call eq_str (c, "")) ($call say (st, "  return ret;\n"))
      ($call say (st, $call concat ("  *(", $call concat (c, " *)retp = ret;\n  return;\n"))))
}.ret
// A function's stable suffix: its module's short name and its rank within that
// module, so an edit to another module leaves it alone. The entry file has no module
// name and takes `e`.
// A function's C name comes from `nmod`, not `mod`: the first is its stable identity
// and the second is only which output it is emitted in. They differ for a
// `$specialize`'s members and for a props-bearing block literal's, which are named
// from themselves and emitted in the file whose source produced them.
// **Two allocators share `rank`, so the key has to separate them.** A module member's
// rank is its index among its module's props (source order, so it is stable); every
// other function's is `next_rank`'s counter. Both start at 0, so `parser`'s member #15
// (`n_err`) and `parser`'s 15th counter-allocated function — a §3.3 effect — came out
// with one C name, two definitions and two different signatures.
//
// That was a **miscompile, not a link error**: the duplicate was accepted and calls
// resolved to whichever definition won, which is how the emitted compiler lost
// `emit_fn`'s temporary reset. It showed up as self-compilation oscillating with
// period 2 instead of reaching BOOTSTRAP's stage-3 fixed point, and nothing smaller
// than the whole-compiler closure reproduced it.
//
// `pub` is exactly the distinction, not a proxy for it: it is set at the two sites
// that give a function a prop index (`lower_prop_body`, `lower_prop_thunk`) and
// nowhere else. So `_m` on a member makes the two spaces disjoint by construction.
// Within each, uniqueness is already guaranteed — §4.1 gives a module one binding per
// name, hence one prop index each, and a counter repeats nothing.
$decl fn_key $func ($decl f IR.proto_fn) {
  $decl nd $call P.sval (f.nmod)
  $decl ret  $call concat ($if ($call eq_str (nd, "")) "e" nd,
               $call concat ($if f.pub "_m" "_", $call int_to_str (f.rank)))
}.ret

$decl fn_keys $func ($decl fs IR.fns.node, $decl acc strs.node) $match fs (
  $case {$prop tag "cons"}
    $call fn_keys ($call IR.fns.val (fs.tail), $call strs.cons ($call fn_key (fs.head), acc)),
  $case fs ($call strs.reverse (acc, strs.nil))
)

// **The program being emitted, by index.** `fn_at`, `key_at` and `type_at` walked the
// function table, the name list and the type table from the head with `nth` — ~11% of a
// self-emit between them. `emit_program` indexes all three at its start, and they read
// these. Module storage rather than a field of `est` because `type_at` and `fn_at` take
// the table, not the state, at some forty call sites; nothing outside `emit_program`
// calls them, and each `emit_program` rebuilds both before emitting anything, so one
// program's index can never answer for another's.
$decl fent       $func ($decl i 0, $decl f IR.proto_fn,
    $decl k "") { $decl idx i  $decl fn f  $decl key k }
$decl proto_fent $call fent (-1, IR.proto_fn, "")
// By index, an array: it was a trie of ten levels built by path copies, 4.7 MB of a
// self-emit's garbage (PERF.md, 2026-12-01). An index outside it answers `proto_fent`.
$decl fe_v $func ($decl e proto_fent) e
$decl fe_empty $call array (0, proto_fent)
$decl fe_fill $func ($decl a fe_empty, $decl fs IR.fns.node, $decl ks strs.node, $decl i 0)
    $match fs (
  $case {$prop tag "cons"} $match ks (
      $case {$prop tag "cons"}
        $do ($set ($call at (a, i)) ($call fent (i, fs.head, ks.head)))
            ($call fe_fill (a, $call IR.fns.val (fs.tail), ks.tail, $call add (i, 1))),
      $case ks a),
  $case fs a
)
$decl fe_arr $func ($decl a fe_empty) a

$decl em_fnix $mut $alloc $call array (0, proto_fent)
$decl em_fnm  $mut $alloc $call array (0, "")
// The type table by index, and by content in 1,021 buckets of entries, both arrays filled
// once per program in place: they were tries, whose leaf boxes each insert replaced.
$decl em_tyix $mut $alloc $call array (0, T.proto_ty)
$decl em_tyhx $mut $alloc $call array (0, IR.tyents.node)
$decl ty_empty $call array (0, T.proto_ty)
$decl hb_empty $call array (0, IR.tyents.node)
$decl ty_arr $func ($decl a ty_empty) a
$decl hb_arr $func ($decl a hb_empty) a
$decl ty_fill $func ($decl a ty_empty, $decl xs T.tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($set ($call at (a, i)) ($call T.tval (xs.head)))
        ($call ty_fill (a, $call T.tys.val (xs.tail), $call add (i, 1))),
  $case xs a
)
$decl hb_put $func ($decl a hb_empty, $decl i 0, $decl t T.proto_ty) {
  $decl b   $call IR.bucket_of ($call T.hash_of (t))
  $decl ret $set ($call at (a, b)) ($call IR.tyents.cons ($call IR.tyent (i, t), $call at (a, b)))
}.ret
$decl hb_fill $func ($decl a hb_empty, $decl xs T.tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($call hb_put (a, i, $call T.tval (xs.head)))
        ($call hb_fill (a, $call T.tys.val (xs.tail), $call add (i, 1))),
  $case xs a
)
// The entries in `t`'s bucket, none before the first `emit_program`.
$decl hb_at $func ($decl t T.proto_ty)
  $if ($call lt (0, $call alen (em_tyhx)))
      ($call IR.tyents.val ($call at (em_tyhx, $call IR.bucket_of ($call T.hash_of (t)))))
      IR.tyents.nil
// The unrollings whose struct a `μ` has declared (`f`) or defined (`d`) because the table
// holds no entry for them (`rec_tag`), by content hash.
$decl em_ftags $mut $alloc IR.proto_trie
$decl em_dtags $mut $alloc IR.proto_trie
// `IR.find_ty` through `em_tyhx`, the table by content, right inside an `emit_program` call
// as `type_at` is.
$decl find_ty $func ($decl ts T.tys.node, $decl t T.proto_ty)
  {
    $decl r   $call IR.hx_scan ($call hb_at (t), t, false, 0)
    $decl ret $if r.hit r ($call IR.find_ty (ts, t))
  }.ret
$decl em_at   $func ($decl i 0)
  $if ($and $call lt (-1, i) $call lt (i, $call alen (em_fnix)))
      ($call fe_v ($call at (em_fnix, i))) proto_fent

$decl key_at $func ($decl st proto_est, $decl i 0) ($call em_at (i)).key

$decl gbl_name  $func ($decl st proto_est, $decl i 0)
  $call concat ("mpl_g", $call key_at (st, i))
// Under `mplc -g` (BUILD.md's B9) a function's name ends in its morphl name, so a debugger's
// frames and `break` read `mpl_frand_m8_mix`, not `mpl_frand_m8` alone. The key before it is
// what keeps names apart, as without `-g`; the morphl name is the function's own, so a module's
// output still depends on its source alone, and its bytes that a C identifier cannot hold are
// `_`.
$decl c_ident_at $func ($decl s "", $decl i 0, $decl acc strs.node)
  $if ($call not ($call lt (i, $call len (s)))) ($call P.join_chunks (acc)) {
    $decl b    $call byte (s, i)
    $decl ok   $or $or $and $call lt (96, b) $call lt (b, 123)
                       $and $call lt (64, b) $call lt (b, 91)
                   $or $and $call lt (47, b) $call lt (b, 58)
                       $call eq_int (b, 95)
    $decl ret2 $call c_ident_at (s, $call add (i, 1),
                   $call strs.cons ($if ok ($call slice (s, i, $call add (i, 1))) "_", acc))
  }.ret2
$decl fn_name0  $func ($decl st proto_est, $decl i 0)
  $if ($call P.bval (em_lgo)) {
    $decl e    $call em_at (i)
    $decl ret2 $call concat ("mpl_f", $call concat (e.key, $call concat ("_",
                   $call c_ident_at (e.fn.name, 0, strs.nil))))
  }.ret2 ($call concat ("mpl_f", $call key_at (st, i)))
// Made once per function and kept (`em_fnm`, by index, "" until asked): a name was a new
// string at every call site naming it, 0.75 MB of a self-emit's garbage. A said piece is
// never given back, so sharing one is sound.
$decl fn_name  $func ($decl st proto_est, $decl i 0)
  $if ($and $call lt (-1, i) $call lt (i, $call alen (em_fnm))) {
    $decl c    $call P.sval ($call at (em_fnm, i))
    $decl ret2 $if ($call eq_str (c, "")) {
      $decl n    $call fn_name0 (st, i)
      $decl w    $set ($call at (em_fnm, i)) n
      $decl ret3 n
    }.ret3 c
  }.ret2 ($call fn_name0 (st, i))

// The C side of §8's string intrinsics.
//
// §3.1 makes a `Str` a pointer and a length, immutable and always valid UTF-8 —
// so `slice` shares the bytes and costs nothing, while `concat` and
// `int_to_str` have to put their result somewhere. That somewhere is `malloc`
// and never `free`, which is stage 0's model exactly (BOOTSTRAP.md §3): a `Str`
// a program holds is never released. Scratch the runtime makes for itself — a
// C path, `read_file`'s outgrown buffers, `run`'s argv — is freed before it returns.
$decl runtime_c "#include <stdint.h>\n#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#include <errno.h>\n#include <spawn.h>\n#include <sys/wait.h>\n#include <sys/stat.h>\n#include <dirent.h>\n\ntypedef struct { const char *p; int64_t n; } mpl_str;\n/* An empty `Str` may have a null `p` (8's `view (0, 0)`, an empty text's view), so no\n   `mem*` call is handed one: C makes even a zero-length copy from NULL undefined. */\n\n/* A function value is a code pointer and an environment, two words whatever\n   its signature (7.3): captures belong to the body, not to the type. */\ntypedef struct { void *code; void *env; } mpl_fun;\n\nstatic _Noreturn void mpl_panic(const char *m) { fflush(NULL); fputs(m, stderr); fputc('\\n', stderr); abort(); }\n\nstatic char *mpl_alloc(int64_t n) {\n  char *p = (char *)malloc((size_t)(n > 0 ? n : 1));\n  if (!p) mpl_panic(\"out of memory\");\n  return p;\n}\n\n/* 8's `args`, as the host gave them. Set before `mpl_init` runs, because a\n   top-level `$decl` initializer may read them (4.10). */\nextern int mpl_argc;\nextern char **mpl_argv;\n\nstatic mpl_str mpl_concat(mpl_str a, mpl_str b) {\n  char *p = mpl_alloc(a.n + b.n);\n  if (a.n > 0) memcpy(p, a.p, (size_t)a.n);\n  if (b.n > 0) memcpy(p + a.n, b.p, (size_t)b.n);\n  return (mpl_str){ p, a.n + b.n };\n}\n\n/* 8's `concat_all (parts)`: the pieces in order, in one allocation of their total\n   length, which is what text built from many pieces is built with (STRINGS.md). The\n   array arrives as its elements and count: this cannot name its struct, which is a\n   content-derived `mpl_t`. No validation: pieces of valid UTF-8 join to valid UTF-8. */\nstatic mpl_str mpl_concat_all(const mpl_str *a, int64_t n) {\n  int64_t t = 0, i;\n  char *p;\n  for (i = 0; i < n; i++) t += a[i].n;\n  p = mpl_alloc(t);\n  t = 0;\n  for (i = 0; i < n; i++) {\n    if (a[i].n > 0) memcpy(p + t, a[i].p, (size_t)a[i].n);\n    t += a[i].n;\n  }\n  return (mpl_str){ p, t };\n}\n\nstatic int64_t mpl_str_eq(mpl_str a, mpl_str b) {\n  return a.n == b.n && (a.n == 0 || memcmp(a.p, b.p, (size_t)a.n) == 0);\n}\n\nstatic int64_t mpl_len(mpl_str s) { return s.n; }\n\nstatic mpl_str mpl_slice(mpl_str s, int64_t i, int64_t j) {\n  if (i < 0 || j < i || j > s.n) mpl_panic(\"slice: out of range\");\n  return (mpl_str){ s.p + i, j - i };\n}\n\nstatic int64_t mpl_byte(mpl_str s, int64_t i) {\n  if (i < 0 || i >= s.n) mpl_panic(\"byte: index out of range\");\n  return (int64_t)(unsigned char)s.p[i];\n}\n\nstatic mpl_str mpl_int_to_str(int64_t v) {\n  char buf[24];\n  int k = snprintf(buf, sizeof buf, \"%lld\", (long long)v);\n  char *p = mpl_alloc(k);\n  memcpy(p, buf, (size_t)k);\n  return (mpl_str){ p, k };\n}\n\nstatic int64_t mpl_print(mpl_str s) {\n  fwrite(s.p, 1, (size_t)s.n, stdout);\n  return 0;\n}\n\n/* BOOTSTRAP 2's `eprint`: `print` to stderr, which is how a compiled compiler\n   reports a warning without writing it into the C on stdout. */\nstatic int64_t mpl_eprint(mpl_str s) {\n  fwrite(s.p, 1, (size_t)s.n, stderr);\n  return 0;\n}\n\n/* BOOTSTRAP 2's `errno`: the last error code, read after an `$extern` call that\n   failed - a thread's `int`, widened. */\nstatic int64_t mpl_errno(void) { return (int64_t)errno; }\n\n/* 8's `args`: the arguments after the program name, made once and shared by every call,\n   which is why `args` answers a read-only `const [Str]` (SPEC 11). Static, so one copy per\n   output; the copies hold the same read-only strings. */\nstatic mpl_str *mpl_args_p(void) {\n  static mpl_str *p = 0;\n  int64_t i;\n  if (!p && mpl_argc > 1) {\n    p = (mpl_str *)mpl_alloc((int64_t)(mpl_argc - 1) * (int64_t)sizeof(mpl_str));\n    for (i = 0; i < mpl_argc - 1; i++) { p[i].p = mpl_argv[i + 1]; p[i].n = (int64_t)strlen(mpl_argv[i + 1]); }\n  }\n  return p;\n}\n\n/* 8's arithmetic and comparisons are C operators, so they have no address. A\n   value of function type is a pair (7.3), and a pair needs one - `$decl isub\n   sub` is an intrinsic used as a value, which the compiler's own sources do.\n   These are that address, and nothing else calls them: a *call* to an\n   intrinsic is still emitted infix. */\n/* 3.1: `Int` overflow panics, and so do `div` and `mod` by zero (8) - with stage 0's\n   messages, since the two implementations have to agree on what a program means.\n   `mod` by -1 is 0, which is the one remainder C leaves undefined (INT64_MIN % -1). */\nstatic inline int64_t mpl_iadd(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_add_overflow(a, b, &r)) mpl_panic(\"panic: Int overflow in add\");\n  return r;\n}\nstatic inline int64_t mpl_isub(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_sub_overflow(a, b, &r)) mpl_panic(\"panic: Int overflow in sub\");\n  return r;\n}\nstatic inline int64_t mpl_imul(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_mul_overflow(a, b, &r)) mpl_panic(\"panic: Int overflow in mul\");\n  return r;\n}\nstatic inline int64_t mpl_idiv(int64_t a, int64_t b) {\n  if (b == 0) mpl_panic(\"panic: division by zero\");\n  if (a == INT64_MIN && b == -1) mpl_panic(\"panic: Int overflow in div\");\n  return a / b;\n}\nstatic inline int64_t mpl_imod(int64_t a, int64_t b) {\n  if (b == 0) mpl_panic(\"panic: division by zero in mod\");\n  if (b == -1) return 0;\n  return a % b;\n}\nstatic inline int64_t mpl_ineg(int64_t a) {\n  if (a == INT64_MIN) mpl_panic(\"panic: Int overflow in neg\");\n  return -a;\n}\n\n/* 8's explicit Int arithmetic, which never panics: wrapping is two's complement\n   modulo 2^64 (what the overflow builtins store), saturating clamps to the range. */\nstatic inline int64_t mpl_add_wrap(int64_t a, int64_t b) { int64_t r; (void)__builtin_add_overflow(a, b, &r); return r; }\nstatic inline int64_t mpl_sub_wrap(int64_t a, int64_t b) { int64_t r; (void)__builtin_sub_overflow(a, b, &r); return r; }\nstatic inline int64_t mpl_mul_wrap(int64_t a, int64_t b) { int64_t r; (void)__builtin_mul_overflow(a, b, &r); return r; }\nstatic inline int64_t mpl_add_sat(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_add_overflow(a, b, &r)) return a < 0 ? INT64_MIN : INT64_MAX;\n  return r;\n}\nstatic inline int64_t mpl_sub_sat(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_sub_overflow(a, b, &r)) return a < 0 ? INT64_MIN : INT64_MAX;\n  return r;\n}\nstatic inline int64_t mpl_mul_sat(int64_t a, int64_t b) {\n  int64_t r;\n  if (__builtin_mul_overflow(a, b, &r)) return (a < 0) != (b < 0) ? INT64_MIN : INT64_MAX;\n  return r;\n}\n\n/* 8's shifts. A count outside 0..63 panics, with stage 0's message; `shl` drops the\n   bits shifted out and `shr` copies the sign in - written so that neither depends on\n   what C leaves to the implementation for a negative operand. */\nstatic _Noreturn void mpl_shift_panic(int64_t n, const char *op) {\n  char m[80];\n  snprintf(m, sizeof m, \"panic: shift count %lld out of range in %s\", (long long)n, op);\n  mpl_panic(m);\n}\nstatic inline int64_t mpl_shl(int64_t a, int64_t n) {\n  uint64_t u;\n  if (n < 0 || n > 63) mpl_shift_panic(n, \"shl\");\n  u = (uint64_t)a << n;\n  return u > (uint64_t)INT64_MAX ? -(int64_t)(~u) - 1 : (int64_t)u;\n}\nstatic inline int64_t mpl_shr(int64_t a, int64_t n) {\n  if (n < 0 || n > 63) mpl_shift_panic(n, \"shr\");\n  return a < 0 ? ~(~a >> n) : a >> n;\n}\n\n#define MPL_FNOP(n) \\\n  static int64_t mpl_fn_##n(void *env, int64_t a, int64_t b) { (void)env; return mpl_##n(a, b); }\nMPL_FNOP(add_wrap)\nMPL_FNOP(sub_wrap)\nMPL_FNOP(mul_wrap)\nMPL_FNOP(add_sat)\nMPL_FNOP(sub_sat)\nMPL_FNOP(mul_sat)\nMPL_FNOP(shl)\nMPL_FNOP(shr)\n#undef MPL_FNOP\n\n#define MPL_CHKOP(n) \\\n  static int64_t mpl_fn_##n(void *env, int64_t a, int64_t b) { (void)env; return mpl_i##n(a, b); }\nMPL_CHKOP(add)\nMPL_CHKOP(sub)\nMPL_CHKOP(mul)\nMPL_CHKOP(div)\nMPL_CHKOP(mod)\n#undef MPL_CHKOP\n#define MPL_BINOP(n, op) \\\n  static int64_t mpl_fn_##n(void *env, int64_t a, int64_t b) { (void)env; return a op b; }\nMPL_BINOP(lt, <)\nMPL_BINOP(band, &)\nMPL_BINOP(bor, |)\nMPL_BINOP(bxor, ^)\nMPL_BINOP(eq_int, ==)\n#undef MPL_BINOP\n\n/* The rest of 8's overloads as values: unary `neg`, `to_float` and `to_str`, and\n   `eq` on strings. `eq` on `Int` and on `Bool` is `mpl_fn_eq_int`. */\nstatic int64_t mpl_fn_neg(void *env, int64_t a) { (void)env; return mpl_ineg(a); }\nstatic double mpl_fn_to_float(void *env, int64_t a) { (void)env; return (double)a; }\nstatic mpl_str mpl_fn_to_str(void *env, int64_t a) { (void)env; return mpl_int_to_str(a); }\nstatic int64_t mpl_fns_eq(void *env, mpl_str a, mpl_str b) { (void)env; return mpl_str_eq(a, b); }\n\n/* 3.1's `Float` is a C double, and 8's arithmetic on it is C's. `mod` is computed\n   here rather than by libm's `fmod`, so a program links against nothing but libc.\n   It is exact: each step takes off the largest power-of-two multiple of `y` that\n   fits, and with t <= r < 2t that subtraction is exact (Sterbenz). The sign is the\n   dividend's, as C's `%` and `fmod` both have it. */\nstatic double mpl_fmod(double x, double y) {\n  double ax = x < 0 ? -x : x, ay = y < 0 ? -y : y, r;\n  if (x != x || y != y || ay == 0 || ax - ax != 0) return (ax - ax) / (ax - ax);\n  if (ax < ay) return x;\n  r = ax;\n  while (r >= ay) {\n    double t = ay;\n    while (t <= r - t) t += t;\n    r -= t;\n  }\n  return x < 0 ? -r : r;\n}\n\n/* The shortest of 15, 16 and 17 significant digits that reads back as the same\n   double, so `to_str` round-trips; and a `.0` when the digits alone would read as\n   an `Int`, so the text is a morphl float literal whenever it is finite. A NaN is\n   `nan` whatever its sign bit: one made at run time has it set on x86, and printf\n   would say `-nan`, which distinguishes nothing 8 can observe. */\nstatic mpl_str mpl_float_to_str(double v) {\n  char buf[48];\n  int k = 0, prec, i, plain = 1;\n  char *p;\n  if (v != v) return (mpl_str){ \"nan\", 3 };\n  for (prec = 15; prec <= 17; prec++) {\n    k = snprintf(buf, 40, \"%.*g\", prec, v);\n    if (strtod(buf, NULL) == v) break;\n  }\n  for (i = 0; i < k; i++)\n    if (buf[i] == '.' || buf[i] == 'e' || buf[i] == 'n' || buf[i] == 'i') plain = 0;\n  if (plain) { buf[k++] = '.'; buf[k++] = '0'; }\n  p = mpl_alloc(k);\n  memcpy(p, buf, (size_t)k);\n  return (mpl_str){ p, k };\n}\n\n/* 8's `to_int` on a `Float` truncates toward zero, and a value outside `Int`'s\n   range - or NaN, which fails both comparisons - is `none`. */\nstatic int mpl_float_to_int(double v, int64_t *out) {\n  if (!(v >= -9223372036854775808.0 && v < 9223372036854775808.0)) return 0;\n  *out = (int64_t)v;\n  return 1;\n}\n\nstatic double mpl_fnf_add(void *env, double a, double b) { (void)env; return a + b; }\nstatic double mpl_fnf_sub(void *env, double a, double b) { (void)env; return a - b; }\nstatic double mpl_fnf_mul(void *env, double a, double b) { (void)env; return a * b; }\nstatic double mpl_fnf_div(void *env, double a, double b) { (void)env; return a / b; }\nstatic double mpl_fnf_mod(void *env, double a, double b) { (void)env; return mpl_fmod(a, b); }\nstatic int64_t mpl_fnf_lt(void *env, double a, double b) { (void)env; return a < b; }\nstatic int64_t mpl_fnf_eq(void *env, double a, double b) { (void)env; return a == b; }\nstatic double mpl_fnf_neg(void *env, double a) { (void)env; return -a; }\nstatic mpl_str mpl_fnf_to_str(void *env, double a) { (void)env; return mpl_float_to_str(a); }\n\n/* 7.8: `panic` aborts. It takes a morphl `Str`, which is bytes and not a C\n   string (3.1), so it is written out by length rather than by NUL. What was\n   printed before it is flushed first: `abort` does not, and stdout to a pipe or a\n   file is buffered, so a failing program used to lose its last output. The return\n   type is a lie the call site needs and the body never tells: nothing after a\n   call to this runs. */\nstatic int64_t mpl_panic_str(mpl_str s) {\n  fflush(NULL);\n  fwrite(s.p, 1, (size_t)s.n, stderr);\n  fputc('\\n', stderr);\n  abort();\n}\n\n/* BOOTSTRAP 2's `exit (code)`: the process ends with that status. C's `exit` flushes\n   stdio; no deferral runs, as none does for `panic`. A code outside 0..255 panics, as in\n   stage 0, since a host keeps only the low byte. Typed like `mpl_panic_str`. */\nstatic int64_t mpl_exit(int64_t c) {\n  if (c < 0 || c > 255) {\n    char m[80];\n    snprintf(m, sizeof m, \"panic: exit: %lld is outside 0..255\", (long long)c);\n    mpl_panic(m);\n  }\n  exit((int)c);\n}\n\n/* 8 makes a failing operation answer an option rather than panic, and 7.5\n   lays that out as a tag and a union. These do the work and report whether it\n   succeeded; the *emitted* code builds the option, because only the call site\n   knows which position `some` and `none` took in its own interned union - 3.6\n   makes a union a set and 7.5 makes the order the discriminator, so the two\n   numbers are not fixed. */\nstatic int mpl_str_to_int(mpl_str s, int64_t *out) {\n  uint64_t v = 0;\n  uint64_t limit;\n  int64_t i = 0;\n  int neg = 0;\n  if (s.n == 0) return 0;\n  /* Exactly 2.1's integer-literal grammar: an optional `-`, then decimal digits. */\n  if (s.p[0] == '-') { neg = 1; i = 1; }\n  if (i >= s.n) return 0;\n  /* The negative range is one larger, and -9223372036854775808 does parse. */\n  limit = neg ? (uint64_t)INT64_MAX + 1u : (uint64_t)INT64_MAX;\n  for (; i < s.n; i++) {\n    unsigned char c = (unsigned char)s.p[i];\n    if (c < '0' || c > '9') return 0;\n    if (v > (limit - (uint64_t)(c - '0')) / 10u) return 0;\n    v = v * 10u + (uint64_t)(c - '0');\n  }\n  if (neg) *out = (v == (uint64_t)INT64_MAX + 1u) ? INT64_MIN : -(int64_t)v;\n  else *out = (int64_t)v;\n  return 1;\n}\n\n/* 3.1 makes a `Str` UTF-8, so this is the encoder, and a code point outside\n   the scalar range has no encoding - which is the `none`. */\nstatic int mpl_from_code(int64_t cp, mpl_str *out) {\n  char *p;\n  int64_t n;\n  if (cp < 0 || cp > 0x10FFFF || (cp >= 0xD800 && cp <= 0xDFFF)) return 0;\n  n = cp < 0x80 ? 1 : cp < 0x800 ? 2 : cp < 0x10000 ? 3 : 4;\n  p = mpl_alloc(n);\n  if (n == 1) { p[0] = (char)cp; }\n  else if (n == 2) { p[0] = (char)(0xC0 | (cp >> 6)); p[1] = (char)(0x80 | (cp & 0x3F)); }\n  else if (n == 3) { p[0] = (char)(0xE0 | (cp >> 12)); p[1] = (char)(0x80 | ((cp >> 6) & 0x3F)); p[2] = (char)(0x80 | (cp & 0x3F)); }\n  else { p[0] = (char)(0xF0 | (cp >> 18)); p[1] = (char)(0x80 | ((cp >> 12) & 0x3F)); p[2] = (char)(0x80 | ((cp >> 6) & 0x3F)); p[3] = (char)(0x80 | (cp & 0x3F)); }\n  out->p = p;\n  out->n = n;\n  return 1;\n}\n\n/* Stage 0 validates UTF-8 before answering `some` (3.1 again), so this does\n   too: a file that is not text is `none`, not a `Str` that lies about itself. */\nstatic int mpl_utf8_ok(const char *p, int64_t n) {\n  int64_t i = 0;\n  while (i < n) {\n    unsigned char c = (unsigned char)p[i];\n    int64_t k, j;\n    int64_t lo;\n    if (c < 0x80) { i++; continue; }\n    else if ((c & 0xE0) == 0xC0) { k = 2; lo = 0x80; }\n    else if ((c & 0xF0) == 0xE0) { k = 3; lo = 0x800; }\n    else if ((c & 0xF8) == 0xF0) { k = 4; lo = 0x10000; }\n    else return 0;\n    if (i + k > n) return 0;\n    {\n      int64_t cp = c & (0xFF >> (k + 1));\n      for (j = 1; j < k; j++) {\n        unsigned char cc = (unsigned char)p[i + j];\n        if ((cc & 0xC0) != 0x80) return 0;\n        cp = (cp << 6) | (cc & 0x3F);\n      }\n      if (cp < lo || cp > 0x10FFFF) return 0;\n      if (cp >= 0xD800 && cp <= 0xDFFF) return 0;\n    }\n    i += k;\n  }\n  return 1;\n}\n\n/* Read by growing, never by `ftell`: a directory opens for reading on Linux\n   and reports a size of LONG_MAX, which sized an allocation that aborted where\n   stage 0 simply answers `none`. `fread` failing is the only signal trusted. */\n/* 8's `write_file`, the counterpart of `mpl_read_file`. Answers 1 on success and\n   0 on any failure, which the call site turns into 4.15's `ok` or `err` - which of\n   the two positions each takes belongs to the call site's interned union (7.5),\n   not to this. Truncating, like stage 0's platform. */\nstatic int mpl_write_file(mpl_str path, mpl_str data) {\n  char *name = mpl_alloc(path.n + 1);\n  FILE *f;\n  size_t put;\n  if (path.n > 0) memcpy(name, path.p, (size_t)path.n);\n  name[path.n] = 0;\n  f = fopen(name, \"wb\");\n  free(name);\n  if (!f) return 0;\n  put = data.n > 0 ? fwrite(data.p, 1, (size_t)data.n, f) : 0;\n  if (put != (size_t)data.n) { fclose(f); return 0; }\n  if (fclose(f) != 0) return 0;\n  return 1;\n}\n\nstatic int mpl_read_file(mpl_str path, mpl_str *out) {\n  char *name = mpl_alloc(path.n + 1);\n  FILE *f;\n  char *buf;\n  int64_t cap = 4096;\n  int64_t n = 0;\n  if (path.n > 0) memcpy(name, path.p, (size_t)path.n);\n  name[path.n] = 0;\n  f = fopen(name, \"rb\");\n  free(name);\n  if (!f) return 0;\n  buf = mpl_alloc(cap);\n  for (;;) {\n    size_t got;\n    if (n == cap) {\n      char *nb = mpl_alloc(cap * 2);\n      memcpy(nb, buf, (size_t)n);\n      free(buf);\n      buf = nb;\n      cap *= 2;\n    }\n    got = fread(buf + n, 1, (size_t)(cap - n), f);\n    n += (int64_t)got;\n    if (got == 0) break;\n  }\n  if (ferror(f)) { fclose(f); free(buf); return 0; }\n  fclose(f);\n  if (!mpl_utf8_ok(buf, n)) { free(buf); return 0; }\n  out->p = buf;\n  out->n = n;\n  return 1;\n}\n\n/* BOOTSTRAP 2's `list_dir`: a directory's entries as one string, each name followed by a NUL - the\n   one byte no name holds - a directory's with a `/` before it (a link followed), sorted\n   bytewise by name, `.` and `..` and any name that is not UTF-8 left out, as stage 0's\n   platform has it. 0, which the call site makes `none`, when it cannot be opened. */\ntypedef struct { char *p; int64_t n; int dir; } mpl_dent;\nstatic int mpl_dent_cmp(const void *a, const void *b) {\n  const mpl_dent *x = (const mpl_dent *)a, *y = (const mpl_dent *)b;\n  int64_t m = x->n < y->n ? x->n : y->n;\n  int c = m > 0 ? memcmp(x->p, y->p, (size_t)m) : 0;\n  if (c != 0) return c;\n  return x->n < y->n ? -1 : x->n > y->n ? 1 : 0;\n}\nstatic int mpl_list_dir(mpl_str path, mpl_str *out) {\n  char *name;\n  DIR *d;\n  struct dirent *e;\n  mpl_dent *es = 0;\n  int64_t n = 0, cap = 0, i, t = 0;\n  char *buf;\n  if (path.n == 0) return 0;\n  name = mpl_alloc(path.n + 1);\n  memcpy(name, path.p, (size_t)path.n);\n  name[path.n] = 0;\n  d = opendir(name);\n  if (!d) { free(name); return 0; }\n  while ((e = readdir(d)) != 0) {\n    int64_t k = (int64_t)strlen(e->d_name);\n    char *full;\n    struct stat sb;\n    if (strcmp(e->d_name, \".\") == 0 || strcmp(e->d_name, \"..\") == 0) continue;\n    if (!mpl_utf8_ok(e->d_name, k)) continue;\n    if (n == cap) {\n      int64_t nc = cap ? cap * 2 : 16;\n      mpl_dent *ne = (mpl_dent *)realloc(es, (size_t)nc * sizeof(mpl_dent));\n      if (!ne) mpl_panic(\"out of memory\");\n      es = ne;\n      cap = nc;\n    }\n    full = mpl_alloc(path.n + k + 2);\n    memcpy(full, name, (size_t)path.n);\n    full[path.n] = '/';\n    memcpy(full + path.n + 1, e->d_name, (size_t)k + 1);\n    es[n].dir = stat(full, &sb) == 0 && S_ISDIR(sb.st_mode);\n    free(full);\n    es[n].p = mpl_alloc(k);\n    if (k > 0) memcpy(es[n].p, e->d_name, (size_t)k);\n    es[n].n = k;\n    t += k + 1 + es[n].dir;\n    n++;\n  }\n  closedir(d);\n  free(name);\n  if (n > 1) qsort(es, (size_t)n, sizeof(mpl_dent), mpl_dent_cmp);\n  buf = mpl_alloc(t);\n  t = 0;\n  for (i = 0; i < n; i++) {\n    if (es[i].n > 0) memcpy(buf + t, es[i].p, (size_t)es[i].n);\n    t += es[i].n;\n    if (es[i].dir) buf[t++] = '/';\n    buf[t++] = 0;\n    free(es[i].p);\n  }\n  free(es);\n  out->p = buf;\n  out->n = t;\n  return 1;\n}\n\n/* BOOTSTRAP 2's `make_dir`: one directory, its parent already there. One that exists already as a\n   directory is success, so a build can make its own every time; 1 or 0, as\n   `mpl_write_file` answers. */\nstatic int mpl_make_dir(mpl_str path) {\n  char *name;\n  struct stat sb;\n  int ok;\n  if (path.n == 0) return 0;\n  name = mpl_alloc(path.n + 1);\n  memcpy(name, path.p, (size_t)path.n);\n  name[path.n] = 0;\n  ok = mkdir(name, 0777) == 0 || (errno == EEXIST && stat(name, &sb) == 0 && S_ISDIR(sb.st_mode));\n  free(name);\n  return ok;\n}\n\n/* 8's raw memory, for an allocator written in morphl (7.6): an address, 0 when none\n   is to be had, and its release. The root allocator's members are these two, and\n   `mpl_alloc` is the same `malloc`, so `raw_free` releases what a default `$alloc`\n   made. Unsafe by declaration, like the rest of the group. */\nstatic int64_t mpl_raw_alloc(int64_t n) {\n  return (int64_t)(intptr_t)malloc((size_t)(n > 0 ? n : 1));\n}\n/* DEFER.md: the root's `defer_at`. An `$alloc` block with deferrals from the root\n   registers a function running them against its address, and `raw_free` runs it before\n   releasing - the root's half of the contract an arena keeps for itself. The table is\n   shared state, defined once beside `main` (`runtime_state`), since storage registered\n   in one output may be freed in another. Newest first, so an address made, freed and\n   made again finds its live entry. */\ntypedef struct { int64_t a; mpl_fun f; } mpl_fin;\nextern mpl_fin *mpl_fins;\nextern int64_t mpl_nfins;\nextern int64_t mpl_capfins;\nstatic int64_t mpl_raw_defer_at(int64_t a, mpl_fun f) {\n  if (mpl_nfins == mpl_capfins) {\n    int64_t cap = mpl_capfins ? mpl_capfins * 2 : 16;\n    mpl_fin *nf = (mpl_fin *)realloc(mpl_fins, (size_t)cap * sizeof(mpl_fin));\n    if (!nf) mpl_panic(\"out of memory\");\n    mpl_fins = nf;\n    mpl_capfins = cap;\n  }\n  mpl_fins[mpl_nfins].a = a;\n  mpl_fins[mpl_nfins].f = f;\n  mpl_nfins++;\n  return 0;\n}\n/* DEFER.md example 12: a file's top-level deferrals. Each is registered as\n   initialisation reaches it and they run newest first once `main` has returned and its\n   answer is printed, so the file initialised last cleans up first. Shared state, defined\n   beside `main`, like the table above. */\nextern mpl_fun *mpl_exits;\nextern int64_t mpl_nexits;\nextern int64_t mpl_capexits;\nstatic int64_t mpl_at_exit(mpl_fun f) {\n  if (mpl_nexits == mpl_capexits) {\n    int64_t cap = mpl_capexits ? mpl_capexits * 2 : 16;\n    mpl_fun *nf = (mpl_fun *)realloc(mpl_exits, (size_t)cap * sizeof(mpl_fun));\n    if (!nf) mpl_panic(\"out of memory\");\n    mpl_exits = nf;\n    mpl_capexits = cap;\n  }\n  mpl_exits[mpl_nexits++] = f;\n  return 0;\n}\nstatic void mpl_run_exits(void) {\n  while (mpl_nexits > 0) {\n    mpl_fun f = mpl_exits[--mpl_nexits];\n    ((int64_t (*)(void *))f.code)(f.env);\n  }\n}\nstatic int64_t mpl_raw_free(int64_t a) {\n  int64_t i;\n  for (i = mpl_nfins - 1; i >= 0; i--) {\n    if (mpl_fins[i].a == a) {\n      mpl_fun f = mpl_fins[i].f;\n      memmove(mpl_fins + i, mpl_fins + i + 1, (size_t)(mpl_nfins - i - 1) * sizeof(mpl_fin));\n      mpl_nfins--;\n      ((int64_t (*)(void *))f.code)(f.env);\n      break;\n    }\n  }\n  free((void *)(intptr_t)a);\n  return 0;\n}\n/* 7.6: the root allocator's `free (addr, size)`, as `$free` calls every allocator's and\n   `std/mem`'s `M.any` has it - so the root's `allocator` conforms. The size is not needed. */\nstatic int64_t mpl_raw_free_n(int64_t a, int64_t n) { (void)n; return mpl_raw_free(a); }\n\n/* 8's `str_from_ptr (addr, n)`: n bytes from an address C handed over, copied, so\n   that a `Str` stays immutable whatever C later does with its buffer, and validated,\n   since 3.1 makes a `Str` always UTF-8 - 4.16's \"bytes received from C become a\n   `Str` only through a validating library function returning `option Str`\". */\nstatic int mpl_str_from_ptr(int64_t addr, int64_t n, mpl_str *out) {\n  char *p;\n  if (n < 0 || (n > 0 && addr == 0)) return 0;\n  if (!mpl_utf8_ok((const char *)(intptr_t)addr, n)) return 0;\n  p = mpl_alloc(n);\n  if (n > 0) memcpy(p, (const char *)(intptr_t)addr, (size_t)n);\n  out->p = p;\n  out->n = n;\n  return 1;\n}\n\n/* 8's byte (TEXT.md T7): `to_u8` panics outside 0..255, as checked `Int` arithmetic\n   does, and `view (addr, n)` is the n bytes at an address as a `Str`, with no copy and\n   no UTF-8 check - sound only where every byte was copied from a view or encoded from a\n   code point, which is what `std/str` keeps to. */\nstatic uint8_t mpl_to_u8(int64_t n) {\n  if (n < 0 || n > 255) {\n    char m[80];\n    snprintf(m, sizeof m, \"panic: to_u8: %lld is outside 0..255\", (long long)n);\n    mpl_panic(m);\n  }\n  return (uint8_t)n;\n}\nstatic int64_t mpl_fn_of_u8(void *env, uint8_t b) { (void)env; return (int64_t)b; }\nstatic mpl_str mpl_view(int64_t addr, int64_t n) {\n  if (n < 0) mpl_panic(\"panic: view: negative length\");\n  return (mpl_str){ (const char *)(intptr_t)addr, n };\n}\n\n/* BOOTSTRAP 2's `run (argv)`: the program named by the first element, with the\n   array as its argv and no shell between, so no argument needs quoting. Answers 0\n   - which the call site makes `none` - when it cannot be started, and otherwise\n   its exit status, or 128 plus the signal that ended it, as a shell reports one.\n   stdout and stderr are flushed first, so what the child prints follows what this\n   program already has. */\nextern char **environ;\nstatic int mpl_run(const mpl_str *a, int64_t n, int64_t *out) {\n  char **argv;\n  int64_t i;\n  pid_t pid;\n  int st, ok;\n  if (n < 1) return 0;\n  argv = (char **)mpl_alloc((n + 1) * (int64_t)sizeof(char *));\n  for (i = 0; i < n; i++) {\n    argv[i] = mpl_alloc(a[i].n + 1);\n    if (a[i].n > 0) memcpy(argv[i], a[i].p, (size_t)a[i].n);\n    argv[i][a[i].n] = 0;\n  }\n  argv[n] = NULL;\n  fflush(stdout);\n  fflush(stderr);\n  ok = posix_spawnp(&pid, argv[0], NULL, NULL, argv, environ) == 0 && waitpid(pid, &st, 0) >= 0;\n  for (i = 0; i < n; i++) free(argv[i]);\n  free(argv);\n  if (!ok) return 0;\n  *out = WIFEXITED(st) ? (int64_t)WEXITSTATUS(st) : 128 + (int64_t)WTERMSIG(st);\n  return 1;\n}\n"

// ------------------------------------------------------------------- types
//
// Everything in this subset is a machine word. §7.2's real layout — a block as
// a C struct in `$decl` order — is what the next slice adds; refusing by name
// is better than emitting a struct whose fields nothing yet writes.

// §8's `args`, as the host gave them — the one piece of the runtime that is *state*
// rather than code. The runtime's functions may be `static` in a shared header and
// duplicated per translation unit at no cost beyond size, but a copy of these per file
// would leave every file except the one holding `main` reading zero. So they are
// declared `extern` in the runtime and defined exactly once, beside `main`.
$decl runtime_state "int mpl_argc = 0;\nchar **mpl_argv = 0;\nmpl_fin *mpl_fins = 0;\nint64_t mpl_nfins = 0;\nint64_t mpl_capfins = 0;\nmpl_fun *mpl_exits = 0;\nint64_t mpl_nexits = 0;\nint64_t mpl_capexits = 0;\n"

$decl type_at $func ($decl ts T.tys.node, $decl i 0)
  $if ($and $call lt (-1, i) $call lt (i, $call alen (em_tyix)))
      ($call T.tval ($call at (em_tyix, i))) T.t_bot

// A struct's name is derived from the type's **content**, not from its position in
// §9.3's table. The index would do for one whole-program emit — one index per
// distinct type is the point of interning — but it makes the name depend on every
// other type in the program: interning one more type early renumbers everything
// after it, so two modules lowered separately would disagree about what `mpl_t7`
// is, and the emitted C changes under edits that have nothing to do with it.
// Hashing the structure gives a name two independent lowerings agree on, which is
// what any per-module or cached scheme needs first. A collision would be two
// conflicting definitions of one struct name, which `cc` rejects — see `hmod`.
// Both by the type's interned index, made once per program: `emit_program` sizes `em_hnum`
// and `em_tname` to its table beside `em_tyix`, which `type_at` reads, so an index names one
// type throughout. Built at each use they were 232k strings of a self-emit.
$decl em_hnum  $mut $alloc $call array (0, "")
$decl em_tname $mut $alloc $call array (0, "")
// What `memo` holds for `i`, "" for none yet (no name is empty), made by `mk` and kept.
$decl nm_memo $func ($decl memo $call array (0, ""), $decl i 0, $decl mk "") {
  $decl ok  $and $call lt (-1, i) $call lt (i, $call alen (memo))
  $decl w   $if ok ($do ($set ($call at (memo, i)) mk) ()) ()
  $decl ret mk
}.ret
$decl nm_held $func ($decl memo $call array (0, ""), $decl i 0)
  $if ($and $call lt (-1, i) $call lt (i, $call alen (memo))) ($call P.sval ($call at (memo, i)))
      ""
$decl ty_hnum $func ($decl ts T.tys.node, $decl i 0) {
  $decl h   $call nm_held (em_hnum, i)
  $decl ret $if ($call eq_str (h, ""))
      ($call nm_memo (em_hnum, i,
          $call int_to_str ($call T.hash_of ($call T.tval ($call type_at (ts, i)))))) h
}.ret
$decl ty_name $func ($decl ts T.tys.node, $decl i 0) {
  $decl h   $call nm_held (em_tname, i)
  $decl ret $if ($call eq_str (h, ""))
      ($call nm_memo (em_tname, i, $call concat ("mpl_t", $call ty_hnum (ts, i)))) h
}.ret

// A type's C spelling, by its interned index — the index is the struct's name,
// which is the whole point of interning (§5.1: one index per distinct type).
$fwd c_type

$decl c_scalar $func ($decl st proto_est, $decl t T.proto_ty)
  $if ($call T.same (t, T.t_int))   "int64_t"
  ($if ($call T.same (t, T.t_float)) "double"
  ($if ($call T.same (t, T.t_u8))   "uint8_t"
  ($if ($or $call T.same (t, T.t_bool) $or $call T.same (t, T.t_true) $call T.same (t, T.t_false))
       "int64_t"
       ($if ($call T.same (t, T.t_str))  "mpl_str"
       ($if ($or $call T.same (t, T.t_unit) $call T.same (t, T.t_bot))  "int64_t" {
         $decl e   $call eerr (st, $call concat ("cannot emit the type ", $call T.show (t)))
         $decl ret "int64_t"
       }.ret)))))

// A signature or layout part that was never interned: a function value and a trait object
// have one C type whatever their type (§7.3, §6) — including a trait closed into a μ
// (TRAITS.md, design point 7), whose members name it and so were not interned when the μ
// was. A scalar is spelled without the table. Anything else has a struct name only the
// table gives, and spelling it `int64_t` was a call through the wrong signature — `cc`
// caught a block passed that way, and a union of the same size would not be caught — or
// a union member laid out as a word (`opt_unread.mpl`), so it is reported.
$decl miss_ctype $func ($decl st proto_est, $decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "trait"} "mpl_tobj", $case {$prop tag "func"} "mpl_fun",
                      $case t ($call c_scalar (st, t)))
}.ret

$decl c_type $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t   $call type_at (ts, i)
  $decl ret $match t (
      // §7.2: a block is a C struct in `$decl` order.
      $case {$prop tag "block"} ($call ty_name (ts, i)),
      // §5.5's `μ` is laid out as its unrolling, under its own index's name:
      // one struct however the type was spelled, which is what makes the
      // index a C struct name at all.
      // A μ around a trait (TRAITS.md, design point 7) is a trait object like any other.
      $case {$prop tag "rec"}
        $if ($call T.is_trait ($call T.unroll (t))) "mpl_tobj" ($call ty_name (ts, i)),
      // §7.2: "Groups are laid out elementwise" — a struct whose members
      // have positions instead of names, which is what `.n` indexes.
      $case {$prop tag "group"} ($call ty_name (ts, i)),
      // §4.8: "at runtime an overload *is* that group", laid out as one.
      $case {$prop tag "over"} ($call ty_name (ts, i)),
      // §7.5: a value of union type carries a discriminator, and that is the
      // only construct that reads it (§4.7). Except `Bool` — §3.2 makes it
      // the union `true | false`, but its discriminator *is* its value, which
      // is what lets `$if` take one as a condition.
      $case {$prop tag "union"}
        $if ($call T.same (t, T.t_bool)) "int64_t" ($call ty_name (ts, i)),
      // §7.3: every function value has the same shape, which is what lets a
      // function-typed slot have a size at all (§7.2).
      $case {$prop tag "func"} "mpl_fun",
      // §7.2: a trait object is two pointers whatever its trait — the referent and its
      // implementation's table — so one C type serves them all, as `mpl_fun` does.
      $case {$prop tag "trait"} "mpl_tobj",
      // §4.12: props have no layout, so a `with` is laid out as its base.
      $case {$prop tag "with"} {
        $decl f    $call find_ty (ts, t.base)
        $decl ret2 $if f.hit ($call c_type (st, ts, f.id)) {
          $decl e    $call eerr (st, "an $impl's base type that was never interned")
          $decl ret3 "int64_t"
        }.ret3
      }.ret2,
      // §8's `const [T]` is laid out as `[T]`, and named as it, so the one coerces to the
      // other as the same C type (`emit_inject`'s `same_c`); lowering interned it beside.
      $case {$prop tag "array"} $if ($call eq_str (t.qual, "")) ($call ty_name (ts, i)) {
        $decl f    $call find_ty (ts, $call T.t_array ($call T.tval (t.elem)))
        $decl ret2 $if f.hit ($call ty_name (ts, f.id)) ($call ty_name (ts, i))
      }.ret2,
      // §7.4: `&T` and `&mut T` are thin pointers.
      $case {$prop tag "ref"} {
        $decl f $call find_ty (ts, t.inner)
        $decl ret2 $if f.hit ($call concat ($call c_type (st, ts, f.id), " *")) {
          $decl e    $call eerr (st, "a reference to a type that was never interned")
          $decl ret3 "int64_t *"
        }.ret3
      }.ret2,
      $case t ($call c_scalar (st, t))
    )
}.ret

// §8's arithmetic and comparisons, as C operators. Everything else in the root
// block needs a runtime this slice does not emit.
$decl prim_op $func ($decl n "")
  $if ($call eq_str (n, "add")) "+"
  ($if ($call eq_str (n, "sub")) "-"
  ($if ($call eq_str (n, "mul")) "*"
  ($if ($call eq_str (n, "div")) "/"
  ($if ($call eq_str (n, "mod")) "%"
  ($if ($call eq_str (n, "lt")) "<"
  ($if ($or $call eq_str (n, "eq_int") $call eq_str (n, "eq_float")) "=="
  ($if ($call eq_str (n, "band")) "&"
  ($if ($call eq_str (n, "bor"))  "|"
  ($if ($call eq_str (n, "bxor")) "^"
       "")))))))))

// §8's unary intrinsics that are C operators: a prefix, applied to one temporary.
$decl prim_un $func ($decl n "")
  $if ($call eq_str (n, "neg")) "-"
  ($if ($call eq_str (n, "to_float")) "(double)"
  ($if ($call eq_str (n, "of_u8")) "(int64_t)"
       ""))

// §8's arithmetic is overloaded over `Int` and `Float` (and `eq`, `to_str` and
// `to_int` over more), so the C an intrinsic call becomes depends on which candidate
// lowering chose — read off the callee's type, whose first parameter says. The
// bootstrap's monomorphic names map to themselves.
$decl prim_kind $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "func"} {
    $decl ps  $call T.tys.val (t.params)
    $decl p0  $match ps ($case {$prop tag "cons"} ($call T.tval (ps.head)), $case ps T.t_unit)
    $decl ret $if ($call T.same (p0, T.t_float)) "f" ($if ($call T.same (p0, T.t_str)) "s" "")
  }.ret,
  $case t ""
)

$decl is_iarith $func ($decl n "")
  $or $or $call eq_str (n, "add") $call eq_str (n, "sub")
      $or $or $call eq_str (n, "mul") $call eq_str (n, "div")
      $or $call eq_str (n, "mod") $call eq_str (n, "neg")

// §8's explicit `Int` arithmetic and shifts, each a runtime call `mpl_<name>`.
$decl is_xarith $func ($decl n "")
  $or $or $or $call eq_str (n, "add_wrap") $call eq_str (n, "sub_wrap")
      $or $call eq_str (n, "mul_wrap") $call eq_str (n, "add_sat")
    $or $or $call eq_str (n, "sub_sat") $call eq_str (n, "mul_sat")
      $or $call eq_str (n, "shl") $call eq_str (n, "shr")

$decl prim_resolve $func ($decl n "", $decl k "")
  $if ($call eq_str (n, "eq"))
      ($if ($call eq_str (k, "f")) "eq_float" ($if ($call eq_str (k, "s")) "eq_str" "eq_int"))
  ($if ($call eq_str (n, "to_str")) ($if ($call eq_str (k, "f")) "float_to_str" "int_to_str")
  ($if ($call eq_str (n, "to_int")) ($if ($call eq_str (k, "f")) "float_to_int" "str_to_int")
  ($if ($and $call eq_str (n, "mod") $call eq_str (k, "f")) "fmod"
  // §3.1: on `Int`, overflow (and §8's division by zero) panics, so these are the
  // runtime's checked calls rather than C's operators.
  ($if ($and $call eq_str (k, "") $call is_iarith (n)) ($call concat ("int_", n))
       n))))

// The wrapper an intrinsic named as a *value* points at (§7.3), by candidate — ""
// for one that has none.
$decl prim_wrap $func ($decl n "", $decl k "") {
  $decl r   $call prim_resolve (n, k)
  $decl f   $call eq_str (k, "f")
  $decl ret $if ($call eq_str (r, "eq_float")) "mpl_fnf_eq"
      ($if ($call eq_str (r, "eq_str")) "mpl_fns_eq"
      ($if ($call eq_str (r, "fmod")) "mpl_fnf_mod"
      ($if ($call eq_str (r, "float_to_str")) "mpl_fnf_to_str"
      ($if ($call eq_str (r, "int_to_str")) "mpl_fn_to_str"
      ($if ($call is_iarith (n)) ($call concat ($if f "mpl_fnf_" "mpl_fn_", n))
      ($if ($call is_xarith (n)) ($call concat ("mpl_fn_", n))
      ($if ($or $call not ($call eq_str ($call prim_op (r), ""))
                $call not ($call eq_str ($call prim_un (r), "")))
          ($call concat ($if f "mpl_fnf_" "mpl_fn_", r))
          "")))))))
}.ret

// §7.2: the layout is the `$decl` order, and props occupy no space — so the
// struct is exactly the fields, named by position rather than by their morphl
// names, which need not be C identifiers.
$decl emit_fields $func ($decl st proto_est, $decl ts T.tys.node, $decl fs T.fields.node,
                         $decl i 0) $match fs (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, fs.head.ty)
    $decl d $call say (st, $call concat (" ",
        $call concat ($if f.hit ($call c_type (st, ts, f.id)) ($call miss_ctype (st, fs.head.ty)),
        $call concat (" f", $call concat ($call int_to_str (i), ";")))))
    $decl ret $call emit_fields (st, ts, fs.tail, $call add (i, 1))
  }.ret,
  $case fs ()
)

$decl emit_members $func ($decl st proto_est, $decl ts T.tys.node, $decl ms T.tys.node,
                          $decl i 0) $match ms (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, ms.head)
    $decl d $call say (st, $call concat (" ",
        $call concat ($if f.hit ($call c_type (st, ts, f.id)) ($call miss_ctype (st, ms.head)),
        $call concat (" m", $call concat ($call int_to_str (i), ";")))))
    $decl ret $call emit_members (st, ts, ms.tail, $call add (i, 1))
  }.ret,
  $case ms ()
)

$decl eval_ints $func ($decl x IR.ints.node) x

$decl mem_int $func ($decl xs IR.ints.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head, i)) true ($call mem_int ($call IR.ints.val (xs.tail), i)),
  $case xs false
)

$decl mem_int_e $func ($decl xs IR.ints.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head, i)) true ($call mem_int_e (xs.tail, i)),
  $case xs false
)
// A member of a contified group has no definition of its own — the group
// function holds its body and the wrapper carries its name (§6a).
$decl in_a_group $func ($decl gs IR.groups.node, $decl i 0) $match gs (
  $case {$prop tag "cons"}
    $if ($call mem_int_e ($call IR.ints.val (gs.head.members), i)) true
        ($call in_a_group ($call IR.groups.val (gs.tail), i)),
  $case gs false
)

// Which types get a C struct of their own.
$decl is_structy $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "block"} true,
  // §8's array is a pointer and a length, like §3.1's `Str` — one struct per
  // element type, because `at` has to index it and C needs the element's size.
  // A `const [T]` is `[T]`'s, which `c_type` names it as.
  $case {$prop tag "array"} $call eq_str (t.qual, ""),
  // §3.2 makes `Bool` the union `true | false`, but its discriminator *is* its
  // value, so it stays an `int64_t` and gets no struct.
  $case {$prop tag "union"} ($call not ($call T.same (t, T.t_bool))),
  $case {$prop tag "rec"}   true,
  $case {$prop tag "group"} true,
  $case {$prop tag "over"}  true,
  $case t false
)

// §5.5 makes `μR. B(R)` and its one-step unrolling the same type, and the checker treats
// them so — which is why a value of one is assigned to a slot of the other. But they are
// distinct *terms*, so `T.same` separates them and `intern` gives them two indices, and two
// C structs for one type is what `cc` refuses. So a `μ` has no struct of its own: its name
// is a `typedef` of its unrolling's struct, which is the truth and costs nothing, since the
// unrolling's members and their order are the `μ`'s. Two `μ`s with one unrolling share it.
//
// The struct is named by the unrolling's content, whether or not the table holds the
// unrolling as an entry: when it does not, the `μ` declares and defines it under that name
// itself (`em_ftags`, `em_dtags`). It used to be whichever of the pair the table held whose
// name sorted first, so an output's declarations depended on the program — `str.c` named a
// `μ` that was a `typedef` in one program and a struct in another (INCREMENTAL.md 3c).
$decl is_rec $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "rec"} true,
  $case t false
)
// The struct a `μ` entry is laid out as, or "" for a type that is its own.
$decl rec_tag $func ($decl t T.proto_ty)
  $if ($call is_rec (t))
      ($if ($call T.has_var (t, 0)) "" {
        $decl u    $call T.unroll (t)
        $decl ret2 $if ($and $call is_structy (u) $call not ($call is_rec (u)))
                       ($call concat ("mpl_t", $call int_to_str ($call T.hash_of (u)))) ""
      }.ret2)
      ""
$decl in_bucket $func ($decl t T.proto_ty) $call IR.hx_scan ($call hb_at (t), t, false, 0)
// Whether the table holds `u` as an entry.
$decl in_table $func ($decl u T.proto_ty) ($call in_bucket (u)).hit

// Every struct is declared before any is defined, so a field that is a
// *pointer* to one needs nothing else — §5.5 makes every recursive edge a
// pointer, which is what keeps the definitions themselves acyclic.
// One entry's forward declaration, and a `μ`'s unrolling's when no entry is that (`rec_tag`).
// Split out of the walk below, which covers the whole type table: §7.7 makes a call inside a
// block a real frame.
$decl emit_fwd1 $func ($decl st proto_est, $decl all T.tys.node, $decl t0 T.proto_ty,
                       $decl i 0) {
  $decl t $call T.tval (t0)
  $decl ret $if ($call is_structy (t)) {
    $decl nm $call ty_name (all, i)
    $decl tg $call rec_tag (t)
    $decl sn $if ($call eq_str (tg, "")) nm tg
    $decl d0 $call say (st, $call concat ("typedef struct ", $call concat (sn,
                 $call concat (" ", $call concat (nm, ";\n")))))
    $decl mk $call mark (st, "f", nm)
    $decl u  $call T.unroll (t)
    $decl hu $call T.hash_of (u)
    $decl ret2 $if ($or $call eq_str (tg, "")
                    $or $call in_table (u) $call IR.ix_has ($call IR.tval_trie (em_ftags), hu)) () {
      $decl w    $set em_ftags ($call IR.ix_own ($call IR.tval_trie (em_ftags), hu, u))
      $decl d1   $call say (st, $call concat ("typedef struct ", $call concat (tg,
                     $call concat (" ", $call concat (tg, ";\n")))))
      $decl ret3 $call mark (st, "f", tg)
    }.ret3
  }.ret2
      ()
}.ret

$decl emit_fwds $func ($decl st proto_est, $decl all T.tys.node, $decl ts T.tys.node,
                       $decl i 0) $match ts (
  $case {$prop tag "cons"}
    $do ($call emit_fwd1 (st, all, ts.head, i))
        ($call emit_fwds (st, all, $call T.tys.val (ts.tail), $call add (i, 1))),
  $case ts ()
)

$decl mark_emitted $func ($decl st proto_est, $decl i 0) {
  $decl m   $set st.emitted ($call IR.ix_own ($call IR.tval_trie (st.emitted), i, T.t_bot))
  $decl ret 0
}.ret

$fwd emit_struct_at

// A type this one contains *by value*, so it has to be defined first. A `ref`
// is not one: it is a pointer, and the forward declaration covers it.
$decl emit_dep_tys $func ($decl st proto_est, $decl all T.tys.node, $decl xs T.tys.node)
  $match xs (
    $case {$prop tag "cons"} {
      $decl f   $call find_ty (all, xs.head)
      $decl d   $if f.hit ($call emit_struct_at (st, all, f.id)) 0
      $decl ret $call emit_dep_tys (st, all, $call T.tys.val (xs.tail))
    }.ret,
    $case xs 0
  )

$decl emit_dep_flds $func ($decl st proto_est, $decl all T.tys.node, $decl xs T.fields.node)
  $match xs (
    $case {$prop tag "cons"} {
      $decl f   $call find_ty (all, xs.head.ty)
      $decl d   $if f.hit ($call emit_struct_at (st, all, f.id)) 0
      $decl ret $call emit_dep_flds (st, all, $call T.fields.val (xs.tail))
    }.ret,
    $case xs 0
  )

$decl emit_gfields $func ($decl st proto_est, $decl ts T.tys.node, $decl xs T.tys.node,
                          $decl i 0) $match xs (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, xs.head)
    $decl d $call say (st, $call concat (" ",
        $call concat ($if f.hit ($call c_type (st, ts, f.id)) ($call miss_ctype (st, xs.head)),
        $call concat (" f", $call concat ($call int_to_str (i), ";")))))
    $decl ret $call emit_gfields (st, ts, xs.tail, $call add (i, 1))
  }.ret,
  $case xs ()
)

$decl emit_group_struct $func ($decl st proto_est, $decl all T.tys.node,
                               $decl its T.tys.node, $decl nm "") {
  $decl d $call emit_dep_tys (st, all, its)
  $decl h $call say (st, $call concat ("struct ", $call concat (nm,
               $call concat (" {", $if ($call T.tys.is_nil (its)) " char unit;" ""))))
  $decl f   $call emit_gfields (st, all, its, 0)
  $decl ret $call say (st, " };\n")
  $decl mk  $call mark (st, "d", nm)
}.ret

$decl emit_block_struct $func ($decl st proto_est, $decl all T.tys.node,
                               $decl fs T.fields.node, $decl nm "") {
  $decl d $call emit_dep_flds (st, all, fs)
  $decl h $call say (st, $call concat ("struct ", $call concat (nm,
               $call concat (" {", $if ($call T.fields.is_nil (fs)) " char unit;" ""))))
  $decl f   $call emit_fields (st, all, fs, 0)
  $decl ret $call say (st, " };\n")
  $decl mk  $call mark (st, "d", nm)
}.ret

// §7.5's discriminator plus the members, which is what `$match` tests and
// nothing else reads.
$decl emit_union_struct $func ($decl st proto_est, $decl all T.tys.node,
                               $decl ms T.tys.node, $decl nm "") {
  $decl d $call emit_dep_tys (st, all, ms)
  $decl h $call say (st, $call concat ("struct ", $call concat (nm,
               " { int64_t tag; union {")))
  $decl m   $call emit_members (st, all, ms, 0)
  $decl ret $call say (st, " } u; };\n")
  $decl mk  $call mark (st, "d", nm)
}.ret

// §8's array: a pointer to the elements and a count. The element is *behind*
// the pointer, so — unlike a block's fields — this embeds nothing and needs
// only the element's forward declaration, which `emit_fwds` has already made.
$decl emit_array_struct $func ($decl st proto_est, $decl all T.tys.node,
                               $decl el T.proto_ty, $decl nm "") {
  $decl f  $call find_ty (all, el)
  $decl et $if f.hit ($call c_type (st, all, f.id)) ($call miss_ctype (st, el))
  $decl ret  $call say (st, $call concat ("struct ", $call concat (nm,
               $call concat (" { ", $call concat (et, " *p; int64_t n; };\n")))))
  $decl mk   $call mark (st, "d", nm)
}.ret

// Marked *before* the dependencies are walked, which is what stops a cycle —
// and §5.5's guardedness is why marking early cannot emit a type before
// something it embeds: every recursive edge is a pointer, so it is not an
// embedding.
$decl emit_layout $func ($decl st proto_est, $decl all T.tys.node, $decl t T.proto_ty,
                         $decl nm "") $match t (
  $case {$prop tag "block"} ($call emit_block_struct (st, all, $call T.fields.val (t.fields), nm)),
  $case {$prop tag "group"} ($call emit_group_struct (st, all, $call T.tys.val (t.items), nm)),
  $case {$prop tag "over"}  ($call emit_group_struct (st, all, $call T.tys.val (t.cands), nm)),
  // A `const [T]` has `[T]`'s struct (`c_type`).
  $case {$prop tag "array"}
    $if ($call eq_str (t.qual, "")) ($call emit_array_struct (st, all, $call T.tval (t.elem), nm))
        (),
  $case {$prop tag "union"}
    $if ($call T.same (t, T.t_bool)) ()
        ($call emit_union_struct (st, all, $call T.tys.val (t.members), nm)),
  $case t ()
)
$decl emit_struct_at $func ($decl st proto_est, $decl all T.tys.node, $decl i 0)
  $if ($call IR.ix_has ($call IR.tval_trie (st.emitted), i)) () {
    $decl t  $call T.tval ($call type_at (all, i))
    $decl m  $call mark_emitted (st, i)
    $decl tg $call rec_tag (t)
    // A `μ` laid out as its unrolling (`rec_tag`) defines nothing of its own: the unrolling's
    // entry does, or, when the table holds none, the first `μ` to need it does, under its name.
    // A type still holding a §5.5 placeholder was derived in a type-only position (§5.7) whose
    // tree was discarded — it is in the table only because interning is unconditional, and
    // nothing at run time has it. Skipped rather than failed on; `c_type` still refuses it if
    // something live turns out to name it.
    $decl d  $if ($call not ($call eq_str (tg, ""))) {
        $decl u    $call T.unroll (t)
        $decl f    $call in_bucket (u)
        $decl hu   $call T.hash_of (u)
        $decl ret2 $if f.hit ($call emit_struct_at (st, all, f.id))
            ($if ($call IR.ix_has ($call IR.tval_trie (em_dtags), hu)) ()
                 ($do ($set em_dtags ($call IR.ix_own ($call IR.tval_trie (em_dtags), hu, u)))
                      ($call emit_layout (st, all, u, tg))))
      }.ret2
      ($if ($call T.has_var (t, 0)) () ($match t (
        // §5.5: a `μ` whose unrolling has no struct of its own (`rec_tag`) is laid out as
        // that unrolling, under its own name.
        $case {$prop tag "rec"} {
          $decl u    $call T.unroll (t)
          $decl ret2 $match u (
              $case {$prop tag "block"}
                ($call emit_block_struct (st, all, $call T.fields.val (u.fields),
                    $call ty_name (all, i))),
              $case {$prop tag "union"}
                ($call emit_union_struct (st, all, $call T.tys.val (u.members),
                    $call ty_name (all, i))),
              $case u ()
            )
        }.ret2,
        $case t ($call emit_layout (st, all, t, $call ty_name (all, i))))))
    $decl ret ()
  }.ret

$decl emit_defs $func ($decl st proto_est, $decl ts T.tys.node, $decl all T.tys.node,
                       $decl i 0) $match ts (
  $case {$prop tag "cons"}
    $do ($call emit_struct_at (st, all, i))
        ($call emit_defs (st, $call T.tys.val (ts.tail), all, $call add (i, 1))),
  $case ts ()
)

$decl emit_structs $func ($decl st proto_est, $decl ts T.tys.node, $decl all T.tys.node,
                          $decl i 0)
  $do ($call emit_fwds (st, ts, ts, 0)) ($call emit_defs (st, ts, all, 0))

$decl join_args $func ($decl xs strs.node, $decl acc "", $decl first P.boolean) $match xs (
  $case {$prop tag "cons"}
    $call join_args (xs.tail, $call concat (acc, $call concat ($if first "" ", ", xs.head)), false),
  $case xs acc
)

// `  <dest> = <rhs>;` — the shape of almost every line this backend emits.
// Deep `$call concat` nesting is how the paren counts go wrong.
$decl assign $func ($decl st proto_est, $decl dest "", $decl rhs "")
  $call say_ps (st, $call strs.cons ("  ", $call strs.cons (dest, $call strs.cons (" = ",
      $call strs.cons (rhs, $call semi ())))))
// The same with the right-hand side as pieces, `semi` last.
$decl assign_ps $func ($decl st proto_est, $decl dest "", $decl ps strs.node)
  $call say_ps (st, $call strs.cons ("  ", $call strs.cons (dest, $call strs.cons (" = ", ps))))

// An argument list's pieces on `acc`, newest first: each after a comma, but the first when
// `first`.
$decl args_rev $func ($decl as strs.node, $decl acc strs.node, $decl first P.boolean) $match as (
  $case {$prop tag "cons"}
    $call args_rev (as.tail, $call strs.cons (as.head, $if first acc ($call strs.cons (", ", acc))),
        false),
  $case as acc
)
// `acc` (newest first), the argument list and `)`, then `tl`, in order. `acc` and `tl` are
// fresh; `as` is only read.
$decl args_ps $func ($decl acc strs.node, $decl as strs.node, $decl first P.boolean,
                     $decl tl strs.node)
  $call strs.rev_free ($call strs.cons (")", $call args_rev (as, acc, first)), tl)

// §8's intrinsics are C functions of their own and take no environment.
$decl prim_ps $func ($decl f "", $decl as strs.node, $decl tl strs.node)
  $call args_ps ($call strs.cons ("(", $call strs.cons (f, strs.nil)), as, true, tl)

// Through a closure: cast the code pointer to the signature the call site
// knows, and hand it the environment the pair carries.
// §6a: filling the pending block instead of making the call. The arguments are
// already in temporaries (`emit_args` put them there), so nothing can clobber
// anything; `mpl_tc` goes last so a partly-filled block is never live. The
// destination is assigned a zero of its own type because the caller's `return`
// will hand it back and nothing may read it — a compound literal, which is valid
// for a struct and for a machine word alike.
$decl tc_stores $func ($decl st proto_est, $decl m "", $decl as strs.node, $decl k 0) $match as (
  $case {$prop tag "cons"} {
    $decl d $call say (st, $call concat ("  ", $call concat (m,
        $call concat ("a", $call concat ($call int_to_str (k),
        $call concat (" = ", $call concat (as.head, ";\n")))))))
    $decl ret $call tc_stores (st, m, as.tail, $call add (k, 1))
  }.ret,
  $case as ()
)

$decl emit_report $func ($decl st proto_est, $decl ts T.tys.node, $decl fv "",
                         $decl as strs.node, $decl dest "", $decl cty 0, $decl rty 0) {
  $decl h  $call ty_hnum (ts, cty)
  $decl m  $call concat ("((mpl_tcs", $call concat (h, " *)mpl_tc_args)->"))
  $decl d0 $call tc_stores (st, m, as, 0)
  $decl d1 $call say (st, $call concat ("  mpl_tc_fn = ", $call concat (fv, ";\n")))
  $decl d2 $call say (st, $call concat ("  mpl_tc_call = mpl_tcc", $call concat (h, ";\n")))
  $decl d3 $call say (st, "  mpl_tc = 1;\n")
  $decl ret  $call assign (st, dest, $call concat ("(",
               $call concat ($call c_type (st, ts, rty), "){0}")))
}.ret

$decl indirect_ps $func ($decl sig "", $decl fv "", $decl as strs.node, $decl tl strs.node)
  $call args_ps ($call strs.cons (".env", $call strs.cons (fv, $call strs.cons (".code)(",
      $call strs.cons (fv, $call strs.cons (sig, $call strs.cons ("(", strs.nil)))))),
      as, false, tl)

// A morphl function does, even called directly: §7.3 gives every function the
// same shape so that an indirect call can supply its own.
$decl call_ps $func ($decl f "", $decl as strs.node, $decl tl strs.node)
  $call args_ps ($call strs.cons ("(NULL", $call strs.cons (f, strs.nil)), as, false, tl)

$decl prim_fn $func ($decl n "")
  $if ($call eq_str (n, "concat"))     "mpl_concat"
  ($if ($call eq_str (n, "concat_all")) "mpl_concat_all"
  ($if ($call eq_str (n, "eq_str"))    "mpl_str_eq"
  ($if ($call eq_str (n, "len"))       "mpl_len"
  ($if ($call eq_str (n, "slice"))     "mpl_slice"
  ($if ($call eq_str (n, "byte"))      "mpl_byte"
  ($if ($call eq_str (n, "int_to_str")) "mpl_int_to_str"
  ($if ($call eq_str (n, "float_to_str")) "mpl_float_to_str"
  ($if ($call eq_str (n, "fmod"))      "mpl_fmod"
  ($if ($call eq_str (n, "int_add"))   "mpl_iadd"
  ($if ($call eq_str (n, "int_sub"))   "mpl_isub"
  ($if ($call eq_str (n, "int_mul"))   "mpl_imul"
  ($if ($call eq_str (n, "int_div"))   "mpl_idiv"
  ($if ($call eq_str (n, "int_mod"))   "mpl_imod"
  ($if ($call eq_str (n, "int_neg"))   "mpl_ineg"
  ($if ($call is_xarith (n))           ($call concat ("mpl_", n))
  ($if ($call eq_str (n, "raw_alloc")) "mpl_raw_alloc"
  ($if ($call eq_str (n, "raw_free"))  "mpl_raw_free"
  ($if ($call eq_str (n, "raw_free_n")) "mpl_raw_free_n"
  ($if ($call eq_str (n, "raw_defer_at")) "mpl_raw_defer_at"
  ($if ($call eq_str (n, "at_exit"))   "mpl_at_exit"
  ($if ($call eq_str (n, "print"))     "mpl_print"
  ($if ($call eq_str (n, "eprint"))    "mpl_eprint"
  ($if ($call eq_str (n, "errno"))     "mpl_errno"
  ($if ($call eq_str (n, "panic"))     "mpl_panic_str"
  ($if ($call eq_str (n, "exit"))      "mpl_exit"
  ($if ($call eq_str (n, "to_u8"))     "mpl_to_u8"
  ($if ($call eq_str (n, "view"))      "mpl_view"
       "")))))))))))))))))))))))))))

// A morphl `Str` is bytes, not a C string: it may hold a NUL, a quote or a
// newline, and it is not terminated. Every byte goes out as a three-digit
// octal escape — `\x` would be wrong, because C lets a hex escape run on into
// the next character if that happens to be a hex digit.
// Made once per byte (`oct_tab`): made per use it was 378k strings of a self-emit.
$decl oct3_mk $func ($decl b 0)
  $call concat ("\\", $call concat ($call int_to_str ($call div (b, 64)),
      $call concat ($call int_to_str ($call mod ($call div (b, 8), 8)),
                    $call int_to_str ($call mod (b, 8)))))
$decl oct_fill $func ($decl a $call array (0, ""), $decl i 0)
  $if ($call lt (i, 256)) ($do ($set ($call at (a, i)) ($call oct3_mk (i)))
                               ($call oct_fill (a, $call add (i, 1)))) a
$decl oct_tab $call oct_fill ($call array (256, ""), 0)
$decl oct3 $func ($decl b 0) $call P.sval ($call at (oct_tab, b))

// Collected and joined once (`P.join_chunks`), never appended: a left fold over `concat`
// copies O(L n) for an L-byte literal, and the runtime's own text is one, so this was
// 116 MB of a self-emit's 2.5 GB (PERF.md).
// The pieces are `oct_tab`'s, so only the list's cells are given back.
$decl c_bytes_on $func ($decl s "", $decl i 0, $decl acc strs.node)
  $if ($call not ($call lt (i, $call len (s)))) acc ($call c_bytes_on (s, $call add (i, 1),
      $call strs.cons ($call oct3 ($call byte (s, i)), acc)))
$decl joined_free $func ($decl xs strs.node) {
  $decl ret $call P.join_chunks (xs)
  $decl fr  $call strs.free (xs)
}.ret
$decl c_bytes $func ($decl s "", $decl i 0, $decl acc strs.node)
  $call joined_free ($call c_bytes_on (s, i, acc))

$decl c_str_lit $func ($decl s "")
  $call joined_free ($call strs.cons ("}", $call strs.cons ($call int_to_str ($call len (s)),
      $call strs.cons ("\", ", $call c_bytes_on (s, 0, $call strs.cons ("(mpl_str){\"",
      strs.nil))))))

// ------------------------------------------------------------- expressions

$fwd emit_expr

// ------------------------------------------------------------- `#line` (`mplc -g`)
//
// Lowering notes the line of each item and each function body against the node it lowered to,
// and emit writes `#line <n> "<file>"` in front of that node's statements, so a debugger, a
// sanitizer or `perf` names the `.mpl` line. A directive is written at every noted node, even
// one on the line before it: a function is emitted wherever its turn comes, so the C lines
// before its first node, and the ones after the last, follow whatever line stood last.
$decl lines_lo $func ($decl xs IR.lnotes.node, $decl lo 0, $decl hi 0) $match xs (
  $case {$prop tag "cons"}
    $call lines_lo ($call IR.lnotes.val (xs.tail),
        $if ($call lt (xs.head.id, lo)) xs.head.id lo,
        $if ($call lt (hi, xs.head.id)) xs.head.id hi),
  $case xs { $decl low lo  $decl high hi }
)
// The first note of a node wins: the notes come oldest first, and a node's own line (lowering's
// `lower_noted`) is noted before the line of the item or function it is the whole of.
$decl line_put $func ($decl x IR.proto_lnote, $decl b 0, $decl ln ($call array (0, 0)),
                      $decl fl ($call array (0, ""))) {
  $decl k   $call sub (x.id, b)
  $decl ret $if ($call eq_int ($call P.ival ($call at (ln, k)), 0))
                ($do ($set ($call at (ln, k)) x.line) ($do ($set ($call at (fl, k)) x.file) ())) ()
}.ret
// A tail call per note, of which a large program has hundreds of thousands (§7.7).
$decl lines_fill $func ($decl xs IR.lnotes.node, $decl b 0, $decl ln ($call array (0, 0)),
                        $decl fl ($call array (0, ""))) $match xs (
  $case {$prop tag "cons"} $do ($call line_put (xs.head, b, ln, fl))
      ($call lines_fill ($call IR.lnotes.val (xs.tail), b, ln, fl)),
  $case xs ()
)
$decl lines_set $func ($decl xs IR.lnotes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl r    $call lines_lo (xs, xs.head.id, xs.head.id)
    $decl n    $call add ($call sub (r.high, r.low), 1)
    $decl ln   $call array (n, 0)
    $decl fl   $call array (n, "")
    $decl f    $call lines_fill (xs, r.low, ln, fl)
    $decl ret2 $do ($set em_lbase r.low) ($do ($set em_lnum ln) ($do ($set em_lfile fl)
                   ($do ($set em_lgo true) ($do ($set em_lnow 0) ($do ($set em_bol true) ())))))
  }.ret2,
  $case xs $do ($set em_lgo false) ($do ($set em_lnum $call array (0, 0))
               ($do ($set em_lfile $call array (0, "")) ()))
)
// Node `id`'s line made the one being emitted, if lowering noted it (`say_lined` writes it).
$decl line_at $func ($decl st proto_est, $decl id 0)
  $if ($call P.bval (em_lgo)) {
    $decl k    $call sub (id, $call P.ival (em_lbase))
    $decl n    $call alen (em_lnum)
    $decl ln   $if ($and $call not ($call lt (k, 0)) $call lt (k, n))
                   ($call P.ival ($call at (em_lnum, k))) 0
    $decl ret2 $if ($call lt (0, ln))
        ($do ($set em_lnow ln) ($do ($set em_lfnow ($call P.sval ($call at (em_lfile, k)))) ()))
        ()
  }.ret2 ()
// No line is being emitted: what follows is not a node's. It is marked as the compiler's,
// `<mplc>`, since the C lines after a directive would otherwise count on from its line.
$decl line_off $func ($decl st proto_est)
  $if ($call lt (0, $call P.ival (em_lnow))) {
    $decl z    $set em_lnow 0
    $decl b    $if ($call P.bval (em_bol)) () ($call say (st, "\n"))
    $decl ret2 $call say (st, "#line 1 \"<mplc>\"\n")
  }.ret2 ()

// Declare a temporary of the right type and emit `e` into it. Typed, because a
// reference is a pointer and a block is a struct — `int64_t` stopped being the
// answer two slices ago.
// §7.4: using a value where a supertype is expected costs a copy, and when the
// supertype is a union that copy is §7.5's discriminated value. Lowering leaves
// this to the backend, which has both types in the tree.
$decl member_index $func ($decl ms T.tys.node, $decl t T.proto_ty, $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call T.same (ms.head, t)) i ($call member_index (ms.tail, t, $call add (i, 1))),
  $case ms -1
)

// The member a value *belongs in*: §3.6's most specific member (`T.inject_slot`) — its own
// type if that is a member, otherwise the one member it is a subtype of that is below every
// other it is a subtype of. -2 is the ambiguous case, which `emit_inject` reports.
$decl member_slot $func ($decl ms T.tys.node, $decl t T.proto_ty) $call T.inject_slot (ms, t)

$decl block_is $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "block"} true, $case t false)
}.ret

$decl block_fields $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} ($call T.fields.val (t.fields)),
      $case t T.fields.nil
    )
}.ret

// A union's members, after §5.5's unrolling. Empty when the type is not one.
$decl union_members $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "union"} ($call T.tys.val (t.members)),
      $case t T.tys.nil
    )
}.ret

// The function-pointer type a call through a closure is cast to. §7.3 gives
// every function the same value shape, so the signature has to come from the
// static type at the call site — which is exactly what it is for.

$decl sig_params $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                        $decl acc "") $match ps (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, ps.head)
    $decl ret $call sig_params (st, ts, $call T.tys.val (ps.tail),
                $call concat (acc, $call concat (", ",
                    $if f.hit ($call c_type (st, ts, f.id)) ($call miss_ctype (st, ps.head)))))
  }.ret,
  $case ps acc
)

$decl fn_sig $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t $call type_at (ts, i)
  $decl ret $match t (
      $case {$prop tag "func"} {
        $decl rf $call find_ty (ts, t.result)
        $decl ret2  $call concat ("(", $call concat (
            $if rf.hit ($call c_type (st, ts, rf.id)) ($call miss_ctype (st, t.result)),
            $call concat ("(*)(void *",
            $call concat ($call sig_params (st, ts, $call T.tys.val (t.params), ""),
                          "))"))))
      }.ret2,
      $case t "(int64_t(*)(void *))"
    )
}.ret

// §7.4, where both sides are unions: `<A,B>` used where `<A,B,C>` is expected.
// The two agree on the *members* and disagree on the positions — §3.6 makes a
// union a set, so nothing fixes an order across two of them — and §7.5 makes
// the position the discriminator. So the coercion is a re-tag: one `case` per
// source member, writing the target's discriminator and moving the payload
// across.
//
// `boolish` is §3.2's exception. `Bool` is the union `true | false` but its
// discriminator *is* its value, so there is no `.tag` to read and no payload
// to move — its members are nullary tags, whose structs are empty.
// §3.6: a value a subtype of two members unrelated to each other has no member to go in.
$decl ambiguous_err $func ($decl st proto_est, $decl ft T.proto_ty, $decl wt T.proto_ty)
  $call eerr (st, $call concat ("ambiguous: ", $call concat ($call T.show (ft),
      $call concat (" is a subtype of two members of ", $call concat ($call T.show (wt),
      " and neither is below the other (§3.6)")))))

$fwd emit_inject

$decl emit_retag_arms $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "",
                             $decl src     "",
                             $decl fs      T.tys.node, $decl ws T.tys.node, $decl i 0,
                             $decl boolish P.boolean, $decl wt T.proto_ty) $match fs (
  $case {$prop tag "cons"} {
    $decl k  $call member_slot (ws, fs.head)
    // A source member that *is* the target — §3.6 cannot flatten a union
    // hidden behind a `μ`, so `<μ, X>` really can arrive with the whole
    // recursive type as one of its members. That case has the target's
    // layout already: the payload is moved across whole, with no tag to
    // rewrite, because it carries its own.
    $decl whole $call T.same (fs.head, wt)
    $decl d0 $call say (st, $call concat ("  case ",
                 $call concat ($call int_to_str (i), ":\n")))
    $decl d1 $if whole
        ($call assign (st, dest,
             $call concat (src, $call concat (".u.m", $call int_to_str (i)))))
    ($if ($call eq_int (k, -2)) ($call ambiguous_err (st, fs.head, wt))
    ($if ($call lt (k, 0))
        ($call eerr (st, $call concat ("no member of ", $call concat ($call T.show (wt),
             $call concat (" accepts ", $call T.show (fs.head)))))) {
          $decl a $call assign (st, $call concat (dest, ".tag"), $call int_to_str (k))
          // The payload is not always a plain move: `member_slot` finds a
          // member by `T.same` and *then* by `T.sub`, so the target member
          // can be a §5.1 prefix of the source's — which is §7.4's copy, not
          // an assignment. Going through `emit_inject` costs nothing when
          // the two are the same type, since that is its free case.
          $decl fi0 $call find_ty (ts, fs.head)
          $decl wi0 $call find_ty (ts, $call T.tys.nth (ws, k))
          $decl b $if boolish 0
              ($if ($and fi0.hit wi0.hit)
                  ($call emit_inject (st, ts, $call concat (dest,
                       $call concat (".u.m", $call int_to_str (k))),
                       $call concat (src, $call concat (".u.m", $call int_to_str (i))),
                       fi0.id, wi0.id))
                  ($call assign (st, $call concat (dest,
                       $call concat (".u.m", $call int_to_str (k))),
                       $call concat (src, $call concat (".u.m", $call int_to_str (i))))))
          $decl ret2 0
        }.ret2))
    $decl d2 $call say (st, "  break;\n")
    $decl ret  $call emit_retag_arms (st, ts, dest, src, $call T.tys.val (fs.tail), ws,
                 $call add (i, 1), boolish, wt)
  }.ret,
  $case fs ()
)

$decl emit_retag $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "",
                        $decl src "",
                        $decl ft  T.proto_ty, $decl fs T.tys.node, $decl ws T.tys.node,
                        $decl wt  T.proto_ty) {
  $decl bl $call T.same (ft, T.t_bool)
  $decl d0 $call say (st, $call concat ("  switch ((int)",
               $call concat (src, $if bl ") {\n" ".tag) {\n")))
  $decl d1 $call emit_retag_arms (st, ts, dest, src, fs, ws, 0, bl, wt)
  // The source's tag is always one of its own members, so this is as
  // unreachable as §5.6 makes a `$match`'s default.
  $decl d2  $call say (st, "  default: mpl_panic(\"bad discriminator\");\n  }\n")
  $decl ret ()
}.ret

// A type's interned index, or -1.
$decl ty_id $func ($decl ts T.tys.node, $decl t T.proto_ty) {
  $decl f   $call find_ty (ts, t)
  $decl ret $if f.hit f.id -1
}.ret

// §5.1 again: a block's fields are an ordered prefix, so `S <: T` when `T`'s
// fields are `S`'s first fields — and §7.4 makes coercing a *value* that way a
// **copy**, field by field, because the target struct is shorter and nothing
// scatters. (Coercing a *reference* costs nothing and produces no node at all,
// which is why this only ever runs on values.)
//
// `thru` is how the source is reached. A union whose members all share the
// prefix has it in common (§5.1), and C guarantees a common initial sequence
// is readable through any member of a union of structs — so the first member
// serves, exactly as it does for a projection.
//
// Each field is coerced into the target's (`emit_inject`), not assigned: §5.1's block rule
// is depth as well as prefix, so `{ty a, m}` joined with `{ty w, m}`, `a` a member of the
// union `w`, copies `ty` as an injection — a plain assignment there is two C structs. A
// field whose type the table does not hold is assigned, as every field once was.
$decl emit_prefix_copy $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "",
                              $decl src "", $decl thru "", $decl fs T.fields.node,
                              $decl ws T.fields.node, $decl i 0) $match ws (
  $case {$prop tag "cons"} {
    $decl f    $call concat (".f", $call int_to_str (i))
    $decl d    $call concat (dest, f)
    $decl s    $call concat (src, $call concat (thru, f))
    $decl wi   $call ty_id (ts, ws.head.ty)
    $decl fi   $match fs (
                   $case {$prop tag "cons"} ($call ty_id (ts, fs.head.ty)),
                   $case fs -1)
    $decl d0   $if ($or $call lt (wi, 0) $call lt (fi, 0)) ($call assign (st, d, s))
                   ($call emit_inject (st, ts, d, s, fi, wi))
    $decl rest $match fs ($case {$prop tag "cons"} ($call T.fields.val (fs.tail)),
                   $case fs T.fields.nil)
    $decl ret2 $call emit_prefix_copy (st, ts, dest, src, thru, rest,
                   $call T.fields.val (ws.tail), $call add (i, 1))
  }.ret2,
  $case ws ()
)

// Whether `ws`'s names are the first of `fs`'s, in order (§5.1's prefix).
$decl names_prefix $func ($decl fs T.fields.node, $decl ws T.fields.node) $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"}
        $if ($call eq_str (fs.head.name, ws.head.name))
            ($call names_prefix ($call T.fields.val (fs.tail), $call T.fields.val (ws.tail)))
            false,
      $case fs false),
  $case ws true
)

// The fields a prefix copy reads from a source reached `thru`: its own, or its first
// member's (§5.1's common prefix).
$decl prefix_src_fields $func ($decl t0 T.proto_ty, $decl thru "") {
  $decl ms  $call union_members (t0)
  $decl ret $if ($call eq_str (thru, "")) ($call block_fields (t0))
                ($if ($call T.tys.is_nil (ms)) T.fields.nil
                     ($call block_fields ($call T.tys.nth (ms, 0))))
}.ret

// How to reach a block's fields from a value of this type: directly when it is
// a block, through the first member when it is a union of blocks sharing the
// prefix. Empty means there is no such reading.
$decl prefix_thru $func ($decl t0 T.proto_ty) {
  $decl t $call T.unroll (t0)
  $decl ret $match t (
      $case {$prop tag "block"} "b",
      $case {$prop tag "union"} $if ($call T.same (t, T.t_bool)) "" "u",
      $case t ""
    )
}.ret

// Rendering a type is what a diagnostic costs, and §7.1 makes morphl strict —
// so a message bound with `$decl` is built on *every* call, not only the ones
// that report. `emit_inject` runs at every coercion, and building this one
// eagerly put `T.show` at 438,239 calls and 21% of an emit that reports
// nothing at all. Behind a `$func` it is built only when it is used.
$decl coerce_err $func ($decl st proto_est, $decl ft T.proto_ty, $decl wt T.proto_ty)
  $call eerr (st, $call concat ("cannot coerce ", $call concat ($call T.show (ft),
      $call concat (" to ", $call T.show (wt)))))

// §4.12a: an `$override`'s result is laid out as its base and differs only in props, which
// have no layout (§4.10) — so a reference to one is a reference to the other, and the two
// C pointer types differ in nothing but the struct's name. A base member reached through
// the result takes its receiver that way.
$decl layout_ty $func ($decl t T.proto_ty) {
  $decl u   $call T.unroll (t)
  $decl ret $match u (
      $case {$prop tag "block"} ($call T.t_block ($call T.fields.val (u.fields), T.props.nil)),
      $case {$prop tag "with"}  ($call T.tval (u.base)),
      $case u u
    )
}.ret
// §5.1: a block whose fields are another's first is a prefix of it, and a reference to the
// longer one is read as a reference to the prefix — a pointer cast, since the prefix's fields
// sit at the same offsets. `std/str`'s view holds its text as `&const {hd}`.
$decl fields_prefix $func ($decl fs T.fields.node, $decl ws T.fields.node) $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"}
        $if ($and $call eq_str (fs.head.name, ws.head.name)
                  $call T.same ($call T.tval (fs.head.ty), $call T.tval (ws.head.ty)))
            ($call fields_prefix ($call T.fields.val (fs.tail), $call T.fields.val (ws.tail)))
            false,
      $case fs false),
  $case ws true
)
$decl layout_prefix $func ($decl a T.proto_ty, $decl b T.proto_ty) $match a (
  $case {$prop tag "block"} $match b (
      $case {$prop tag "block"}
        $call fields_prefix ($call T.fields.val (a.fields), $call T.fields.val (b.fields)),
      $case b $call T.same (a, b)),
  $case a $call T.same (a, b)
)
$decl same_layout_refs $func ($decl ft T.proto_ty, $decl wt T.proto_ty) {
  $decl a   $call T.unroll (ft)
  $decl b   $call T.unroll (wt)
  $decl ret $match a (
      $case {$prop tag "ref"} $match b (
          $case {$prop tag "ref"}
            $call layout_prefix ($call layout_ty ($call T.tval (a.inner)),
                                 $call layout_ty ($call T.tval (b.inner))),
          $case b false),
      $case a false
    )
}.ret

// §4.12: a `with` is laid out as its base, so a coercion *into* one is the coercion of the
// bases — `with (ok, P)` into `with (<ok, err>, P)` is `ok` injected into `<ok, err>`. Only
// the target is asked: a `with` into a plain union is found by `member_slot`'s subtype step,
// and unwrapping it there would lose the props a union of `with` members is told apart by.
$decl layout_id $func ($decl ts T.tys.node, $decl i 0) {
  $decl t   $call T.unroll ($call type_at (ts, i))
  $decl ret $match t (
      $case {$prop tag "with"} {
        $decl f    $call find_ty (ts, $call T.tval (t.base))
        $decl ret2 $if f.hit f.id i
      }.ret2,
      $case t i
    )
}.ret
$decl is_with_at $func ($decl ts T.tys.node, $decl i 0) {
  $decl t   $call T.unroll ($call type_at (ts, i))
  $decl ret $match t ($case {$prop tag "with"} true, $case t false)
}.ret

// ------------------------------------------------- §7.4: coercing a function value
//
// §7.3 makes every function value the pair `mpl_fun`, whatever its signature, and the
// *call site* supplies the C signature from its own static type. §5.1 lets a function
// stand where a function of a supertype is expected — a result that is a prefix of the
// expected one, a member of the expected union, anything at all where `()` is expected,
// and parameters the other way round — and then the caller calls the code pointer with
// a signature it was not compiled with: a three-field block returned through a hidden
// pointer the caller never passed, which crashed. The two pair types are one C type, so
// `emit_inject` called that coercion free and copied the pair.
//
// So a coercion whose two signatures do not agree component by component goes through
// a **shim**: a static function with the *target's* signature, whose environment is the
// original pair, that coerces each argument into the source's parameter (§5.1's
// contravariance: the target's parameter is the subtype), calls the original, and
// coerces its result into the target's. Every step is an ordinary `emit_inject`, so a
// prefix copy, an injection, a re-tag, a discard into `()` and a function-typed
// parameter — which wants a shim of its own — all come from there. One per pair of
// types per output, `static` and named after the output's module, so the outputs link
// separately and concatenated alike. A coercion whose components agree costs nothing,
// which is nearly all of them.
//
// One limit: a shim calls the original in no tail position, since it has a result to
// coerce, so a chain of tail calls through a coerced value costs a frame per hop through
// the shim — §7.7 holds up to the coercion, not across it. A trait object's table meets
// the same mismatch between a member's signature and the trait's, and adapts it the same
// way (`emit_tad`).
$decl is_fn_at $func ($decl ts T.tys.node, $decl i 0) {
  $decl t   $call T.unroll ($call type_at (ts, i))
  $decl ret $match t ($case {$prop tag "func"} true, $case t false)
}.ret
// ------------------------------------------ §7.4 / §6: coercing a trait object
//
// A trait object is `mpl_tobj` whatever its trait, so one trait object used as another
// looked free — and a call through the result indexes the table by the *target* trait's
// member order (§6 sorts members by name), so `$traitsof small` taken from a
// `$traitsof big` object called `big`'s first member for `small`'s. It is free only when
// the two traits lay their tables out alike: the same member names in the same order, each
// with the same signature — a trait-typed part of one compared the same way, assuming the
// pair being checked, so two traits that name themselves (`self_trait.mpl`'s `seq` and
// `cd`) compare as their members do. Otherwise the coercion builds the target's table out
// of the source's, by name (`emit_retable`).
$decl tpair      $func ($decl x T.proto_ty, $decl y T.proto_ty) { $decl a x  $decl b y }
$decl proto_tpair $call tpair (T.t_bot, T.t_bot)
$decl tpairs     $specialize P.list proto_tpair
$decl pair_seen $func ($decl xs tpairs.node, $decl x T.proto_ty, $decl y T.proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call T.same (xs.head.a, x) $call T.same (xs.head.b, y)) true
        ($call pair_seen ($call tpairs.val (xs.tail), x, y)),
  $case xs false
)
$decl member_names_eq $func ($decl xs T.fields.node, $decl ys T.fields.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call eq_str (xs.head.name, ys.head.name))
            ($call member_names_eq ($call T.fields.val (xs.tail), $call T.fields.val (ys.tail)))
            false,
      $case ys false),
  $case xs ($call T.fields.is_nil (ys))
)
$decl trait_at $func ($decl t T.proto_ty) $call T.unroll (t)
$fwd ty_compat
$decl tys_compat $func ($decl xs T.tys.node, $decl ys T.tys.node, $decl seen tpairs.node)
    $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call ty_compat ($call T.tval (xs.head), $call T.tval (ys.head), seen))
            ($call tys_compat ($call T.tys.val (xs.tail), $call T.tys.val (ys.tail), seen)) false,
      $case ys false),
  $case xs ($call T.tys.is_nil (ys))
)
$decl members_compat $func ($decl a T.proto_ty, $decl b T.proto_ty, $decl ms T.fields.node,
                            $decl seen tpairs.node) $match ms (
  $case {$prop tag "cons"}
    $if ($call ty_compat ($call T.trait_member (a, ms.head.name, a),
                          $call T.trait_member (b, ms.head.name, b), seen))
        ($call members_compat (a, b, $call T.fields.val (ms.tail), seen)) false,
  $case ms true
)
// Two trait types whose tables are laid out alike, so an object of one is an object of the
// other as it stands.
$decl tbl_compat_in $func ($decl x T.proto_ty, $decl y T.proto_ty, $decl seen tpairs.node) {
  $decl a   $call trait_at (x)
  $decl b   $call trait_at (y)
  $decl ret $match a (
      $case {$prop tag "trait"} $match b (
          $case {$prop tag "trait"}
            $if ($call member_names_eq ($call T.fields.val (a.members),
                                        $call T.fields.val (b.members)))
                ($call members_compat (a, b, $call T.fields.val (b.members),
                     $call tpairs.cons ($call tpair (x, y), seen)))
                false,
          $case b false),
      $case a false
    )
}.ret
// The same type up to §5.5 is compatible at once — `sub` both ways, which reads a `μ`
// through and assumes its goals, so two self-naming traits spelt with their unrollings
// compare without this walk going round them. A ⊥ member is one not typed yet where the
// trait was taken — inside the block it describes (`comp_free_or`) — and is taken as
// agreeing, which is what the table did before.
$decl ty_compat $func ($decl x T.proto_ty, $decl y T.proto_ty, $decl seen tpairs.node)
  $if ($or $or $call T.same (x, T.t_bot) $call T.same (y, T.t_bot)
       $or $or $call T.same (x, y) $and $call T.sub (x, y) $call T.sub (y, x)
           $call pair_seen (seen, x, y)) true
 ($if ($and $call T.is_trait (x) $call T.is_trait (y))
      ($call tbl_compat_in (x, y, seen)) {
    $decl a   $call T.unroll (x)
    $decl b   $call T.unroll (y)
    $decl ret $match a (
        $case {$prop tag "func"} $match b (
            $case {$prop tag "func"}
              $if ($call tys_compat ($call T.tys.val (a.params), $call T.tys.val (b.params), seen))
                  ($call ty_compat ($call T.tval (a.result), $call T.tval (b.result), seen)) false,
            $case b false),
        $case a false
      )
  }.ret)
$decl tbl_compat $func ($decl x T.proto_ty, $decl y T.proto_ty)
  $call tbl_compat_in (x, y, tpairs.nil)
$decl is_trait_at $func ($decl ts T.tys.node, $decl i 0) $call T.is_trait ($call type_at (ts, i))

$fwd comp_free
$decl tys_free $func ($decl st proto_est, $decl ts T.tys.node, $decl as T.tys.node,
                      $decl bs T.tys.node, $decl d 0) $match as (
  $case {$prop tag "cons"} $match bs (
      $case {$prop tag "cons"} {
        $decl fa  $call find_ty (ts, as.head)
        $decl fb  $call find_ty (ts, bs.head)
        $decl ret $if ($and $and fa.hit fb.hit $call comp_free (st, ts, fa.id, fb.id, d))
                      ($call tys_free (st, ts, $call T.tys.val (as.tail), $call T.tys.val (bs.tail),
                                       d))
                      false
      }.ret,
      $case bs false),
  $case as $match bs ($case {$prop tag "cons"} false, $case bs true)
)
// Whether the pair of a `from` can be used as a `want` unchanged: the same arity, and each
// parameter and the result free. `d` bounds a recursive function type; past it the answer
// is "not free", which costs a shim and never a wrong call.
$decl fn_free $func ($decl st proto_est, $decl ts T.tys.node, $decl from 0, $decl want 0,
                     $decl d 0) {
  $decl a   $call T.unroll ($call type_at (ts, from))
  $decl b   $call T.unroll ($call type_at (ts, want))
  $decl ret $match a (
      $case {$prop tag "func"} $match b (
          $case {$prop tag "func"} {
            $decl ra   $call find_ty (ts, a.result)
            $decl rb   $call find_ty (ts, b.result)
            $decl ret2 $if ($call lt (16, d)) false
                ($if ($and $and ra.hit rb.hit
                           $call comp_free (st, ts, ra.id, rb.id, $call add (d, 1)))
                     ($call tys_free (st, ts, $call T.tys.val (b.params),
                          $call T.tys.val (a.params), $call add (d, 1)))
                     false)
          }.ret2,
          $case b true),
      $case a true
    )
}.ret
$decl comp_free $func ($decl st proto_est, $decl ts T.tys.node, $decl a 0, $decl b 0, $decl d 0)
  $if ($call eq_int (a, b)) true
      ($if ($and $call is_fn_at (ts, a) $call is_fn_at (ts, b))
           ($call fn_free (st, ts, a, b, d))
      ($if ($and $call is_trait_at (ts, a) $call is_trait_at (ts, b))
           ($call tbl_compat ($call type_at (ts, a), $call type_at (ts, b)))
           ($call eq_str ($call c_type (st, ts, a), $call c_type (st, ts, b)))))

// The shim for `from` → `want` in this output, named on first use and queued to be written.
$decl ad_find $func ($decl xs adents.node, $decl f 0, $decl w 0, $decl sl -1, $decl pn "")
    $match xs (
  $case {$prop tag "cons"}
    $if ($and $and $call eq_int (xs.head.from, f) $call eq_int (xs.head.want, w)
         $and $call eq_int (xs.head.slot, sl) $call eq_str (xs.head.prim, pn)) xs.head.name
        ($call ad_find ($call adents.val (xs.tail), f, w, sl, pn)),
  $case xs ""
)
// Named by what it adapts — the two types' contents, the slot and the intrinsic — not by
// how many came before it: the header's are each a declaration of their own (`hdr_flush`),
// and a count would make one program's shims rename another's.
$decl ad_key $func ($decl f 0, $decl w 0, $decl sl -1, $decl pn "")
  $call int_to_str ($call T.hash_str ($call P.join_strs ($call strs.cons (
      $call ty_hnum (T.tys.nil, f), $call strs.cons (",", $call strs.cons (
      $call ty_hnum (T.tys.nil, w), $call strs.cons (",", $call strs.cons (
      $call int_to_str (sl), $call strs.cons (",", $call strs.cons (pn, strs.nil)))))))), 0, 0))
$decl ad_name $func ($decl st proto_est, $decl f 0, $decl w 0, $decl sl -1, $decl pn "") {
  $decl seen $call ad_find ($call adents.val (st.ads), f, w, sl, pn)
  $decl ret  $if ($call not ($call eq_str (seen, ""))) seen {
    $decl ads  $call adents.val (st.ads)
    $decl nm   $call concat ("mpl_ad_", $call concat ($call P.sval (st.admod),
                   $call concat ("_", $call ad_key (f, w, sl, pn))))
    $decl e    $call adent (f, w, nm, sl, pn)
    $decl a1   $set st.ads ($call adents.cons (e, ads))
    $decl a2   $set st.adq ($call adents.cons (e, $call adents.val (st.adq)))
    $decl ret2 nm
  }.ret2
}.ret

// The coercion itself: the original pair into storage of its own, and a pair of the shim
// and that storage. Allocated like a closure's environment, and for the same reason — the
// value may outlive this frame — so it lives as long as the pair it wraps does.
$decl adapt_fn $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "", $decl src "",
                      $decl from 0, $decl want 0) {
  $decl nm  $call ad_name (st, from, want)
  $decl e   $call fresh_tmp (st)
  $decl d0  $call say (st, $call concat ("  mpl_fun *", $call concat (e,
                $call concat (" = (mpl_fun *)mpl_alloc((int64_t)sizeof(mpl_fun));\n  *",
                $call concat (e, $call concat (" = ", $call concat (src, ";\n")))))))
  $decl ret $call assign (st, dest, $call concat ("(mpl_fun){(void *)", $call concat (nm,
                $call concat (", ", $call concat (e, "}")))))
}.ret

// The target trait's table built from the source object's: entry `j` is the source's entry
// for the member of that name. Allocated per coercion, like a closure's environment, since
// the object may outlive this frame. A member whose signature differs between the two —
// not merely its place — needs an adapter around an entry known only at run time, so then
// the object is wrapped instead (`emit_retable`, `rt_name`).
$decl member_ix $func ($decl ms T.fields.node, $decl nm "", $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_str (ms.head.name, nm)) i
        ($call member_ix ($call T.fields.val (ms.tail), nm, $call add (i, 1))),
  $case ms -1
)
$decl retable_fill $func ($decl st proto_est, $decl t "", $decl src "", $decl a T.proto_ty,
                          $decl b T.proto_ty, $decl ams T.fields.node, $decl ws T.fields.node,
                          $decl j 0) $match ws (
  $case {$prop tag "cons"} {
    $decl i    $call member_ix (ams, ws.head.name, 0)
    $decl ok   $if ($call lt (i, 0)) false
                   ($call ty_compat ($call T.trait_member (a, ws.head.name, a),
                        $call T.trait_member (b, ws.head.name, b), tpairs.nil))
    $decl d0   $if ok
        ($call say (st, $call concat ("  ", $call concat (t, $call concat ("[",
             $call concat ($call int_to_str (j), $call concat ("] = (void *)",
             $call concat (src, $call concat (".tbl[", $call concat ($call int_to_str (i),
             "];\n"))))))))))
        ($call eerr (st, $call concat ("cannot coerce a trait object: member '",
             $call concat (ws.head.name,
             "' has another signature in the target trait, and an entry known only at run time cannot be adapted (§6, §7.4)"))))
    $decl ret2 $call retable_fill (st, t, src, a, b, ams, $call T.fields.val (ws.tail),
                   $call add (j, 1))
  }.ret2,
  $case ws ()
)
// Whether every target member is the source's of that name with the same signature, so a
// table of the source's own entries, reordered, serves.
$decl retable_ok $func ($decl a T.proto_ty, $decl b T.proto_ty, $decl ams T.fields.node,
                        $decl ws T.fields.node) $match ws (
  $case {$prop tag "cons"}
    $if ($if ($call lt ($call member_ix (ams, ws.head.name, 0), 0)) false
             ($call ty_compat ($call T.trait_member (a, ws.head.name, a),
                  $call T.trait_member (b, ws.head.name, b), tpairs.nil)))
        ($call retable_ok (a, b, ams, $call T.fields.val (ws.tail))) false,
  $case ws true
)

// A member's signature as a call through an object is typed, as lowering interns it
// (`intern_msigs`): the member's function type, or `() -> T` for a scalar member.
$decl fn_shaped $func ($decl t T.proto_ty) $match t ($case {$prop tag "func"} true, $case t false)
$decl msig $func ($decl t T.proto_ty, $decl nm "") {
  $decl mt  $call T.trait_member (t, nm, t)
  $decl ret $if ($call fn_shaped ($call T.unroll (mt))) mt ($call T.t_func (T.tys.nil, mt))
}.ret

// The thunks of a wrapper's table, one per target member: the source's entry for the
// member of that name, called through the original object and coerced around (`emit_ad`
// with a `slot`). Refused where the source has no such member, a signature is not interned,
// or the source's is no subtype of the target's — none of which §6's conformance allows.
$decl rt_thunks $func ($decl st proto_est, $decl ts T.tys.node, $decl a T.proto_ty,
                       $decl b T.proto_ty, $decl ams T.fields.node, $decl ws T.fields.node,
                       $decl acc strs.node) $match ws (
  $case {$prop tag "cons"} {
    $decl nm   ws.head.name
    $decl i    $call member_ix (ams, nm, 0)
    $decl sa   $call msig (a, nm)
    $decl sb   $call msig (b, nm)
    $decl sid  $call ty_id (ts, sa)
    $decl wid  $call ty_id (ts, sb)
    $decl ok   $if ($or $call lt (i, 0) $or $call lt (sid, 0) $call lt (wid, 0)) false
                   ($call T.sub (sa, sb))
    $decl tn   $if ok ($call ad_name (st, sid, wid, i)) {
      $decl e    $call eerr (st, $call concat ("cannot coerce a trait object: member '",
                     $call concat (nm, "' cannot be adapted to the target trait's (§6, §7.4)")))
      $decl ret3 "0"
    }.ret3
    $decl ret2 $call rt_thunks (st, ts, a, b, ams, $call T.fields.val (ws.tail),
                   $call strs.cons (tn, acc))
  }.ret2,
  $case ws ($call strs.reverse (acc, strs.nil))
)
$decl rt_find $func ($decl xs rtents.node, $decl f 0, $decl w 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_int (xs.head.from, f) $call eq_int (xs.head.want, w)) xs.head.name
        ($call rt_find ($call rtents.val (xs.tail), f, w)),
  $case xs ""
)
// The wrapper table for coercing an object of trait `from` to trait `want`, in this output.
$decl rt_name $func ($decl st proto_est, $decl ts T.tys.node, $decl from 0, $decl want 0,
                     $decl a T.proto_ty, $decl b T.proto_ty) {
  $decl seen $call rt_find ($call rtents.val (st.rts), from, want)
  $decl ret  $if ($call not ($call eq_str (seen, ""))) seen {
    $decl nm   $call concat ("mpl_rt_", $call concat ($call P.sval (st.admod),
                   $call concat ("_", $call ad_key (from, want, -1, ""))))
    $decl es   $match a ($case {$prop tag "trait"} $match b (
                     $case {$prop tag "trait"} ($call rt_thunks (st, ts, a, b,
                         $call T.fields.val (a.members), $call T.fields.val (b.members), strs.nil)),
                     $case b strs.nil), $case a strs.nil)
    $decl w    $set st.rts ($call rtents.cons ($call rtent (from, want, nm, es),
                   $call rtents.val (st.rts)))
    $decl ret2 nm
  }.ret2
}.ret

$decl emit_retable $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "", $decl src "",
                          $decl from 0, $decl want 0) {
  $decl ft  $call type_at (ts, from)
  $decl wt  $call type_at (ts, want)
  $decl a   $call trait_at (ft)
  $decl b   $call trait_at (wt)
  $decl ok  $match a ($case {$prop tag "trait"} $match b (
                $case {$prop tag "trait"} ($call retable_ok (a, b, $call T.fields.val (a.members),
                    $call T.fields.val (b.members))),
                $case b false), $case a false)
  // A member whose signature differs needs its entry adapted, and an entry is known only
  // at run time — so the object is wrapped: its referent is the original object, and its
  // table the target's, of thunks that call through that object (`rt_name`).
  $decl ret $if ($call not (ok)) {
    $decl tn   $call rt_name (st, ts, from, want, a, b)
    $decl o    $call fresh_tmp (st)
    $decl d0   $call say (st, $call concat ("  mpl_tobj *", $call concat (o,
                   $call concat (" = (mpl_tobj *)mpl_alloc((int64_t)sizeof(mpl_tobj));\n  *",
                   $call concat (o, $call concat (" = ", $call concat (src, ";\n")))))))
    $decl d1   $call assign (st, $call concat (dest, ".ref"), $call concat ("(void *)", o))
    $decl ret2 $call assign (st, $call concat (dest, ".tbl"), $call concat (tn, "()"))
  }.ret2 ($match a (
      $case {$prop tag "trait"} $match b (
          $case {$prop tag "trait"} {
            $decl ws   $call T.fields.val (b.members)
            $decl t    $call fresh_tmp (st)
            $decl d0   $call say (st, $call concat ("  void **", $call concat (t,
                           $call concat (" = (void **)mpl_alloc((int64_t)(", $call concat (
                           $call int_to_str ($call T.fields.length (ws, 0)),
                           " * sizeof(void *)));\n")))))
            $decl d1   $call retable_fill (st, t, src, a, b, $call T.fields.val (a.members), ws, 0)
            $decl d2   $call assign (st, $call concat (dest, ".ref"), $call concat (src, ".ref"))
            $decl ret2 $call assign (st, $call concat (dest, ".tbl"),
                           $call concat ("(void *const *)", t))
          }.ret2,
          $case b ($call coerce_err (st, ft, wt))),
      $case a ($call coerce_err (st, ft, wt))
    ))
}.ret

// §5.1's group rule as a coercion of a value: a group into a shorter group is a copy of
// its first items, each coerced into the target's — depth as well as prefix, so not a
// plain field copy — and a group into a non-group is its first item (§2.3), coerced.
$decl group_items_of $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "group"} ($call T.tys.val (t.items)), $case t T.tys.nil)
}.ret
$decl group_is $func ($decl t0 T.proto_ty) {
  $decl t   $call T.unroll (t0)
  $decl ret $match t ($case {$prop tag "group"} true, $case t false)
}.ret
$fwd emit_group_copy

// §5.1 makes a group stand for its first item, and the rest is dropped without a word, so
// it is noted wherever it happens — a warning from `mplc`, without a position, since the
// typed tree carries none — under a code a program that means it turns off.
$decl group_note $func ($decl st proto_est, $decl ft T.proto_ty, $decl wt T.proto_ty)
  $call enote (st, "group-first-item",
      $call concat ("a group ", $call concat ($call T.show (ft),
      $call concat (" is used as its first item, ", $call concat ($call T.show (wt),
      ", and the rest is discarded (§5.1)")))))

$decl emit_inject $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "",
                         $decl src "", $decl from0 0, $decl want0 0) {
  $decl unw  $call is_with_at (ts, want0)
  $decl from $if unw ($call layout_id (ts, from0)) from0
  $decl want $if unw ($call layout_id (ts, want0)) want0
  $decl wt $call type_at (ts, want)
  $decl ft $call type_at (ts, from)
  // §7.4: one C shape either way and the coercion is nothing — a change of
  // reference qualifier, or a member of `Bool`, whose discriminator is its
  // own value (§3.2).
  $decl same_c $call eq_str ($call c_type (st, ts, from), $call c_type (st, ts, want))
  // Two function types are both `mpl_fun`, and that is not enough (see `adapt_fn`).
  $decl fns  $if same_c ($and $call is_fn_at (ts, from) $call is_fn_at (ts, want)) false
  $decl adp  $if fns ($call not ($call fn_free (st, ts, from, want, 0))) false
  // Two trait objects are both `mpl_tobj`, and that is not enough either (`tbl_compat`).
  $decl trt  $if ($and same_c $and $call T.is_trait (ft) $call T.is_trait (wt))
                 ($call not ($call tbl_compat (ft, wt))) false
  $decl free $if ($or adp trt) false same_c
  // §5.5: a `μ` is laid out as its unrolling, so the members a value can be
  // injected into are the unrolling's — the discriminator is the member's
  // position there, which is also the order `emit_union_struct` wrote them
  // in.
  $decl ws $call union_members (wt)
  // A union on the *left* is a re-tag, not an injection: its value is
  // already discriminated, just against a different set of positions.
  $decl fs $if free T.tys.nil ($call union_members (ft))
  $decl k  $if free -1 ($call member_slot (ws, ft))
  // §7.8 again: coercing *from* ⊥ is coercing something that never arrives.
  // The code is unreachable — `mpl_panic` does not return — so there is
  // nothing to write and nothing to complain about.
  $decl from_bot $call T.same (ft, T.t_bot)
  // §2.3: `()` is the top type and keeps nothing, so a coercion into it discards the
  // value — which has already been computed into `src`, so `(void)` says so to `cc` —
  // and writes `()`'s one value.
  $decl to_unit  $call T.same (wt, T.t_unit)
  // A *block* on the right is §7.4's prefix copy, whichever shape the source
  // is — and it has to be tested before the union cases, since a union on the
  // left is a re-tag only when the target is a union too.
  $decl wf  $call block_fields (wt)
  $decl how $if ($call block_is (wt)) ($call prefix_thru (ft)) ""
  $decl gg   $if ($call group_is (ft)) ($call group_is (wt)) false
  $decl g1   $if ($call group_is (ft))
                 ($if ($call group_is (wt)) false
                      ($call T.tys.is_nil ($call union_members (wt))))
                 false
  $decl ret $if free ($call assign (st, dest, src))
      ($if adp ($call adapt_fn (st, ts, dest, src, from, want))
      ($if trt ($call emit_retable (st, ts, dest, src, from, want))
      ($if gg ($call emit_group_copy (st, ts, dest, src, $call group_items_of (ft),
                   $call group_items_of (wt), 0))
      ($if g1 ($do ($call group_note (st, ft, wt))
                   ($call emit_inject (st, ts, dest, $call concat (src, ".f0"),
                       $call ty_id (ts, $call T.tys.nth ($call group_items_of (ft), 0)), want)))
      ($if from_bot ()
      ($if to_unit ($do ($call say (st, $call concat ("  (void)", $call concat (src, ";\n"))))
                        ($call assign (st, dest, "0")))
      ($if ($call not ($call eq_str (how, "")))
           { $decl thru $if ($call eq_str (how, "u")) ".u.m0" ""
             $decl sf   $call prefix_src_fields (ft, thru)
             // §5.1: the target's fields are the source's first, by name. A source that
             // lacks one is no subtype, and copying would read a field it does not have —
             // `none` into a block result read `.f0` off a struct with none, which `cc`
             // caught only because no member of that name existed.
             $decl ret2 $if ($call names_prefix (sf, wf))
                            ($call emit_prefix_copy (st, ts, dest, src, thru, sf, wf, 0))
                            ($call coerce_err (st, ft, wt)) }.ret2
      ($if ($call not ($call T.tys.is_nil (fs)))
           ($if ($call T.tys.is_nil (ws)) ($call coerce_err (st, ft, wt))
                ($call emit_retag (st, ts, dest, src, ft, fs, ws, wt)))
      ($if ($call same_layout_refs (ft, wt))
           ($call assign (st, dest, $call concat ("(", $call concat ($call c_type (st, ts, want),
               $call concat (")", src)))))
      ($if ($call eq_int (k, -2)) ($call ambiguous_err (st, ft, wt))
      ($if ($call lt (k, 0)) ($call coerce_err (st, ft, wt)) {
        $decl a  $call assign (st, $call concat (dest, ".tag"), $call int_to_str (k))
        // The payload is not always a plain move. `member_slot` finds a
        // member by `T.same` and *then* by `T.sub`, so the member chosen
        // can be a §5.1 prefix of what is being injected — and §7.4 makes
        // that a copy. Guarded on the two being different types, which is
        // also what stops this recurring on itself.
        $decl wk $call find_ty (ts, $call T.tys.nth (ws, k))
        $decl ret2  $if ($and wk.hit $call not ($call eq_int (wk.id, from)))
            ($call emit_inject (st, ts, $call concat (dest,
                 $call concat (".u.m", $call int_to_str (k))), src, from, wk.id))
            ($call assign (st, $call concat (dest,
                 $call concat (".u.m", $call int_to_str (k))), src))
      }.ret2)))))))))))
}.ret

$decl emit_group_copy $func ($decl st proto_est, $decl ts T.tys.node, $decl dest "", $decl src "",
                             $decl fs T.tys.node, $decl ws T.tys.node, $decl i 0) $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"} {
        $decl f    $call concat (".f", $call int_to_str (i))
        $decl d0   $call emit_inject (st, ts, $call concat (dest, f), $call concat (src, f),
                       $call ty_id (ts, fs.head), $call ty_id (ts, ws.head))
        $decl ret2 $call emit_group_copy (st, ts, dest, src, $call T.tys.val (fs.tail),
                       $call T.tys.val (ws.tail), $call add (i, 1))
      }.ret2,
      $case fs ()),
  $case ws ()
)

// Emit `e` into `dest`, injecting into a union first if `e` is a member of one
// — which is where subsumption shows up, at an `$if` or `$match` arm.
$decl emit_as $func ($decl st proto_est, $decl fi 0, $decl e IR.proto_expr,
                     $decl dest "", $decl want 0, $decl ts T.tys.node)
  $if ($call eq_int (e.ty, want)) ($call emit_expr (st, fi, e, dest, ts)) {
    $decl tv $call fresh_tmp (st)
    $decl d0 $call say_decl (st, $call c_type (st, ts, e.ty), tv)
    $decl d1  $call emit_expr (st, fi, e, tv, ts)
    $decl ret $call emit_inject (st, ts, dest, tv, e.ty, want)
  }.ret

// The interned index of what a `&T` points at, or -1.
//
// §4.2 types storage from its operand, but the *node's* type is regularly
// wider: §4.8a makes a `$union` evaluate to its first member while carrying
// the whole union's type, and §5.1 makes a block a subtype of a shorter prefix
// of itself. So storage has to be sized and typed from the node and the
// operand coerced into it — sizing it from the operand emits a `mpl_tA *` into
// a `mpl_tB *`, which is what `cc` refused.
$decl pointee_of $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t $call T.unroll ($call type_at (ts, i))
  $decl ret $match t (
      $case {$prop tag "ref"} {
        $decl f    $call find_ty (ts, t.inner)
        $decl ret2 $if f.hit f.id -1
      }.ret2,
      $case t -1
    )
}.ret

// A declared temporary of a *given* type, where `into_tmp` gives one of the
// expression's own type.
$decl decl_tmp $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl tv $call fresh_tmp (st)
  $decl d0 $call say_decl (st, $call c_type (st, ts, i), tv)
  $decl ret  tv
}.ret

$decl into_tmp $func ($decl st proto_est, $decl fi 0, $decl e IR.proto_expr, $decl ts T.tys.node) {
  $decl tv $call fresh_tmp (st)
  $decl d0 $call say_decl (st, $call c_type (st, ts, e.ty), tv)
  $decl d1  $call emit_expr (st, fi, e, tv, ts)
  $decl ret tv
}.ret

// Each argument into its own temporary, left to right (§7.1), so the caller can
// use them all at once — which is what a parallel parameter update needs.
// Each argument into its own temporary, left to right (§7.1), so the caller can
// use them all at once — which is what a parallel parameter update needs.
//
// The temporary has the *parameter's* type, not the argument's: passing a
// member where a union is expected is subsumption, and §7.4 makes that a copy —
// here, §7.5's discriminated value. The callee's own type carries the parameter
// types, so nothing else has to be threaded in.
$decl emit_args $func ($decl st proto_est, $decl fi 0, $decl xs IR.exprs.node,
                       $decl ps T.tys.node, $decl ts T.tys.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl want $match ps (
        $case {$prop tag "cons"} {
          $decl f    $call find_ty (ts, ps.head)
          $decl ret2 $if f.hit f.id xs.head.ty
        }.ret2,
        $case ps xs.head.ty
      )
    $decl tv $call fresh_tmp (st)
    $decl d1 $call say_decl (st, $call c_type (st, ts, want), tv)
    $decl d2   $call emit_as (st, fi, xs.head, tv, want, ts)
    $decl rest $match ps ($case {$prop tag "cons"} ($call T.tys.val (ps.tail)), $case ps T.tys.nil)
    $decl ret  $call emit_args (st, fi, $call IR.exprs.val (xs.tail), rest, ts,
                 $call strs.cons (tv, acc))
  }.ret,
  $case xs ($call strs.rev_free (acc, strs.nil))
)

// Every operator in `prim_op` is binary, so the two temporaries go either side
// of it — `join_args` is for an argument list, which this is not.
$decl binop_ps $func ($decl xs strs.node, $decl op "", $decl tl strs.node)
  $call strs.cons ("(", $call strs.cons ($call strs.nth (xs, 0), $call strs.cons (" ",
      $call strs.cons (op, $call strs.cons (" ", $call strs.cons ($call strs.nth (xs, 1),
      $call strs.cons (")", tl)))))))

// A self tail call (§6a): every argument is already in a temporary, so the
// slots can be overwritten in one go and the loop re-entered.
// §6a's parameter update. `pre` is what a parameter is called where the tail
// call stands: the shared slots on the fast path, and the target member's own
// parameter variables in a general group, where no two members share a name.
$decl assign_slots $func ($decl st proto_est, $decl xs strs.node, $decl i 0,
                          $decl pre "s") $match xs (
  $case {$prop tag "cons"} {
    $decl d $call say (st, $call concat ("  ", $call concat (pre,
        $call concat ($call int_to_str (i),
        $call concat (" = ", $call concat (xs.head, ";\n"))))))
    $decl ret $call assign_slots (st, xs.tail, $call add (i, 1), pre)
  }.ret,
  $case xs ()
)

// §6a's cheap case: the callee is this very function. The mutual case asks the
// same question of the whole group — the answer is which state to jump to.
$decl state_of $func ($decl g IR.ints.node, $decl f 0, $decl i 0) $match g (
  $case {$prop tag "cons"}
    $if ($call eq_int (g.head, f)) i ($call state_of (g.tail, f, $call add (i, 1))),
  $case g -1
)

$decl thunk_at $func ($decl st proto_est, $decl i 0) $call fa_find ($call fa_val (st.thix), i)
$decl is_thunk $func ($decl st proto_est, $decl i 0) $call lt (-1, ($call thunk_at (st, i)).from)

$decl thunk_ids $func ($decl fs IR.fns.node, $decl i 0, $decl acc IR.ints.node) $match fs (
  $case {$prop tag "cons"}
    $call thunk_ids ($call IR.fns.val (fs.tail), $call add (i, 1),
        $if fs.head.thunk ($call IR.ints.cons (i, acc)) acc),
  $case fs acc
)

// An **alias is a thunk whose whole body is one `global`**, and resolving it is
// what §6a's indirect case mostly consists of in practice.
//
// `$decl not P.not` and `$decl isub sub` — the idiom CLAUDE.md prescribes for
// keeping an intrinsic a file shadows — are top-level `$decl`s that are not
// `$func`s, so they lower to thunks (§7.3: a thunk's index names a *static*, not
// something to call). A call through one is therefore a call through a function
// *value*, which §6a cannot turn into a loop because the target is unknown until
// run time. Except that here it is not unknown at all: the static is assigned
// once from a `global` naming a real function, so the callee is a compile-time
// constant and the call can be direct.
//
// Every one of the fifteen indirect tail calls in the compiler's own emitted C
// was this — `not`, `and`, `or` and `isub` — and none of them was a genuinely
// dynamic target. Resolving them makes §7.7 hold for all of them and turns the
// most-called helpers in the codebase into direct calls.
//
// This lives in the backend rather than in the tree, which is deliberate: §6a is
// an obligation on emit, the whole function table is right here to derive it
// from, and nothing about the tree changes — so `verify` still checks what
// lowering built and no node gains a second index (§9.3).
// An alias's body is one node, and there are two kinds worth resolving: a
// `global`, which names another function, and a **`prim`**, which names an §8
// intrinsic. `$decl isub sub` is the second — it is the idiom for keeping an
// operator a file shadows, and §8's operators are emitted *infix* when called,
// so resolving it turns the call back into `a - b` rather than a call at all.
// That was the fifteenth of the fifteen, and the one an alias-of-a-function test
// alone does not catch.
$decl alias_of_body $func ($decl i 0, $decl e IR.proto_expr) $match e (
  $case {$prop tag "global"} ($call fnal (i, e.fn, "", "")),
  $case {$prop tag "prim"} ($call fnal (i, -1, e.name, "")),
  // §4.16: the idiomatic binding is `$decl puts $extern "puts" sig` at top level,
  // which is a thunk whose whole body is one extern node — so calling it by name
  // resolves to a direct C call, exactly as an aliased intrinsic does.
  $case {$prop tag "extern"} ($call fnal (i, -1, "", e.sym)),
  $case e ($call fnal (i, -1, "", ""))
)

$decl is_alias $func ($decl a proto_fnal)
  $if ($or $call lt (-1, a.to) $call not ($call eq_str (a.prim, ""))) true
      ($call not ($call eq_str (a.xsym, "")))

// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl alias_one $func ($decl f IR.proto_fn, $decl i 0, $decl acc fnals.node) {
  $decl a   $if f.thunk ($call alias_of_body (i, $call IR.eval (f.body)))
                ($call fnal (i, -1, "", ""))
  $decl ret $if ($call is_alias (a)) ($call fnals.cons (a, acc)) acc
}.ret
$decl collect_aliases $func ($decl fs IR.fns.node, $decl i 0, $decl acc fnals.node) $match fs (
  $case {$prop tag "cons"}
    $call collect_aliases ($call IR.fns.val (fs.tail), $call add (i, 1),
                           $call alias_one (fs.head, i, acc)),
  $case fs acc
)

$decl fnal_at $func ($decl as fnals.node, $decl i 0) $match as (
  $case {$prop tag "cons"}
    $if ($call eq_int (as.head.from, i)) as.head ($call fnal_at (as.tail, i)),
  $case as ($call fnal (i, -1, "", ""))
)

// An alias may name an alias, so follow the chain as far as it goes and answer
// the index it ends at. Bounded by the number of aliases, because nothing here
// rules out a cycle and a compiler must not hang on one; running out of budget
// stops where it is, which resolves to "not an alias" below.
$decl chase_alias $func ($decl as fnals.node, $decl i 0, $decl n 0)
  $if ($call lt (n, 1)) i {
    $decl t   $call fnal_at (as, i)
    $decl ret $if ($call lt (t.to, 0)) i ($call chase_alias (as, t.to, $call sub (n, 1)))
  }.ret

$decl end_of_alias $func ($decl st proto_est, $decl i 0) {
  $decl as  $call fnals.val (st.aliases)
  $decl ret $call chase_alias (as, i, $call fnals.length (as, 0))
}.ret

// Each thunk in `ts` resolved: the end of its alias chain, -1 for `to` when that is a thunk
// still — a static holding a function value computed at run time, §6a's genuinely indirect
// case — and the intrinsic or C symbol the end aliases. Once per program, before anything
// is emitted.
$decl thunk_ix $func ($decl st proto_est, $decl ts IR.ints.node, $decl tr fatrie) $match ts (
  $case {$prop tag "cons"} {
    $decl i   ts.head
    $decl j   $call end_of_alias (st, i)
    $decl a   $call fnal_at ($call fnals.val (st.aliases), j)
    $decl e   $call fnal (i, $if ($call mem_int (st.thunks, j)) -1 j, $call P.sval (a.prim),
                          $call P.sval (a.xsym))
    $decl ret $call thunk_ix (st, $call IR.ints.val (ts.tail),
                  $call fa_add (tr, $call mod (i, 1021), 0, e))
  }.ret,
  $case ts tr
)

// The index a global callee really names: itself when it is an ordinary
// function, the end of the alias chain when it is one, and -1 when it is a thunk
// this cannot see through (`thunk_ix`).
$decl res_fn $func ($decl st proto_est, $decl i 0) {
  $decl e   $call thunk_at (st, i)
  $decl ret $if ($call lt (e.from, 0)) i e.to
}.ret

// The intrinsic a global callee names, if it aliases one.
$decl alias_prim $func ($decl st proto_est, $decl i 0) $call P.sval (($call thunk_at (st, i)).prim)

// The intrinsic a callee names, directly or through an alias — "" when it names none.
// A `global` is a thunk whose whole body is a `prim`, which is what `$decl isub sub`
// lowers to; a `field` of one is that alias's candidate, chosen at an overloaded
// intrinsic (§4.8). Either way the callee is a compile-time constant, so §8 emits it
// exactly as a direct call.
$decl callee_prim $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "prim"} c.name,
  $case {$prop tag "global"} ($call alias_prim (st, c.fn)),
  $case {$prop tag "field"} {
    $decl t   $call IR.eval (c.target)
    $decl ret $match t ($case {$prop tag "global"} ($call alias_prim (st, t.fn)), $case t "")
  }.ret,
  $case c ""
)

// And the C symbol, if it aliases a §4.16 extern.
$decl alias_xsym $func ($decl st proto_est, $decl i 0) $call P.sval (($call thunk_at (st, i)).xsym)

// An alias resolves to its target here too, so a tail call through one gets the
// same treatment its target would: the group's state if the target is a member,
// and otherwise a direct call.
//
// **The `-2` test deliberately asks about the *unresolved* callee.** `-2` means
// "this very function", which makes emit write `continue` — and the `while (1)`
// around it is there only if lowering set `self_tail`, which it decided from the
// tree, where the callee is still the alias. So resolving in the `-2` test would
// be emit contradicting the tree, and the result would be a `continue` outside
// any loop. As it happens that cannot arise — §4.10 makes an alias strictly
// later than its target and a body can only name what precedes it, so a call
// through an alias never reaches the function it sits in, and the checker
// rejects both ways of trying — but the agreement is free here and `verify`
// cannot see a disagreement between the tree and the C.
//
// The *group* case is safe resolved: if the target is a member then this code is
// inside that group's function and its dispatch loop exists, and if it is not
// then `st.grp` is nil and `state_of` answers -1.
$decl cap_slot $func ($decl e IR.proto_expr) $match e ($case {$prop tag "capture"} e.slot, $case e -1)
$decl caps_in_order $func ($decl xs IR.exprs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int ($call cap_slot (xs.head), i))
        ($call caps_in_order ($call IR.exprs.val (xs.tail), $call add (i, 1))) false,
  $case xs true
)
$decl is_self_closure $func ($decl e IR.proto_expr, $decl fi 0) $match e (
  $case {$prop tag "closure"}
    $if ($call eq_int (e.fn, fi)) ($call caps_in_order ($call IR.exprs.val (e.captures), 0)) false,
  $case e false
)

$decl tail_state $func ($decl st proto_est, $decl c IR.proto_expr, $decl fi 0) $match c (
  $case {$prop tag "global"} {
    $decl fn $call res_fn (st, c.fn)
    $decl g  $if ($call lt (fn, 0)) IR.ints.nil ($call IR.ints.val (st.grp))
    $decl s  $call state_of (g, fn, 0)
    // -1: not a loop at all. -2: this very function, so the state does not
    // change. Otherwise the state to jump to.
    $decl ret $if ($call eq_int (s, -1)) ($if ($call eq_int (c.fn, fi)) -2 -1) s
  }.ret,
  // A local `$func` calling itself (lowering's `self_closure`): the same function, so the
  // loop (§7.7) — its environment is unchanged, being the closure over its own captures.
  $case {$prop tag "closure"} $if ($call eq_int (c.fn, fi)) -2 -1,
  $case c -1
)

// A call to a global is direct only when that global is a *function*. A
// top-level `$decl` that is not a `$func` — `$decl and P.and`, an alias — is a
// thunk, and its index names the static, not something to call. Calling it is
// an indirect call through the function value that static holds (§7.3), which
// is the branch below.
$decl is_global $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "global"} ($call lt (-1, $call res_fn (st, c.fn))),
  $case c false
)

$decl callee_name $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "global"} ($call fn_name (st, $call res_fn (st, c.fn))),
  $case c "0"
)

// --------------------------------------------------------------- §4.16 externs
//
// `$extern "symbol" sig` binds a C function, and §4.16's ABI mapping is a
// function of the signature alone — a block is a struct in `$decl` order, `&T` is
// a thin pointer, `Int` is `int64_t`, `Str` is pointer + length — which `c_type`
// already implements for every other purpose. So the backend needs two things
// from a program: the declarations to emit, and a wrapper for each symbol that is
// used as a *value* rather than called.
//
// The wrapper is the same device §8's operators need. A C function has no
// `void *env` first parameter, and §7.3 makes a function value a pair, so a
// symbol used as a value has to point at something with morphl's calling
// convention. `mpl_fn_sub` is the precedent; these are generated per symbol
// because their signatures come from the program.
//
// Both need the whole set before any body is emitted, which is why this walks the
// tree. It is the one full traversal in the backend: everything else emit needs
// it reads off `IR.fn` or the type table.
// §4.16's ABI mapping differs from §7.2's layout in exactly one place, and the
// section does not say so: it lists blocks, `&T`, `Int`, `Float`, `Str` and
// `array`, and omits **functions**. §7.3 makes a morphl function value two words,
// a code pointer and an environment, and C wants one pointer — so rendering a
// function-typed parameter with `c_type` declared `extern int64_t host_apply
// (mpl_fun, int64_t);` against a host `int64_t host_apply(int64_t (*)(int64_t),
// int64_t)`. That links (C has no mangling) and miscompiles: on SysV the pair
// takes two registers, so every later argument is read from the wrong one. It
// answered 1000 where 1042 was correct, silently.
//
// So a function crossing to C is its **code pointer alone**, which is exactly why
// §4.16 rule 2 requires the captured set to be empty — a closure's code pointer
// without its environment is meaningless. `emit_ffi_arg` and the rule in
// `infer.mpl` are two halves of one thing.
// §4.16's ABI mapping names blocks, `&T`, `Int`, `Float`, `Str` and `array`, and
// says nothing about a **function**. It has to: §7.3 makes a morphl function value
// a two-word pair, which occupies two argument registers, so declaring a callback
// parameter as the pair puts every argument after it in the wrong register — a
// silent miscompile, not a `cc` error, since the pair is a perfectly good struct.
// What crosses is the *code pointer alone*, and §4.16 rule 2 — a callback may not
// capture — is exactly what makes dropping the environment word sound.
//
// The C type is spelt through a **typedef** rather than inline. A function-pointer
// type in C is a declarator and not a type name: as a parameter `int64_t (*)(int64_t)`
// works, but as a *result* the declarator wraps itself around the function's own
// name (`int64_t (*host_pick(void))(int64_t)`), which no `concat` of a type and a
// name can produce. One `typedef` per function type makes every FFI position a
// plain identifier and the problem disappears.
$decl fp_name $func ($decl ts T.tys.node, $decl i 0) $call concat ("mpl_fp", $call ty_hnum (ts, i))

// A C function pointer cannot be §7.3's `code`: every morphl function takes
// `void *env` first, and a C one does not, so calling it through the pair shifts
// every argument by a register. The pair points at a generated **adapter**
// instead and carries the C pointer as its *environment* — which is exactly what
// the environment word is for, and needs no allocation because a C function
// pointer is one word.
$decl fpw_name $func ($decl ts T.tys.node, $decl i 0) $call concat ("mpl_fpw", $call ty_hnum (ts, i))

$decl c_type_ffi $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t $call type_at (ts, i)
  $decl ret $match t (
      $case {$prop tag "func"} ($call fp_name (ts, i)),
      $case t ($call c_type (st, ts, i))
    )
}.ret

$decl ffi_params $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                        $decl acc "", $decl first P.boolean) $match ps (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, ps.head)
    $decl ret $call ffi_params (st, ts, ps.tail,
                $call concat (acc, $call concat ($if first "" ", ",
                    $if f.hit ($call c_type_ffi (st, ts, f.id)) "int64_t")), false)
  }.ret,
  $case ps acc
)

// Resolving a parameter *type value* to its interned index, tolerating a list
// that has run out — §3.4 fixes a parameter's type, not its presence.
$decl ps_id $func ($decl ts T.tys.node, $decl ps T.tys.node) $match ps (
  $case {$prop tag "cons"} {
    $decl f   $call find_ty (ts, ps.head)
    $decl ret $if f.hit f.id -1
  }.ret,
  $case ps -1
)

$decl ps_rest $func ($decl ps T.tys.node) $match ps (
  $case {$prop tag "cons"} ($call T.tys.val (ps.tail)),
  $case ps T.tys.nil
)

$decl is_func_ty $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t   $call type_at (ts, i)
  $decl ret $match t ($case {$prop tag "func"} true, $case t false)
}.ret

// ------------------------------------------- §4.16: a C prototype in the symbol
//
// §3.1 has one integer type, so the ABI mapping alone can only say `int64_t`, and a C
// function taking an `int` or a `const char *` — every libc one — could not be bound: the
// declaration conflicted with the header that already declared it, and an `int` result
// read as 64 bits has garbage in its upper half. So the symbol may be the C prototype
// itself, types only: `$extern "int puts(const char *)" sig`. It is emitted verbatim,
// which a header's own declaration agrees with; each argument is cast to its declared C
// type and the result cast back, C's own conversion doing the sign or zero extension. A
// pointer is an `Int` address (§8), a reference, or a callback's code pointer. A plain
// symbol keeps the mapping above.

$decl find_byte $func ($decl s "", $decl b 0, $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), b)) i ($call find_byte (s, b, $call add (i, 1))))
      -1

$decl rfind_byte $func ($decl s "", $decl b 0, $decl i 0)
  $if ($call lt (i, 0)) -1
      ($if ($call eq_int ($call byte (s, i), b)) i ($call rfind_byte (s, b, $call sub (i, 1))))

$decl is_space $func ($decl b 0)
  $or $call eq_int (b, 32) $or $call eq_int (b, 9) $call eq_int (b, 10)

$decl skip_sp $func ($decl s "", $decl i 0)
  $if ($and $call lt (i, $call len (s)) $call is_space ($call byte (s, i)))
      ($call skip_sp (s, $call add (i, 1)))
      i

$decl back_sp $func ($decl s "", $decl j 0)
  $if ($and $call lt (0, j) $call is_space ($call byte (s, $call sub (j, 1))))
      ($call back_sp (s, $call sub (j, 1))) j

$decl trim $func ($decl s "") {
  $decl a   $call skip_sp (s, 0)
  $decl b   $call back_sp (s, $call len (s))
  $decl ret $if ($call lt (a, b)) ($call slice (s, a, b)) ""
}.ret

$decl is_idb $func ($decl b 0)
  $or $or $and $call lt (96, b) $call lt (b, 123)
          $and $call lt (64, b) $call lt (b, 91)
      $or $and $call lt (47, b) $call lt (b, 58) $call eq_int (b, 95)

// Where the identifier ending at `j` starts.
$decl id_start $func ($decl s "", $decl j 0)
  $if ($and $call lt (0, j) $call is_idb ($call byte (s, $call sub (j, 1))))
      ($call id_start (s, $call sub (j, 1))) j

$decl xt_proto $func ($decl y "") $call lt (-1, $call find_byte (y, 40, 0))

$decl xt_head $func ($decl y "") $call trim ($call slice (y, 0, $call find_byte (y, 40, 0)))

// The C name: the identifier before the `(`, or the symbol itself.
$decl xt_cname $func ($decl y "")
  $if ($call xt_proto (y)) {
    $decl h   $call xt_head (y)
    $decl ret $call slice (h, $call id_start (h, $call len (h)), $call len (h))
  }.ret y

$decl xt_cret $func ($decl y "") {
  $decl h   $call xt_head (y)
  $decl ret $call trim ($call slice (h, 0, $call id_start (h, $call len (h))))
}.ret

$decl split_commas $func ($decl s "", $decl from 0, $decl i 0, $decl acc strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 44))
           ($call split_commas (s, $call add (i, 1), $call add (i, 1),
               $call strs.cons ($call trim ($call slice (s, from, i)), acc)))
           ($call split_commas (s, from, $call add (i, 1), acc)))
      ($call strs.reverse ($call strs.cons ($call trim ($call slice (s, from, i)), acc), strs.nil))

// The parameters' C types; `()` and `(void)` are none.
$decl xt_cparams $func ($decl y "") {
  $decl p   $call find_byte (y, 40, 0)
  $decl q   $call rfind_byte (y, 41, $call sub ($call len (y), 1))
  $decl in  $if ($call lt (p, q)) ($call trim ($call slice (y, $call add (p, 1), q))) ""
  $decl ret $if ($or $call eq_str (in, "") $call eq_str (in, "void")) strs.nil
                ($call split_commas (in, 0, 0, strs.nil))
}.ret

$decl c_is_ptr $func ($decl ct "") $call lt (-1, $call find_byte (ct, 42, 0))

$decl is_ref_at $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0)
  $if ($call lt (i, 0)) false {
    $decl t   $call type_at (ts, i)
    $decl ret $match t ($case {$prop tag "ref"} true, $case t false)
  }.ret

// One argument, cast to the C type it is declared with.
$decl xt_conv $func ($decl st proto_est, $decl ts T.tys.node, $decl ct "", $decl pi 0, $decl a "")
  $call concat ("(", $call concat (ct, $call concat (")",
      $if ($call c_is_ptr (ct))
          ($if ($and $call lt (-1, pi) $call is_func_ty (st, ts, pi))
               ($call concat (a, ".code"))
               ($if ($call is_ref_at (st, ts, pi)) a ($call concat ("(intptr_t)", a))))
          a)))

$decl xt_conv_args $func ($decl st proto_est, $decl ts T.tys.node, $decl cps strs.node,
                          $decl ps T.tys.node, $decl as strs.node, $decl acc "",
                          $decl first P.boolean) $match as (
  $case {$prop tag "cons"} {
    $decl ct  $match cps ($case {$prop tag "cons"} cps.head, $case cps "int64_t")
    $decl one $call xt_conv (st, ts, ct, $call ps_id (ts, ps), as.head)
    $decl ret $call xt_conv_args (st, ts, $match cps (
                    $case {$prop tag "cons"} ($call strs.val (cps.tail)), $case cps strs.nil),
                $call ps_rest (ps), as.tail,
                $call concat (acc, $call concat ($if first "" ", ", one)), false)
  }.ret,
  $case as acc
)

// The call, and its result as morphl holds it: `void` is unit, a pointer an address.
// The name is parenthesised, in the declaration and at every call: a C library may also
// define a function-like macro of that name (glibc's `strchr` is C23's `_Generic`), and
// `(name)(…)` is C's way of reaching the function itself.
$decl xt_call $func ($decl st proto_est, $decl ts T.tys.node, $decl y "", $decl ps T.tys.node,
                     $decl as strs.node)
  $call concat ("(", $call concat ($call xt_cname (y), $call concat (")(", $call concat (
      $call xt_conv_args (st, ts, $call xt_cparams (y), ps, as, "", true), ")"))))

// `R (name)(params);`, the prototype with its name parenthesised (see `xt_call`).
$decl xt_decl $func ($decl y "") {
  $decl p   $call find_byte (y, 40, 0)
  $decl ret $call concat ($call xt_cret (y), $call concat (" (", $call concat ($call xt_cname (y),
                $call concat (")", $call concat ($call slice (y, p, $call len (y)), ";\n")))))
}.ret

$decl xt_back $func ($decl st proto_est, $decl ts T.tys.node, $decl y "", $decl ri 0,
                     $decl c "") {
  $decl rt  $call xt_cret (y)
  $decl mt  $if ($call lt (-1, ri)) ($call c_type (st, ts, ri)) "int64_t"
  $decl ret $if ($call c_is_ptr (rt)) ($call concat ("(int64_t)(intptr_t)(", $call concat (c, ")")))
                ($call concat ("(", $call concat (mt, $call concat (")(", $call concat (c, ")")))))
}.ret

// A prototype's parameter count has to be the signature's.
$decl xt_chk $func ($decl st proto_est, $decl y "", $decl np 0)
  $if ($call eq_int ($call strs.length ($call xt_cparams (y), 0), np)) ()
      ($call eerr (st, $call concat ("$extern \"", $call concat (y,
           "\": the C prototype and the signature take different numbers of parameters (§4.16)"))))

$decl xt_names $func ($decl k 0, $decl n 0, $decl acc strs.node)
  $if ($call lt (k, n))
      ($call xt_names ($call add (k, 1), n,
           $call strs.cons ($call concat ("x", $call int_to_str (k)), acc)))
      ($call strs.reverse (acc, strs.nil))

// One argument on its way to C. Everything but a function crosses as itself;
// a function crosses as its **code pointer**, cast to the signature §4.16 gives
// it, because C has no place to put §7.3's environment word. §4.16 rule 2 is what
// makes discarding it sound — an empty captured set means there is nothing in it.
$decl ffi_one $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0, $decl a "")
  $if ($call lt (i, 0)) a
      ($if ($call is_func_ty (st, ts, i))
           ($call concat ("(", $call concat ($call c_type_ffi (st, ts, i),
               $call concat (")", $call concat (a, ".code")))))
           a)

// The other direction: a C function *returned* has no environment, so §7.3's pair
// is the pointer and a NULL env. §4.16 rule 2 is symmetric here — a C function
// cannot capture, so there is nothing the missing word could have held.
$decl ffi_ret $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0,
                     $decl dest "", $decl rhs "")
  $if ($call is_func_ty (st, ts, i)) {
    $decl d0 $call say (st, $call concat ("  ", $call concat (dest,
                 $call concat (".code = (void *)", $call concat ($call fpw_name (ts, i), ";\n")))))
    $decl ret $call assign (st, $call concat (dest, ".env"),
                 $call concat ("(void *)", rhs))
  }.ret
      ($call assign (st, dest, rhs))

$decl ffi_args $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                      $decl as strs.node, $decl acc "", $decl first P.boolean) $match as (
  $case {$prop tag "cons"} {
    $decl one $call ffi_one (st, ts, $call ps_id (ts, ps), as.head)
    $decl ret $call ffi_args (st, ts, $call ps_rest (ps), as.tail,
                $call concat (acc, $call concat ($if first "" ", ", one)), false)
  }.ret,
  $case as acc
)

// The same for the generated wrapper, whose parameters are `x0`, `x1`, … and whose
// own signature stays morphl-side because morphl is what calls it.
$decl ffi_wargs $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                       $decl k 0, $decl acc "", $decl first P.boolean) $match ps (
  $case {$prop tag "cons"} {
    $decl one $call ffi_one (st, ts, $call ps_id (ts, ps),
                  $call concat ("x", $call int_to_str (k)))
    $decl ret $call ffi_wargs (st, ts, $call ps_rest (ps), $call add (k, 1),
                $call concat (acc, $call concat ($if first "" ", ", one)), false)
  }.ret,
  $case ps acc
)

$decl xt       $func ($decl y "", $decl t 0) { $decl sym y  $decl ty t }
$decl proto_xt $call xt ("", 0)
$decl xts      $specialize P.list proto_xt

// Whether `xs` holds this very declaration: its text and its signature. Two that differ in
// either but name one C symbol are both kept, for `emit_xts` to refuse.
$decl has_xt $func ($decl xs xts.node, $decl y "", $decl t 0) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call eq_str (xs.head.sym, y) $call eq_int (xs.head.ty, t)) true
        ($call has_xt (xs.tail, y, t)),
  $case xs false
)
// The declaration in `xs` of the C symbol `cn`, if there is one.
$decl xt_named $func ($decl xs xts.node, $decl cn "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call xt_cname (xs.head.sym), cn)) xs ($call xt_named (xs.tail, cn)),
  $case xs xs
)

$fwd xt_of

$decl xt_of_list $func ($decl xs IR.exprs.node, $decl acc xts.node) $match xs (
  $case {$prop tag "cons"}
    $call xt_of_list ($call IR.exprs.val (xs.tail), $call xt_of (xs.head, acc)),
  $case xs acc
)

$decl xt_of_slots $func ($decl xs IR.bslots.node, $decl acc xts.node) $match xs (
  $case {$prop tag "cons"}
    $call xt_of_slots ($call IR.bslots.val (xs.tail), $call xt_of (xs.head.init, acc)),
  $case xs acc
)

$decl xt_of_arms $func ($decl xs IR.arms.node, $decl acc xts.node) $match xs (
  $case {$prop tag "cons"}
    $call xt_of_arms ($call IR.arms.val (xs.tail), $call xt_of (xs.head.body, acc)),
  $case xs acc
)

// Every position, not only tail ones: an extern may stand anywhere a value may.
$decl xt_of $func ($decl e IR.proto_expr, $decl acc xts.node) $match e (
  $case {$prop tag "extern"}
    $if ($call has_xt (acc, e.sym, e.ty)) acc ($call xts.cons ($call xt (e.sym, e.ty), acc)),
  $case {$prop tag "field"}   ($call xt_of ($call IR.eval (e.target), acc)),
  $case {$prop tag "new"}     ($call xt_of ($call IR.eval (e.init), acc)),
  $case {$prop tag "deref"}   ($call xt_of ($call IR.eval (e.src), acc)),
  $case {$prop tag "copy"}    ($call xt_of ($call IR.eval (e.src), acc)),
  $case {$prop tag "try"}
    $call xt_of_list ($call IR.exprs.val (e.pre), $call xt_of ($call IR.eval (e.value), acc)),
  $case {$prop tag "set"}
    $call xt_of ($call IR.eval (e.value), $call xt_of ($call IR.eval (e.target), acc)),
  $case {$prop tag "do"}
    $call xt_of ($call IR.eval (e.then), $call xt_of ($call IR.eval (e.first), acc)),
  $case {$prop tag "if"}
    $call xt_of ($call IR.eval (e.els),
        $call xt_of ($call IR.eval (e.then), $call xt_of ($call IR.eval (e.cond), acc))),
  $case {$prop tag "call"}
    $call xt_of_list ($call IR.exprs.val (e.args), $call xt_of ($call IR.eval (e.callee), acc)),
  $case {$prop tag "group"}   ($call xt_of_list ($call IR.exprs.val (e.items), acc)),
  $case {$prop tag "closure"} ($call xt_of_list ($call IR.exprs.val (e.captures), acc)),
  $case {$prop tag "block"}   ($call xt_of_slots ($call IR.bslots.val (e.slots), acc)),
  $case {$prop tag "switch"}
    $call xt_of ($call IR.eval (e.default),
        $call xt_of_arms ($call IR.arms.val (e.arms), $call xt_of ($call IR.eval (e.scrut), acc))),
  $case {$prop tag "tobj"}    ($call xt_of ($call IR.eval (e.ref), acc)),
  $case {$prop tag "tmem"}    ($call xt_of ($call IR.eval (e.obj), acc)),
  $case {$prop tag "addr"}    ($call xt_of ($call IR.eval (e.src), acc)),
  $case e acc
)

// Linkage is decided by `IR.fn.pub` — a property of each function on its own, so a
// module's emitted text depends on its own source and not on who calls it. The walk
// that used to derive it from the whole table is gone; what it computed (a symbol is
// external iff a *different* module names it) was finer, and finer was the problem.

$decl xts_of_fns $func ($decl fs IR.fns.node, $decl acc xts.node) $match fs (
  $case {$prop tag "cons"}
    $call xts_of_fns ($call IR.fns.val (fs.tail), $call xt_of (fs.head.body, acc)),
  $case fs acc
)

$decl xt_sym $func ($decl st proto_est, $decl y "")
  $call concat ("mpl_x_", $call xt_cname (y))

// `extern R sym(T0, T1);` — the declaration §4.16's ABI mapping asks for. The
// parameter *names* are omitted: a prototype needs only types, and a name here
// could collide with a macro the headers define.
$decl xt_params $func ($decl st proto_est, $decl ts T.tys.node, $decl xs T.tys.node,
                       $decl acc "", $decl first P.boolean) $match xs (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, xs.head)
    $decl ret $call xt_params (st, ts, xs.tail,
                $call concat (acc, $call concat ($if first "" ", ",
                    $if f.hit ($call c_type_ffi (st, ts, f.id)) "int64_t")), false)
  }.ret,
  $case xs acc
)

// The wrapper's parameters, which do need names because the body passes them on.
$decl xt_wparams $func ($decl st proto_est, $decl ts T.tys.node, $decl xs T.tys.node,
                        $decl k 0, $decl acc "") $match xs (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, xs.head)
    $decl ret $call xt_wparams (st, ts, xs.tail, $call add (k, 1),
                $call concat (acc, $call concat (", ",
                    $call concat ($if f.hit ($call c_type (st, ts, f.id)) "int64_t",
                    $call concat (" x", $call int_to_str (k))))))
  }.ret,
  $case xs acc
)

$decl xt_wargs $func ($decl n 0, $decl k 0, $decl acc "", $decl first P.boolean)
  $if ($call not ($call lt (k, n))) acc
      ($call xt_wargs (n, $call add (k, 1),
          $call concat (acc, $call concat ($if first "" ", ",
              $call concat ("x", $call int_to_str (k)))), false))

// What a C function's result becomes on the morphl side. A plain value is
// returned as itself; a *function* is §7.3's pair, built around the adapter above.
$fwd fn_inside

// Whether a `$func` appears somewhere §4.16's mapping cannot spell it. A function
// directly, or behind a `&T`, is fine: the first crosses as a code pointer and the
// second as a pointer to §7.3's pair, and C can write either. Inside a **block
// field, group member, union member or array element** it is not, because §7.2
// lays the pair out inline and two words is not one — a C struct declared with a
// function pointer where morphl put a pair disagrees about every field after it,
// silently. §4.16's mapping says nothing about this shape, so it is reported here
// rather than emitted; the workaround is to pass the callback beside the block.
$decl fn_in_flds $func ($decl ts T.tys.node, $decl fs T.fields.node) $match fs (
  $case {$prop tag "cons"}
    $if ($call fn_inside (ts, $call T.tval (fs.head.ty), true)) true
        ($call fn_in_flds (ts, $call T.fields.val (fs.tail))),
  $case fs false
)

$decl fn_in_tys $func ($decl ts T.tys.node, $decl xs T.tys.node, $decl inner P.boolean)
  $match xs (
    $case {$prop tag "cons"}
      $if ($call fn_inside (ts, $call T.tval (xs.head), inner)) true
          ($call fn_in_tys (ts, $call T.tys.val (xs.tail), inner)),
    $case xs false
  )

$decl fn_inside $func ($decl ts T.tys.node, $decl t T.proto_ty, $decl inner P.boolean)
  $match t (
    // A callback's own signature is an FFI position too, by the same argument, so
    // the rule applies inside it at top-level status rather than stopping here.
    $case {$prop tag "func"}
      $if ($or inner $call fn_in_tys (ts, $call T.tys.val (t.params), false)) true
          ($call fn_inside (ts, $call T.tval (t.result), false)),
    // A reference crosses as a pointer, so what it points at is written through
    // the pointer and the pair is fine there — the top-level status carries.
    $case {$prop tag "ref"} ($call fn_inside (ts, $call T.tval (t.inner), inner)),
    $case {$prop tag "block"} ($call fn_in_flds (ts, $call T.fields.val (t.fields))),
    $case {$prop tag "group"} ($call fn_in_tys (ts, $call T.tys.val (t.items), true)),
    $case {$prop tag "union"} ($call fn_in_tys (ts, $call T.tys.val (t.members), true)),
    $case {$prop tag "array"} ($call fn_inside (ts, $call T.tval (t.elem), true)),
    $case {$prop tag "rec"} ($call fn_inside (ts, $call T.tval (t.body), true)),
    $case t false
  )

$decl chk_ffi_ty $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0, $decl sym "",
                        $decl what "")
  $if ($if ($call lt (i, 0)) false
           ($call fn_inside (ts, $call type_at (ts, i), false))) {
    $decl m $call concat ("$extern \"", $call concat (sym,
                $call concat ("\": §4.16's ABI mapping cannot cross a $func inside a block, group, union or array (",
                $call concat (what, ")"))))
    // Said in the C as well as in the diagnostics. An emit diagnostic is
    // non-fatal (a library with no `main` reports one), so the declaration
    // below is emitted anyway — and unlike §6a's refusal, which emits
    // something correct that is merely not a loop, this one emits a struct
    // the C side cannot match. The artifact has to say so on its own.
    // ASCII, like `runtime_c`: the emitted file is bytes and `emit_test`
    // slices it by byte. The detail is in the diagnostic, which is text.
    $decl d $call say (st, $call concat ("/* unmappable (4.16 ABI): a $func inside a block, group, union or array, in ",
                $call concat (what, " */\n")))
    $decl ret $call eerr (st, m)
  }.ret ()

$decl chk_ffi_ps $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                        $decl sym "", $decl k 0) $match ps (
  $case {$prop tag "cons"} {
    $decl d $call chk_ffi_ty (st, ts, $call ps_id (ts, ps), sym,
                $call concat ("parameter ", $call int_to_str (k)))
    $decl ret $call chk_ffi_ps (st, ts, $call ps_rest (ps), sym, $call add (k, 1))
  }.ret,
  $case ps ()
)

$decl ffi_retstmt $func ($decl st proto_est, $decl ts T.tys.node, $decl ri 0, $decl c "")
  $if ($if ($call lt (ri, 0)) false ($call is_func_ty (st, ts, ri)))
      ($call concat ("mpl_fun r; r.code = (void *)",
          $call concat ($call fpw_name (ts, ri),
          $call concat ("; r.env = (void *)", $call concat (c, "; return r; }\n")))))
      ($call concat ("return ", $call concat (c, "; }\n")))

$fwd emit_fp

// A function type reached through another one's signature needs its own typedef,
// and needs it *first*: C has no forward declaration for a typedef name.
$decl emit_fp_ps $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node)
  $match ps (
    $case {$prop tag "cons"} {
      $decl f   $call find_ty (ts, ps.head)
      $decl d   $if f.hit ($call emit_fp (st, ts, f.id)) ()
      $decl ret $call emit_fp_ps (st, ts, $call T.tys.val (ps.tail))
    }.ret,
    $case ps ()
  )

$decl emit_fp $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0)
  $if ($call mem_int (st.fps, i)) () {
    $decl t $call type_at (ts, i)
    $decl ret $match t (
        $case {$prop tag "func"} {
          $decl m  $set st.fps ($call IR.ints.cons (i, st.fps))
          $decl ps $call T.tys.val (t.params)
          $decl np $call T.tys.length (ps, 0)
          $decl rf $call find_ty (ts, t.result)
          $decl d0 $if rf.hit ($call emit_fp (st, ts, rf.id)) ()
          $decl d1 $call emit_fp_ps (st, ts, ps)
          $decl d2 $call say (st, $call concat ("typedef ",
                       $call concat ($if rf.hit ($call c_type_ffi (st, ts, rf.id)) "int64_t",
                       $call concat (" (*", $call concat ($call fp_name (ts, i),
                       $call concat (")(", $call concat ($if ($call eq_int (np, 0)) "void"
                               ($call ffi_params (st, ts, ps, "", true)),
                           ");\n")))))))
          // The adapter: morphl's convention outside, C's inside. Its own
          // parameters are the morphl ones, so a nested callback still
          // crosses through `ffi_wargs` rather than by assignment.
          $decl w0 $call say (st, $call concat ("static ",
                       $call concat ($if rf.hit ($call c_type (st, ts, rf.id)) "int64_t",
                       $call concat (" ", $call concat ($call fpw_name (ts, i),
                       $call concat ("(void *env", $call concat ($call xt_wparams (st, ts, ps, 0, ""),
                                     ") { ")))))))
          $decl w1 $call say (st, $call ffi_retstmt (st, ts, $if rf.hit rf.id -1,
                       $call concat ("((", $call concat ($call fp_name (ts, i),
                       $call concat (")env)(", $call concat ($call ffi_wargs (st, ts, ps, 0, "", true),
                                     ")"))))))
          // A declaration of its own, given only to an output that names the typedef or
          // the adapter: both are named by the type's content, so it reads the same in
          // every program.
          $decl ret2 $call mark_k (st, $call concat ("fp_", $call fp_name (ts, i)),
                       $call strs.cons ($call fp_name (ts, i),
                           $call strs.cons ($call fpw_name (ts, i), strs.nil)), 0)
        }.ret2,
        $case t ()
      )
  }.ret


$decl emit_xt $func ($decl st proto_est, $decl ts T.tys.node, $decl x proto_xt) {
  $decl t $call type_at (ts, x.ty)
  $decl ret $match t (
      $case {$prop tag "func"} $if ($call xt_proto (x.sym)) {
        // The prototype verbatim, then the wrapper a value of the symbol points at.
        $decl ps   $call T.tys.val (t.params)
        $decl np   $call T.tys.length (ps, 0)
        $decl rf   $call find_ty (ts, t.result)
        $decl ri   $if rf.hit rf.id -1
        $decl c0   $call xt_chk (st, x.sym, np)
        $decl d0   $call say (st, $call xt_decl (x.sym))
        $decl wc   $if rf.hit ($call c_type (st, ts, rf.id)) "int64_t"
        $decl cl   $call xt_call (st, ts, x.sym, ps, $call xt_names (0, np, strs.nil))
        $decl ret3 $call say (st, $call concat ("static ", $call concat (wc,
                       $call concat (" ", $call concat ($call xt_sym (st, x.sym),
                       $call concat ("(void *env", $call concat ($call xt_wparams (st, ts, ps, 0, ""),
                       $call concat (") { (void)env; ",
                       $if ($call eq_str ($call xt_cret (x.sym), "void"))
                           ($call concat (cl, "; return 0; }\n"))
                           ($call concat ("return ", $call concat (
                               $call xt_back (st, ts, x.sym, ri, cl), "; }\n")))))))))))
      }.ret3 {
        $decl ps $call T.tys.val (t.params)
        $decl np $call T.tys.length (ps, 0)
        $decl rf $call find_ty (ts, t.result)
        // The typedefs first: they are what `c_type_ffi` names below, and a
        // typedef name has no forward declaration in C.
        $decl c0 $call chk_ffi_ps (st, ts, ps, x.sym, 0)
        $decl c1 $call chk_ffi_ty (st, ts, $if rf.hit rf.id -1, x.sym, "the result")
        $decl f0 $if rf.hit ($call emit_fp (st, ts, rf.id)) ()
        $decl f1 $call emit_fp_ps (st, ts, ps)
        $decl rc $if rf.hit ($call c_type_ffi (st, ts, rf.id)) "int64_t"
        $decl d0 $call say (st, $call concat ("extern ", $call concat (rc,
                     $call concat (" ", $call concat (x.sym,
                     $call concat ("(", $call concat ($if ($call eq_int (np, 0)) "void"
                             ($call xt_params (st, ts, ps, "", true)), ");\n")))))))
        // §7.3's pair needs morphl's convention, which a C function does not
        // have — so a symbol used as a *value* points at this instead.
        // The wrapper is called *by morphl*, so its own signature is the
        // morphl one — `c_type`, not `c_type_ffi`. When the result is itself a
        // function the two differ, and the pair has to be built here.
        $decl wc $if rf.hit ($call c_type (st, ts, rf.id)) "int64_t"
        $decl d1 $call say (st, $call concat ("static ", $call concat (wc,
                     $call concat (" ", $call concat ($call xt_sym (st, x.sym),
                     $call concat ("(void *env", $call concat ($call xt_wparams (st, ts, ps, 0, ""),
                                   ") { (void)env; ")))))))
        $decl ret2 $call say (st, $call ffi_retstmt (st, ts, $if rf.hit rf.id -1,
                     $call concat (x.sym, $call concat ("(",
                     $call concat ($call ffi_wargs (st, ts, ps, 0, "", true), ")")))))
      }.ret2,
      $case t ($call eerr (st, $call concat ("the signature of $extern \"",
                   $call concat (x.sym, "\" is not a function type"))))
    )
}.ret

// One declaration per symbol, given to an output only if it names the symbol or its
// wrapper (`with_decls`, by `xsyms`): taken by every output, the program's whole set of
// `$extern`s was in each, and a module's text changed when another module declared one.
// The chunk's first name is the C symbol, which is how `xsyms_of` finds it.
//
// A program declares a symbol one way (§4.16). Two `$extern`s naming one symbol with different
// prototypes or signatures are refused: one chunk per symbol means only one of them can be the
// declaration, and which one an output was given followed the program — `read` declared by
// `std/io` and again by the language server put the server's prototype in `std/io`'s output.
$decl emit_xts $func ($decl st proto_est, $decl ts T.tys.node, $decl xs xts.node,
                      $decl done xts.node) $match xs (
  $case {$prop tag "cons"} {
    $decl cn  $call xt_cname (xs.head.sym)
    $decl was $call xt_named (done, cn)
    $decl ret $match was (
      $case {$prop tag "cons"} $do ($call eerr (st, $call concat ("$extern \"",
          $call concat (was.head.sym, $call concat ("\" and $extern \"",
          $call concat (xs.head.sym, $call concat ("\" declare the C symbol '",
          $call concat (cn, "' differently; a program declares a symbol one way (§4.16)"))))))))
          ($call emit_xts (st, ts, xs.tail, done)),
      $case was {
        $decl d0   $call emit_xt (st, ts, xs.head)
        $decl d1   $call mark_k (st, $call concat ("x_", cn),
                       $call strs.cons (cn, $call strs.cons ($call xt_sym (st, xs.head.sym),
                           strs.nil)), 0)
        $decl ret2 $call emit_xts (st, ts, xs.tail, $call xts.cons (xs.head, done))
      }.ret2)
  }.ret,
  $case xs ()
)

// ------------------------------------------- §6a's indirect case: reporting
//
// A tail call through a function *value* cannot become a loop: the target is
// unknown until run time, so there is no body to jump back into. §6a's answer is
// a trampoline, and this is it — the smallest one that keeps §7.7.
//
// **The function reports the call instead of making it.** It fills a pending
// block, returns a zero of its own result type, and whoever called it drives the
// chain to completion. So the chain costs one frame per *hop*, reused, instead of
// one frame per hop accumulated. Nothing about any function's C signature
// changes, which is what makes this affordable: BOOTSTRAP §6a expected "every
// function returns a value or a pending call", a whole-program calling
// convention, and that is not needed if the pending call travels beside the
// value rather than inside it.
//
// The pending block is static. §7.8 puts concurrency behind `$extern` and gives
// the language none of its own, so there is one chain at a time; the driver
// copies the block into locals *before* calling, so a nested drive — an indirect
// call in a non-tail position, say — cannot clobber the outer one.
//
// Who reports and who drives:
//
//   - a function containing an indirect tail call **reports** it, and every call
//     site that can reach such a function drives afterwards: every indirect call
//     site (the target is unknown, so it might), and every direct call to a
//     function known to report.
//   - a member of a contified group is excluded and **drives locally** instead.
//     Reporting from inside a group function would have to travel out through
//     the wrappers, and one frame per such member is bounded anyway.
//
// A call is indirect exactly when emit would not make it directly — which is the
// same question `is_global` and the alias resolution answer, so it is asked
// through them rather than duplicated.
$decl is_direct_callee $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "prim"} true,
  // A closure *literal* names its function: the call is made to it directly, with the
  // environment the literal built (`emit_call`), never through §6a's trampoline.
  $case {$prop tag "closure"} true,
  $case {$prop tag "global"}
    $if ($call is_global (st, c)) true
        ($call not ($call eq_str ($call alias_prim (st, c.fn), ""))),
  $case c ($call not ($call eq_str ($call callee_prim (st, c), "")))
)

$fwd indirect_tails

$decl indirect_tails_arms $func ($decl st proto_est, $decl xs IR.arms.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call indirect_tails (st, xs.head.body)) true
        ($call indirect_tails_arms (st, xs.tail)),
  $case xs false
)

// Only tail positions, for the same reason `self_tails` walks only these: §7.7
// says what they are, and a call anywhere else is not a tail call at all.
$decl indirect_tails $func ($decl st proto_est, $decl e IR.proto_expr) $match e (
  $case {$prop tag "call"}
    $if e.tail ($call not ($call is_direct_callee (st, $call IR.eval (e.callee)))) false,
  $case {$prop tag "if"}
    $if ($call indirect_tails (st, e.then)) true ($call indirect_tails (st, e.els)),
  $case {$prop tag "do"} ($call indirect_tails (st, e.then)),
  $case {$prop tag "switch"}
    $if ($call indirect_tails_arms (st, $call IR.arms.val (e.arms))) true
        ($call indirect_tails (st, e.default)),
  $case e false
)

$fwd tail_sigs

$decl tail_sigs_arms $func ($decl st proto_est, $decl xs IR.arms.node, $decl acc IR.ints.node)
  $match xs (
    $case {$prop tag "cons"}
      $call tail_sigs_arms (st, xs.tail, $call tail_sigs (st, xs.head.body, acc)),
    $case xs acc
  )

// The callee *type* at every indirect tail call: one `case` in the driver's
// switch and one member of its argument union, because the driver has to make
// the call with the right C signature and §3.6 gives it no other way to know.
$decl tail_sigs $func ($decl st proto_est, $decl e IR.proto_expr, $decl acc IR.ints.node)
  $match e (
    $case {$prop tag "call"} {
      $decl c $call IR.eval (e.callee)
      $decl ret $if e.tail
          ($if ($or $call is_direct_callee (st, c) $call mem_int (acc, c.ty))
               acc
               ($call IR.ints.cons (c.ty, acc)))
          acc
    }.ret,
    $case {$prop tag "if"}
      $call tail_sigs (st, e.els, $call tail_sigs (st, e.then, acc)),
    $case {$prop tag "do"} ($call tail_sigs (st, e.then, acc)),
    $case {$prop tag "switch"}
      $call tail_sigs (st, e.default, $call tail_sigs_arms (st, $call IR.arms.val (e.arms), acc)),
    $case e acc
  )

// Whether a direct tail call to `k` from a function answering `res` may hand the chain
// `k` leaves pending up to that function's own caller rather than drive it here: `k`
// reports and its result needs no coercion into ours, so the value is the caller's to
// wait for exactly as `k`'s is. The call site and the reporter set below ask this one
// question, so a function reports exactly when one of its calls passes a chain up.
$decl passes_up $func ($decl st proto_est, $decl ts T.tys.node, $decl reps IR.ints.node,
                       $decl k 0, $decl ty 0, $decl res 0)
  $if ($call mem_int (reps, k)) ($call comp_free (st, ts, ty, res, 0)) false

// The function a direct callee names, or -1: an alias resolved, a closure literal's own.
$decl direct_fn $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "global"} $if ($call is_global (st, c)) ($call res_fn (st, c.fn)) -1,
  $case {$prop tag "closure"} c.fn,
  $case c -1
)

$fwd up_tails

$decl up_tails_arms $func ($decl st proto_est, $decl ts T.tys.node, $decl reps IR.ints.node,
                           $decl self 0, $decl res 0, $decl xs IR.arms.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call up_tails (st, ts, reps, self, res, xs.head.body)) true
        ($call up_tails_arms (st, ts, reps, self, res, xs.tail)),
  $case xs false
)

// Whether some direct tail call in `e` passes a chain up (`passes_up`). A call to the
// function itself is §6a's loop, not a call, and is not counted.
$decl up_tails $func ($decl st proto_est, $decl ts T.tys.node, $decl reps IR.ints.node,
                      $decl self 0, $decl res 0, $decl e IR.proto_expr) $match e (
  $case {$prop tag "call"}
    $if e.tail {
      $decl k   $call direct_fn (st, $call IR.eval (e.callee))
      $decl ret $if ($or $call lt (k, 0) $call eq_int (k, self))
                    false
                    ($call passes_up (st, ts, reps, k, e.ty, res))
    }.ret false,
  $case {$prop tag "if"}
    $if ($call up_tails (st, ts, reps, self, res, e.then)) true
        ($call up_tails (st, ts, reps, self, res, e.els)),
  $case {$prop tag "do"} ($call up_tails (st, ts, reps, self, res, e.then)),
  $case {$prop tag "switch"}
    $if ($call up_tails_arms (st, ts, reps, self, res, $call IR.arms.val (e.arms))) true
        ($call up_tails (st, ts, reps, self, res, e.default)),
  $case e false
)

// The functions `mpl_init` calls: a thunk (its static's initializer) and a §3.3 effect.
// Nothing drives after them, and nothing else calls them, so a chain one starts is never
// part of a longer one — they drive in place, as a contified group's member does.
$decl effect_fns $func ($decl xs IR.effects.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call effect_fns ($call IR.effects.val (xs.tail), $call IR.ints.cons (xs.head.fn, acc)),
  $case xs acc
)

// Whether function `i` reports, apart from `reporter_step` so that the walk over the table is
// a tail call (§7.7): inside its block, the compiler's 3,400 functions held 3,400 frames.
$decl reports_at $func ($decl st proto_est, $decl ts T.tys.node, $decl f IR.proto_fn,
                        $decl gs IR.groups.node, $decl efs IR.ints.node,
                        $decl reps IR.ints.node, $decl i 0) {
  $decl own $if ($or $call in_a_group (gs, i) f.thunk) false ($call not ($call mem_int (efs, i)))
  $decl ret $if own
                ($if ($call indirect_tails (st, f.body)) true
                     ($call up_tails (st, ts, reps, i, f.result, f.body)))
                false
}.ret
$decl reporter_step $func ($decl st proto_est, $decl ts T.tys.node, $decl fs IR.fns.node,
                           $decl gs IR.groups.node, $decl efs IR.ints.node,
                           $decl reps IR.ints.node, $decl i 0, $decl acc IR.ints.node)
    $match fs (
  $case {$prop tag "cons"}
    $call reporter_step (st, ts, $call IR.fns.val (fs.tail), gs, efs, reps, $call add (i, 1),
        $if ($call reports_at (st, ts, fs.head, gs, efs, reps, i)) ($call IR.ints.cons (i, acc))
            acc),
  $case fs acc
)

// Who reports: a function with an indirect tail call, and — to a fixed point — one whose
// direct tail call passes a chain up. Each step's set contains the last's, so the sizes
// settle; without the second half `go` → value → `f` → `go` nests a frame per hop in `f`.
$decl sigs_onto $func ($decl xs IR.ints.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call sigs_onto ($call IR.ints.val (xs.tail),
        $if ($call mem_int (acc, xs.head)) acc ($call IR.ints.cons (xs.head, acc))),
  $case xs acc
)
$decl ints_union $func ($decl xs IR.ints.node, $decl acc IR.ints.node) $call sigs_onto (xs, acc)
$decl reporter_ids_go $func ($decl st proto_est, $decl ts T.tys.node, $decl fs IR.fns.node,
                             $decl gs IR.groups.node, $decl efs IR.ints.node,
                             $decl seed IR.ints.node, $decl reps IR.ints.node) {
  $decl nx  $call ints_union (seed, $call reporter_step (st, ts, fs, gs, efs, reps, 0,
                IR.ints.nil))
  $decl ret $if ($call eq_int ($call IR.ints.length (nx, 0), $call IR.ints.length (reps, 0)))
      nx ($call reporter_ids_go (st, ts, fs, gs, efs, seed, nx))
}.ret
// `reps` starts as the program's `xreps`, functions known to report whose bodies it does not
// hold, and every step keeps them (`seed`).
$decl reporter_ids $func ($decl st proto_est, $decl ts T.tys.node, $decl fs IR.fns.node,
                          $decl gs IR.groups.node, $decl efs IR.ints.node,
                          $decl reps IR.ints.node) {
  $decl nx  $call reporter_ids_go (st, ts, fs, gs, efs, reps, reps)
}.nx

$decl all_tail_sigs $func ($decl st proto_est, $decl fs IR.fns.node, $decl acc IR.ints.node)
  $match fs (
    $case {$prop tag "cons"}
      $call all_tail_sigs (st, $call IR.fns.val (fs.tail), $call tail_sigs (st, fs.head.body, acc)),
    $case fs acc
  )

$decl reports $func ($decl st proto_est, $decl i 0) $call mem_int (st.reps, i)

// Whether an indirect call drives after it: always. It used to be only in a program with an
// indirect *tail* call somewhere, since only one of those ever reports — which made a
// module's text depend on the rest of the program: `std/test`'s output, emitted for a
// program with one, drove, and linked against nothing in one without (INCREMENTAL.md 3c,
// found by the emitted-text cache). So the driver is always declared and the block always
// defined beside `main`; a program with nothing that reports pays a flag test per indirect
// call.
$decl any_reports $func ($decl st proto_est) true

// Whether a *direct* call needs driving afterwards: the callee is resolved first,
// because an alias reports exactly when the function it names does.
$decl callee_reports $func ($decl st proto_est, $decl c IR.proto_expr) $match c (
  $case {$prop tag "global"} ($call reports (st, $call res_fn (st, c.fn))),
  $case {$prop tag "closure"} ($call reports (st, c.fn)),
  $case c false
)

// Whether a direct call drives afterwards: its callee reports, and the call is not a tail
// call of a reporting function handing the chain up (`passes_up`) — the same question the
// reporter set was built from, so a function reports exactly when it skips a drive here.
$decl drives_after $func ($decl st proto_est, $decl ts T.tys.node, $decl c IR.proto_expr,
                          $decl tail P.boolean, $decl ty 0)
  $if ($call callee_reports (st, c))
      ($if ($and tail $call P.bval (st.inrep))
           ($call not ($call passes_up (st, ts, st.reps, $call direct_fn (st, c), ty,
                $call P.ival (st.fnres))))
           true)
      false

$decl is_closure_node $func ($decl c IR.proto_expr) $match c (
  $case {$prop tag "closure"} true,
  $case c false
)

$decl closure_fn $func ($decl c IR.proto_expr) $match c ($case {$prop tag "closure"} c.fn, $case c -1)

// One union member per participating signature: the arguments of a pending call,
// which the driver has to hold across the hop.
$decl tcargs_fields $func ($decl st proto_est, $decl ts T.tys.node, $decl xs T.tys.node,
                           $decl k 0, $decl acc "") $match xs (
  $case {$prop tag "cons"} {
    $decl f $call find_ty (ts, xs.head)
    $decl ret $call tcargs_fields (st, ts, xs.tail, $call add (k, 1),
                $call concat (acc, $call concat (" ",
                $call concat ($if f.hit ($call c_type (st, ts, f.id)) "int64_t",
                $call concat (" a", $call concat ($call int_to_str (k), ";"))))))
  }.ret,
  $case xs acc
)

// The arguments of a pending call of signature `i`, read back out of its struct.
$decl tcd_args $func ($decl n 0, $decl k 0, $decl acc "")
  $if ($call not ($call lt (k, n))) acc
      ($call tcd_args (n, $call add (k, 1),
          $call concat (acc, $call concat (", a.a", $call int_to_str (k)))))

// One signature's part of the trampoline, a declaration of its own: the struct its
// arguments wait in, and the **caller** that makes the call with that signature and
// writes the result through `out`. A reporter names the caller, so the driver needs no
// list of signatures — it calls whatever was named — and nothing here depends on which
// other signatures the program has. The struct and the caller are named by the
// signature's content, like a struct (`ty_hnum`). The copy into locals *before* the call
// is what makes a nested drive safe; `mpl_tc = 0` after it, so a hop that reports again
// sets it afresh. The result type comes from the signature too, and along a chain it
// never changes — §7.7 makes a tail call's result the calling function's.
$decl emit_tcsig $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl t $call type_at (ts, i)
  $decl ret $match t (
      $case {$prop tag "func"} {
        $decl h   $call ty_hnum (ts, i)
        $decl sn  $call concat ("mpl_tcs", h)
        $decl cn  $call concat ("mpl_tcc", h)
        $decl ps  $call T.tys.val (t.params)
        $decl np  $call T.tys.length (ps, 0)
        $decl fl  $call tcargs_fields (st, ts, ps, 0, "")
        $decl rf  $call find_ty (ts, t.result)
        $decl rc  $if rf.hit ($call c_type (st, ts, rf.id)) "int64_t"
        $decl d0  $call say (st, $call P.join_strs ($call strs.cons ("typedef struct {",
            $call strs.cons ($if ($call eq_int (np, 0)) " char pad;" fl,
            $call strs.cons (" } ", $call strs.cons (sn,
            $call strs.cons (";\nstatic void ", $call strs.cons (cn,
            $call strs.cons ("(void *out) {\n  ", $call strs.cons (sn,
            $call strs.cons (" a = *(", $call strs.cons (sn,
            $call strs.cons (" *)mpl_tc_args;\n  mpl_fun f = mpl_tc_fn;\n  (void)a;\n  mpl_tc = 0;\n  *(",
            $call strs.cons (rc, $call strs.cons (" *)out = (",
            $call strs.cons ($call fn_sig (st, ts, i),
            $call strs.cons ("f.code)(f.env", $call strs.cons ($call tcd_args (np, 0, ""),
            $call strs.cons (");\n}\n", strs.nil)))))))))))))))))))
        $decl ret2 $call mark_k (st, $call concat ("tc_", h),
                     $call strs.cons (sn, $call strs.cons (cn, strs.nil)), 0)
      }.ret2,
      $case t ()
    )
}.ret

$decl emit_tcsigs $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.ints.node)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call emit_tcsig (st, ts, xs.head))
          ($call emit_tcsigs (st, ts, $call IR.ints.val (xs.tail))),
    $case xs ()
  )

// The pending block and the driver, in every program (`any_reports`) and the same text in
// each, so an output that reports or drives depends on no other output's signatures. The
// block's arguments are bytes, sized beside `main` (`tc_defs`), which is the one output that
// knows every signature.
$decl emit_tramp $func ($decl st proto_est, $decl ts T.tys.node) {
  $decl sg $call IR.ints.val (st.tsigs)
  $decl ret  {
    $decl d0 $call say (st,
        "\n/* 6a's indirect case: a tail call through a function value is reported\n   here rather than made, and driven by the loop below - one frame per hop,\n   reused. One block for the program because 7.8 gives the language no concurrency\n   of its own - and *one*: a callee in another output reports into it and this\n   output's caller drives it, so it is declared here and defined beside main. A\n   reporter names the caller for its signature (mpl_tcc...), which reads the\n   arguments back out of the block. */\nextern int mpl_tc;\nextern mpl_fun mpl_tc_fn;\nextern void (*mpl_tc_call)(void *);\nextern _Alignas(16) unsigned char mpl_tc_args[];\n\nstatic void mpl_tcdrive(void *out) {\n  while (mpl_tc) mpl_tc_call(out);\n}\n")
    $decl d1 $call mark_k (st, "tc", $call strs.cons ("mpl_tc", $call strs.cons ("mpl_tc_fn",
                 $call strs.cons ("mpl_tc_call", $call strs.cons ("mpl_tc_args",
                 $call strs.cons ("mpl_tcdrive", strs.nil))))), 0)
    $decl ret2 $call emit_tcsigs (st, ts, sg)
  }.ret2
}.ret

// The block's definitions, beside `main`: its size is the largest signature's.
$decl tc_members $func ($decl ts T.tys.node, $decl xs IR.ints.node, $decl k 0, $decl acc strs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call tc_members (ts, $call IR.ints.val (xs.tail), $call add (k, 1),
          $call strs.cons (";", $call strs.cons ($call int_to_str (k),
          $call strs.cons (" m", $call strs.cons ($call ty_hnum (ts, xs.head),
          $call strs.cons (" mpl_tcs", acc)))))),
    $case xs acc
  )
// `join_chunks` reads newest first, so each member's pieces are consed in reverse.
$decl tc_defs $func ($decl st proto_est, $decl ts T.tys.node) {
  $decl sg  $call IR.ints.val (st.tsigs)
  $decl ret $if ($call IR.ints.is_nil (sg))
      "int mpl_tc = 0;\nmpl_fun mpl_tc_fn;\nvoid (*mpl_tc_call)(void *);\n_Alignas(16) unsigned char mpl_tc_args[1];\n"
      ($call P.join_chunks ($call strs.cons (
          " })];\n", $call tc_members (ts, sg, 0, $call strs.cons (
          "int mpl_tc = 0;\nmpl_fun mpl_tc_fn;\nvoid (*mpl_tc_call)(void *);\n_Alignas(16) unsigned char mpl_tc_args[sizeof(union {",
          strs.nil)))))
}.ret


// §8's failing operations: `str_to_int`, `from_code` and `read_file` answer an
// *option* — `<{tag "none"}, {tag "some", v T}>` — where every other intrinsic
// answers a machine word or a `mpl_str`. So they cannot be a `prim_fn` entry:
// §7.5 lays a union out as a tag and a payload, and §3.6 makes a union a *set*,
// so which position `some` and `none` hold is a property of the call site's own
// interned union and not of the intrinsic. The runtime does the work and says
// whether it succeeded; the option is built here, from the members in front of
// us.
$decl opt_fn $func ($decl n "")
  $if ($call eq_str (n, "str_to_int")) "mpl_str_to_int"
  ($if ($call eq_str (n, "from_code")) "mpl_from_code"
  ($if ($call eq_str (n, "read_file")) "mpl_read_file"
  ($if ($call eq_str (n, "float_to_int")) "mpl_float_to_int"
  ($if ($call eq_str (n, "run")) "mpl_run"
  ($if ($call eq_str (n, "str_from_ptr")) "mpl_str_from_ptr"
  ($if ($call eq_str (n, "list_dir")) "mpl_list_dir"
       ""))))))

// The position of the option's two members. `some` is the one with a field to
// carry (§4.10 erases the `tag` prop, so it has exactly one slot); `none` is
// the one with none.
$decl opt_slot $func ($decl ms T.tys.node, $decl want_field P.boolean, $decl i 0) $match ms (
  $case {$prop tag "cons"} {
    $decl has $call not ($call T.fields.is_nil ($call block_fields (ms.head)))
    $decl ret $if ($call eq_int ($if has 1 0, $if want_field 1 0)) i
                ($call opt_slot (ms.tail, want_field, $call add (i, 1)))
  }.ret,
  $case ms -1
)

// The C type the payload is carried in — read off `some`'s one field rather
// than assumed from the intrinsic, the way `emit_fields` reads every other
// field's type.
$decl opt_payload_c $func ($decl st proto_est, $decl ts T.tys.node, $decl m T.proto_ty) {
  $decl fs $call block_fields (m)
  $decl ret  $match fs (
      $case {$prop tag "cons"} {
        $decl f    $call find_ty (ts, fs.head.ty)
        $decl ret2 $if f.hit ($call c_type (st, ts, f.id)) "int64_t"
      }.ret2,
      $case fs "int64_t"
    )
}.ret

// §8's `write_file` answers `<ok, err>`, where **both** members are nullary — so
// `opt_slot`, which tells `some` from `none` by which one has a field, cannot separate
// them. They are told apart structurally instead: one *is* §4.15's `ok` tag block and the
// other its `err`. The positions still belong to the call site's interned union and not
// to the intrinsic, for the reason §7.5 gives.
$decl ok_tag $call T.tag_block ("tag", "ok")
$decl res_slot $func ($decl ms T.tys.node, $decl wantu P.boolean, $decl i 0) $match ms (
  $case {$prop tag "cons"} {
    $decl isu $call T.same ($call T.tval (ms.head), ok_tag)
    $decl hit $if wantu isu ($call not (isu))
    $decl ret   $if hit i
                  ($call res_slot ($call T.tys.val (ms.tail), wantu, $call add (i, 1)))
  }.ret,
  $case ms -1
)

// Not `res_fn`: that name is already the alias resolver, and §4.1 binds a name once
// per block — which is what reported this.
$decl unit_err_fn $func ($decl n "")
  $if ($call eq_str (n, "write_file")) "mpl_write_file"
  ($if ($call eq_str (n, "make_dir")) "mpl_make_dir" "")

// Only the tag is written, as `emit_opt_prim` does for `none`: §4.7 narrows to the
// member the discriminator selected and neither of these carries anything to bind.
$decl emit_res_prim $func ($decl st proto_est, $decl ts T.tys.node, $decl cf "",
                           $decl as strs.node, $decl dest "", $decl ty 0) {
  $decl wt $call type_at (ts, ty)
  $decl ms $call union_members (wt)
  $decl ku $call res_slot (ms, true, 0)
  $decl ke $call res_slot (ms, false, 0)
  $decl ok $if ($call lt (-1, ku)) ($call lt (-1, ke)) false
  $decl ret $if ($call not (ok))
      ($call eerr (st, $call concat ("the result of ", $call concat (cf,
           " is not <ok, err>; cannot emit it")))) {
        $decl d0 $call say (st, $call concat ("  if (", $call concat (cf,
                     $call concat ("(", $call concat ($call join_args (as, "", true),
                     ")) {\n")))))
        $decl d1   $call assign (st, $call concat (dest, ".tag"), $call int_to_str (ku))
        $decl d2   $call say (st, "  } else {\n")
        $decl d3   $call assign (st, $call concat (dest, ".tag"), $call int_to_str (ke))
        $decl ret2 $call say (st, "  }\n")
      }.ret2
}.ret

$decl emit_opt_prim $func ($decl st proto_est, $decl ts T.tys.node, $decl cf "",
                           $decl as strs.node, $decl dest "", $decl ty 0) {
  $decl wt $call type_at (ts, ty)
  $decl ms $call union_members (wt)
  $decl ks $call opt_slot (ms, true, 0)
  $decl kn $call opt_slot (ms, false, 0)
  $decl ok $if ($call lt (-1, ks)) ($call lt (-1, kn)) false
  $decl ret $if ($call not (ok))
      ($call eerr (st, $call concat ("the result of ", $call concat (cf,
           " is not an option; cannot emit it")))) {
        $decl tmp $call fresh_tmp (st)
        $decl pc  $call opt_payload_c (st, ts, $call T.tys.nth (ms, ks))
        $decl d0  $call say (st, $call concat ("  ", $call concat (pc,
                      $call concat (" ", $call concat (tmp, ";\n")))))
        $decl d1  $call say (st, $call concat ("  if (", $call concat (cf,
                      $call concat ("(", $call concat ($call join_args (as, "", true),
                      $call concat (", &", $call concat (tmp, ")) {\n")))))))
        $decl d2  $call assign (st, $call concat (dest, ".tag"), $call int_to_str (ks))
        $decl d3  $call assign (st, $call concat (dest, $call concat (".u.m",
                      $call concat ($call int_to_str (ks), ".f0"))), tmp)
        $decl d4   $call say (st, "  } else {\n")
        $decl d5   $call assign (st, $call concat (dest, ".tag"), $call int_to_str (kn))
        $decl ret2 $call say (st, "  }\n")
      }.ret2
}.ret

// §8's array intrinsics. None can be a `prim_fn`: `at` answers a *reference*
// into the elements (stage 0 returns `.ref = &a.elems[i]`, and §5.4 reads it
// through where a value is wanted), `alen` is a field, and `array` needs the
// element's size. So they are emitted inline, the way the option-returning ones
// are and for the same kind of reason.
//
// The bounds check is not decoration: stage 0 *panics* on an out-of-range index
// and two implementations of one intrinsic have to agree (§8). The text differs
// — stage 0 formats the index and the length into the message and `mpl_panic`
// takes a C string — but the behaviour does not.
$decl arr_prim $func ($decl n "")
  $if ($or $call eq_str (n, "at") $or $call eq_str (n, "alen") $call eq_str (n, "array")) true
 ($or $call eq_str (n, "array_view") $call eq_str (n, "args"))

// §8's FFI addresses, all `Int` (§3.1): a `Str`'s or an array's base pointer, the
// address of storage, and the reference at an address, typed by the call — lowering
// gave `unbox` the result type the example fixed, so its C type is the node's.
$decl ffi_prim $func ($decl n "")
  $or $or $call eq_str (n, "str_ptr") $call eq_str (n, "array_ptr")
      $or $call eq_str (n, "box_ptr") $call eq_str (n, "unbox")

$decl emit_ffi_prim $func ($decl st proto_est, $decl ts T.tys.node, $decl nm "",
                           $decl as strs.node, $decl dest "", $decl ty 0) {
  $decl a   $call strs.nth (as, 0)
  // `unbox`'s example only fixes the type: a type-only position (§8), which lowering
  // replaces with a unit node at its type (`ex_arg`), never read.
  $decl d   $if ($call eq_str (nm, "unbox"))
                ($call say (st, $call concat ("  (void)", $call concat ($call strs.nth (as, 1),
                    ";\n")))) ()
  $decl ret $call assign (st, dest,
      $if ($call eq_str (nm, "unbox"))
          ($call concat ("(", $call concat ($call c_type (st, ts, ty),
               $call concat (")(intptr_t)", a))))
          ($call concat ("(int64_t)(intptr_t)", $if ($call eq_str (nm, "box_ptr")) a
               ($call concat (a, ".p")))))
}.ret

// TEXT.md step 7: `size_of (example)` is the C size of the example's type — what an array of
// it steps by, since `at` indexes the C array. The example is type-only (§8, `ex_arg`).
$decl emit_size_of $func ($decl st proto_est, $decl ts T.tys.node, $decl as strs.node,
                          $decl dest "", $decl aty 0) {
  $decl d   $call say (st, $call concat ("  (void)", $call concat ($call strs.nth (as, 0), ";\n")))
  $decl ret $call assign (st, dest, $call concat ("(int64_t)sizeof(", $call concat (
                $call c_type (st, ts, aty), ")")))
}.ret

$decl emit_arr_prim $func ($decl st proto_est, $decl ts T.tys.node, $decl nm "",
                           $decl as strs.node, $decl dest "", $decl ty 0)
  // §8's `args`, built from the host's `argv` **without** the program name, so
  // that `$call at (argv, 0)` is the first real argument — which is what stage 0
  // answers, since its platform hands over the arguments and not the
  // interpreter's own name.
  // It is made once, by the runtime, and every call shares it (`mpl_args_p`).
  $if ($call eq_str (nm, "args")) {
    $decl d0 $call assign (st, $call concat (dest, ".n"),
                 "(int64_t)(mpl_argc > 1 ? mpl_argc - 1 : 0)")
    $decl d1 $call assign (st, $call concat (dest, ".p"), "mpl_args_p()")
    $decl ret  ()
  }.ret
  ($if ($call eq_str (nm, "alen"))
      ($call assign (st, dest, $call concat ($call strs.nth (as, 0), ".n")))
  // `array_view (addr, n, example)`: the elements at the address, nothing copied; a negative
  // length panics, as `array`'s does.
  ($if ($call eq_str (nm, "array_view")) {
    $decl at0 $call type_at (ts, ty)
    $decl el  $match at0 ($case {$prop tag "array"} ($call T.tval (at0.elem)), $case at0 T.t_bot)
    $decl f   $call find_ty (ts, el)
    $decl et  $if f.hit ($call c_type (st, ts, f.id)) "int64_t"
    $decl n   $call strs.nth (as, 1)
    $decl v   $call say (st, $call concat ("  (void)", $call concat ($call strs.nth (as, 2), ";\n")))
    $decl g   $call say (st, $call concat ("  if (", $call concat (n,
                  " < 0) mpl_panic(\"array_view: negative length\");\n")))
    $decl d0  $call assign (st, $call concat (dest, ".p"), $call concat ("(", $call concat (et,
                  $call concat (" *)(intptr_t)", $call strs.nth (as, 0)))))
    $decl ret $call assign (st, $call concat (dest, ".n"), n)
  }.ret
  ($if ($call eq_str (nm, "at")) {
    $decl a $call strs.nth (as, 0)
    $decl i $call strs.nth (as, 1)
    $decl g $call say (st, $call concat ("  if (", $call concat (i,
                $call concat (" < 0 || ", $call concat (i,
                $call concat (" >= ", $call concat (a,
                ".n) mpl_panic(\"at: index out of range\");\n")))))))
    $decl ret $call assign (st, dest, $call concat ("&", $call concat (a,
                $call concat (".p[", $call concat (i, "]")))))
  }.ret {
    // §8: `array (n, init)` is `n` copies of `init`, and a negative length
    // panics — again matching stage 0.
    $decl at0 $call type_at (ts, ty)
    $decl el  $match at0 ($case {$prop tag "array"} ($call T.tval (at0.elem)), $case at0 T.t_bot)
    $decl f   $call find_ty (ts, el)
    $decl et  $if f.hit ($call c_type (st, ts, f.id)) "int64_t"
    $decl n   $call strs.nth (as, 0)
    $decl v   $call strs.nth (as, 1)
    $decl k   $call fresh_tmp (st)
    $decl g   $call say (st, $call concat ("  if (", $call concat (n,
                  " < 0) mpl_panic(\"array: negative length\");\n")))
    $decl d0  $call say (st, $call concat ("  ", $call concat (dest,
                  $call concat (".p = (", $call concat (et,
                  $call concat (" *)mpl_alloc(", $call concat (n,
                  $call concat (" * (int64_t)sizeof(", $call concat (et, "));\n")))))))))
    $decl d1  $call assign (st, $call concat (dest, ".n"), n)
    $decl d2  $call say (st, $call concat ("  { int64_t ", $call concat (k,
                  $call concat ("; for (", $call concat (k,
                  $call concat (" = 0; ", $call concat (k,
                  $call concat (" < ", $call concat (n,
                  $call concat ("; ", $call concat (k,
                  $call concat ("++) ", $call concat (dest,
                  $call concat (".p[", $call concat (k,
                  $call concat ("] = ", $call concat (v, "; }\n")))))))))))))))))
    $decl ret   ()
  }.ret)))

// The call shape, since narrowing does not cross a call (§5.7).
$decl proto_call $call IR.e_call (0, $call IR.e_unit (0), IR.exprs.nil, false)

$decl has_str $func ($decl xs strs.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head, n)) true ($call has_str (xs.tail, n)),
  $case xs false
)
// Whether another output may call `f`: a module member (`pub`), or any function of a module
// whose bodies are cut into parts.
$decl ext_fn $func ($decl st proto_est, $decl f IR.proto_fn)
  $if f.pub true ($call has_str ($call strs.val (st.splits), f.mod))

// §4.14's "effects run once, at first import": an `$import` is lowered to `init:<module>`
// before its record (lowering's `init_first`), and this is the call — to the module's
// initialiser, which returns at once after its first run. A module with no output has no
// initialiser, and nothing in it to run.
// Whether `n` starts with `pre`; the first `:` in `s` from `i`; and `s`'s digits as an `Int`.
$decl has_pre $func ($decl n "", $decl pre "")
  $if ($call lt ($call len (pre), $call len (n)))
      ($call eq_str ($call slice (n, 0, $call len (pre)), pre)) false
$decl colon_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 58)) i ($call colon_at (s, $call add (i, 1))))
      i
$decl str_to_int0 $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($call lt (i, $call len (s)))
      ($call str_to_int0 (s, $call add (i, 1), $call add ($call mul (acc, 10),
          $call sub ($call byte (s, i), 48))))
      acc
$decl is_init_prim $func ($decl n "")
  $if ($call lt (5, $call len (n))) ($call eq_str ($call slice (n, 0, 5), "init:")) false
$decl emit_init_call $func ($decl st proto_est, $decl n "", $decl dest "") {
  $decl m   $call slice (n, 5, $call len (n))
  $decl c   $if ($call has_str ($call strs.val (st.imods), m))
                ($call say (st, $call concat ("  mpl_init_", $call concat (m, "();\n")))) ()
  $decl ret $call assign (st, dest, "0")
}.ret

// §7.6: `$alloc` from an allocator other than the root's. Lowering made it the prim
// `alloc_in (member, value)`, the member being the allocator's `alloc` as a §7.3 pair; this
// asks it for the storage's size, which only the C compiler knows, and stores the value at
// the address it answers. An allocator that has none answers 0, and that is a panic: the
// alternative is a store through a null pointer.
$decl emit_alloc_in $func ($decl st proto_est, $decl ts T.tys.node, $decl as strs.node,
                           $decl dest "", $decl ty 0) {
  $decl f   $call strs.nth (as, 0)
  $decl v   $call strs.nth (as, 1)
  $decl pid $call pointee_of (st, ts, ty)
  $decl vt  $if ($call lt (-1, pid)) ($call c_type (st, ts, pid)) "int64_t"
  $decl a   $call fresh_tmp (st)
  $decl d0  $call say (st, $call concat ("  int64_t ", $call concat (a,
                $call concat (" = ((int64_t (*)(void *, int64_t))", $call concat (f,
                $call concat (".code)(", $call concat (f, $call concat (".env, (int64_t)sizeof(",
                $call concat (vt, "));\n")))))))))
  $decl d1  $if ($call any_reports (st))
                ($call say_drive (st, a)) ()
  $decl d2  $call say (st, $call concat ("  if (!", $call concat (a,
                ") mpl_panic(\"$alloc: the allocator answered no storage\");\n")))
  $decl d3  $call assign (st, dest, $call concat ("(", $call concat (vt,
                $call concat (" *)(intptr_t)", a))))
  $decl ret $call say (st, $call concat ("  *", $call concat (dest,
                $call concat (" = ", $call concat (v, ";\n")))))
}.ret

// DEFER.md step 4: `$free` through an allocator other than the root's. Lowering made it the
// prim `free_in (member, ref)`, the member being the allocator's `free` as a §7.3 pair; this
// hands it the address and the storage's size, which only the C compiler knows.
$decl emit_free_in $func ($decl st proto_est, $decl ts T.tys.node, $decl as strs.node,
                          $decl dest "", $decl rty 0) {
  $decl f   $call strs.nth (as, 0)
  $decl r   $call strs.nth (as, 1)
  $decl pid $call pointee_of (st, ts, rty)
  $decl vt  $if ($call lt (-1, pid)) ($call c_type (st, ts, pid)) "int64_t"
  $decl a   $call fresh_tmp (st)
  $decl d0  $call say (st, $call concat ("  int64_t ", $call concat (a,
                $call concat (" = ((int64_t (*)(void *, int64_t, int64_t))", $call concat (f,
                $call concat (".code)(", $call concat (f, $call concat (".env, (int64_t)(intptr_t)",
                $call concat (r, $call concat (", (int64_t)sizeof(", $call concat (vt, "));\n")))))))))))
  $decl d1  $if ($call any_reports (st))
                ($call say_drive (st, a)) ()
  $decl d2  $call say (st, $call concat ("  (void)", $call concat (a, ";\n")))
  $decl ret $call assign (st, dest, "0")
}.ret

// §7.3: a closure literal called where it stands may keep its environment in the caller's
// frame. A member called through its receiver (§4.10) is one, built per call, and the heap
// copy was never freed: eight bytes a `t.write (…)`. The frame will do when nothing can hold
// the environment past the call — the callee takes no capture's address and makes no closure
// over itself, which `is_self_closure` hands this environment — and when the call need not be
// a jump: a tail call that can come back round to the caller must be one (§7.7), which C
// never makes of a call passed a local's address. Other tail calls only nest a bounded way.
// Named by its function's key, as the function is: an index would move whenever an earlier
// function in the program came or went, and with it every output naming it (B7).
$decl env_name $func ($decl st proto_est, $decl i 0) $call concat ("mpl_env_", $call key_at (st, i))

$fwd lets_env_out
$decl lets_env_list $func ($decl xs IR.exprs.node, $decl fi 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lets_env_out (xs.head, fi)) true
        ($call lets_env_list ($call IR.exprs.val (xs.tail), fi)),
  $case xs false
)
$decl lets_env_arms $func ($decl xs IR.arms.node, $decl fi 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lets_env_out (xs.head.body, fi)) true
        ($call lets_env_arms ($call IR.arms.val (xs.tail), fi)),
  $case xs false
)
$decl lets_env_slots $func ($decl xs IR.bslots.node, $decl fi 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lets_env_out (xs.head.init, fi)) true
        ($call lets_env_slots ($call IR.bslots.val (xs.tail), fi)),
  $case xs false
)
// A callee: the closure over this very function, called where it stands, hands its
// environment only to a call that returns before this one does (or is this one's loop,
// §7.7), so it lets nothing out. A recursive member called through its receiver is one:
// counted as letting its environment out, every call into it from another member built that
// environment on the heap and never freed it, eight bytes a `std/map` `has`.
$decl lets_env_callee $func ($decl c IR.proto_expr, $decl fi 0)
  $if ($call is_self_closure (c, fi)) false ($call lets_env_out (c, fi))
// Whether `e`, in the body of function `fi`, may let that function's environment out: the
// walk `news_of` makes, and a `$func` literal's own body is not entered.
$decl lets_env_out $func ($decl e IR.proto_expr, $decl fi 0) $match e (
  $case {$prop tag "addr"} {
    $decl x   $call IR.eval (e.src)
    $decl ret $match x ($case {$prop tag "capture"} true, $case x ($call lets_env_out (x, fi)))
  }.ret,
  $case {$prop tag "closure"}
    $if ($call is_self_closure (e, fi)) true
        ($call lets_env_list ($call IR.exprs.val (e.captures), fi)),
  $case {$prop tag "new"}     ($call lets_env_out ($call IR.eval (e.init), fi)),
  $case {$prop tag "field"}   ($call lets_env_out ($call IR.eval (e.target), fi)),
  $case {$prop tag "deref"}   ($call lets_env_out ($call IR.eval (e.src), fi)),
  $case {$prop tag "copy"}    ($call lets_env_out ($call IR.eval (e.src), fi)),
  $case {$prop tag "try"}
    $if ($call lets_env_out ($call IR.eval (e.value), fi)) true
        ($call lets_env_list ($call IR.exprs.val (e.pre), fi)),
  $case {$prop tag "set"}
    $if ($call lets_env_out ($call IR.eval (e.target), fi)) true
        ($call lets_env_out ($call IR.eval (e.value), fi)),
  $case {$prop tag "do"}
    $if ($call lets_env_out ($call IR.eval (e.first), fi)) true
        ($call lets_env_out ($call IR.eval (e.then), fi)),
  $case {$prop tag "if"}
    $if ($or $call lets_env_out ($call IR.eval (e.cond), fi)
             $call lets_env_out ($call IR.eval (e.then), fi)) true
        ($call lets_env_out ($call IR.eval (e.els), fi)),
  $case {$prop tag "call"}
    $if ($call lets_env_callee ($call IR.eval (e.callee), fi)) true
        ($call lets_env_list ($call IR.exprs.val (e.args), fi)),
  $case {$prop tag "group"}   ($call lets_env_list ($call IR.exprs.val (e.items), fi)),
  $case {$prop tag "block"}   ($call lets_env_slots ($call IR.bslots.val (e.slots), fi)),
  $case {$prop tag "switch"}
    $if ($or $call lets_env_out ($call IR.eval (e.scrut), fi)
             $call lets_env_arms ($call IR.arms.val (e.arms), fi)) true
        ($call lets_env_out ($call IR.eval (e.default), fi)),
  $case {$prop tag "tobj"}    ($call lets_env_out ($call IR.eval (e.ref), fi)),
  $case {$prop tag "tmem"}    ($call lets_env_out ($call IR.eval (e.obj), fi)),
  $case e false
)

// The functions a body's tail calls name directly (§7.7's positions, as lowering's
// `tail_targets`), aliases resolved and a closure literal's own included.
$fwd tail_fns
$decl tail_fns_arms $func ($decl st proto_est, $decl xs IR.arms.node, $decl acc IR.ints.node)
  $match xs (
    $case {$prop tag "cons"}
      $call tail_fns_arms (st, $call IR.arms.val (xs.tail), $call tail_fns (st, xs.head.body, acc)),
    $case xs acc
  )
$decl tail_fns $func ($decl st proto_est, $decl e IR.proto_expr, $decl acc IR.ints.node)
  $match e (
    $case {$prop tag "call"} {
      $decl k   $call direct_fn (st, $call IR.eval (e.callee))
      $decl ret $if ($call lt (k, 0)) acc ($call IR.ints.cons (k, acc))
    }.ret,
    $case {$prop tag "if"}
      $call tail_fns (st, $call IR.eval (e.els), $call tail_fns (st, $call IR.eval (e.then), acc)),
    $case {$prop tag "do"} ($call tail_fns (st, $call IR.eval (e.then), acc)),
    $case {$prop tag "switch"}
      $call tail_fns (st, $call IR.eval (e.default),
          $call tail_fns_arms (st, $call IR.arms.val (e.arms), acc)),
    $case e acc
  )
// Whether tail calls lead from any of `todo` to `to`; `seen` the functions already followed.
$decl tail_reach $func ($decl st proto_est, $decl todo IR.ints.node, $decl seen IR.ints.node,
                        $decl to 0) $match todo (
  $case {$prop tag "cons"}
    $if ($call eq_int (todo.head, to)) true
    ($if ($call mem_int (seen, todo.head)) ($call tail_reach (st, todo.tail, seen, to))
         ($call tail_reach (st, $call tail_fns (st, ($call em_at (todo.head)).fn.body, todo.tail),
                            $call IR.ints.cons (todo.head, seen), to))),
  $case todo false
)

// Answers already found, by function: whose environment cannot get out, and whose can.
$decl em_envin  $mut $alloc IR.ints.node
$decl em_envout $mut $alloc IR.ints.node
$decl env_stays $func ($decl k 0)
  $if ($call mem_int ($call IR.ints.val (em_envin), k)) true
  ($if ($call mem_int ($call IR.ints.val (em_envout), k)) false {
    $decl out  $call lets_env_out (($call em_at (k)).fn.body, k)
    $decl w    $if out ($set em_envout ($call IR.ints.cons (k, $call IR.ints.val (em_envout))))
                       ($set em_envin ($call IR.ints.cons (k, $call IR.ints.val (em_envin))))
    $decl ret2 $call not (out)
  }.ret2)

// Whether the closure literal `c`, called from function `fi`, takes its environment from the
// frame; `tail` whether the call is a tail call.
$decl frame_env $func ($decl st proto_est, $decl c IR.proto_expr, $decl fi 0, $decl tail P.boolean)
  $match c (
    $case {$prop tag "closure"}
      $if ($or $call IR.exprs.is_nil ($call IR.exprs.val (c.captures))
           $or $call is_self_closure (c, fi) $call not ($call env_stays (c.fn))) false
     ($if tail
          ($call not ($call tail_reach (st, $call IR.ints.cons (c.fn, IR.ints.nil), IR.ints.nil,
                                        fi)))
          true),
    $case c false
  )

// Its environment as a local of this frame, filled, and the call made through it.
$decl fill_env $func ($decl st proto_est, $decl fi 0, $decl xs IR.exprs.node,
                      $decl ev "", $decl i 0, $decl ts T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl d   $call emit_expr (st, fi, xs.head,
                  $call concat (ev, $call concat ("->c", $call int_to_str (i))), ts)
    $decl ret $call fill_env (st, fi, $call IR.exprs.val (xs.tail), ev, $call add (i, 1), ts)
  }.ret,
  $case xs ()
)
$decl frame_env_ptr $func ($decl st proto_est, $decl fi 0, $decl c IR.proto_expr,
                           $decl ts T.tys.node) $match c (
  $case {$prop tag "closure"} {
    $decl en  $call env_name (st, c.fn)
    $decl ev  $call fresh_tmp (st)
    $decl d0  $call say (st, $call concat ("  ", $call concat (en, $call concat (" ",
                  $call concat (ev, $call concat ("_e; ", $call concat (en, $call concat (" *",
                  $call concat (ev, $call concat (" = &", $call concat (ev, "_e;\n")))))))))))
    $decl d1  $call fill_env (st, fi, $call IR.exprs.val (c.captures), ev, 0, ts)
    $decl ret ev
  }.ret,
  $case c "0"
)

$decl emit_call $func ($decl st proto_est, $decl fi 0, $decl e proto_call,
                       $decl dest "", $decl ts T.tys.node) {
  $decl cal $call IR.eval (e.callee)
  $decl cty $call type_at (ts, cal.ty)
  $decl ps  $match cty ($case {$prop tag "func"} ($call T.tys.val (cty.params)), $case cty T.tys.nil)
  $decl as  $call emit_args (st, fi, $call IR.exprs.val (e.args), ps, ts, strs.nil)
  // The intrinsic this call names (`callee_prim`), resolved to the candidate the
  // callee's type selects.
  $decl pnm $call prim_resolve ($call callee_prim (st, cal), $call prim_kind (cty))
  // §4.16: the C symbol this call names, directly or through the thunk a
  // top-level `$decl` of an `$extern` lowers to. The call is emitted as an
  // ordinary C call — **no `void *env`**, because the callee is a C function
  // and not a morphl one, which is the whole of what the ABI mapping asks for
  // on this side.
  $decl xnm $match cal (
      $case {$prop tag "extern"} cal.sym,
      $case {$prop tag "global"} ($call alias_xsym (st, cal.fn)),
      $case cal ""
    )
  $decl ret $if ($call not ($call eq_str (xnm, "")))
      // A tail call to a C function cannot be a loop and needs no trampoline:
      // §7.7 is a rule about morphl functions, and C's stack is C's business —
      // an extern is opaque (§4.16 rule 1), so it does not tail-call back in.
      ($if ($call xt_proto (xnm)) {
         $decl cl   $call xt_call (st, ts, xnm, ps, as)
         $decl ret3 $if ($call eq_str ($call xt_cret (xnm), "void"))
             ($do ($call say (st, $call concat ("  ", $call concat (cl, ";\n"))))
                  ($call assign (st, dest, "0")))
             ($call assign (st, dest, $call xt_back (st, ts, xnm, e.ty, cl)))
       }.ret3
       ($call ffi_ret (st, ts, e.ty, dest, $call concat (xnm,
          $call concat ("(", $call concat ($call ffi_args (st, ts, ps, as, "", true), ")"))))))
    ($if ($call not ($call eq_str (pnm, ""))) {
      // §8's operators inline; nothing else in the root block has a C form
      // this slice can emit.
      $decl op $call prim_op (pnm)
      $decl uo $call prim_un (pnm)
      $decl cf $call prim_fn (pnm)
      $decl of $call opt_fn (pnm)
      $decl rf $call unit_err_fn (pnm)
      $decl ret2  $if ($call is_init_prim (pnm)) ($call emit_init_call (st, pnm, dest))
        ($if ($call eq_str (pnm, "alloc_in"))
          ($call emit_alloc_in (st, ts, as, dest, e.ty))
        // A block's `$fwd` (lowering's `lower_fwd_item`): the cell its name is read through until
        // the completing `$decl` writes it, and the zero its own slot holds until then.
        ($if ($call eq_str (pnm, "fwd_cell")) {
          $decl pid  $call pointee_of (st, ts, e.ty)
          $decl vt   $if ($call lt (-1, pid)) ($call c_type (st, ts, pid)) "int64_t"
          $decl ret3 $call assign (st, dest, $call concat ("(", $call concat (vt,
                         $call concat (" *)mpl_alloc((int64_t)sizeof(", $call concat (vt, "))")))))
        }.ret3
        // SPEC §5.3a, composition: a field of the region a constructor builds its own storage
        // in, by the parameter's slot (`rgat:<slot>:<k>`), and a field of the block a
        // reference points at (`faddr:<k>`) — lowering's `rg_at` and `field_at`.
        ($if ($call has_pre (pnm, "rgat:")) {
          $decl rest $call slice (pnm, 5, $call len (pnm))
          $decl c    $call colon_at (rest, 0)
          $decl ret3 $call assign (st, dest, $call concat ("&", $call concat ($call slot_name (
                         $call str_to_int0 ($call slice (rest, 0, c))), $call concat ("->f",
                         $call slice (rest, $call add (c, 1), $call len (rest))))))
        }.ret3
        ($if ($call has_pre (pnm, "faddr:"))
          ($call assign (st, dest, $call concat ("&(", $call concat ($call strs.nth (as, 0),
              $call concat (")->f", $call slice (pnm, 6, $call len (pnm)))))))
        ($if ($call eq_str (pnm, "fwd_hole"))
          ($call assign (st, dest, $call concat ("(", $call concat ($call c_type (st, ts, e.ty),
              "){0}"))))
        ($if ($call eq_str (pnm, "free_in"))
          ($call emit_free_in (st, ts, as, dest,
              ($call IR.exprs.nth ($call IR.exprs.val (e.args), 1)).ty))
        ($if ($call not ($call eq_str (op, "")))
          ($call assign_ps (st, dest, $call binop_ps (as, op, $call semi ())))
        ($if ($call not ($call eq_str (uo, "")))
          ($call assign (st, dest, $call concat ("(", $call concat (uo,
              $call concat ($call strs.nth (as, 0), ")")))))
        ($if ($call not ($call eq_str (cf, "")))
          // `concat_all` takes the array's elements and count, as `run` does below.
          ($call assign_ps (st, dest, $call prim_ps (cf, $if ($call eq_str (pnm, "concat_all"))
              ($call strs.cons ($call concat ($call strs.nth (as, 0), ".p"),
                   $call strs.cons ($call concat ($call strs.nth (as, 0), ".n"), strs.nil)))
              as, $call semi ())))
        ($if ($call not ($call eq_str (of, "")))
          // `run` takes the array's elements and count: the runtime cannot name the
          // array's struct, which is a content-derived `mpl_t`.
          ($call emit_opt_prim (st, ts, of, $if ($call eq_str (pnm, "run"))
              ($call strs.cons ($call concat ($call strs.nth (as, 0), ".p"),
                   $call strs.cons ($call concat ($call strs.nth (as, 0), ".n"), strs.nil)))
              as, dest, e.ty))
        ($if ($call eq_str (pnm, "size_of"))
          ($call emit_size_of (st, ts, as, dest,
              ($call IR.exprs.nth ($call IR.exprs.val (e.args), 0)).ty))
        ($if ($call ffi_prim (pnm))
          ($call emit_ffi_prim (st, ts, pnm, as, dest, e.ty))
        ($if ($call not ($call eq_str (rf, "")))
          ($call emit_res_prim (st, ts, rf, as, dest, e.ty))
        ($if ($call arr_prim (pnm))
          ($call emit_arr_prim (st, ts, pnm, as, dest, e.ty))
          ($call eerr (st, $call concat ("cannot emit the intrinsic ", pnm)))))))))))))))))
    }.ret2
    $match cal (
      $case cal {
        // §6a: a direct self tail call is the loop; anything else is a plain
        // call, which is correct but is not §7.7's guarantee.
        $decl ts2 $if e.tail ($call tail_state (st, cal, fi)) -1
        $decl ret2 $if ($call eq_int (ts2, -1))
          ($if ($call is_global (st, cal)) {
            // A direct call, and it has to **drive** afterwards if the
            // callee is one of the functions that report an indirect tail
            // call: the value it handed back is a zero and the real answer
            // is at the end of the chain it left pending (§6a).
            $decl d0 $call assign_ps (st, dest, $call call_ps ($call callee_name (st, cal), as,
                         $call semi ()))
            $decl ret3  $if ($call drives_after (st, ts, cal, e.tail, e.ty))
                ($call say_drive (st, dest))
                ()
          }.ret3
          ($if ($call is_closure_node (cal)) {
            // A closure literal: the function is known, so it is called directly
            // with the literal's environment. Not merely faster — a receiver's
            // closure (§4.10) captures the target's own storage, which may be this
            // frame's, and §6a's trampoline would make the call after the frame
            // had gone. A direct call keeps it alive for the call's duration.
            $decl env  $if ($call frame_env (st, cal, fi, e.tail))
                           ($call frame_env_ptr (st, fi, cal, ts))
                           ($call concat ($call into_tmp (st, fi, cal, ts), ".env"))
            $decl d0   $call assign_ps (st, dest, $call args_ps ($call strs.cons (env,
                           $call strs.cons ("(", $call strs.cons ($call fn_name (st,
                           $call closure_fn (cal)), strs.nil))), as, false, $call semi ()))
            $decl ret4 $if ($call drives_after (st, ts, cal, e.tail, e.ty))
                ($call say_drive (st, dest)) ()
          }.ret4 {
            // §7.3: through the pair. The signature comes from the static
            // type at the call site, since every function value has the
            // same shape and carries none of it.
            $decl fv $call into_tmp (st, fi, cal, ts)
            // §6a's indirect case. In **tail** position, inside a
            // function that reports, the call is not made at all: the
            // pending block is filled and a zero returned, and the
            // driver above whoever called us makes the call. That is
            // what keeps §7.7 — the chain reuses one frame per hop
            // instead of accumulating one.
            //
            // Anywhere else the call is made and then driven to
            // completion here, because this position needs the value:
            // a non-tail call, or a tail call in a function that is not
            // a reporter (a contified group's member, which drives
            // locally rather than reporting out through its wrapper).
            //
            // And only when the chain's answer *is* this function's: a call whose
            // value is coerced into the result — re-tagged into a wider union by the
            // `$if` arm it ends — must drive here, so the coercion has the value. A
            // reporter returns a zero and its caller's driver writes the chain's end
            // straight into the result, so `wide`'s `<b, c>` landed in its `<a, b, c>`
            // untagged and read as `a`. `passes_up` asks the same for a direct call.
            $decl rep $if ($and e.tail $call P.bval (st.inrep))
                          ($call comp_free (st, ts, e.ty, $call P.ival (st.fnres), 0)) false
            $decl ret3  $if rep
                ($call emit_report (st, ts, fv, as, dest, cal.ty, e.ty)) {
                  $decl d0 $call assign_ps (st, dest,
                      $call indirect_ps ($call fn_sig (st, ts, cal.ty), fv, as, $call semi ()))
                  $decl ret4 $if ($call any_reports (st))
                      ($call say_drive (st, dest)) ()
                }.ret4
          }.ret3)) {
            // §6a: the parameters are updated *in parallel* — every new
            // argument is already in a temporary — then the loop re-enters,
            // at another member's state if this is a mutual call.
            $decl a $call assign_slots (st, as, 0,
                $if ($call P.bval (st.gen)) ($call qpre (ts2)) "s")
            $decl b $if ($call eq_int (ts2, -2)) ()
                ($call assign (st, "state", $call int_to_str (ts2)))
            $decl ret3 $call say (st, "  continue;\n")
          }.ret3
      }.ret2
    ))
  // Every use above reads the temporaries' names; the list itself is spent.
  $decl fra $call strs.free (as)
}.ret

// §7.2: "Groups are laid out elementwise." Each item is evaluated into a
// temporary of its own first, because an item may need statements and a C
// initializer cannot hold one — the same reason a block is built this way.
$decl emit_gitems $func ($decl st proto_est, $decl fi 0, $decl xs IR.exprs.node,
                         $decl ts T.tys.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl nm $call fresh_tmp (st)
    $decl d0 $call say_decl (st, $call c_type (st, ts, xs.head.ty), nm)
    $decl d1 $call emit_expr (st, fi, xs.head, nm, ts)
    $decl ret  $call emit_gitems (st, fi, $call IR.exprs.val (xs.tail), ts,
                 $call strs.cons (nm, acc))
  }.ret,
  $case xs ($call strs.reverse (acc, strs.nil))
)

$decl emit_slot_inits $func ($decl st proto_est, $decl fi 0, $decl xs IR.bslots.node,
                             $decl ts T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl d   $call emit_expr (st, fi, xs.head.init, $call slot_name (xs.head.slot), ts)
    $decl ret $call emit_slot_inits (st, fi, xs.tail, ts)
  }.ret,
  $case xs ()
)

$decl emit_slot_reads $func ($decl st proto_est, $decl xs IR.bslots.node,
                             $decl first P.boolean) $match xs (
  $case {$prop tag "cons"} {
    $decl d   $call say (st, $call concat ($if first " " ", ", $call slot_name (xs.head.slot)))
    $decl ret $call emit_slot_reads (st, xs.tail, false)
  }.ret,
  $case xs ()
)


$decl env_fields $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.ints.node,
                        $decl i 0, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call env_fields (st, ts, xs.tail, $call add (i, 1),
        $call concat (acc, $call concat (" ", $call concat ($call c_type (st, ts, xs.head),
            $call concat (" c", $call concat ($call int_to_str (i), ";")))))),
  $case xs acc
)

// One per capturing function: the body names it to read a capture, and the
// closure names it to fill one in (§7.3).
// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl emit_env_one $func ($decl st proto_est, $decl f IR.proto_fn, $decl ts T.tys.node,
                          $decl i 0) {
  $decl ev  $call IR.ints.val (f.env)
  $decl ret $if ($call IR.ints.is_nil (ev)) ()
      ($do ($call say (st, $call concat ("typedef struct {",
          $call concat ($call env_fields (st, ts, ev, 0, ""),
          $call concat (" } ", $call concat ($call env_name (st, i), ";\n"))))))
          ($call mark (st, "e", $call env_name (st, i))))
}.ret
$decl emit_envs $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                       $decl i 0) $match fs (
  $case {$prop tag "cons"}
    $do ($call emit_env_one (st, fs.head, ts, i))
        ($call emit_envs (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1))),
  $case fs ()
)

$decl emit_env $func ($decl st proto_est, $decl fi 0, $decl xs IR.exprs.node,
                      $decl ev "", $decl i 0, $decl ts T.tys.node) $match xs (
  $case {$prop tag "cons"} {
    $decl d $call emit_expr (st, fi, xs.head,
        $call concat (ev, $call concat ("->c", $call int_to_str (i))), ts)
    $decl ret $call emit_env (st, fi, $call IR.exprs.val (xs.tail), ev, $call add (i, 1), ts)
  }.ret,
  $case xs ()
)

// The member `$try` leaves behind. §1.3 keeps the bootstrap's patterns to one
// tag, so exactly one other member survives; anything else needs a re-tag that
// this slice does not emit.
$decl other_disc $func ($decl ms T.tys.node, $decl taken 0, $decl i 0) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_int (i, taken)) ($call other_disc ($call T.tys.val (ms.tail), taken,
                                       $call add (i, 1))) i,
  $case ms 0
)

// The C value a discriminator tests against. For an ordinary union that is the
// member's index; for `Bool` it is the member's own value (§3.2), since a
// boolean is a machine word and carries no separate tag.
$decl disc_label $func ($decl ms T.tys.node, $decl d 0, $decl boolish P.boolean)
  $if ($call not (boolish)) d
      ($if ($call T.same ($call T.tys.nth (ms, d), T.t_true)) 1 0)

$decl emit_labels $func ($decl st proto_est, $decl xs IR.ints.node, $decl ms T.tys.node,
                         $decl boolish P.boolean) $match xs (
  $case {$prop tag "cons"} {
    $decl d $call say (st, $call concat ("  case ",
        $call concat ($call int_to_str ($call disc_label (ms, xs.head, boolish)), ": ")))
    $decl ret $call emit_labels (st, xs.tail, ms, boolish)
  }.ret,
  $case xs ()
)

$decl emit_first_arm $func ($decl st proto_est, $decl fi 0, $decl xs IR.arms.node,
                            $decl dest "", $decl want 0, $decl ts T.tys.node) $match xs (
  $case {$prop tag "cons"} ($call emit_as (st, fi, xs.head.body, dest, want, ts)),
  $case xs ($call eerr (st, "a $match with no arms"))
)

$decl emit_cases $func ($decl st proto_est, $decl fi 0, $decl xs IR.arms.node,
                        $decl dest    "", $decl want 0, $decl ts T.tys.node,
                        $decl scrut   "", $decl ms T.tys.node,
                        $decl boolish P.boolean) $match xs (
  $case {$prop tag "cons"} {
    $decl ds $call IR.ints.val (xs.head.discs)
    $decl d0 $call emit_labels (st, ds, ms, boolish)
    $decl d1 $call say (st, "{\n")
    // §4.7's narrowing: the arm's slot holds the member the discriminator
    // selected, which is what the body reads the fields off.
    // An arm whose body ignores the narrowed value is ordinary — `$case
    // {$prop tag "none"} 0` reads nothing — so say the slot may go unread
    // rather than silence the warning for the file.
    $decl d2 $if ($call eq_int (xs.head.slot, -1)) () {
      $decl a $call assign (st, $call slot_name (xs.head.slot),
          $if boolish scrut
              ($call concat (scrut, $call concat (".u.m",
                  $call int_to_str ($call IR.ints.nth (ds, 0))))))
      $decl ret2 $call say (st, $call concat ("  (void)",
          $call concat ($call slot_name (xs.head.slot), ";\n")))
    }.ret2
    $decl d3  $call emit_as (st, fi, xs.head.body, dest, want, ts)
    $decl d4  $call say (st, "  } break;\n")
    $decl ret $call emit_cases (st, fi, xs.tail, dest, want, ts, scrut, ms, boolish)
  }.ret,
  $case xs ()
)

// Named from its members' own names, which are stable (`fn_key`), so a table's name is
// a function of the implementation and not of the program.
$decl tbl_key $func ($decl st proto_est, $decl xs IR.ints.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call tbl_key (st, $call IR.ints.val (xs.tail),
        $call concat (acc, $call concat (",", $call key_at (st, $call res_fn (st, xs.head))))),
  $case xs acc
)

$decl tbl_name $func ($decl st proto_est, $decl xs IR.ints.node)
  $call concat ("mpl_tbl", $call int_to_str ($call T.hash_str ($call tbl_key (st, xs, ""), 0, 0)))


$decl is_fn_ty $func ($decl t T.proto_ty) $match t ($case {$prop tag "func"} true, $case t false)

// The signature a call through the object makes for member `j`: the trait's member type,
// or `() -> T` for a scalar member, whose entry answers it (`scalar_fn`). -1 when it is not
// interned, which the entry then takes as agreeing — what it always did.
$decl tab_want $func ($decl ts T.tys.node, $decl tid 0, $decl j 0) {
  $decl tt  $call T.unroll ($call type_at (ts, tid))
  $decl ret $match tt (
      $case {$prop tag "trait"} {
        $decl m    $call T.fields.nth ($call T.fields.val (tt.members), j)
        $decl mt   $call T.trait_member (tt, m.name, tt)
        $decl ret2 $call ty_id (ts, $if ($call is_fn_ty (mt)) mt ($call T.t_func (T.tys.nil, mt)))
      }.ret2,
      $case tt -1
    )
}.ret

// Whether member function `k` can stand in the table as itself for signature `want`: each
// of the trait's parameters coerces freely into the member's, and the member's result
// into the trait's — `fn_free`'s question, with the member's side read off `IR.fn`.
// A component that is not interned is taken as agreeing, which is what every entry did
// before; the adapter is for what is known. The case that reaches it is a trait taken inside
// the block it describes — `$traitsof s2` in one of `s2`'s own props — whose member being
// lowered at that point has no type yet (⊥), so its signature is unknown to lowering as much
// as to this. Recording lowering's signatures on the object was tried and changed nothing.
$decl comp_free_or $func ($decl st proto_est, $decl ts T.tys.node, $decl a 0, $decl b 0)
  $if ($or $call lt (a, 0) $call lt (b, 0)) true ($call comp_free (st, ts, a, b, 0))
$decl ids_free $func ($decl st proto_est, $decl ts T.tys.node, $decl ws T.tys.node,
                      $decl fs IR.ints.node) $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"}
        $if ($call comp_free_or (st, ts, $call ty_id (ts, ws.head), fs.head))
            ($call ids_free (st, ts, $call T.tys.val (ws.tail), $call IR.ints.val (fs.tail)))
            false,
      $case fs false),
  $case ws ($call IR.ints.is_nil (fs))
)
$decl entry_free $func ($decl st proto_est, $decl ts T.tys.node, $decl want 0, $decl k 0)
  $if ($call lt (want, 0)) true {
    $decl w   $call T.unroll ($call type_at (ts, want))
    $decl f   ($call em_at ($call res_fn (st, k))).fn
    $decl ret $match w (
        $case {$prop tag "func"}
          $if ($call comp_free_or (st, ts, f.result, $call ty_id (ts, w.result)))
              ($call ids_free (st, ts, $call T.tys.val (w.params), $call IR.ints.val (f.params)))
              false,
        $case w true
      )
  }.ret

$decl tab_free $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.ints.node,
                      $decl tid 0, $decl j 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call entry_free (st, ts, $call tab_want (ts, tid, j), xs.head))
        ($call tab_free (st, ts, $call IR.ints.val (xs.tail), tid, $call add (j, 1)))
        false,
  $case xs true
)

// A table that needs no adapter is named from its members alone, as it always was, so a
// program with none emits what it did before; one that does is named for its trait too.
$decl tab_name $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.ints.node,
                      $decl tid 0)
  $if ($call tab_free (st, ts, xs, tid, 0)) ($call tbl_name (st, xs))
      ($call concat ($call tbl_name (st, xs), $call concat ("_", $call ty_name (ts, tid))))
$decl tad_name $func ($decl tn "", $decl j 0)
  $call concat (tn, $call concat ("_a", $call int_to_str (j)))

// §4.13: the storage a name already has — a frame slot, a capture in the environment, or
// a global's static (§4.10). `verify` has checked it is one of the three.
$decl addr_of $func ($decl st proto_est, $decl fi 0, $decl x IR.proto_expr) $match x (
  $case {$prop tag "local"}   ($call concat ("&", $call slot_name (x.slot))),
  $case {$prop tag "capture"}
    ($call concat ("&((", $call concat ($call env_name (st, fi),
        $call concat (" *)env)->c", $call int_to_str (x.slot))))),
  $case {$prop tag "global"}  ($call concat ("&", $call gbl_name (st, x.fn))),
  $case x ($do ($call eerr (st, "an address of something that is not a name")) "0")
)

// A candidate with no wrapper of its own gets a generated one (`emit_pw`), at the candidate's
// type, which lowering interned for this (`intern_cands`).
$decl prim_pairs $func ($decl st proto_est, $decl ts T.tys.node, $decl n "", $decl cs T.tys.node,
                        $decl acc strs.node) $match cs (
  $case {$prop tag "cons"} {
    $decl w0   $call prim_wrap (n, $call prim_kind ($call T.tval (cs.head)))
    $decl ci   $if ($call eq_str (w0, "")) ($call ty_id (ts, $call T.tval (cs.head))) -1
    $decl w    $if ($call lt (-1, ci)) ($call ad_name (st, ci, ci, -2, n)) w0
    $decl e    $if ($call eq_str (w, ""))
                   ($call eerr (st, $call concat ("cannot emit the intrinsic ", n))) ()
    $decl ret  $call prim_pairs (st, ts, n, $call T.tys.val (cs.tail), $call strs.cons (
                   $call concat ("(mpl_fun){(void *)", $call concat ($if ($call eq_str (w, ""))
                       "0" w, ", NULL}")), acc))
  }.ret,
  $case cs ($call strs.reverse (acc, strs.nil))
)

// §7.6's frame storage: a `$new` is a C local of the function it stands in, released by
// C's own return — no allocator, no header, no runtime component. §5.3a is what makes that
// sound: storage never holds a place, a result holds only places that came in, and a
// tail call passes none this call made, so nothing can reach the local once its function
// has returned or its loop has gone round. Each site runs at most once per activation —
// morphl has no loops — so one local per site is enough, named by the node's §9.3 index.
//
// They are declared with the slots, at the top of the function or of a group member's
// `case`, never where the `$new` stands: a place made inside an `$if` arm is used after
// the arm, and a C local's lifetime is its C block. A thunk runs once, from `mpl_init`,
// and its value is the global's (§4.10): its storage is a `static` local, the program's
// frame, which is §7.6's top level being the outermost frame.
$decl is_frame_new $func ($decl ts T.tys.node, $decl ty 0) {
  $decl t   $call T.unroll ($call type_at (ts, ty))
  $decl ret $match t ($case {$prop tag "ref"} ($call not ($call T.is_alloc (t.kind))), $case t false)
}.ret

$fwd news_of

$decl news_list $func ($decl ts T.tys.node, $decl xs IR.exprs.node, $decl acc IR.exprs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call news_list (ts, $call IR.exprs.val (xs.tail), $call news_of (ts, xs.head, acc)),
    $case xs acc
  )

$decl news_slots $func ($decl ts T.tys.node, $decl xs IR.bslots.node, $decl acc IR.exprs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call news_slots (ts, $call IR.bslots.val (xs.tail), $call news_of (ts, xs.head.init, acc)),
    $case xs acc
  )

$decl news_arms $func ($decl ts T.tys.node, $decl xs IR.arms.node, $decl acc IR.exprs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call news_arms (ts, $call IR.arms.val (xs.tail), $call news_of (ts, xs.head.body, acc)),
    $case xs acc
  )

// Every `new` of frame kind in a body, in any position: the same walk as `xt_of`. A
// `$func` literal's body is its own function and is not entered — a `closure` node holds
// only its captures.
$decl news_of $func ($decl ts T.tys.node, $decl e IR.proto_expr, $decl acc IR.exprs.node) $match e (
  $case {$prop tag "new"} {
    $decl a2  $call news_of (ts, $call IR.eval (e.init), acc)
    $decl ret $if ($call is_frame_new (ts, e.ty)) ($call IR.exprs.cons (e, a2)) a2
  }.ret,
  $case {$prop tag "field"}   ($call news_of (ts, $call IR.eval (e.target), acc)),
  $case {$prop tag "deref"}   ($call news_of (ts, $call IR.eval (e.src), acc)),
  $case {$prop tag "copy"}    ($call news_of (ts, $call IR.eval (e.src), acc)),
  $case {$prop tag "try"}
    $call news_list (ts, $call IR.exprs.val (e.pre),
        $call news_of (ts, $call IR.eval (e.value), acc)),
  $case {$prop tag "set"}
    $call news_of (ts, $call IR.eval (e.value), $call news_of (ts, $call IR.eval (e.target), acc)),
  $case {$prop tag "do"}
    $call news_of (ts, $call IR.eval (e.then), $call news_of (ts, $call IR.eval (e.first), acc)),
  $case {$prop tag "if"}
    $call news_of (ts, $call IR.eval (e.els),
        $call news_of (ts, $call IR.eval (e.then),
            $call news_of (ts, $call IR.eval (e.cond), acc))),
  $case {$prop tag "call"}
    $call news_list (ts, $call IR.exprs.val (e.args),
        $call news_of (ts, $call IR.eval (e.callee), acc)),
  $case {$prop tag "group"}   ($call news_list (ts, $call IR.exprs.val (e.items), acc)),
  $case {$prop tag "closure"} ($call news_list (ts, $call IR.exprs.val (e.captures), acc)),
  $case {$prop tag "block"}   ($call news_slots (ts, $call IR.bslots.val (e.slots), acc)),
  $case {$prop tag "switch"}
    $call news_of (ts, $call IR.eval (e.default),
        $call news_arms (ts, $call IR.arms.val (e.arms),
            $call news_of (ts, $call IR.eval (e.scrut), acc))),
  $case {$prop tag "tobj"}    ($call news_of (ts, $call IR.eval (e.ref), acc)),
  $case {$prop tag "tmem"}    ($call news_of (ts, $call IR.eval (e.obj), acc)),
  $case {$prop tag "addr"}    ($call news_of (ts, $call IR.eval (e.src), acc)),
  $case e acc
)

$decl new_pos $func ($decl xs IR.ints.node, $decl id 0, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_int (xs.head, id)) k
        ($call new_pos ($call IR.ints.val (xs.tail), id, $call add (k, 1))),
  $case xs -1
)
$decl new_local $func ($decl st proto_est, $decl id 0)
  $call concat ("n", $call int_to_str ($call new_pos ($call IR.ints.val (st.newids), id, 0)))
$decl new_ids $func ($decl xs IR.exprs.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call new_ids ($call IR.exprs.val (xs.tail),
                   $call IR.ints.cons (($call IR.eval (xs.head)).id, acc)),
  $case xs ($call IR.ints.reverse (acc, IR.ints.nil))
)

// The C type a `new` stores: its node's pointee, as the `new` case reads it.
$decl new_ctype $func ($decl st proto_est, $decl ts T.tys.node, $decl e IR.proto_expr) {
  $decl x   e
  $decl ret $match x (
      $case {$prop tag "new"} {
        $decl pid  $call pointee_of (st, ts, x.ty)
        $decl wnt  $if ($call lt (-1, pid)) pid ($call IR.eval (x.init)).ty
        $decl ret2 $call c_type (st, ts, wnt)
      }.ret2,
      $case x "int64_t"
    )
}.ret

$decl emit_news_list $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.exprs.node,
                            $decl stat P.boolean) $match xs (
  $case {$prop tag "cons"}
    $do ($call say (st, $call concat ($if stat "  static " "  ", $call concat (
             $call new_ctype (st, ts, xs.head), $call concat (" ", $call concat (
             $call new_local (st, ($call IR.eval (xs.head)).id), ";\n"))))))
        ($call emit_news_list (st, ts, $call IR.exprs.val (xs.tail), stat)),
  $case xs ()
)

$decl emit_news $func ($decl st proto_est, $decl ts T.tys.node, $decl body IR.proto_expr,
                       $decl stat P.boolean) {
  $decl ns  $call news_of (ts, body, IR.exprs.nil)
  $decl w   $set st.newids ($call new_ids (ns, IR.ints.nil))
  $decl ret $call emit_news_list (st, ts, ns, stat)
}.ret

// §4.15a: a `$try`'s pending deferrals, each run for effect where the return happens.
$decl emit_pre $func ($decl st proto_est, $decl fi 0, $decl xs IR.exprs.node, $decl ts T.tys.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl tv  $call into_tmp (st, fi, xs.head, ts)
    $decl d1  $call say (st, $call concat ("  (void)", $call concat (tv, ";\n")))
    $decl ret $call emit_pre (st, fi, $call IR.exprs.val (xs.tail), ts)
  }.ret,
  $case xs ()
)

$decl emit_expr0 $func ($decl st proto_est, $decl fi 0, $decl e IR.proto_expr,
                        $decl dest "", $decl ts T.tys.node) $match e (
  // C has no negative literals: `-9223372036854775808` negates a constant too big for
  // `int64_t`, so the one value with no positive counterpart is spelt as arithmetic.
  $case {$prop tag "int"}
    $call assign (st, dest, $if ($call eq_int (e.v, -9223372036854775808))
        "(-9223372036854775807 - 1)" ($call int_to_str (e.v))),
  // §3.1: a float literal is kept as its source text, which is a valid C double.
  $case {$prop tag "float"} ($call assign (st, dest, e.text)),
  $case {$prop tag "bool"}
    $call say_ps (st, $call strs.cons ("  ", $call strs.cons (dest,
        $call strs.cons ($if e.v " = 1;\n" " = 0;\n", strs.nil)))),
  // At a type that is not a scalar it is §8's example standing in for a value of that type
  // (`lower.mpl`'s `ex_arg`), never read: zeroed whatever its layout.
  $case {$prop tag "unit"}
    $if ($call eq_str ($call c_type (st, ts, e.ty), "int64_t"))
        ($call say (st, $call concat ("  ", $call concat (dest, " = 0;\n"))))
        ($call say (st, $call concat ("  memset(&", $call concat (dest,
            $call concat (", 0, sizeof ", $call concat (dest, ");\n")))))),
  // An inferred generic's value (`lower.mpl`'s `tyhole`), which lowering reports anywhere
  // but a type-only position — so this is reached only in code nothing runs, such as a
  // parameter default's `$func` literal, lifted while its type was derived. `mpl_panic`
  // does not return, so `dest` is never read. The message is the compiler's own ASCII.
  $case {$prop tag "panic"}
    $call say (st, $call concat ("  mpl_panic(\"", $call concat (e.msg, "\");\n"))),
  $case {$prop tag "str"} ($call assign (st, dest, $call c_str_lit (e.text))),
  $case {$prop tag "local"}
    $call assign (st, dest, $call slot_name (e.slot)),
  // Naming a global is one of two things, and the type says which. A function
  // named as a value is §7.3's pair — and a top-level function captures
  // nothing, so its environment is null, which is what makes the pair two
  // words whatever the signature. Anything else is a top-level `$decl` that
  // was lowered to a thunk and has a static of its own, assigned once by
  // `mpl_init` (§4.10, source order).
  $case {$prop tag "global"}
    // A thunk's index names its static and nothing else (§4.10: one cell,
    // assigned once in source order). Every other global is a function, and a
    // function named as a value is §7.3's pair — with a null environment,
    // because a top-level function captures nothing, which is what makes the
    // pair two words whatever the signature.
    $if ($call is_thunk (st, e.fn)) ($call assign (st, dest, $call gbl_name (st, e.fn)))
        ($do ($call assign (st, $call concat (dest, ".code"),
                  $call concat ("(void *)", $call fn_name (st, e.fn))))
             ($call assign (st, $call concat (dest, ".env"), "NULL"))),
  // §4.15: the root block declares `err` and `none` as prop-only blocks, so a
  // `prim` can stand in value position as well as callee position. With no
  // fields there is nothing to initialise but the placeholder C needs.
  $case {$prop tag "prim"} {
    $decl t $call type_at (ts, e.ty)
    $decl ret $match t (
        $case {$prop tag "block"}
          $if ($call T.fields.is_nil ($call T.fields.val (t.fields)))
              ($call assign (st, dest, $call concat ("(", $call concat ($call c_type (st, ts, e.ty),
                   "){0}"))))
              ($call eerr (st, $call concat ("cannot emit the intrinsic ", e.name))),
        // §8's `$primitives.u8`: a byte, as `0` is an `Int` — an example, whose value is 0.
        $case {$prop tag "u8"} ($call assign (st, dest, "0")),
        // §7.3: an intrinsic named as a value is the pair, like any other
        // function. §8's arithmetic is emitted infix when it is *called*, so
        // the pair points at a wrapper that exists only to have an address.
        $case {$prop tag "func"} {
          $decl w0   $call prim_wrap (e.name, $call prim_kind (t))
          // One with no hand-written wrapper gets a generated one (`emit_pw`).
          $decl w    $if ($call eq_str (w0, "")) ($call ad_name (st, e.ty, e.ty, -2, e.name)) w0
          $decl ret2 $if ($call eq_str (w, ""))
              ($call eerr (st, $call concat ("cannot emit the intrinsic ", e.name)))
              ($do ($call assign (st, $call concat (dest, ".code"), $call concat ("(void *)", w)))
                   ($call assign (st, $call concat (dest, ".env"), "NULL")))
        }.ret2,
        // §4.8: an overloaded intrinsic as a value is the group of its candidates,
        // each a pair at its wrapper.
        $case {$prop tag "over"} {
          $decl ws   $call prim_pairs (st, ts, e.name, $call T.tys.val (t.cands), strs.nil)
          $decl ret2 $call assign (st, dest, $call concat ("(", $call concat (
              $call c_type (st, ts, e.ty), $call concat ("){", $call concat (
              $call join_args (ws, "", true), "}")))))
        }.ret2,
        $case t ($call eerr (st, $call concat ("cannot emit the intrinsic ", e.name)))
      )
  }.ret,
  // §4.16: an extern named as a *value* rather than called. §7.3 makes a function
  // value a pair and a C function has no `void *env`, so the pair points at the
  // generated wrapper — the same device §8's operators need, and for the same
  // reason. The environment is `NULL`: a C function has nothing to capture.
  $case {$prop tag "extern"}
    $do ($call assign (st, $call concat (dest, ".code"),
             $call concat ("(void *)", $call xt_sym (st, e.sym))))
        ($call assign (st, $call concat (dest, ".env"), "NULL")),
  $case {$prop tag "call"} ($call emit_call (st, fi, e, dest, ts)),
  $case {$prop tag "if"} {
    $decl c   $call fresh_tmp (st)
    $decl d0  $call say (st, $call concat ("  int64_t ", $call concat (c, ";\n")))
    $decl d1  $call emit_expr (st, fi, e.cond, c, ts)
    $decl d2  $call say (st, $call concat ("  if (", $call concat (c, ") {\n")))
    $decl d3  $call emit_as (st, fi, e.then, dest, e.ty, ts)
    $decl d4  $call say (st, "  } else {\n")
    $decl d5  $call emit_as (st, fi, e.els, dest, e.ty, ts)
    $decl ret $call say (st, "  }\n")
  }.ret,
  $case {$prop tag "do"} {
    $decl tv $call into_tmp (st, fi, e.first, ts)
    // §4.8b runs the first operand for effect and discards it, so C is right
    // that the temporary is never read — say so rather than silence the
    // warning for the whole file.
    $decl d1  $call say (st, $call concat ("  (void)", $call concat (tv, ";\n")))
    $decl ret $call emit_expr (st, fi, e.then, dest, ts)
  }.ret,
  // §4.5: each entry is assigned to its slot in order — a later `$decl` may
  // name an earlier one — and the block's value is the struct of those slots
  // afterwards.
  // §7.2: "Groups are laid out elementwise." Each item into its own temporary
  // first, then the struct literal — the same shape a block gets, and for the
  // same reason: a C initializer cannot hold the statements an item may need.
  $case {$prop tag "group"} {
    $decl ns $call emit_gitems (st, fi, $call IR.exprs.val (e.items), ts, strs.nil)
    $decl ret  $call say (st, $call concat ("  ", $call concat (dest,
        $call concat (" = (", $call concat ($call c_type (st, ts, e.ty),
        $call concat ("){", $call concat ($call join_args (ns, "", true), "};\n")))))))
  }.ret,
  $case {$prop tag "block"} {
    $decl d0 $call emit_slot_inits (st, fi, $call IR.bslots.val (e.slots), ts)
    $decl d1 $call say (st, $call concat ("  ", $call concat (dest,
        $call concat (" = (", $call concat ($call c_type (st, ts, e.ty), "){")))))
    $decl d2  $call emit_slot_reads (st, $call IR.bslots.val (e.slots), true)
    $decl ret $call say (st, "};\n")
  }.ret,
  // §4.6 as a layout position (§7.2).
  $case {$prop tag "field"} {
    $decl tgt $call IR.eval (e.target)
    $decl tv  $call fresh_tmp (st)
    $decl d0  $call say_decl (st, $call c_type (st, ts, tgt.ty), tv)
    $decl d1  $call emit_expr (st, fi, tgt, tv, ts)
    // §5.1: a union whose members share an ordered prefix has that prefix in
    // common, and C guarantees a common initial sequence is readable through
    // any member of a union of structs — so the first member serves for all
    // of them. Lowering already checked that every member has the field at
    // this position.
    $decl tt  $call T.unroll ($call type_at (ts, tgt.ty))
    $decl thru $match tt (
        $case {$prop tag "union"} $if ($call T.same (tt, T.t_bool)) "" ".u.m0",
        $case tt ""
      )
    $decl ret   $call assign_ps (st, dest, $call strs.cons (tv, $call strs.cons (thru,
                  $call strs.cons (".f", $call strs.cons ($call int_to_str (e.index),
                  $call semi ())))))
  }.ret,
  // §4.2: the only way storage comes into existence. §7.4 makes `&T` a thin
  // pointer, so this is one allocation and one store.
  $case {$prop tag "new"} {
    $decl v   $call IR.eval (e.init)
    $decl pid $call pointee_of (st, ts, e.ty)
    // Not a reference type is not supposed to happen; falling back to the
    // operand keeps the old behaviour rather than inventing a worse one.
    $decl wnt $if ($call lt (-1, pid)) pid v.ty
    $decl vt  $call c_type (st, ts, wnt)
    $decl tv  $call decl_tmp (st, ts, wnt)
    $decl d1  $call emit_as (st, fi, v, tv, wnt, ts)
    // Frame storage is the local `emit_news` declared for this site; allocated storage
    // is the allocator's (§7.6).
    $decl d0  $call assign (st, dest, $if ($call is_frame_new (ts, e.ty))
                  ($call concat ("&", $call new_local (st, e.id)))
                  ($call concat ("(", $call concat (vt,
                  $call concat (" *)mpl_alloc((int64_t)sizeof(", $call concat (vt, "))"))))))
    $decl ret   $call say_ps (st, $call strs.cons ("  *", $call strs.cons (dest,
                  $call strs.cons (" = ", $call strs.cons (tv, $call semi ())))))
  }.ret,
  // §5.4's implicit read, which lowering made explicit.
  $case {$prop tag "deref"} {
    $decl sv  $call into_tmp (st, fi, e.src, ts)
    $decl ret $call assign (st, dest, $call concat ("*", sv))
  }.ret,
  // §4.4: writes *through* storage, and evaluates to the written value.
  $case {$prop tag "set"} {
    $decl tn $call IR.eval (e.target)
    $decl tg $call into_tmp (st, fi, tn, ts)
    $decl vn $call IR.eval (e.value)
    // What is *stored* is what the storage holds, not what the value node
    // happens to be — §5.1 and §4.8a again. But the node's own type is the
    // **written value's**: §4.4 makes `$set` evaluate to the value written,
    // and both `infer_set` and lowering answer `v.ty`.
    //
    // So the value is built at the node's type and coerced **up** into the
    // storage's, not the other way round. Building it at the storage's type
    // first and coercing from there into the node's went the wrong direction:
    // a member written into union-typed storage needed union -> member, which
    // is a narrowing and not a §7.4 coercion at all, so `emit_inject` emitted
    // *nothing* and the destination slot was left uninitialised. There were
    // five in the compiler's own C — every one a `$decl … $set …` whose
    // enclosing `{ … $decl out e }.out` then read every slot to build its
    // struct, which is reading an uninitialised automatic. `cc -Wall` on the
    // emitted C is what found it; nothing in the morphl suites could.
    $decl pid $call pointee_of (st, ts, tn.ty)
    $decl wnt $if ($call lt (-1, pid)) pid vn.ty
    $decl vl  $call decl_tmp (st, ts, e.ty)
    $decl d1  $call emit_as (st, fi, vn, vl, e.ty, ts)
    $decl up  $call decl_tmp (st, ts, wnt)
    $decl d2  $call emit_inject (st, ts, up, vl, e.ty, wnt)
    $decl d0  $call say (st, $call concat ("  *", $call concat (tg,
                  $call concat (" = ", $call concat (up, ";\n")))))
    // §4.4: the result is the value that was written, at its own type.
    $decl ret   $call assign (st, dest, vl)
  }.ret,
  // §4.7, as §7.5's discriminator test — the one construct that reads runtime
  // type information. Several `case` labels may share a body, because an arm
  // answers for every member no earlier arm claimed.
  // §4.7, as §7.5's discriminator test — the one construct that reads runtime
  // type information. Several `case` labels may share a body, because an arm
  // answers for every member no earlier arm claimed.
  $case {$prop tag "switch"} {
    $decl sc $call IR.eval (e.scrut)
    // §5.5: a `μ` *is* its unrolling, so the members `$match` discriminates
    // over are the unrolling's — and they are in the order
    // `emit_union_struct` laid the C union out in, because both ask
    // `T.unroll` the same question.
    // §4.12: a `with` is laid out as its base, so it switches on the base's discriminator.
    $decl sct $call type_at (ts, sc.ty)
    $decl st2 $call T.unroll ($call T.with_base ($call T.unroll (sct)))
    $decl ret $match st2 (
        $case {$prop tag "union"} {
          $decl sv $call into_tmp (st, fi, sc, ts)
          // §3.2: a boolean is its own discriminator.
          $decl bl $call T.same (st2, T.t_bool)
          // The members as lowering numbered them, a `with`'s keeping its props.
          $decl ms $call T.match_members (sct)
          $decl d0 $call say (st, $call concat ("  switch ((int)",
                       $call concat (sv, $if bl ") {\n" ".tag) {\n")))
          $decl d1 $call emit_cases (st, fi, $call IR.arms.val (e.arms), dest, e.ty, ts, sv,
                       ms, bl)
          // §5.6 checked exhaustiveness, so nothing reaches this.
          $decl d2   $call say (st, "  default: mpl_panic(\"no $match arm applied\");\n  }\n")
          $decl ret2 ()
        }.ret2,
        // Not a union, so there is no discriminator and no choice: §4.7's
        // first arm covers the whole type. The scrutinee is still evaluated (§7.1): it
        // used to be dropped, so `$match ($call bump ()) ($case 0 5)` never bumped.
        $case st2 {
          $decl sv   $call into_tmp (st, fi, sc, ts)
          $decl d0   $call say (st, $call concat ("  (void)", $call concat (sv, ";\n")))
          $decl xs   $call IR.arms.val (e.arms)
          $decl d1   $match xs (
              $case {$prop tag "cons"}
                $if ($call eq_int (xs.head.slot, -1)) ()
                    ($call assign (st, $call slot_name (xs.head.slot), sv)),
              $case xs ())
          $decl ret2 $call emit_first_arm (st, fi, xs, dest, e.ty, ts)
        }.ret2
      )
  }.ret,
  // §7.3: the captures are copied *here*, where the literal stood, into an
  // environment the pair points at. The struct is anonymous — nothing reads it
  // but the lifted body, which knows its shape from the capture order.
  // §7.3: the pair is a code pointer and an environment. **A literal with no
  // free names has no environment**, and `emit_envs` emits `mpl_env<N>` only for
  // a function that captures — so allocating one unconditionally named a struct
  // that was never declared. Unreached for a long time because every `$func`
  // literal in the compiler's own source captures something; `cc` is what found
  // it, on a `$func` used as a value whose body mentions nothing outside itself.
  $case {$prop tag "closure"} {
    $decl cs $call IR.exprs.val (e.captures)
    $decl en $call env_name (st, e.fn)
    $decl d2 $call assign (st, $call concat (dest, ".code"),
                 $call concat ("(void *)", $call fn_name (st, e.fn)))
    $decl ret  $if ($call is_self_closure (e, fi))
        // The closure over this very function and its own captures, in order — a local
        // `$func` naming itself (P10) — is the environment this call already has.
        ($call assign (st, $call concat (dest, ".env"), "env"))
      ($if ($call IR.exprs.is_nil (cs))
        ($call assign (st, $call concat (dest, ".env"), "0")) {
          $decl ev $call fresh_tmp (st)
          $decl d0 $call say (st, $call concat ("  ", $call concat (en,
                       $call concat (" *", $call concat (ev,
                       $call concat (" = (", $call concat (en,
                       $call concat (" *)mpl_alloc((int64_t)sizeof(", $call concat (en, "));\n")))))))))
          $decl d1 $call emit_env (st, fi, cs, ev, 0, ts)
          $decl ret2  $call assign (st, $call concat (dest, ".env"),
                       $call concat ("(void *)", ev))
        }.ret2)
  }.ret,
  // §6: a trait object is its referent's address and its implementation's table.
  $case {$prop tag "tobj"} {
    $decl rv  $call into_tmp (st, fi, $call IR.eval (e.ref), ts)
    $decl d0  $call assign (st, $call concat (dest, ".ref"), $call concat ("(void *)", rv))
    $decl ret $call assign (st, $call concat (dest, ".tbl"),
                  $call concat ($call tab_name (st, ts, $call IR.ints.val (e.fns), e.ty), "()"))
  }.ret,
  // A member through the object is §7.3's pair: the table's shim, whose environment
  // *is* the referent — so a call is an ordinary indirect call (§10 item 13).
  $case {$prop tag "tmem"} {
    $decl ov  $call into_tmp (st, fi, $call IR.eval (e.obj), ts)
    $decl d0  $call assign (st, $call concat (dest, ".code"),
                  $call concat (ov, $call concat (".tbl[",
                      $call concat ($call int_to_str (e.idx), "]"))))
    $decl ret $call assign (st, $call concat (dest, ".env"), $call concat (ov, ".ref"))
  }.ret,
  $case {$prop tag "addr"}
    ($call assign (st, dest, $call addr_of (st, fi, $call IR.eval (e.src)))),
  // §7.3 again: a capture is read out of the environment the pair carried in.
  $case {$prop tag "capture"}
    $call assign (st, dest, $call concat ("((", $call concat ($call env_name (st, fi),
        $call concat (" *)env)->c", $call int_to_str (e.slot))))),
  // §4.15: evaluate, and if the discriminator says the pattern matched, inject
  // that member into the function's result and return. Otherwise carry on with
  // what is left — which lowering already computed as this node's type.
  $case {$prop tag "try"} {
    $decl v  $call IR.eval (e.value)
    $decl vt $call type_at (ts, v.ty)
    $decl tv $call into_tmp (st, fi, v, ts)
    $decl ms $match ($call T.with_base (vt)) (
        $case {$prop tag "union"} ($call T.match_members (vt)),
        $case vt T.tys.nil)
    $decl mf $call find_ty (ts, $call T.tys.nth (ms, e.disc))
    $decl rf $call find_ty (ts, $call type_at (ts, e.ty))
    $decl d0 $call say (st, $call concat ("  if ((int)", $call concat (tv,
                 $call concat (".tag == ", $call concat ($call int_to_str (e.disc), ") {\n")))))
    $decl dp $call emit_pre (st, fi, $call IR.exprs.val (e.pre), ts)
    // A miss used to fall back to index 0 and inject whatever type that was.
    $decl d1 $if mf.hit
        ($call emit_inject (st, ts, "ret",
             $call concat (tv, $call concat (".u.m", $call int_to_str (e.disc))),
             mf.id, $call P.ival (st.fnres)))
        ($call eerr (st, "$try returns a member whose type was never interned"))
    $decl d2 $do ($call emit_return (st)) ($call say (st, "  }\n"))
    // What survives is a single member, so reading it out is the narrowing.
    $decl ret  $call assign (st, dest, $call concat (tv,
                 $call concat (".u.m", $call int_to_str ($call other_disc (ms, e.disc, 0)))))
  }.ret,
  // §7.4's coercion, made explicit by lowering where it could not be left to
  // the use site — `$union`'s value is a member and its type is the union.
  $case {$prop tag "copy"} {
    $decl sv  $call IR.eval (e.src)
    $decl tv  $call into_tmp (st, fi, sv, ts)
    $decl ret $call emit_inject (st, ts, dest, tv, sv.ty, e.ty)
  }.ret,
  $case e ($call eerr (st, $call concat ("cannot emit ", $call IR.show (e))))
)

// `mplc -g`: a node's statements under its line when lowering noted one (`line_at`), and the
// line before it back after them — a call's own statement follows its arguments', and is the
// call's line, not the last argument's.
$decl emit_lined $func ($decl st proto_est, $decl fi 0, $decl e IR.proto_expr,
                        $decl dest "", $decl ts T.tys.node) {
  $decl ln  $call P.ival (em_lnow)
  $decl lf  $call P.sval (em_lfnow)
  $decl la  $call line_at (st, $call IR.id_of (e))
  $decl x   $call emit_expr0 (st, fi, e, dest, ts)
  $decl ret $do ($set em_lnow ln) ($do ($set em_lfnow lf) ())
}.ret
// Every node's statements. Without lines it is `emit_expr0`, a tail call.
$decl emit_expr $func ($decl st proto_est, $decl fi 0, $decl e IR.proto_expr,
                       $decl dest "", $decl ts T.tys.node)
  $if ($call P.bval (em_lgo)) ($call emit_lined (st, fi, e, dest, ts))
      ($call emit_expr0 (st, fi, e, dest, ts))

// -------------------------------------------------------------- functions

$decl emit_params $func ($decl st proto_est, $decl xs IR.ints.node, $decl ts T.tys.node,
                         $decl i 0, $decl first P.boolean) $match xs (
  $case {$prop tag "cons"} {
    $decl d $call say_ps (st, $call strs.cons ($if first "" ", ",
        $call strs.cons ($call c_type (st, ts, xs.head),
        $call strs.cons (" ", $call strs.cons ($call slot_name (i), strs.nil)))))
    $decl ret $call emit_params (st, xs.tail, ts, $call add (i, 1), false)
  }.ret,
  $case xs ()
)

// The slots past the parameters, each with its own type (§7.2).
$decl emit_slots $func ($decl st proto_est, $decl xs IR.ints.node, $decl ts T.tys.node,
                        $decl i 0, $decl skip 0) $match xs (
  $case {$prop tag "cons"} {
    $decl d $if ($call lt (i, skip)) ()
        ($call say_decl (st, $call c_type (st, ts, xs.head), $call slot_name (i)))
    $decl ret $call emit_slots (st, xs.tail, ts, $call add (i, 1), skip)
  }.ret,
  $case xs ()
)

$decl emit_fn $func ($decl st proto_est, $decl i 0, $decl f IR.proto_fn, $decl ts T.tys.node) {
  $decl np  $call IR.ints.length (f.params, 0)
  // A temporary is a C **local**, so its number need only be unique inside this
  // function — and resetting here is what makes a body's text depend on the body
  // alone. It used to run from one counter across the whole program, so emitting
  // a module later in the walk renamed every temporary in it: `prelude.c` differed
  // between two programs in nothing but `t1955` against `t2115`.
  $decl z0  $set st.ntmp 0
  // `mplc -g`: the function's own line for its header and declarations (`line_at`).
  $decl ln0 $call line_at (st, $call IR.id_of (f.body))
  // `static` unless the function is a module member. §4.14 makes a projection onto a
  // module the only way to name one across that edge, so `pub` is a property of the
  // function alone — which is what lets a module's text be cached on its own source.
  $decl h0  $call say (st, $call concat ($if ($call ext_fn (st, f)) "\n" "\nstatic ",
                $call concat ($call c_type (st, ts, f.result),
                $call concat (" ", $call concat ($call fn_name (st, i), "(void *env")))))
  $decl h1 $call emit_params (st, f.params, ts, 0, false)
  $decl h2 $call say (st, $call concat (") {  /* ", $call concat (f.name, " */\n")))
  $decl h3 $call say (st, "  (void)env;\n")
  $decl s0 $call emit_slots (st, $call IR.ints.val (f.slots), ts, 0, np)
  $decl s1 $call emit_news (st, ts, f.body, f.thunk)
  $decl fr $set st.fnres f.result
  // §6a: whether an indirect tail call in this body reports or drives.
  $decl ir0 $set st.inrep ($call reports (st, i))
  $decl r0  $call say (st, $call concat ("  ",
                $call concat ($call c_type (st, ts, f.result), " ret;\n")))
  $decl l0  $if f.self_tail ($call say (st, "  while (1) {\n")) ()
  $decl b0  $call emit_as (st, i, f.body, "ret", f.result, ts)
  $decl r1  $call emit_return (st)
  $decl l1  $if f.self_tail ($call say (st, "  }\n")) ()
  $decl ir1 $set st.inrep false
  $decl ret $do ($call say (st, "}\n")) ($call line_off (st))
}.ret

// §6a's mutual case: the group becomes one function with a state variable and
// one dispatch loop, and each member becomes a wrapper that enters at its own
// state — so calls from outside the group are unchanged.
//
// Restricted to a group whose members share a signature, which is what lets one
// parameter list and one `ret` serve them all. A group that does not is left as
// ordinary calls and reported, because emitting it wrongly would be worse.
$decl same_ints $func ($decl a IR.ints.node, $decl b IR.ints.node) $match a (
  $case {$prop tag "cons"}
    $match b (
        $case {$prop tag "cons"}
          $if ($call eq_int (a.head, b.head)) ($call same_ints (a.tail, b.tail)) false,
        $case b false
      ),
  $case a ($call IR.ints.is_nil (b))
)
$decl slot_args $func ($decl xs IR.ints.node, $decl i 0, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call slot_args (xs.tail, $call add (i, 1),
        $call concat (acc, $call concat (", ", $call slot_name (i)))),
  $case xs acc
)
$decl grp_name $func ($decl st proto_est) $call concat ("mpl_grp", $call P.sval (st.grpn))

// Set once at the top of each group emitter, from the group's first member's key.
$decl set_grpn $func ($decl st proto_est, $decl g IR.ints.node)
  $set st.grpn ($call key_at (st, $call IR.ints.nth (g, 0)))

$decl fn_at $func ($decl fs IR.fns.node, $decl i 0) ($call em_at (i)).fn

$decl same_sig $func ($decl fs IR.fns.node, $decl g IR.ints.node, $decl p IR.ints.node,
                      $decl res 0) $match g (
  $case {$prop tag "cons"} {
    $decl f $call fn_at (fs, g.head)
    $decl ret $if ($and $call eq_int (f.result, res)
                        $call same_ints ($call IR.ints.val (f.params), p))
                ($call same_sig (fs, g.tail, p, res)) false
  }.ret,
  $case g true
)


$decl emit_member $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                         $decl ts T.tys.node, $decl i 0) $match g (
  $case {$prop tag "cons"} {
    $decl f  $call fn_at (fs, g.head)
    $decl np $call IR.ints.length ($call IR.ints.val (f.params), 0)
    $decl d0 $call say (st, $call concat ("  case ", $call concat ($call int_to_str (i),
                 $call concat (": {  /* ", $call concat (f.name, " */\n")))))
    // The non-parameter slots live in the case's own block, so members do
    // not collide over a slot number.
    $decl d1  $call emit_slots (st, $call IR.ints.val (f.slots), ts, 0, np)
    $decl d1n $call emit_news (st, ts, f.body, f.thunk)
    $decl d2  $call emit_as (st, g.head, f.body, "ret", f.result, ts)
    $decl d3  $do ($call emit_return (st)) ($call say (st, "  }\n"))
    $decl ret $call emit_member (st, fs, g.tail, ts, $call add (i, 1))
  }.ret,
  $case g ()
)

$decl emit_wrappers $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                           $decl gi 0, $decl ts T.tys.node, $decl i 0) $match g (
  $case {$prop tag "cons"} {
    $decl f  $call fn_at (fs, g.head)
    // A group *member* keeps its own name, so another module can call it — `T.same` and
    // `T.sub` are both members of one — and its linkage has to match what the header
    // declared. The group *function* (`mpl_grpN`) stays `static`: it has no name outside
    // this file, because §4.14 keeps a tail-call cycle inside one module.
    // `mplc -g`: the member's own line, not the one the group function left (`line_at`).
    $decl ln $call line_at (st, $call IR.id_of (f.body))
    $decl h0 $call say (st, $call concat ($if ($call ext_fn (st, f)) "\n" "\nstatic ",
                 $call concat ($call c_type (st, ts, f.result),
                 $call concat (" ", $call concat ($call fn_name (st, g.head), "(void *env")))))
    $decl h1 $call emit_params (st, $call IR.ints.val (f.params), ts, 0, false)
    $decl h2 $call say (st, $call concat (") {  /* ", $call concat (f.name, " */\n  return ")))
    $decl h3 $call say (st, $call concat ($call grp_name (st),
                 $call concat ("(env, ", $call concat ($call int_to_str (i),
                 $call concat ($call slot_args ($call IR.ints.val (f.params), 0, ""),
                               ");\n}\n")))))
    $decl ret  $call emit_wrappers (st, fs, g.tail, gi, ts, $call add (i, 1))
  }.ret,
  $case g ()
)


// §6a's *general* case: a group whose members do not share a signature.
//
// The restriction above exists because the fast path gives the group function
// one parameter list and one `ret`, which only serves members that agree. The
// way out is to stop sharing either. Each member gets parameter variables of its
// own — `q<state>_<k>`, so no two members can collide — and the result leaves
// through an out-parameter, because a C function has exactly one return type and
// the members have several. Everything else is the fast path exactly: one
// dispatch loop, a `case` per member holding its body, a wrapper per member
// keeping its name and entering at its own state.
//
// The group function's parameters are therefore *every* member's parameters
// concatenated. A wrapper passes its own arguments in its own positions and a
// zero compound literal everywhere else — the other members' parameters are dead
// on entry at that state, and C needs something there.
//
// A tail call to member j fills `q<j>_*` and `continue`s, and the parallel-update
// problem the fast path has does not arise: a member reads its parameters out of
// `q` into its slots when its `case` is entered, so writing `q` cannot clobber
// what the arguments are being computed from.
$decl emit_qparams $func ($decl st proto_est, $decl xs IR.ints.node, $decl ts T.tys.node,
                          $decl si 0, $decl k 0) $match xs (
  $case {$prop tag "cons"} {
    $decl d $call say (st, $call concat (", ",
        $call concat ($call c_type (st, ts, xs.head),
        $call concat (" ", $call concat ($call qpre (si), $call int_to_str (k))))))
    $decl ret $call emit_qparams (st, xs.tail, ts, si, $call add (k, 1))
  }.ret,
  $case xs ()
)

$decl emit_gparams $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                          $decl ts T.tys.node, $decl si 0) $match g (
  $case {$prop tag "cons"} {
    $decl f   $call fn_at (fs, g.head)
    $decl d   $call emit_qparams (st, $call IR.ints.val (f.params), ts, si, 0)
    $decl ret $call emit_gparams (st, fs, g.tail, ts, $call add (si, 1))
  }.ret,
  $case g ()
)

// §7.2 puts the parameters in the first slots, so a member's `case` declares
// every slot it has and opens by copying the parameters in from its own `q`.
$decl copy_qparams $func ($decl st proto_est, $decl xs IR.ints.node, $decl si 0, $decl k 0)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call say (st, $call concat ("  ", $call concat ($call slot_name (k),
               $call concat (" = ", $call concat ($call qpre (si),
               $call concat ($call int_to_str (k), ";\n")))))))
          ($call copy_qparams (st, xs.tail, si, $call add (k, 1))),
    $case xs ()
  )

$decl emit_member_gen $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                             $decl ts T.tys.node, $decl si 0) $match g (
  $case {$prop tag "cons"} {
    $decl f  $call fn_at (fs, g.head)
    $decl rc $call c_type (st, ts, f.result)
    $decl d0 $call say (st, $call concat ("  case ", $call concat ($call int_to_str (si),
                 $call concat (": {  /* ", $call concat (f.name, " */\n")))))
    $decl d1  $call emit_slots (st, $call IR.ints.val (f.slots), ts, 0, 0)
    $decl d1n $call emit_news (st, ts, f.body, f.thunk)
    $decl d2  $call copy_qparams (st, $call IR.ints.val (f.params), si, 0)
    $decl d3  $call say (st, $call concat ("  ", $call concat (rc, " ret;\n")))
    $decl fr  $set st.fnres f.result
    $decl rr  $set st.retc rc
    $decl d4  $call emit_as (st, g.head, f.body, "ret", f.result, ts)
    $decl d5  $do ($call emit_return (st)) ($call say (st, "  }\n"))
    $decl ret $call emit_member_gen (st, fs, g.tail, ts, $call add (si, 1))
  }.ret,
  $case g ()
)

$decl emit_zeros $func ($decl st proto_est, $decl xs IR.ints.node, $decl ts T.tys.node)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call say (st, $call concat (", (",
               $call concat ($call c_type (st, ts, xs.head), "){0}"))))
          ($call emit_zeros (st, xs.tail, ts)),
    $case xs ()
  )

$decl emit_owns $func ($decl st proto_est, $decl xs IR.ints.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $do ($call say (st, $call concat (", ", $call slot_name (k))))
        ($call emit_owns (st, xs.tail, $call add (k, 1))),
  $case xs ()
)

$decl emit_fillers $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                          $decl ts T.tys.node, $decl si 0, $decl want 0) $match g (
  $case {$prop tag "cons"} {
    $decl f $call fn_at (fs, g.head)
    $decl d $if ($call eq_int (si, want))
        ($call emit_owns (st, $call IR.ints.val (f.params), 0))
        ($call emit_zeros (st, $call IR.ints.val (f.params), ts))
    $decl ret $call emit_fillers (st, fs, g.tail, ts, $call add (si, 1), want)
  }.ret,
  $case g ()
)

$decl emit_wrappers_gen $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                               $decl gi 0, $decl ts T.tys.node, $decl all IR.ints.node,
                               $decl si 0) $match g (
  $case {$prop tag "cons"} {
    $decl f  $call fn_at (fs, g.head)
    $decl rc $call c_type (st, ts, f.result)
    $decl ln $call line_at (st, $call IR.id_of (f.body))
    $decl h0 $call say (st, $call concat ($if ($call ext_fn (st, f)) "\n" "\nstatic ",
                 $call concat (rc, $call concat (" ",
                 $call concat ($call fn_name (st, g.head), "(void *env")))))
    $decl h1 $call emit_params (st, $call IR.ints.val (f.params), ts, 0, false)
    $decl h2 $call say (st, $call concat (") {  /* ", $call concat (f.name,
                 $call concat (" */\n  ", $call concat (rc, " r;\n  ")))))
    $decl h3 $call say (st, $call concat ($call grp_name (st),
                 $call concat ("(env, ", $call concat ($call int_to_str (si), ", &r"))))
    $decl h4  $call emit_fillers (st, fs, all, ts, 0, si)
    $decl h5  $call say (st, ");\n  return r;\n}\n")
    $decl ret $call emit_wrappers_gen (st, fs, g.tail, gi, ts, all, $call add (si, 1))
  }.ret,
  $case g ()
)

$decl emit_group_gen $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                            $decl gi 0, $decl ts T.tys.node) {
  // One C function for the whole group (§6a), so one reset at its top: the
  // members share its scope, so their temporaries must be unique across the group
  // and need be unique no further.
  $decl z0 $set st.ntmp 0
  $decl z1 $call set_grpn (st, g)
  $decl h0  $call say (st, $call concat ("\nstatic void ",
                $call concat ($call grp_name (st), "(void *env, int64_t state, void *retp")))
  $decl h1  $call emit_gparams (st, fs, g, ts, 0)
  $decl h2  $call say (st, ") {\n  (void)env;\n")
  $decl g0  $set st.grp g
  $decl gn  $set st.gen true
  $decl l0  $call say (st, "  while (1) {\n  switch ((int)state) {\n")
  $decl m0  $call emit_member_gen (st, fs, g, ts, 0)
  $decl l1  $call say (st, "  default: mpl_panic(\"bad state\");\n  }\n  }\n}\n")
  $decl g1  $set st.grp IR.ints.nil
  $decl gn2 $set st.gen false
  $decl rr  $set st.retc ""
  $decl ret $call emit_wrappers_gen (st, fs, g, gi, ts, g, 0)
}.ret

$decl emit_group $func ($decl st proto_est, $decl fs IR.fns.node, $decl g IR.ints.node,
                        $decl gi 0, $decl ts T.tys.node) {
  // One C function for the whole group (§6a), so one reset at its top: the
  // members share its scope, so their temporaries must be unique across the group
  // and need be unique no further.
  $decl z0 $set st.ntmp 0
  $decl z1 $call set_grpn (st, g)
  $decl f0 $call fn_at (fs, $call IR.ints.nth (g, 0))
  $decl np $call IR.ints.length ($call IR.ints.val (f0.params), 0)
  $decl h0  $call say (st, $call concat ("\nstatic ",
                $call concat ($call c_type (st, ts, f0.result),
                $call concat (" ", $call concat ($call grp_name (st), "(void *env, int64_t state")))))
  $decl h1 $call emit_params (st, $call IR.ints.val (f0.params), ts, 0, false)
  $decl h2 $call say (st, ") {\n  (void)env;\n")
  $decl r0  $call say (st, $call concat ("  ",
                $call concat ($call c_type (st, ts, f0.result), " ret;\n")))
  $decl g0  $set st.grp g
  $decl fr  $set st.fnres f0.result
  $decl l0  $call say (st, "  while (1) {\n  switch ((int)state) {\n")
  $decl m0  $call emit_member (st, fs, g, ts, 0)
  $decl l1  $call say (st, "  default: mpl_panic(\"bad state\");\n  }\n  }\n}\n")
  $decl g1  $set st.grp IR.ints.nil
  $decl ret $call emit_wrappers (st, fs, g, gi, ts, 0)
}.ret

// Filtered by module like `emit_fns`, and a group *has* one: §4.14 lowers a module
// against the root block alone, so a module cannot name its importer and a tail-call
// cycle cannot cross that edge — every contified group therefore lives inside one
// module, which is checked (all five of the compiler's own are within `parser`, `types`
// or `emit`). Its module is its lowest member's.
$decl emit_groups $func ($decl st proto_est, $decl fs IR.fns.node, $decl gs IR.groups.node,
                         $decl gi 0, $decl ts T.tys.node, $decl md "") $match gs (
  $case {$prop tag "cons"} {
    $decl g    $call IR.ints.val (gs.head.members)
    $decl f0   $call fn_at (fs, $call IR.ints.nth (g, 0))
    $decl mine $call eq_str (f0.mod, md)
    $decl ok   $call same_sig (fs, g, $call IR.ints.val (f0.params), f0.result)
    // Both paths contify, so §7.7 holds either way; the fast one is kept
    // because it is what the emitted compiler's own hot mutual recursions go
    // through, and a shared signature lets it pass parameters as parameters
    // and return a value as a value.
    $decl d  $if ($call not (mine)) ()
                 ($if ok ($call emit_group (st, fs, g, gi, ts))
                         ($call emit_group_gen (st, fs, g, gi, ts)))
    $decl lo $call line_off (st)
    $decl ret  $call emit_groups (st, fs, $call IR.groups.val (gs.tail), $call add (gi, 1),
                 ts, md)
  }.ret,
  $case gs ()
)

// Forward declarations first: §4.10 is source order, but C needs every callee
// visible before its caller, and a `$fwd` group is mutually recursive by
// construction (§5.5).
// `pub` picks which half. The shared header declares the functions another module names,
// with no `static` because they must be reachable from another translation unit; a
// module's own output declares the rest `static`, because a `static` declaration in the
// header would be a promise every *other* file could not keep.
// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl emit_proto $func ($decl st proto_est, $decl f IR.proto_fn, $decl ts T.tys.node,
                        $decl i 0, $decl md "", $decl pub P.boolean) {
  $decl ex   $call ext_fn (st, f)
  $decl mine $if pub ex ($if ex false ($call eq_str (f.mod, md)))
  $decl h0 $if ($call not (mine)) ()
      ($call say (st, $call concat ($if pub "" "static ",
          $call concat ($call c_type (st, ts, f.result),
          $call concat (" ", $call concat ($call fn_name (st, i), "(void *env"))))))
  $decl h1 $if mine ($call emit_params (st, f.params, ts, 0, false)) ()
  $decl h2 $if mine ($call say (st, ");\n")) ()
  // The shared prototypes are each a declaration an output takes only if it names it.
  $decl ret $if ($and mine pub) ($call mark (st, "p", $call fn_name (st, i))) ()
}.ret
$decl emit_protos $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                         $decl i 0, $decl md "", $decl pub P.boolean) $match fs (
  $case {$prop tag "cons"}
    $do ($call emit_proto (st, fs.head, ts, i, md, pub))
        ($call emit_protos (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1), md, pub)),
  $case fs ()
)

// One static per thunk, and one assignment each in source order (§4.10). A
// later global may name an earlier one, and index order is source order, so
// running them in order is all it takes.
// §4.10's statics, **declared** in the header and **defined once** beside the `mpl_init`
// that assigns them. `static` was right while there was one output and is wrong with
// several: each file would take a private copy, and `mpl_init` would assign its own while
// every other module read a zero. Defining them all in one place also keeps `mpl_init`
// whole — a `static` global could only be assigned from its own file, which is what would
// force an `mpl_init` per module.
// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl emit_global $func ($decl st proto_est, $decl f IR.proto_fn, $decl ts T.tys.node,
                         $decl i 0, $decl decl_only P.boolean) {
  $decl d   $if f.thunk
      ($call say (st, $call concat ($if decl_only "extern " "",
          $call concat ($call c_type (st, ts, f.result),
          $call concat (" ", $call concat ($call gbl_name (st, i),
          $call concat (";  /* ", $call concat (f.name, " */\n")))))))) ()
  $decl ret $if ($and f.thunk decl_only) ($call mark (st, "g", $call gbl_name (st, i)))
                ()
}.ret
$decl emit_globals $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                          $decl i 0, $decl decl_only P.boolean) $match fs (
  $case {$prop tag "cons"}
    $do ($call emit_global (st, fs.head, ts, i, decl_only))
        ($call emit_globals (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1), decl_only)),
  $case fs ()
)

// The statics' definitions beside `main`, by name rather than index (INCREMENTAL.md 3c): the
// index is the order the program lowered them in, and a module read from its record lowers
// nothing.
$decl globals_def $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                         $decl i 0, $decl acc chunks.node) $match fs (
  $case {$prop tag "cons"}
    $call globals_def (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1),
        $if fs.head.thunk ($call chunks.cons ($call chunk ($call gbl_name (st, i), strs.nil,
            $call concat ($call c_type (st, ts, fs.head.result), $call concat (" ",
            $call concat ($call gbl_name (st, i), $call concat (";  /* ", $call concat (
            fs.head.name, " */\n"))))), 0), acc)) acc),
  $case fs acc
)
$decl nthunks $func ($decl fs IR.fns.node, $decl n 0) $match fs (
  $case {$prop tag "cons"}
    $call nthunks ($call IR.fns.val (fs.tail), $if fs.head.thunk ($call add (n, 1)) n),
  $case fs n
)
$decl say_chunks $func ($decl st proto_est, $decl xs chunks.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call say (st, xs.head.text)) ($call say_chunks (st, $call chunks.val (xs.tail))),
  $case xs ()
)

// §3.3's top-level expressions, at their position in §4.10's order. `after` is
// how many globals precede one, so everything with `after` equal to the global
// about to be assigned runs first. The result is dropped — that is what "and is
// discarded" means — and `(void)` says so to a C compiler that might warn.
// The whole list is scanned at every index rather than consumed as it goes: a
// file and each module it imports both append here, so the entries are not in
// `after` order and a walk that kept its place would stop at the first one out
// of turn. There are a handful of effects against a few thousand functions, so
// the cost is nothing and the independence is worth having.
$decl same_bool $func ($decl a P.boolean, $decl b P.boolean) $if a b ($call not (b))

// `inmod` selects which numbering this pass is walking: a module's effects count
// lifted indices and a file's count fields, and the two collide at `fnbase`
// (`IR.effect` says why). Without it a trailing bare expression in the entry
// file would fire in the module pass, which is before the globals it is meant to
// run after.
// An effect belongs to the module its *function* was lowered in, which is how it finds
// its way into that module's initialiser.
// `all` is the **whole** function table, not the suffix `emit_inits` is walking: an
// effect's `fn` is a global index, and indexing a suffix with one is out of range. That
// is what an empty emitted file and a missing `main` turned out to be.
$decl emit_effects $func ($decl st proto_est, $decl all IR.fns.node,
                          $decl es    IR.effects.node, $decl i 0,
                          $decl inmod P.boolean, $decl md "") $match es (
  $case {$prop tag "cons"}
    $do ($if ($and $call eq_int (es.head.after, i)
                  $and $call same_bool (es.head.inmod, inmod)
                   $call eq_str (($call fn_at (all, es.head.fn)).mod, md))
             ($call say (st, $call concat ("  (void)",
                 $call concat ($call fn_name (st, es.head.fn), "(NULL);\n"))))
             ())
        ($call emit_effects (st, all, $call IR.effects.val (es.tail), i, inmod, md)),
  $case es ()
)

// One pass over the table, assigning the thunks whose index falls in `[glo, ghi)`
// and running the effects of the matching kind. The effects need no window of
// their own: `inmod` already separates them, and each fires at the single `i`
// its `after` names.
// `md` narrows this to one module's own globals and effects, which is what lets each
// module carry its own `mpl_init_<mod>`. The index window and `inmod` stay: they encode
// *which numbering* `after` is in — a file's effect counts fields and a module's counts
// lifted indices, and the two spaces meet at `fnbase` — and §4.10's order here has
// already been got wrong once silently (`tests/fixtures/init_order.mpl`, answer 106).
// Adding a filter beside them changes which entries a pass acts on and nothing about the
// order it acts in.
// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl emit_init $func ($decl st proto_est, $decl all IR.fns.node, $decl f IR.proto_fn,
                       $decl es IR.effects.node, $decl i 0, $decl glo 0, $decl ghi 0,
                       $decl inmod P.boolean, $decl md "") {
  $decl e    $call emit_effects (st, all, es, i, inmod, md)
  $decl w    $if ($call lt (i, glo)) false ($call lt (i, ghi))
  $decl mine $call eq_str (f.mod, md)
  $decl ret  $if ($and w $and mine f.thunk)
      ($call assign (st, $call gbl_name (st, i), $call concat ($call fn_name (st, i), "(NULL)"))) ()
}.ret
$decl emit_inits $func ($decl st proto_est, $decl all IR.fns.node, $decl fs IR.fns.node,
                        $decl es IR.effects.node,
                        $decl i  0, $decl glo 0, $decl ghi 0, $decl inmod P.boolean,
                        $decl md "") $match fs (
  $case {$prop tag "cons"}
    $do ($call emit_init (st, all, fs.head, es, i, glo, ghi, inmod, md))
        ($call emit_inits (st, all, $call IR.fns.val (fs.tail), es, $call add (i, 1),
                           glo, ghi, inmod, md)),
  $case fs ($call emit_effects (st, all, es, i, inmod, md))
)



// A module's initialiser, in **source order**: §4.10 initialises a `$decl` once, in the
// order it is written, and an effect runs between the members around it.
//
// This used to be `emit_inits` over the table in index order, on the claim that a
// module's members are lifted in source order so index order already is source order.
// Lowering does lift them eagerly in source order — but a `$fwd`'d function is lowered
// at the `$fwd`'s position, and its body may name members written later, so lowering it
// lifts those first, and whatever *their* initialisers name after them:
//
//   $fwd f
//   $decl a 5
//   $decl b $call add (a, 1)   // assigned before `a`, so it read 0
//   $decl f $func () b
//
// answered 1 where stage 0 answers 6, with no diagnostic. A member's `rank` is its
// position among the module's items (`prop_rank`) and a module effect's `after` is its
// position too (`lower_effect`), so sorting on those is source order however the table
// came to be numbered. Only a member is ranked that way, which `pub` says; any other
// thunk placed in a module follows in index order, as before.
$decl ient       $func ($decl k 0, $decl e P.boolean,
    $decl i 0) { $decl key k  $decl eff e  $decl idx i }
$decl proto_ient $call ient (0, false, 0)
$decl ients      $specialize P.list proto_ient

$decl ient_insert $func ($decl x proto_ient, $decl xs ients.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (x.key, xs.head.key)) ($call ients.cons (x, xs))
        ($call ients.cons (xs.head, $call ient_insert (x, $call ients.val (xs.tail)))),
  $case xs ($call ients.cons (x, ients.nil))
)

// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl init_thunk $func ($decl f IR.proto_fn, $decl i 0, $decl md "", $decl ranked P.boolean,
                        $decl acc ients.node) {
  $decl ok  $if ($and f.thunk $call eq_str (f.mod, md))
                ($if ranked f.pub ($call not (f.pub))) false
  $decl ret $if ok ($call ient_insert ($call ient ($if ranked f.rank i, false, i), acc)) acc
}.ret
$decl init_thunks $func ($decl fs IR.fns.node, $decl i 0, $decl md "", $decl ranked P.boolean,
                         $decl acc ients.node) $match fs (
  $case {$prop tag "cons"}
    $call init_thunks ($call IR.fns.val (fs.tail), $call add (i, 1), md, ranked,
                       $call init_thunk (fs.head, i, md, ranked, acc)),
  $case fs acc
)

$decl init_effects $func ($decl all IR.fns.node, $decl es IR.effects.node, $decl md "",
                          $decl acc ients.node) $match es (
  $case {$prop tag "cons"} {
    $decl ok  $if es.head.inmod ($call eq_str (($call fn_at (all, es.head.fn)).mod, md)) false
    $decl a   $if ok ($call ient_insert ($call ient (es.head.after, true, es.head.fn), acc)) acc
    $decl ret $call init_effects (all, $call IR.effects.val (es.tail), md, a)
  }.ret,
  $case es acc
)

$decl emit_ients $func ($decl st proto_est, $decl xs ients.node) $match xs (
  $case {$prop tag "cons"}
    $do ($if xs.head.eff
             ($call say (st, $call concat ("  (void)", $call concat ($call fn_name (st, xs.head.idx), "(NULL);\n"))))
             ($call assign (st, $call gbl_name (st, xs.head.idx),
                 $call concat ($call fn_name (st, xs.head.idx), "(NULL)"))))
        ($call emit_ients (st, $call ients.val (xs.tail))),
  $case xs ()
)

$decl emit_mod_init $func ($decl st proto_est, $decl all IR.fns.node, $decl es IR.effects.node,
    $decl md "") {
  $decl ranked $call init_effects (all, es, md, $call init_thunks (all, 0, md, true, ients.nil))
  $decl a      $call emit_ients (st, ranked)
  $decl ret    $call emit_ients (st, $call init_thunks (all, 0, md, false, ients.nil))
}.ret

// `md` is the module whose bodies this pass emits — §9.1's list of outputs means one
// file per module, and a function's `mod` is what says which. The *index* stays global,
// because a name comes from `st.fnames` by index and every file must agree on it.
$decl emit_fns $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                      $decl i 0, $decl gs IR.groups.node, $decl md "") $match fs (
  $case {$prop tag "cons"}
    $do ($if ($call eq_str (fs.head.mod, md))
             ($if ($call in_a_group (gs, i)) () ($call emit_fn (st, i, fs.head, ts))) ())
        ($call emit_fns (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1), gs, md)),
  $case fs ()
)

// The `main` a hosted C program needs: whichever top-level `$decl` was named
// `main`, printed. §9 leaves the entry point to the build program; this is the
// stand-in that makes an emitted file runnable.
$decl append_ofiles $func ($decl xs IR.ofiles.node, $decl ys IR.ofiles.node) $match xs (
  $case {$prop tag "cons"}
    $call IR.ofiles.cons (xs.head, $call append_ofiles ($call IR.ofiles.val (xs.tail), ys)),
  $case xs ys
)

// The modules this program is made of, in the order they first appear, with the entry
// file's own ("") left out — it is emitted last, because it is the one that holds
// `mpl_init` and `main`.
// Each entry apart, so the walk over the function table is a tail call (§7.7): inside its
// block, the compiler's 3,400 functions held 3,400 frames.
$decl mod_add $func ($decl m "", $decl acc strs.node)
  $if ($or $call eq_str (m, "") $call has_str ($call strs.val (acc), m))
      acc
      ($call strs.cons (m, acc))
$decl mods_of $func ($decl fs IR.fns.node, $decl acc strs.node) $match fs (
  $case {$prop tag "cons"}
    $call mods_of ($call IR.fns.val (fs.tail), $call mod_add (fs.head.mod, acc)),
  $case fs ($call strs.reverse (acc, strs.nil))
)

// Declared in the shared header, because an `$import` anywhere calls them (`emit_init_call`)
// and they are defined in another translation unit.
$decl emit_mod_init_decls $func ($decl st proto_est, $decl ms strs.node) $match ms (
  $case {$prop tag "cons"}
    $do ($call say (st, $call concat ("void mpl_init_", $call concat (ms.head, "(void);\n"))))
        ($do ($call mark (st, "i", $call concat ("mpl_init_", ms.head)))
             ($call emit_mod_init_decls (st, ms.tail))),
  $case ms ()
)

// ------------------------------------------------------------ the shims themselves

// `static <R> <name>(void *env, <P0> a0, …)` — the target's C signature, which is what
// every caller of the coerced value calls it with.
$decl ad_params $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node,
                         $decl i 0, $decl acc "") $match ps (
  $case {$prop tag "cons"} {
    $decl f   $call find_ty (ts, ps.head)
    $decl ret $call ad_params (st, ts, $call T.tys.val (ps.tail), $call add (i, 1),
                $call concat (acc, $call concat (", ", $call concat (
                    $if f.hit ($call c_type (st, ts, f.id)) "int64_t",
                    $call concat (" a", $call int_to_str (i))))))
  }.ret,
  $case ps acc
)
$decl ad_head $func ($decl st proto_est, $decl ts T.tys.node, $decl e proto_adent) {
  $decl b   $call T.unroll ($call type_at (ts, e.want))
  $decl ret $match b (
      $case {$prop tag "func"}
        $call concat ("static ", $call concat ($call c_type (st, ts, $call ty_id (ts, b.result)),
            $call concat (" ", $call concat (e.name, $call concat ("(void *env",
            $call concat ($call ad_params (st, ts, $call T.tys.val (b.params), 0, ""), ")")))))),
      $case b ""
    )
}.ret
$decl ad_protos $func ($decl st proto_est, $decl ts T.tys.node, $decl xs adents.node,
                         $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call ad_protos (st, ts, $call adents.val (xs.tail),
        $call concat ($call concat ($call ad_head (st, ts, xs.head), ";\n"), acc)),
  $case xs acc
)

// Each argument the shim receives, coerced into the original's parameter: `a<i>` at the
// target's type into `b<i>` at the source's. Answers the `b` names, last first.
$decl ad_args $func ($decl st proto_est, $decl ts T.tys.node, $decl ws T.tys.node,
                       $decl fs T.tys.node, $decl i 0, $decl acc strs.node) $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"} {
        $decl wi   $call ty_id (ts, ws.head)
        $decl fi   $call ty_id (ts, fs.head)
        $decl bn   $call concat ("b", $call int_to_str (i))
        $decl d0   $call say_decl (st, $call c_type (st, ts, fi), bn)
        $decl d1   $call emit_inject (st, ts, bn, $call concat ("a", $call int_to_str (i)), wi, fi)
        $decl ret2 $call ad_args (st, ts, $call T.tys.val (ws.tail), $call T.tys.val (fs.tail),
                       $call add (i, 1), $call strs.cons (bn, acc))
      }.ret2,
      $case fs acc),
  $case ws acc
)

// Whether a shim drives a chain its call starts, rather than leaving it to its caller:
// only when there is a chain at all and the result is coerced on the way out.
$decl ad_drives $func ($decl st proto_est, $decl ts T.tys.node, $decl rf 0, $decl rw 0)
  $if ($call any_reports (st)) ($call not ($call comp_free (st, ts, rf, rw, 0))) false

// An intrinsic named as a value with no wrapper of its own in the runtime (`prim_wrap`): §7.3
// makes the value a pair, so it needs a function to point at, and that function's body is
// a call to the intrinsic emitted as any call to it is — through `emit_expr`, so an option's
// discriminators, an array and a checked operator come out as they do at a call site.
$decl pw_args $func ($decl st proto_est, $decl ts T.tys.node, $decl ps T.tys.node, $decl i 0,
                     $decl acc IR.exprs.node) $match ps (
  $case {$prop tag "cons"} {
    $decl pi   $call ty_id (ts, ps.head)
    $decl d0   $if ($call lt (pi, 0))
                   ($call eerr (st, "an intrinsic's wrapper has a parameter type the program never interned"))
                   ($call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, pi),
                       $call concat (" ", $call concat ($call slot_name (i), $call concat (" = a",
                       $call concat ($call int_to_str (i), ";\n"))))))))
    $decl ret2 $call pw_args (st, ts, $call T.tys.val (ps.tail), $call add (i, 1),
                   $call IR.exprs.cons ($call IR.e_local (pi, i), acc))
  }.ret2,
  $case ps ($call IR.exprs.reverse (acc, IR.exprs.nil))
)
$decl emit_pw $func ($decl st proto_est, $decl ts T.tys.node, $decl e proto_adent) {
  $decl t   $call T.unroll ($call type_at (ts, e.from))
  $decl ret $match t (
      $case {$prop tag "func"} {
        $decl rid  $call ty_id (ts, t.result)
        $decl h    $call say (st, $call concat ("\n", $call concat ($call ad_head (st, ts, e),
                       " {\n  (void)env;\n")))
        $decl as   $call pw_args (st, ts, $call T.tys.val (t.params), 0, IR.exprs.nil)
        $decl r0   $if ($call lt (rid, 0))
                       ($call eerr (st, "an intrinsic's wrapper has a result type the program never interned"))
                       ($call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, rid),
                           " r;\n"))))
        $decl c    $call IR.e_call (rid, $call IR.e_prim (e.from, e.prim), as, false)
        $decl r1   $call emit_expr (st, -1, c, "r", ts)
        $decl ret2 $call say (st, "  return r;\n}\n")
      }.ret2,
      $case t ()
    )
}.ret

$decl emit_adapter $func ($decl st proto_est, $decl ts T.tys.node, $decl e proto_adent) {
  $decl a   $call T.unroll ($call type_at (ts, e.from))
  $decl b   $call T.unroll ($call type_at (ts, e.want))
  $decl z0  $set st.ntmp 0
  $decl ret $match a (
      $case {$prop tag "func"} $match b (
          $case {$prop tag "func"} {
            $decl rf  $call ty_id (ts, a.result)
            $decl rw  $call ty_id (ts, b.result)
            // The original pair, or — for a re-table thunk — the original object's entry
            // `slot` paired with its referent, which is how a call through it is made.
            $decl pro $if ($call lt (e.slot, 0)) "  mpl_fun f = *(mpl_fun *)env;\n"
                          ($call concat ("  mpl_tobj o = *(mpl_tobj *)env;\n  mpl_fun f = { (void *)o.tbl[",
                               $call concat ($call int_to_str (e.slot), "], o.ref };\n")))
            $decl h   $call say (st, $call concat ("\n", $call concat ($call ad_head (st, ts, e),
                          $call concat (" {\n", pro))))
            $decl bs  $call ad_args (st, ts, $call T.tys.val (b.params),
                          $call T.tys.val (a.params), 0, strs.nil)
            $decl c0  $call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, rf),
                          " r;\n")))
            $decl c1  $call assign_ps (st, "r", $call indirect_ps ($call fn_sig (st, ts, e.from), "f",
                          $call strs.reverse (bs, strs.nil), $call semi ()))
            // §6a: where the result needs coercing the call is not in tail position, so a
            // chain it starts is driven to its end first. Where it does not, the call *is*
            // the shim's tail call: a pending block it leaves goes back to the shim's
            // caller, an indirect call site and so a driver, and the chain does not nest a
            // shim's frame per hop (§7.7). `emit_shim` has always done this.
            $decl c2  $if ($call ad_drives (st, ts, rf, rw))
                          ($call say (st, "  mpl_tcdrive(&r);\n")) ()
            $decl c3  $call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, rw),
                          " ret;\n  memset(&ret, 0, sizeof ret);\n")))
            $decl c4  $call emit_inject (st, ts, "ret", "r", rf, rw)
            $decl ret2 $call say (st, "  return ret;\n}\n")
          }.ret2,
          $case b ()),
      $case a ()
    )
}.ret

$decl emit_ad $func ($decl st proto_est, $decl ts T.tys.node, $decl e proto_adent)
  $if ($call eq_int (e.slot, -2)) ($do ($set st.ntmp 0) ($call emit_pw (st, ts, e)))
      ($call emit_adapter (st, ts, e))

$decl emit_ad_list $func ($decl st proto_est, $decl ts T.tys.node, $decl xs adents.node)
  $match xs (
    $case {$prop tag "cons"}
      $do ($call emit_ad (st, ts, xs.head))
          ($call emit_ad_list (st, ts, $call adents.val (xs.tail))),
    $case xs ()
  )

// Every shim queued, and the ones writing those queues: a shim's own components may ask
// for more (a function-typed parameter). Each pair is queued once, so this ends.
$decl emit_ads $func ($decl st proto_est, $decl ts T.tys.node) {
  $decl q   $call adents.val (st.adq)
  $decl ret $if ($call adents.is_nil (q)) () {
    $decl c    $set st.adq adents.nil
    $decl w    $call emit_ad_list (st, ts, $call adents.reverse (q, adents.nil))
    $decl ret2 $call emit_ads (st, ts)
  }.ret2
}.ret

// One output's text: what has been said for it, after the shims it asked for —
// prototypes first, so one shim may name another — and nothing extra when it asked for
// none. Then the next output starts with none, named after `next`. The header puts them
// *after* its text instead, since a shim names the structs the header defines; nothing in
// the header coerces a function value today, so it has none.
// A wrapper table's text, and its prototype: after the thunks it lists, which `emit_ads`
// has written, and declared before the bodies that name it.
$decl rt_join $func ($decl xs strs.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call rt_join ($call strs.val (xs.tail), $call concat (acc,
        $call concat ($if ($call eq_str (acc, "")) "" ", ", $call concat ("(void *)", xs.head)))),
  $case xs acc
)
$decl rt_defs $func ($decl xs rtents.node, $decl acc "") $match xs (
  $case {$prop tag "cons"} {
    $decl es   $call rt_join (xs.head.entries, "")
    $decl ret2 $call rt_defs ($call rtents.val (xs.tail), $call concat (acc,
                   $call concat ("static void *const *", $call concat (xs.head.name,
                   $call concat ("(void) {\n  static void *const t[] = { ",
                   $call concat ($if ($call eq_str (es, "")) "0" es, " };\n  return t;\n}\n"))))))
  }.ret2,
  $case xs acc
)
$decl rt_protos $func ($decl xs rtents.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call rt_protos ($call rtents.val (xs.tail), $call concat (acc,
        $call concat ("static void *const *", $call concat (xs.head.name, "(void);\n")))),
  $case xs acc
)

// Always a new string, which only the output holds: `with_decls` gives it back once it has
// put the declarations in front (`decl_one`). So is everything made on the way.
$decl cut_file $func ($decl st proto_est, $decl ts T.tys.node, $decl next "",
                      $decl after P.boolean) {
  $decl bo   $call cut_ownd (st)
  $decl body bo.text
  $decl g    $call emit_ads (st, ts)
  $decl dc   $call cut_ownd (st)
  $decl defs $call concat (dc.text, $call rt_defs ($call rtents.val (st.rts), ""))
  $decl pros $call concat ($call ad_protos (st, ts, $call adents.val (st.ads), ""),
                 $call rt_protos ($call rtents.val (st.rts), ""))
  $decl r0   $set st.ads adents.nil
  $decl r0b  $set st.rts rtents.nil
  $decl r1   $set st.admod next
  $decl ps   $if after
                 ($call strs.cons (body, $call strs.cons ("\n", $call strs.cons (pros,
                     $call strs.cons (defs, strs.nil)))))
                 ($call strs.cons ("\n", $call strs.cons (pros, $call strs.cons (defs,
                     $call strs.cons (body, strs.nil)))))
  $decl np   $call eq_str (pros, "")
  $decl ret  $if np ($if bo.own body ($call concat (body, ""))) ($call P.join_strs (ps))
  $decl f0   $call strs.free (ps)
  $decl f1   $if ($and bo.own $call P.not (np)) ($call str_free (body)) ()
  $decl f2   $if dc.own ($call str_free (dc.text)) ()
  $decl f3   $do ($call str_free (pros)) ($call str_free (defs))
}.ret

// ------------------------------------------------------- each output's declarations
//
// **An output is given the declarations it names, not all of them** (BUILD.md's B7). The
// header used to hold every layout, prototype, static and capture struct in the program,
// so anything that added a function or a type — a local `{ … $decl ret … }.ret` is one —
// changed every output's translation unit, and `mplc build` recompiled every object: 22 of
// 22 of the language server's for four of five ordinary edits. Now `mpl.h` is the runtime,
// and each output starts with the chunks (`mark`) whose names it holds, and theirs in turn,
// in the order they were cut — which is an order each follows what it names in, so the
// subsequence is too. What C needs declared is exactly the `mpl_` identifiers the text
// holds, so that is what is read: a name taken that is not needed is a declaration too
// many, never a missing one. Each is guarded by its key, so the outputs still concatenate
// into one valid unit (`sole_text`, which also drops the repeats).

// An entry of the name tries below (a name and the chunks declaring it, `ints`), or of the
// store, a chunk by its position (`idx`; its key as `name`, its `text`, and as `ints` what
// it names).
$decl dent $func ($decl k 0, $decl n "", $decl t "", $decl xs IR.ints.node)
  { $decl idx k  $decl name n  $decl text t  $decl ints xs }
$decl proto_dent $call dent (-1, "", "", IR.ints.nil)
$decl dents      $specialize P.list proto_dent
$decl by_name $func ($decl xs dents.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs.head ($call by_name ($call dents.val (xs.tail), n)),
  $case xs proto_dent
)
$decl name_b $func ($decl n "") $call mod ($call T.key_hash (n), 1021)

// A name table: its 1,021 buckets in an array, written in place (`nm_add`), and the chunks
// as an array by position: `with_decls` asks for a name at every identifier of every output.
// The table was a trie of ten levels, built by path copies and flattened into this once
// complete: 10 MB of a self-emit's garbage (PERF.md, 2026-12-01). A table is built by one
// walk and read after; only `rt_names` is shared, and nothing adds to it.
$decl fl_empty $call array (0, dents.node)
$decl st_empty $call array (0, proto_dent)
$decl nm_new $func () $call array (1021, dents.node)
// A name's entry, or `proto_dent` (`idx` -1).
$decl nm_get $func ($decl tr fl_empty, $decl n "")
  $call by_name ($call dents.val ($call at (tr, $call name_b (n))), n)
// Chunk `k` added to the ones declaring `n`. The newer entry comes first in its bucket.
$decl nm_add $func ($decl tr fl_empty, $decl n "", $decl k 0) {
  $decl b   $call name_b (n)
  $decl e   $call nm_get (tr, n)
  $decl s   $set ($call at (tr, b)) ($call dents.cons ($call dent (0, n, "",
                $call IR.ints.cons (k, $call IR.ints.val (e.ints))), $call at (tr, b)))
  $decl ret tr
}.ret
// A name's entry, or `proto_dent`, as `nm_get`. `fl_empty` holds nothing.
$decl fl_get $func ($decl a fl_empty, $decl n "")
  $if ($call lt (0, $call alen (a)))
      ($call by_name ($call dents.val ($call at (a, $call name_b (n))), n)) proto_dent

// The `mpl_` identifiers in C text `s`, newest first, repeats and all: a letter, digit, `_`
// or `$` run that starts with `mpl_` — `$` because a default's wrapper is named after the
// callee as written (`…$fn_dflt_m1`), which C compilers take in an identifier. Inside a
// string too, which only ever takes a declaration too many; never inside a comment, which
// is where a function's morphl name is written: `/* write */` took `std/io`'s `$extern`'s
// declaration into `str.c` in a program that had it and not in one that had none, so the
// output's text depended on the program (INCREMENTAL.md 3c).
$decl is_idc $func ($decl c 0)
  $if ($call eq_int (c, 36)) true ($if ($call lt (c, 48)) false ($if ($call lt (c, 58)) true
  ($if ($call lt (c, 65)) false ($if ($or $call lt (c, 91) $call eq_int (c, 95)) true
($if ($call lt (c, 97)) false ($call lt (c, 123)))))))
// With `xs`, a C symbol an `$extern` declares (`xsyms`) is taken too: a direct call
// names the symbol and nothing `mpl_`.
$decl took $func ($decl s "", $decl from 0, $decl i 0, $decl acc strs.node, $decl xs fl_empty,
                  $decl anyx P.boolean) {
  $decl mp  $if ($call lt ($call add (from, 4), i))
                ($call eq_str ($call slice (s, from, $call add (from, 4)), "mpl_")) false
  $decl ret $if ($or mp $and anyx $call lt (-1, ($call fl_get (xs, $call slice (s, from, i))).idx))
                ($call strs.cons ($call slice (s, from, i), acc)) acc
}.ret
// The position after the `*/` closing a comment that opened before `i`, or `n`.
$decl two_at $func ($decl s "", $decl n 0, $decl i 0, $decl a 0, $decl b 0)
  $if ($and $call lt ($call add (i, 1), n) $call eq_int ($call byte (s, i), a))
      ($call eq_int ($call byte (s, $call add (i, 1)), b)) false
$decl cmt_end $func ($decl s "", $decl n 0, $decl i 0)
  $if ($call lt (i, n))
      ($if ($call two_at (s, n, i, 42, 47)) ($call add (i, 2))
           ($call cmt_end (s, n, $call add (i, 1))))
      n
$decl cmt_at $func ($decl s "", $decl n 0, $decl i 0) $call two_at (s, n, i, 47, 42)
$decl ids_go $func ($decl s "", $decl n 0, $decl i 0, $decl from -1, $decl acc strs.node,
                    $decl xs fl_empty, $decl anyx P.boolean)
  $if ($call lt (i, n))
      ($if ($call cmt_at (s, n, i))
           ($call ids_go (s, n, $call cmt_end (s, n, $call add (i, 2)), -1,
                          $if ($call lt (from, 0)) acc ($call took (s, from, i, acc, xs, anyx)),
                          xs, anyx))
      ($if ($call is_idc ($call byte (s, i)))
           ($call ids_go (s, n, $call add (i, 1), $if ($call lt (from, 0)) i from, acc, xs, anyx))
           ($call ids_go (s, n, $call add (i, 1), -1,
                          $if ($call lt (from, 0)) acc ($call took (s, from, i, acc, xs, anyx)),
                          xs, anyx))))
      ($if ($call lt (from, 0)) acc ($call took (s, from, i, acc, xs, anyx)))
$decl ids_x $func ($decl s "", $decl xs fl_empty, $decl anyx P.boolean)
  $call ids_go (s, $call len (s), 0, -1, strs.nil, xs, anyx)
$decl ids_of $func ($decl s "") $call ids_x (s, fl_empty, false)

$decl names_in $func ($decl tr fl_empty, $decl ns strs.node) $match ns (
  $case {$prop tag "cons"} $call names_in ($call nm_add (tr, ns.head, -1), ns.tail),
  $case ns tr
)
// The runtime's own names, which no chunk declares.
$decl rt_names $call names_in ($call nm_new (), $call ids_of (runtime_c))

// A kind-2 chunk declares each name it holds that nothing before it or the runtime does.
$decl names_new $func ($decl tr fl_empty, $decl ns strs.node, $decl k 0) $match ns (
  $case {$prop tag "cons"}
    $call names_new ($if ($or $call lt (-1, ($call nm_get (tr, ns.head)).idx)
                              $call lt (-1, ($call nm_get (rt_names, ns.head)).idx)) tr
                         ($call nm_add (tr, ns.head, k)),
                     ns.tail, k),
  $case ns tr
)
$decl names_k $func ($decl tr fl_empty, $decl ns strs.node, $decl k 0) $match ns (
  $case {$prop tag "cons"} $call names_k ($call nm_add (tr, ns.head, k), ns.tail, k),
  $case ns tr
)
// Every name and the chunks declaring it.
$decl build_map $func ($decl tr fl_empty, $decl cs chunks.node, $decl k 0) $match cs (
  $case {$prop tag "cons"}
    $call build_map ($if ($call eq_int (cs.head.kind, 0)) ($call names_k (tr, cs.head.names, k))
                         ($if ($call eq_int (cs.head.kind, 2))
                              ($call names_new (tr, $call ids_of (cs.head.text), k)) tr),
                     $call chunks.val (cs.tail), $call add (k, 1)),
  $case cs tr
)
// The chunks the names `ns` are declared by, onto `acc`.
$decl ints_onto $func ($decl xs IR.ints.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call ints_onto ($call IR.ints.val (xs.tail), $call IR.ints.cons (xs.head, acc)),
  $case xs acc
)
$decl refs $func ($decl tr fl_empty, $decl ns strs.node, $decl acc IR.ints.node) $match ns (
  $case {$prop tag "cons"}
    $call refs (tr, ns.tail, $call ints_onto ($call IR.ints.val (($call fl_get (tr, ns.head)).ints),
                                              acc)),
  $case ns acc
)
// What C text `t` names, by `refs` of its identifiers, whose list is then given back.
$decl refs_in $func ($decl tr fl_empty, $decl t "", $decl xs fl_empty, $decl anyx P.boolean,
                     $decl acc IR.ints.node) {
  $decl ns  $call ids_x (t, xs, anyx)
  $decl ret $call refs (tr, ns, acc)
  $decl fr  $call strs.free (ns)
}.ret
// Each chunk by position: its key, its text, and the chunks it names.
$decl build_store $func ($decl tr fl_empty, $decl cs chunks.node, $decl k 0, $decl acc st_empty,
                         $decl xs fl_empty, $decl anyx P.boolean)
  $match cs (
    $case {$prop tag "cons"}
      $do ($set ($call at (acc, k)) ($call dent (k, cs.head.key, cs.head.text,
              $call refs_in (tr, cs.head.text, xs, anyx, IR.ints.nil))))
          ($call build_store (tr, $call chunks.val (cs.tail), $call add (k, 1), acc, xs, anyx)),
    $case cs acc
  )
// The C symbols `$extern`s declare: each `x_` chunk's first name (`emit_xts`).
$decl is_xkey $func ($decl k "")
  $if ($call lt (1, $call len (k))) ($call eq_str ($call slice (k, 0, 2), "x_")) false
// One chunk apart, so the walk over every chunk of the program is a tail call (§7.7).
$decl xsym_add $func ($decl c proto_chunk, $decl acc fl_empty) {
  $decl ns  $call strs.val (c.names)
  $decl ret $if ($call is_xkey (c.key))
                ($match ns ($case {$prop tag "cons"} ($call nm_add (acc, ns.head, 0)), $case ns acc))
                acc
}.ret
$decl xsyms_of $func ($decl cs chunks.node, $decl acc fl_empty) $match cs (
  $case {$prop tag "cons"}
    $call xsyms_of ($call chunks.val (cs.tail), $call xsym_add (cs.head, acc)),
  $case cs acc
)
$decl has_xchunk $func ($decl cs chunks.node) $match cs (
  $case {$prop tag "cons"}
    $if ($call is_xkey (cs.head.key)) true ($call has_xchunk ($call chunks.val (cs.tail))),
  $case cs false
)
$decl always_of $func ($decl cs chunks.node, $decl k 0, $decl acc IR.ints.node) $match cs (
  $case {$prop tag "cons"}
    $call always_of ($call chunks.val (cs.tail), $call add (k, 1),
        $if ($call eq_int (cs.head.kind, 1)) ($call IR.ints.cons (k, acc)) acc),
  $case cs acc
)

$decl dctx $func ($decl s st_empty, $decl m fl_empty, $decl a IR.ints.node, $decl n 0,
                  $decl x fl_empty, $decl ax P.boolean, $decl br IR.ints.node)
  { $decl store s  $decl map m  $decl always a  $decl count n  $decl xsyms x  $decl anyx ax
    $decl byname br }
$decl proto_dctx $call dctx (st_empty, fl_empty, IR.ints.nil, 0, fl_empty, false, IR.ints.nil)

// The chunks `work` names, and theirs, marked 1 in `sel` (one entry per chunk). The work
// list is the caller's to give up: each cell is given back as it is taken, the chunks it
// names copied on in front (`ints_onto`).
$fwd close
$decl close_at $func ($decl store st_empty, $decl work IR.ints.node, $decl a 0,
                      $decl sel $call array (0, 0))
  $do ($call raw_free (a)) ($call close (store, work, sel))
$decl close $func ($decl store st_empty, $decl work IR.ints.node, $decl sel $call array (0, 0))
  $match work (
    $case {$prop tag "cons"}
      $if ($call eq_int ($call at (sel, work.head), 1))
          ($call close_at (store, $call IR.ints.val (work.tail), $call box_ptr (work.tail), sel))
          ($do ($set ($call at (sel, work.head)) 1)
               ($call close_at (store,
                   $call ints_onto ($call IR.ints.val (($call at (store, work.head)).ints),
                                    $call IR.ints.val (work.tail)),
                   $call box_ptr (work.tail), sel))),
    $case work sel
  )
// A chunk guarded by its key, onto the output's pieces (newest first), which `with_decls`
// joins once: joining each here first copied every chunk's text once more per output.
$decl guarded $func ($decl e proto_dent, $decl acc strs.node)
  $call strs.cons ("#endif /* MPLH */\n", $call strs.cons (e.text, $call strs.cons ("\n",
      $call strs.cons (e.name, $call strs.cons ("\n#define MPLH_", $call strs.cons (e.name,
      $call strs.cons ("#ifndef MPLH_", acc)))))))
// The chunks in `sel` in an order that is the output's own (INCREMENTAL.md 3c): by key, each
// after what it needs — a typedef the typedefs it names, a struct all it names but the structs
// it holds only by pointer (`mpl_tX * f0` needs the typedef, `mpl_tX f0` the struct too),
// anything else all it names.
// Cut order was the program's: it follows the type table, which a load read from its record
// fills in another order. Newest first.
$decl kind_of $func ($decl k "")
  $if ($call lt ($call len (k), 2)) "" ($call slice (k, 0, 2))
$decl id_before $func ($decl s "", $decl i 0)
  $if ($call lt (i, 0)) false ($call is_idc ($call byte (s, i)))
// Whether `t` holds `nm` by value: the name, then a space and anything but `*`.
// No block: the recursive call must stay in tail position (§7.7), since `i` walks every byte
// of a chunk's text and a frame per byte overflowed stage 0's call depth.
$decl byval $func ($decl t "", $decl nm "", $decl i 0)
  $if ($call lt ($call len (t), $call add (i, $call add ($call len (nm), 2)))) false
      ($if ($and $call eq_str ($call slice (t, i, $call add (i, $call len (nm))), nm)
                 $if ($call id_before (t, $call sub (i, 1))) false
                     ($if ($call eq_int ($call byte (t, $call add (i, $call len (nm))), 32))
                          ($call not ($call eq_int ($call byte (t,
                              $call add (i, $call add ($call len (nm), 1))), 42))) false))
           true ($call byval (t, nm, $call add (i, 1))))
$decl needs $func ($decl x proto_dctx, $decl c proto_dent, $decl d 0) {
  $decl e   $call at (x.store, d)
  $decl kc  $call kind_of (c.name)
  $decl kd  $call kind_of (e.name)
  $decl ret $if ($call eq_int (d, c.idx)) false
      ($if ($call eq_str (kc, "f_")) ($or $call eq_str (kd, "f_") $call eq_str (kd, "o_"))
      ($if ($and $call eq_str (kc, "d_") $call eq_str (kd, "d_"))
           ($call byval (c.text, $call slice (e.name, 2, $call len (e.name)), 0))
           true))
}.ret
$fwd take_one
// Whether a forward declaration is a type's own struct, `typedef struct N N;`, rather than a
// `μ`'s alias of its unrolling's (`rec_tag`).
// Compared in place: building the prefix was 2.2 MB of a self-emit's text.
$decl own_fwd $func ($decl t "", $decl nm "") {
  $decl n   $call add (16, $call len (nm))
  $decl ret $if ($call lt ($call len (t), n)) false
      ($and $call eq_str ($call slice (t, 0, 15), "typedef struct ")
       $and $call eq_str ($call slice (t, 15, $call sub (n, 1)), nm)
            $call eq_int ($call byte (t, $call sub (n, 1)), 32))
}.ret
// A struct holding an alias by value (`typedef struct mpl_tJ mpl_tI;`, `rec_tag`) needs the
// struct the alias names defined first: the alias's own `d_` references.
$decl alias_defs $func ($decl x proto_dctx, $decl c proto_dent, $decl d 0) {
  $decl e   $call at (x.store, d)
  $decl en  $call slice (e.name, 2, $call len (e.name))
  $decl ret $if ($and $call eq_str ($call kind_of (c.name), "d_")
                 $and $call eq_str ($call kind_of (e.name), "f_")
                      $call P.not ($call own_fwd (e.text, en))) ($call byval (c.text, en, 0)) false
}.ret
$decl d_refs $func ($decl x proto_dctx, $decl ds IR.ints.node, $decl acc IR.ints.node) $match ds (
  $case {$prop tag "cons"}
    $call d_refs (x, $call IR.ints.val (ds.tail),
        $if ($call eq_str ($call kind_of (($call at (x.store, ds.head)).name), "d_"))
            ($call IR.ints.cons (ds.head, acc)) acc),
  $case ds ($call IR.ints.reverse (acc, IR.ints.nil))
)
$decl take_ds $func ($decl x proto_dctx, $decl sel $call array (0, 0), $decl ds IR.ints.node,
                     $decl acc strs.node) $match ds (
  $case {$prop tag "cons"}
    $call take_ds (x, sel, $call IR.ints.val (ds.tail),
        $if ($call eq_int ($call at (sel, ds.head), 1)) ($call take_one (x, sel, ds.head, acc))
            acc),
  $case ds acc
)
$decl take_deps $func ($decl x proto_dctx, $decl sel $call array (0, 0), $decl c proto_dent,
                       $decl ds IR.ints.node, $decl acc strs.node) $match ds (
  $case {$prop tag "cons"} {
    $decl a1  $if ($and $call eq_int ($call at (sel, ds.head), 1) $call needs (x, c, ds.head))
                  ($call take_one (x, sel, ds.head, acc)) acc
    $decl a2  $if ($call alias_defs (x, c, ds.head))
                  ($call take_ds (x, sel, $call d_refs (x, $call IR.ints.val (($call at (x.store,
                      ds.head)).ints), IR.ints.nil), a1)) a1
    $decl ret $call take_deps (x, sel, c, $call IR.ints.val (ds.tail), a2)
  }.ret,
  $case ds acc
)
$decl take_one $func ($decl x proto_dctx, $decl sel $call array (0, 0), $decl k 0,
                      $decl acc strs.node) {
  $decl m   $set ($call at (sel, k)) 2
  $decl c   $call at (x.store, k)
  $decl a2  $call take_deps (x, sel, c, $call IR.ints.val (c.ints), acc)
  $decl ret $call guarded (c, a2)
}.ret
$decl taken $func ($decl x proto_dctx, $decl sel $call array (0, 0), $decl ks IR.ints.node,
                   $decl acc strs.node) $match ks (
  $case {$prop tag "cons"}
    $call taken (x, sel, $call IR.ints.val (ks.tail),
        $if ($call eq_int ($call at (sel, ks.head), 1)) ($call take_one (x, sel, ks.head, acc))
            acc),
  $case ks acc
)
// Every chunk's position, by key.
$decl ch_keyed $func ($decl cs chunks.node, $decl k 0, $decl acc chunks.node) $match cs (
  $case {$prop tag "cons"}
    $call ch_keyed ($call chunks.val (cs.tail), $call add (k, 1),
        $call chunks.cons ($call chunk (cs.head.key, strs.nil, "", k), acc)),
  $case cs acc
)
$decl kinds_of $func ($decl cs chunks.node, $decl acc IR.ints.node) $match cs (
  $case {$prop tag "cons"}
    $call kinds_of ($call chunks.val (cs.tail), $call IR.ints.cons (cs.head.kind, acc)),
  $case cs ($call IR.ints.rev_free (acc, IR.ints.nil))
)
$decl ty_chunks $func ($decl ts T.tys.node, $decl xs IR.ints.node, $decl acc chunks.node)
    $match xs (
  $case {$prop tag "cons"}
    $call ty_chunks (ts, $call IR.ints.val (xs.tail),
        $call chunks.cons ($call chunk ($call ty_name (ts, xs.head), strs.nil, "", xs.head), acc)),
  $case xs acc
)
$decl by_tyname $func ($decl ts T.tys.node, $decl xs IR.ints.node)
  $call kinds_of ($call ch_sort ($call ty_chunks (ts, xs, chunks.nil),
      $call IR.ints.length (xs, 0)), IR.ints.nil)
// Output text `t` with the declarations it names in front.
$decl with_decls $func ($decl x proto_dctx, $decl t "") {
  // `always` copied in front, since every output starts from it and `close` gives the work
  // list back as it goes.
  $decl sel $call close (x.store,
                $call ints_onto (x.always, $call refs_in (x.map, t, x.xsyms, x.anyx, IR.ints.nil)),
                $call array (x.count, 0))
  $decl ps  $call strs.cons (t, $call taken (x, sel, x.byname, strs.nil))
  $decl ret $call P.join_chunks (ps)
  $decl fr  $call strs.free (ps)
  $decl fs  $call raw_free ($call array_ptr (sel))
}.ret
// An output in `hit` came from a cache with its declarations already in front.
// An output emitted here, with its declarations in front, and the body (`cut_file`'s, so
// its own) given back unless it is the answer, as it is when the output names nothing.
$decl decl_one $func ($decl x proto_dctx, $decl path "", $decl t "") {
  $decl o   $call with_decls (x, t)
  $decl ret $call IR.ofile (path, o)
  $decl fr  $if ($call eq_int ($call str_ptr (o), $call str_ptr (t))) () ($call str_free (t))
}.ret
$decl decls_all $func ($decl x proto_dctx, $decl fs IR.ofiles.node, $decl hit strs.node,
                       $decl acc IR.ofiles.node)
  $match fs (
    $case {$prop tag "cons"}
      $call decls_all (x, $call IR.ofiles.val (fs.tail), hit,
          $call IR.ofiles.cons ($if ($call has_str (hit, fs.head.path)) fs.head
              ($call decl_one (x, fs.head.path, fs.head.text)), acc)),
    $case fs ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
  )

// `mplc`'s stdout (`C.emit_lazy`, `C.print_text`): an emit whose outputs are their bodies,
// each given its declarations only when it is printed (`finish_one`) and given back after.
// Every output with its declarations in front was 14.9 MB of a self-emit whose C is 9.2 MB,
// all of it held at the peak, which is the end of emit: a declaration is in every output
// that names it, and printing drops the repeats again.
$decl em_lazy $mut $alloc $union (false, true)
$decl em_ldx  $mut $alloc proto_dctx
$decl em_lhit $mut $alloc strs.node
$decl lazy_on $func ($decl b P.boolean) $do ($set em_lazy b) ()
$decl fin $func ($decl t "", $decl o P.boolean) { $decl text t  $decl own o }
// An output of the last lazy emit with its declarations in front, as `decls_all` makes it;
// `own` when the text is the caller's to give back. `mpl.h` and a cache's hit are as they were.
$decl finish_one $func ($decl f IR.proto_ofile)
  $if ($or $call eq_str (f.path, "mpl.h") $call has_str ($call strs.val (em_lhit), f.path))
      ($call fin (f.text, false))
      ($call fin (($call decl_one (em_ldx, f.path, f.text)).text, true))

// ------------------------------------------------------- a big module in parts
//
// `cc` takes a module's output whole, so the largest one bounds a cold build however many
// jobs it runs, and an edit to it recompiles all of it: `lower.c` was 14s of a 27s cold
// `mplc build morphl-lsp`, the rest running beside it. A module of `split_fns` functions or
// more is cut into parts as its bodies are emitted: after a function once the part holds
// `part_min` bytes and the function's name hashes to 0 mod 8, or once it holds `part_max`.
// The boundaries follow the text, not positions, so an edit moves at most the boundary after
// it and the other parts keep their objects. Each part is an output like any other — the
// declarations it names go in front (`with_decls`) and its §7.4 adapters behind
// (`cut_file`, prefixed `<mod>__<k>` so the parts' `static` ones differ) — and the module's
// groups and initialiser go in the last. A function of such a module may be called from
// another part, so it is external (`ext_fn`); its name is unique in the program already,
// since the outputs concatenate into one unit.
$decl split_fns 400
$decl part_min  196608
$decl part_max  524288
$decl count_mod $func ($decl fs IR.fns.node, $decl m "", $decl n 0) $match fs (
  $case {$prop tag "cons"}
    $call count_mod ($call IR.fns.val (fs.tail), m,
        $if ($call eq_str (fs.head.mod, m)) ($call add (n, 1)) n),
  $case fs n
)
$decl big_mods $func ($decl fs IR.fns.node, $decl ms strs.node, $decl acc strs.node)
  $match ms (
    $case {$prop tag "cons"}
      $call big_mods (fs, $call strs.val (ms.tail),
          $if ($call lt ($call count_mod (fs, ms.head, 0), split_fns)) acc
              ($call strs.cons (ms.head, acc))),
    $case ms acc
  )
$decl part_cut $func ($decl n 0, $decl nm "")
  $if ($call lt (n, part_min)) false
      ($if ($call lt (n, part_max)) ($call eq_int ($call mod ($call T.hash_str (nm, 0, 0), 8), 0))
           true)
$decl part_path $func ($decl md "", $decl k 0)
  $if ($call eq_int (k, 0)) ($call concat (md, ".c"))
      ($call concat (md, $call concat (".", $call concat ($call int_to_str (k), ".c"))))
// Where the walk is: the part's number, its bodies so far (newest first) and their size,
// and the outputs finished.
// A part's bodies, newest first, said again: as they are, so `cut_file` joins them once, and
// `xs`'s cells given back. With `-g` they are joined first, as one piece, so `say_lined` writes
// what it always has.
$decl say_all $func ($decl st proto_est, $decl xs strs.node)
  $if ($call P.bval (em_lgo)) ($call say (st, $call P.join_chunks (xs)))
      ($do ($set st.out ($call strs.rev_free ($call strs.rev_free (xs, strs.nil),
                                              $call strs.val (st.out)))) ())
// `ow` are the bodies in `xs` that `cut_ownd` joined, so this code's alone: given back once
// the part holding them is cut, which copies them (`cut_file`).
$decl pstate $func ($decl kk 0, $decl ys strs.node, $decl nn 0, $decl os IR.ofiles.node,
                    $decl ws strs.node)
  { $decl k kk  $decl xs ys  $decl n nn  $decl acc os  $decl ow ws }
$decl proto_pstate $call pstate (0, strs.nil, 0, IR.ofiles.nil, strs.nil)
$decl strs_free_all $func ($decl xs strs.node, $decl all strs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call str_free (xs.head)) ($call strs_free_all ($call strs.val (xs.tail), all)),
  $case xs ($call strs.free (all))
)
$decl part_step $func ($decl st proto_est, $decl f IR.proto_fn, $decl i 0, $decl ts T.tys.node,
                       $decl gs IR.groups.node, $decl md "", $decl r proto_pstate) {
  $decl mine $if ($call eq_str (f.mod, md)) ($call not ($call in_a_group (gs, i))) false
  $decl d    $if mine ($call emit_fn (st, i, f, ts)) ()
  $decl oc   $call cut_ownd (st)
  $decl t    oc.text
  $decl xs   $if ($call eq_str (t, "")) r.xs ($call strs.cons (t, r.xs))
  $decl ow   $if ($and oc.own $call lt (0, $call len (t))) ($call strs.cons (t, r.ow)) r.ow
  $decl n    $call add (r.n, $call len (t))
  $decl cut  $if mine ($call part_cut (n, $call fn_name (st, i))) false
  $decl ret  $if cut {
      $decl w    $call say_all (st, xs)
      $decl nx   $call concat (md, $call concat ("__", $call int_to_str ($call add (r.k, 1))))
      $decl o    $call IR.ofile ($call part_path (md, r.k), $call cut_file (st, ts, nx, false))
      $decl fr   $call strs_free_all (ow, ow)
      $decl ret2 $call pstate ($call add (r.k, 1), strs.nil, 0, $call IR.ofiles.cons (o, r.acc),
                     strs.nil)
    }.ret2
    ($call pstate (r.k, xs, n, r.acc, ow))
}.ret
// Module `md`'s bodies, the finished parts consed onto `r.acc`, and the last part's bodies
// said again for its groups and initialiser to follow.
$decl emit_parts $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                        $decl i 0, $decl gs IR.groups.node, $decl md "",
                        $decl r proto_pstate) $match fs (
  $case {$prop tag "cons"}
    $call emit_parts (st, $call IR.fns.val (fs.tail), ts, $call add (i, 1), gs, md,
        $call part_step (st, fs.head, i, ts, gs, md, r)),
  $case fs $do ($call say_all (st, r.xs)) ($call pstate (r.k, strs.nil, 0, r.acc, strs.nil))
)

// One output per module: that module's function bodies and its contified groups; the
// declarations they name go in front of each afterwards (`with_decls`), guarded, which is
// what makes the outputs valid to concatenate *and* separately compilable. A big module's
// bodies are several outputs (`emit_parts`).
$decl hit_paths $func ($decl fs IR.ofiles.node, $decl acc strs.node) $match fs (
  $case {$prop tag "cons"}
    $call hit_paths ($call IR.ofiles.val (fs.tail), $call strs.cons (fs.head.path, acc)),
  $case fs acc
)
$fwd emit_mod_one
$decl emit_mod_files $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                            $decl gs  IR.groups.node, $decl ms strs.node,
                            $decl efs IR.effects.node, $decl fb 0, $decl nf 0,
                            $decl acc IR.ofiles.node) $match ms (
  $case {$prop tag "cons"} {
    $decl hit $call find_hit ($call ehits.val (st.hits), ms.head)
    $decl mr0 $call strs.val (ms.tail)
    $decl nx0 $match mr0 ($case {$prop tag "cons"} mr0.head, $case mr0 "e")
    $decl ret0 $match hit (
        $case {$prop tag "cons"} {
          $decl fl   $call IR.ofiles.val (hit.head.files)
          $decl hp   $set st.hitps ($call hit_paths (fl, $call strs.val (st.hitps)))
          $decl am   $set st.admod nx0
          $decl ret2 $call emit_mod_files (st, fs, ts, gs, ms.tail, efs, fb, nf,
                         $call IR.ofiles.reverse (fl, acc))
        }.ret2,
        $case hit ($call emit_mod_one (st, fs, ts, gs, ms, efs, fb, nf, acc))
      )
  }.ret0,
  $case ms ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
)
// Module `ms.head` emitted, and marked dirty when it raised anything.
$decl emit_mod_one $func ($decl st proto_est, $decl fs IR.fns.node, $decl ts T.tys.node,
                          $decl gs  IR.groups.node, $decl ms strs.node,
                          $decl efs IR.effects.node, $decl fb 0, $decl nf 0,
                          $decl acc IR.ofiles.node) $match ms (
  $case {$prop tag "cons"} {
    $decl nd0 $call add ($call Pa.diags.length ($call eval_diags (st.errs), 0),
                  $call Pa.diags.length ($call eval_diags (st.notes), 0))
    $decl pr $call emit_protos (st, fs, ts, 0, ms.head, false)
    $decl sp $call has_str ($call strs.val (st.splits), ms.head)
    $decl pt $if sp ($call emit_parts (st, fs, ts, 0, gs, ms.head,
                         $call pstate (0, strs.nil, 0, acc, strs.nil)))
                    ($do ($call emit_fns (st, fs, ts, 0, gs, ms.head))
                         ($call pstate (0, strs.nil, 0, acc, strs.nil)))
    $decl d1 $call emit_groups (st, fs, gs, 0, ts, ms.head)
    // This module's own initialiser: §4.10's source order over *its* globals and
    // effects. It exists so a module's thunks and effect functions can stay private —
    // the one initialiser in the entry file had to be able to call every one of them,
    // which is what forced 269 extra exports.
    // Once: every `$import` of the module calls it, and §4.14 loads a module once.
    $decl j0 $call say (st, $call concat ("\nvoid mpl_init_", $call concat (ms.head,
                  "(void) {\n  static int done = 0;\n  if (done) return;\n  done = 1;\n")))
    $decl j1 $call emit_mod_init (st, fs, $call IR.effects.val (efs), ms.head)
    $decl j2 $call say (st, "}\n")
    $decl mr $call strs.val (ms.tail)
    $decl nx $match mr ($case {$prop tag "cons"} mr.head, $case mr "e")
    $decl f  $call IR.ofile ($call part_path (ms.head, pt.k), $call cut_file (st, ts, nx, false))
    $decl nd1 $call add ($call Pa.diags.length ($call eval_diags (st.errs), 0),
                  $call Pa.diags.length ($call eval_diags (st.notes), 0))
    $decl dy  $if ($call eq_int (nd0, nd1)) ()
                  ($set st.dirty ($call strs.cons (ms.head, $call strs.val (st.dirty))))
    $decl ret  $call emit_mod_files (st, fs, ts, gs, ms.tail, efs, fb, nf,
                 $call IR.ofiles.cons (f, pt.acc))
  }.ret,
  $case ms ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
)

// The entry file's own `main` (`mod` ""): a module's member of that name is not the
// program's entry point, and taking it made a library's `main` one with no note.
$decl find_main $func ($decl fs IR.fns.node, $decl i 0) $match fs (
  $case {$prop tag "cons"}
    $if ($and $call eq_str (fs.head.name, "main") $call eq_str (fs.head.mod, ""))
        i
        ($call find_main ($call IR.fns.val (fs.tail), $call add (i, 1))),
  $case fs -1
)

// ------------------------------------------------------------- §6's tables
//
// One table per distinct implementation — a list of member functions in the trait's
// order — found by walking every body, as `xt_of` finds §4.16's symbols. An entry is a
// **shim** with the ordinary calling convention whose `env` is the referent: it builds
// the member's own environment from it, the reference itself for a `$mut` receiver or
// a copy of the value for a read-only one (§4.10), and calls the member. So a member
// through an object is a pair like any other function value, and the table holds no
// captures (§10 item 13). A table is a function returning its array, because a static
// array a translation unit does not use is a warning where a static function is not.

// A table is an implementation's member functions *and* the trait they are viewed as:
// §5.1 lets a member answer a subtype of the trait's member, and the call through the
// object is made with the trait's signature (`tmem`), so where the two C signatures
// differ the entry is an adapter (`emit_tad`) rather than the member's shim.
$decl itab $func ($decl f IR.ints.node, $decl t 0) { $decl fns f  $decl tid t }
$decl proto_itab $call itab (IR.ints.nil, 0)
$decl itabs $specialize P.list proto_itab

$decl is_ref_c $func ($decl t T.proto_ty) $match t ($case {$prop tag "ref"} true, $case t false)

$decl ints_eq $func ($decl xs IR.ints.node, $decl ys IR.ints.node) $match xs (
  $case {$prop tag "cons"} $match ys (
      $case {$prop tag "cons"}
        $if ($call eq_int (xs.head, ys.head))
            ($call ints_eq ($call IR.ints.val (xs.tail), $call IR.ints.val (ys.tail))) false,
      $case ys false),
  $case xs ($call IR.ints.is_nil (ys))
)

$decl has_tab $func ($decl xs itabs.node, $decl t proto_itab) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call ints_eq (xs.head.fns, t.fns) $call eq_int (xs.head.tid, t.tid)) true
        ($call has_tab (xs.tail, t)),
  $case xs false
)

$fwd tobs_of

$decl tobs_list $func ($decl xs IR.exprs.node, $decl acc itabs.node) $match xs (
  $case {$prop tag "cons"}
    $call tobs_list ($call IR.exprs.val (xs.tail), $call tobs_of (xs.head, acc)),
  $case xs acc
)

$decl tobs_slots $func ($decl xs IR.bslots.node, $decl acc itabs.node) $match xs (
  $case {$prop tag "cons"}
    $call tobs_slots ($call IR.bslots.val (xs.tail), $call tobs_of (xs.head.init, acc)),
  $case xs acc
)

$decl tobs_arms $func ($decl xs IR.arms.node, $decl acc itabs.node) $match xs (
  $case {$prop tag "cons"}
    $call tobs_arms ($call IR.arms.val (xs.tail), $call tobs_of (xs.head.body, acc)),
  $case xs acc
)

$decl tobs_of $func ($decl e IR.proto_expr, $decl acc itabs.node) $match e (
  $case {$prop tag "tobj"} {
    $decl it  $call itab ($call IR.ints.val (e.fns), e.ty)
    $decl a2  $if ($call has_tab (acc, it)) acc ($call itabs.cons (it, acc))
    $decl ret $call tobs_of ($call IR.eval (e.ref), a2)
  }.ret,
  $case {$prop tag "tmem"}    ($call tobs_of ($call IR.eval (e.obj), acc)),
  $case {$prop tag "addr"}    ($call tobs_of ($call IR.eval (e.src), acc)),
  $case {$prop tag "field"}   ($call tobs_of ($call IR.eval (e.target), acc)),
  $case {$prop tag "new"}     ($call tobs_of ($call IR.eval (e.init), acc)),
  $case {$prop tag "deref"}   ($call tobs_of ($call IR.eval (e.src), acc)),
  $case {$prop tag "copy"}    ($call tobs_of ($call IR.eval (e.src), acc)),
  $case {$prop tag "try"}
    $call tobs_list ($call IR.exprs.val (e.pre), $call tobs_of ($call IR.eval (e.value), acc)),
  $case {$prop tag "set"}
    $call tobs_of ($call IR.eval (e.value), $call tobs_of ($call IR.eval (e.target), acc)),
  $case {$prop tag "do"}
    $call tobs_of ($call IR.eval (e.then), $call tobs_of ($call IR.eval (e.first), acc)),
  $case {$prop tag "if"}
    $call tobs_of ($call IR.eval (e.els),
        $call tobs_of ($call IR.eval (e.then), $call tobs_of ($call IR.eval (e.cond), acc))),
  $case {$prop tag "call"}
    $call tobs_list ($call IR.exprs.val (e.args), $call tobs_of ($call IR.eval (e.callee), acc)),
  $case {$prop tag "group"}   ($call tobs_list ($call IR.exprs.val (e.items), acc)),
  $case {$prop tag "closure"} ($call tobs_list ($call IR.exprs.val (e.captures), acc)),
  $case {$prop tag "block"}   ($call tobs_slots ($call IR.bslots.val (e.slots), acc)),
  $case {$prop tag "switch"}
    $call tobs_of ($call IR.eval (e.default),
        $call tobs_arms ($call IR.arms.val (e.arms), $call tobs_of ($call IR.eval (e.scrut), acc))),
  $case e acc
)

$decl tobs_of_fns $func ($decl fs IR.fns.node, $decl acc itabs.node) $match fs (
  $case {$prop tag "cons"}
    $call tobs_of_fns ($call IR.fns.val (fs.tail), $call tobs_of (fs.head.body, acc)),
  $case fs acc
)

$decl tsh_name $func ($decl st proto_est, $decl i 0)
  $call concat ("mpl_tsh", $call key_at (st, $call res_fn (st, i)))

$decl shim_args $func ($decl n 0, $decl i 0, $decl acc "")
  $if ($call lt (i, n)) ($call shim_args (n, $call add (i, 1),
      $call concat (acc, $call concat (", ", $call slot_name (i)))))
      acc

// A trait object's referent is the receiver, so the environment a member reads is
// built from it: a `$mut` receiver is the reference (§4.10), a read-only one a copy.
$decl emit_shim $func ($decl st proto_est, $decl ts T.tys.node, $decl i 0) {
  $decl k   $call res_fn (st, i)
  $decl f   $call fn_at (IR.fns.nil, k)
  $decl ps  $call IR.ints.val (f.params)
  $decl ev  $call IR.ints.val (f.env)
  $decl d0  $call say (st, $call concat ("static ", $call concat ($call c_type (st, ts, f.result),
                $call concat (" ", $call concat ($call tsh_name (st, i), "(void *env")))))
  $decl d1  $call emit_params (st, ps, ts, 0, false)
  $decl d2  $call say (st, ") {\n")
  $decl as  $call shim_args ($call IR.ints.length (ps, 0), 0, "")
  $decl ret $match ev (
      $case {$prop tag "cons"} {
        $decl ct   $call c_type (st, ts, ev.head)
        $decl rf   $call is_ref_c ($call T.tval ($call type_at (ts, ev.head)))
        $decl ld   $if rf ($call concat ("(", $call concat (ct, ")env;\n")))
                       ($call concat ("*(", $call concat (ct, " *)env;\n")))
        $decl d3   $call say (st, $call concat ("  ", $call concat ($call env_name (st, k),
                       $call concat (" e; e.c0 = ", ld))))
        $decl ret2 $call say (st, $call concat ("  return ", $call concat ($call fn_name (st, k),
                       $call concat ("(&e", $call concat (as, ");\n}\n")))))
      }.ret2,
      $case ev $call say (st, $call concat ("  (void)env;\n  return ", $call concat (
          $call fn_name (st, k), $call concat ("(NULL", $call concat (as, ");\n}\n")))))
    )
}.ret

$decl shims_add $func ($decl xs IR.ints.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"}
    $call shims_add ($call IR.ints.val (xs.tail),
        $if ($call mem_int (acc, xs.head)) acc ($call IR.ints.cons (xs.head, acc))),
  $case xs acc
)

$decl shims_of $func ($decl xs itabs.node, $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"} $call shims_of (xs.tail, $call shims_add (xs.head.fns, acc)),
  $case xs acc
)

// Each a declaration of its own, named by its member (`tsh_name`).
$decl emit_shims $func ($decl st proto_est, $decl ts T.tys.node, $decl xs IR.ints.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl d0  $call emit_shim (st, ts, xs.head)
    $decl d1  $call mark (st, "tsh", $call tsh_name (st, xs.head))
    $decl ret $call emit_shims (st, ts, $call IR.ints.val (xs.tail))
  }.ret,
  $case xs ()
)

// The adapter for entry `j`: the trait's signature, the referent passed straight through
// as the member's shim expects it, each argument coerced into the member's parameter and
// the result into the trait's — `emit_ad`'s body, with a direct call in place of the pair.
$decl tad_args $func ($decl st proto_est, $decl ts T.tys.node, $decl ws T.tys.node,
                      $decl fs IR.ints.node, $decl i 0, $decl acc "") $match ws (
  $case {$prop tag "cons"} $match fs (
      $case {$prop tag "cons"} {
        $decl bn   $call concat ("b", $call int_to_str (i))
        $decl d0   $call say_decl (st, $call c_type (st, ts, fs.head), bn)
        $decl d1   $call emit_inject (st, ts, bn, $call concat ("a", $call int_to_str (i)),
                       $call ty_id (ts, ws.head), fs.head)
        $decl ret2 $call tad_args (st, ts, $call T.tys.val (ws.tail), $call IR.ints.val (fs.tail),
                       $call add (i, 1), $call concat (acc, $call concat (", ", bn)))
      }.ret2,
      $case fs acc),
  $case ws acc
)
$decl tad_head $func ($decl st proto_est, $decl ts T.tys.node, $decl nm "", $decl want 0) {
  $decl w   $call T.unroll ($call type_at (ts, want))
  $decl ret $match w (
      $case {$prop tag "func"}
        $call concat ("static ", $call concat ($call c_type (st, ts, $call ty_id (ts, w.result)),
            $call concat (" ", $call concat (nm, $call concat ("(void *env",
            $call concat ($call ad_params (st, ts, $call T.tys.val (w.params), 0, ""), ")")))))),
      $case w ""
    )
}.ret
$decl emit_tad $func ($decl st proto_est, $decl ts T.tys.node, $decl nm "", $decl want 0,
                      $decl k 0) {
  $decl w   $call T.unroll ($call type_at (ts, want))
  $decl f   $call fn_at (IR.fns.nil, $call res_fn (st, k))
  $decl z0  $set st.ntmp 0
  $decl ret $match w (
      $case {$prop tag "func"} {
        $decl rw   $call ty_id (ts, w.result)
        $decl h    $call say (st, $call concat ("\n", $call concat ($call tad_head (st, ts, nm, want),
                       " {\n")))
        $decl as   $call tad_args (st, ts, $call T.tys.val (w.params), $call IR.ints.val (f.params),
                       0, "")
        $decl c0   $call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, f.result),
                       " r;\n")))
        $decl c1   $call assign (st, "r", $call concat ($call tsh_name (st, k),
                       $call concat ("(env", $call concat (as, ")"))))
        $decl c2   $if ($call ad_drives (st, ts, f.result, rw))
                       ($call say (st, "  mpl_tcdrive(&r);\n")) ()
        $decl c3   $call say (st, $call concat ("  ", $call concat ($call c_type (st, ts, rw),
                       " ret;\n  memset(&ret, 0, sizeof ret);\n")))
        $decl c4   $call emit_inject (st, ts, "ret", "r", f.result, rw)
        $decl ret2 $call say (st, "  return ret;\n}\n")
      }.ret2,
      $case w ()
    )
}.ret

// Each entry, as the name the table holds — and, for an adapter, its prototype or its
// definition, by `mode`: 0 the names, 1 the prototypes, 2 the definitions.
$decl tab_entries $func ($decl st proto_est, $decl ts T.tys.node, $decl tn "", $decl tid 0,
                         $decl xs IR.ints.node, $decl j 0, $decl mode 0, $decl acc "") $match xs (
  $case {$prop tag "cons"} {
    $decl want $call tab_want (ts, tid, j)
    $decl own  $call entry_free (st, ts, want, xs.head)
    $decl nm   $if own ($call tsh_name (st, xs.head)) ($call tad_name (tn, j))
    $decl item $if ($call eq_int (mode, 0))
        ($call concat ($if ($call eq_str (acc, "")) "" ", ", $call concat ("(void *)", nm)))
        ($if ($or own $call not ($call eq_int (mode, 1))) ""
             ($call concat ($call tad_head (st, ts, nm, want), ";\n")))
    $decl d    $if ($if own false ($call eq_int (mode, 2)))
                   ($call emit_tad (st, ts, nm, want, xs.head)) ()
    $decl ret  $call tab_entries (st, ts, tn, tid, $call IR.ints.val (xs.tail), $call add (j, 1),
                   mode, $call concat (acc, item))
  }.ret,
  $case xs acc
)

// The header's shims and wrapper tables, each a declaration of its own (BUILD.md's B7): a
// table's adapters, a shim the adapters' coercions asked for, a wrapper table. They used
// to be one piece, so an output that built any trait object took every table in the
// program, and what each named with it. A declaration naming a shim or wrapper table made
// after it — a table's adapter asking for one, a shim asking for another — has its
// prototype in front, since a `static` prototype may be repeated and the definition is
// cut later. All are named by content (`ad_key`, `tab_name`), so the text is the program's
// only where the program is.
$decl ads_first $func ($decl xs adents.node, $decl k 0, $decl acc adents.node)
  $if ($call lt (0, k)) $match xs (
      $case {$prop tag "cons"}
        $call ads_first ($call adents.val (xs.tail), $call sub (k, 1),
                   $call adents.cons (xs.head, acc)),
      $case xs acc)
      acc
$decl rts_first $func ($decl xs rtents.node, $decl k 0, $decl acc rtents.node)
  $if ($call lt (0, k)) $match xs (
      $case {$prop tag "cons"}
        $call rts_first ($call rtents.val (xs.tail), $call sub (k, 1),
                   $call rtents.cons (xs.head, acc)),
      $case xs acc)
      acc
// The prototypes of the shims and wrapper tables made since there were `na` and `nr`.
$decl new_protos $func ($decl st proto_est, $decl ts T.tys.node, $decl na 0, $decl nr 0) {
  $decl as  $call adents.val (st.ads)
  $decl rs  $call rtents.val (st.rts)
  $decl ret $call concat (
      $call ad_protos (st, ts, $call ads_first (as, $call sub ($call adents.length (as, 0), na),
                                                adents.nil), ""),
      $call rt_protos ($call rts_first (rs, $call sub ($call rtents.length (rs, 0), nr),
                                        rtents.nil), ""))
}.ret
// What was said since the last cut, as the declaration `key` of `nm`, with the prototypes
// of what it asked for in front.
$decl cut_own $func ($decl st proto_est, $decl ts T.tys.node, $decl key "", $decl nm "",
                     $decl na 0, $decl nr 0) {
  $decl b   $call cut_out (st)
  $decl d0  $call say (st, $call concat ($call new_protos (st, ts, na, nr), b))
  $decl ret $call mark_k (st, key, $call strs.cons (nm, strs.nil), 0)
}.ret
$fwd hdr_flush
$decl hdr_ads $func ($decl st proto_est, $decl ts T.tys.node, $decl xs adents.node) $match xs (
  $case {$prop tag "cons"} {
    $decl na  $call adents.length ($call adents.val (st.ads), 0)
    $decl nr  $call rtents.length ($call rtents.val (st.rts), 0)
    $decl d0  $call emit_ad (st, ts, xs.head)
    $decl d1  $call cut_own (st, ts, $call concat ("ad_", xs.head.name), xs.head.name, na, nr)
    $decl ret $call hdr_ads (st, ts, $call adents.val (xs.tail))
  }.ret,
  $case xs ()
)
$decl hdr_rts $func ($decl st proto_est, $decl xs rtents.node) $match xs (
  $case {$prop tag "cons"} {
    $decl d0  $call say (st, $call rt_defs ($call rtents.cons (xs.head, rtents.nil), ""))
    $decl d1  $call mark (st, "rt", xs.head.name)
    $decl ret $call hdr_rts (st, $call rtents.val (xs.tail))
  }.ret,
  $case xs ()
)
// Every shim queued, then every wrapper table made since `nr` were done — each table's
// thunks are shims queued when it was made, so they are done by then. Answers how many
// wrapper tables are done.
$decl hdr_flush $func ($decl st proto_est, $decl ts T.tys.node, $decl nr 0) {
  $decl q   $call adents.val (st.adq)
  $decl ret $if ($call adents.is_nil (q)) {
    $decl rs   $call rtents.val (st.rts)
    $decl n    $call rtents.length (rs, 0)
    $decl d0   $call hdr_rts (st, $call rts_first (rs, $call sub (n, nr), rtents.nil))
    $decl ret2 n
  }.ret2 {
    $decl c    $set st.adq adents.nil
    $decl w    $call hdr_ads (st, ts, $call adents.reverse (q, adents.nil))
    $decl ret3 $call hdr_flush (st, ts, nr)
  }.ret3
}.ret

// One table: its adapters' prototypes, the table, the adapters; then the shims they asked
// for. Answers how many wrapper tables are done.
$decl emit_tbls $func ($decl st proto_est, $decl ts T.tys.node, $decl xs itabs.node,
                       $decl done strs.node, $decl nr 0) $match xs (
  $case {$prop tag "cons"} {
    $decl tn  $call tab_name (st, ts, xs.head.fns, xs.head.tid)
    $decl dup $call has_str (done, tn)
    $decl na  $call adents.length ($call adents.val (st.ads), 0)
    $decl nr0 $call rtents.length ($call rtents.val (st.rts), 0)
    $decl p0  $if dup () ($call say (st,
                  $call tab_entries (st, ts, tn, xs.head.tid, xs.head.fns, 0, 1, "")))
    $decl es  $if dup "" ($call tab_entries (st, ts, tn, xs.head.tid, xs.head.fns, 0, 0, ""))
    $decl t0  $if dup ()
        ($call say (st, $call concat ("static void *const *", $call concat (tn, $call concat (
            "(void) {\n  static void *const t[] = { ",
            $call concat ($if ($call eq_str (es, "")) "0" es, " };\n  return t;\n}\n"))))))
    $decl a0  $if dup "" ($call tab_entries (st, ts, tn, xs.head.tid, xs.head.fns, 0, 2, ""))
    $decl c0  $if dup () ($call cut_own (st, ts, $call concat ("tb_", tn), tn, na, nr0))
    $decl nr1 $if dup nr ($call hdr_flush (st, ts, nr))
    $decl ret $call emit_tbls (st, ts, xs.tail, $if dup done ($call strs.cons (tn, done)), nr1)
  }.ret,
  $case xs nr
)

// The members' shims, then the tables. Answers how many wrapper tables are done, for the
// header's last `hdr_flush`.
$decl emit_tables $func ($decl st proto_est, $decl ts T.tys.node, $decl xs itabs.node) {
  $decl s0  $call emit_shims (st, ts, $call shims_of (xs, IR.ints.nil))
  $decl ret $call emit_tbls (st, ts, xs, strs.nil, 0)
}.ret

// Whether any trait type is interned — so that a program without one emits exactly
// what it did before trait objects existed.
$decl has_trait $func ($decl ts T.tys.node) $match ts (
  $case {$prop tag "cons"}
    $if ($call T.is_trait ($call T.tval (ts.head))) true
        ($call has_trait ($call T.tys.val (ts.tail))),
  $case ts false
)

// What the entry point prints, as stage 0's `printAnswer` does by value: a `Str` as its
// bytes, an `Int`, a boolean or unit as a number. A union of those — `$if c 5 "x"` — is
// held once and printed by its tag, each member as stage 0 would print that value; a
// `true`, `false` or unit member is its constant, since its payload carries nothing, and a
// member stage 0 cannot print either is reported on stderr when it arrives, as stage 0
// reports it. Any other answer is refused here: it used to be cast to `long long`, which
// `cc` rejected after `mplc` had reported success.
// ⊥ is a `main` that panics: the call never returns, so how it would print does not matter.
$decl main_num $func ($decl t T.proto_ty) $match t (
  $case {$prop tag "int"} true, $case {$prop tag "true"} true, $case {$prop tag "false"} true,
  $case {$prop tag "unit"} true, $case {$prop tag "bottom"} true,
  $case t ($call T.same (t, T.t_bool))
)
$decl main_leaf $func ($decl t T.proto_ty, $decl v "") $match t (
  $case {$prop tag "str"}   $call concat ("mpl_print(", $call concat (v, ");")),
  $case {$prop tag "int"}   $call concat ("printf(\"%lld\\n\", (long long)", $call concat (v, ");")),
  $case {$prop tag "true"}  "printf(\"1\\n\");",
  $case {$prop tag "false"} "printf(\"0\\n\");",
  $case {$prop tag "unit"}  "printf(\"0\\n\");",
  $case t ""
)
$decl main_any $func ($decl ms T.tys.node) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call main_leaf ($call T.tval (ms.head), "v"), ""))
        ($call main_any ($call T.tys.val (ms.tail))) true,
  $case ms false
)
$decl main_arms $func ($decl ms T.tys.node, $decl i 0, $decl acc "") $match ms (
  $case {$prop tag "cons"} {
    $decl a0  $call main_leaf ($call T.tval (ms.head),
                  $call concat ("mpl_m.u.m", $call int_to_str (i)))
    $decl a   $if ($call eq_str (a0, ""))
                  "fputs(\"main answered a value a compiled program cannot print\\n\", stderr);" a0
    $decl ret $call main_arms ($call T.tys.val (ms.tail), $call add (i, 1),
        $call concat (acc, $call concat ("    case ", $call concat ($call int_to_str (i),
            $call concat (": ", $call concat (a, " break;\n"))))))
  }.ret,
  $case ms acc
)
// Stage 0 prints through a reference (`deref`), so storage holding a scalar prints its value.
$decl main_out $func ($decl st proto_est, $decl mt T.proto_ty, $decl ct "", $decl v0 "") {
  $decl t0   $call T.unroll (mt)
  $decl isr  $match t0 ($case {$prop tag "ref"} true, $case t0 false)
  $decl inr  $match t0 ($case {$prop tag "ref"} ($call T.unroll ($call T.tval (t0.inner))),
                        $case t0 t0)
  $decl rok  $if isr ($if ($call T.same (inr, T.t_str)) true ($call main_num (inr))) false
  $decl t    $if rok inr t0
  $decl val  $if rok ($call concat ("(*", $call concat (v0, ")"))) v0
  $decl arms $match t (
      $case {$prop tag "union"}
        $if ($call main_any ($call T.tys.val (t.members)))
            ($call main_arms ($call T.tys.val (t.members), 0, "")) "",
      $case t "")
  $decl ret  $if ($call T.same (t, T.t_str)) ($call concat ("  mpl_print(", $call concat (val, ");\n")))
      ($if ($call main_num (t))
           ($call concat ("  printf(\"%lld\\n\", (long long)", $call concat (val, ");\n")))
      ($if ($call not ($call eq_str (arms, "")))
           ($call concat ("  ", $call concat (ct, $call concat (" mpl_m = ", $call concat (val,
               $call concat (";\n  switch (mpl_m.tag) {\n", $call concat (arms, "  }\n")))))))
           ($do ($call eerr (st, $call concat ("main answers ", $call concat ($call T.show (mt),
                    ", which a compiled program cannot print: the entry point prints an Int, a Str, a boolean or a union of them (stage 0 refuses the rest too)"))))
                "")))
}.ret

$decl emit_program $func ($decl st proto_est, $decl p IR.proto_program) {
  // First: whether this is a `-g` program decides the names (`fn_name`).
  $decl lx $call lines_set ($call IR.lnotes.val (p.lines))
  $decl ts $call T.tys.val (p.types)
  $decl fs $call IR.fns.val (p.funcs)
  // Before anything is emitted: every name comes from here.
  $decl nms $set st.fnames ($call fn_keys (fs, strs.nil))
  $decl ims $set st.imods ($call mods_of (fs, strs.nil))
  // The header's shims are named `h`, each module's after it, the entry file's `e`.
  $decl mods0 $call mods_of (fs, strs.nil)
  $decl am  $set st.admod "h"
  $decl ac  $do ($set st.ads adents.nil) ($set st.adq adents.nil)
  // And every lookup by index — `fn_at`, `key_at`, `type_at` — from these.
  $decl fo $call fe_arr (em_fnix)
  $decl fx $set em_fnix ($call fe_fill ($call array ($call IR.fns.length (fs, 0), proto_fent), fs,
               $call strs.val (st.fnames), 0))
  $decl fr $call P.raw_free ($call P.array_ptr (fo))
  $decl fnm $do ($call P.raw_free ($call P.array_ptr (em_fnm)))
                ($set em_fnm ($call array ($call IR.fns.length (fs, 0), "")))
  $decl tyo $call ty_arr (em_tyix)
  $decl hbo $call hb_arr (em_tyhx)
  $decl tx $set em_tyix ($call ty_fill ($call array ($call T.tys.length (ts, 0), T.proto_ty), ts,
               0))
  $decl tn $do ($set em_hnum ($call array ($call T.tys.length (ts, 0), "")))
               ($set em_tname ($call array ($call T.tys.length (ts, 0), "")))
  $decl hx $set em_tyhx ($call hb_fill ($call array (1021, IR.tyents.node), ts, 0))
  $decl tyf $do ($call P.raw_free ($call P.array_ptr (tyo)))
                ($call P.raw_free ($call P.array_ptr (hbo)))
  $decl rx $do ($set em_ftags IR.trie_empty) ($set em_dtags IR.trie_empty)
  $decl ex $do ($set em_envin IR.ints.nil) ($set em_envout IR.ints.nil)
  $decl tk $set st.thunks ($call thunk_ids (fs, 0, IR.ints.nil))
  // Before anything is emitted: `res_fn` is asked at every global callee.
  $decl al $set st.aliases ($call collect_aliases (fs, 0, fnals.nil))
  $decl ti $set st.thix ($call thunk_ix (st, $call IR.ints.val (st.thunks), fa_nil))
  $decl gs $call IR.groups.val (p.groups)
  // §6a's indirect case, both halves of it, before any body is emitted: a call
  // site has to know whether its callee reports, and the driver's switch has to
  // know every signature it may be handed.
  $decl rp $set st.reps ($call reporter_ids (st, ts, fs, gs,
                $call effect_fns ($call IR.effects.val (p.effs), IR.ints.nil),
                $call IR.ints.val (p.xreps)))
  // By name: the order the bodies were walked in is the program's (INCREMENTAL.md 3c).
  $decl sg $set st.tsigs ($call by_tyname (ts, $call all_tail_sigs (st, fs, $call sigs_onto (
                $call IR.ints.val (p.xsigs), IR.ints.nil))))
  $decl h   $call say (st, $call concat (runtime_c, "\n"))
  // §9.1's first output, `mpl.h`: the runtime alone, the one part every output needs and
  // the same for every program — so including it changes no output's cache key. Every
  // other declaration is cut out as its own `chunk` below, and each output is given the
  // ones it names (`with_decls`).
  $decl hdr $call cut_out (st)
  $decl tro $call has_trait (ts)
  $decl tty $if tro ($do ($call say (st,
                "/* 7.2: a trait object - the referent and its implementation (6). */\ntypedef struct { void *ref; void *const *tbl; } mpl_tobj;\n"))
                ($call mark (st, "o", "mpl_tobj")))
                ()
  $decl sd  $call emit_structs (st, ts, ts, 0)
  // §4.16's declarations and wrappers, before anything that may call one. They go
  // after the structs, because a signature may name one, and before the prototypes.
  // One chunk per symbol, taken by an output that names it (`emit_xts`, `xsyms`).
  $decl xs  $call emit_xts (st, ts, $call xts_of_fns (fs, xts.nil), xts.nil)
  // Before any prototype: which modules are cut into parts decides who is external.
  $decl spl $set st.splits ($call big_mods (fs, $call mods_of (fs, strs.nil), strs.nil))
  $decl np  $call chunks.length ($call chunks.val (st.chs), 0)
  $decl d0  $call emit_protos (st, fs, ts, 0, "", true)
  $decl d0s $call sort_new (st, np)
  $decl tr  $call emit_tramp (st, ts)
  $decl en  $call emit_envs (st, fs, ts, 0)
  $decl tb  $if tro ($call emit_tables (st, ts, $call tobs_of_fns (fs, itabs.nil))) 0
  $decl ng  $call chunks.length ($call chunks.val (st.chs), 0)
  $decl gv  $call emit_globals (st, fs, ts, 0, true)
  $decl gvs $call sort_new (st, ng)
  $decl ni  $call chunks.length ($call chunks.val (st.chs), 0)
  $decl mid $call emit_mod_init_decls (st, $call mods_of (fs, strs.nil))
  $decl mis $call sort_new (st, ni)
  // Everything above is a *declaration* — §7.2's layouts, §4.16's extern decls, every
  // shared prototype, §6a's driver, the capture structs and §4.10's statics — in an order
  // in which each follows what it names, so any subsequence an output takes is valid too.
  // What is left is the shims and wrapper tables those asked for, each a declaration of
  // its own (`hdr_flush`); anything else said and not cut, which every output takes.
  $decl hrs $call cut_out (st)
  $decl hk  $set st.chs ($if ($call eq_str (hrs, "")) st.chs
                ($call chunks.cons ($call chunk ("a", strs.nil, hrs, 1), st.chs)))
  $decl hf  $call hdr_flush (st, ts, tb)
  $decl hz  $do ($do ($set st.ads adents.nil) ($set st.rts rtents.nil))
                ($set st.admod $match mods0 ($case {$prop tag "cons"} mods0.head,
                                             $case mods0 "e"))
  // One output per imported module, then the entry file's own below. A module's
  // functions are *not* a contiguous range of the table — loading one module can load
  // another partway through a member — so each pass walks the whole table and keeps
  // what is its own, which costs a scan per module and nothing else.
  $decl nfn0 $call IR.fns.length (fs, 0)
  $decl mods $call mods_of (fs, strs.nil)
  $decl mfs $call emit_mod_files (st, fs, ts, gs, mods,
                $call IR.effects.val (p.effs), p.fnbase, nfn0, IR.ofiles.nil)
  $decl ep $call emit_protos (st, fs, ts, 0, "", false)
  $decl eg $call say_chunks (st, $call ch_sort ($call globals_def (st, fs, ts, 0, chunks.nil),
               $call nthunks (fs, 0)))
  $decl e0 $call emit_fns (st, fs, ts, 0, gs, "")
  $decl e1 $call emit_groups (st, fs, gs, 0, ts, "")
  // §4.10 in two passes. First the thunks lifted into the entry file's output (index
  // `fnbase` on, `mod ""`): a prop read deferred to the end of the file (`resolve_pends`),
  // whose body is the prop's value — an alias of a function, or a constant — and which
  // an entry global may read while it initialises. `verify` holds them to that: a lifted
  // thunk may not name an entry-file global (`vorder`). This pass had been lost, and a
  // deferred read of a function-valued prop used as a value read a zero pair: a crash
  // where stage 0 answers (`init_lifted.mpl`). Then the entry file's own globals and
  // effects in source order. No module's initialiser is called from here: each `$import`
  // calls its module's where it is evaluated (§4.14, `emit_init_call`), so a module
  // initialises at its importer's `$import` and not before the importer's first item.
  $decl nfn $call IR.fns.length (fs, 0)
  $decl i0  $call say (st, "\nstatic void mpl_init(void) {\n")
  $decl i1a $call emit_inits (st, fs, fs, IR.effects.nil, 0, p.fnbase, nfn, false, "")
  $decl i1b $call emit_inits (st, fs, fs, $call IR.effects.val (p.effs), 0, 0, p.fnbase,
                 false, "")
  $decl i2  $call say (st, "}\n")
  $decl mi  $call find_main (fs, 0)
  $decl mfn $if ($call lt (mi, 0)) IR.proto_fn ($call IR.fns.nth (fs, mi))
  // §9 leaves the entry point to the build program; this prints whichever of
  // `Int` or `Str` the entry returns, which is as far as a stand-in goes.
  $decl mt  $if ($call lt (mi, 0)) T.t_bot ($call type_at (ts, mfn.result))
  // The entry point is called with no arguments, so a `main` taking any has nothing to
  // be called with; the C it made `cc` refused, as "too few arguments".
  $decl mp  $if ($call IR.ints.is_nil (mfn.params)) ()
      ($call eerr (st, "'main' takes parameters; the entry point is called with none"))
  // Guarded on `mi`, and it did not need to be until names became a *lookup*.
  // §7.1 makes morphl strict, so this `$decl` is built on every emit including one
  // with no `main` — harmless while the name was `concat ("mpl_f", int_to_str (-1))`
  // and a panic now that it indexes `st.fnames`. Same shape as the `$decl bad
  // $call concat (…T.show…)` that used to render two types at every coercion:
  // a `$decl` is not a branch.
  // §6a: a `main` whose body ends in a tail call through a value *reports* it and
  // returns a placeholder, like any reporting function — and every other caller of one
  // drives the pending call afterwards. The entry point has to as well, or the program
  // prints the placeholder.
  $decl drv  $if ($call lt (mi, 0)) false ($call reports (st, mi))
  $decl ct   $if ($call lt (mi, 0)) "int64_t" ($call c_type (st, ts, mfn.result))
  $decl call $if ($call lt (mi, 0)) "" ($call concat ($call fn_name (st, mi), "(NULL)"))
  $decl val  $if drv "mpl_r" call
  $decl pre  $if drv
      ($call concat ("  ", $call concat (ct, $call concat (" mpl_r = ", $call concat (call,
          ";\n  mpl_tcdrive(&mpl_r);\n"))))) ""
  $decl body $if ($call lt (mi, 0)) "" ($call concat (pre, $call main_out (st, mt, ct, val)))
  // A library defines §6a's pending block too: every indirect call drives (`any_reports`), and
  // whoever supplies its `main` — a compiled suite's driver — could not size the block.
  $decl d2 $if ($call lt (mi, 0))
      ($do ($call enote (st, "no-main", "no top-level $decl named 'main'"))
           ($call say (st, $call concat ("\n", $call tc_defs (st, ts)))))
      ($call say (st, $call concat ($call concat ("\n", $call concat (runtime_state,
           // §6a's pending block, when there is one: shared state, so defined once.
           $call tc_defs (st, ts))),
           $call concat ("\nint main(int argc, char **argv) {\n  mpl_argc = argc;\n  mpl_argv = argv;\n  mpl_init();\n",
           // DEFER.md example 12: the program ends once its answer is printed.
           $call concat (body, "  mpl_run_exits();\n  return 0;\n}\n")))))
  // One entry for now: the shape §9.1 asks for, with the split still to come, so
  // the text is byte-for-byte what a single-artifact emit produced before.
  // The body, and for now one of it: the per-module split is the next slice, and
  // keeping the content in one piece here makes this step's output byte-for-byte what
  // a single artifact already was.
  // The entry file's output holds `mpl_init` and `main`, which is why it is last and
  // why it is the one place `runtime_state` is defined.
  $decl bdy $call cut_file (st, ts, "h", false)
  // The chunks in cut order, read into `dx` and given back: this is the end of emit, a
  // self-emit's peak, and the list, its copy in key order and the sort's were 2.6 MB there.
  // Nothing reads `st.chs` after it.
  $decl cs  $call chunks.rev_free ($call chunks.val (st.chs), chunks.nil)
  $decl cz  $set st.chs chunks.nil
  $decl dm  $call build_map ($call nm_new (), cs, 0)
  $decl xsy $call xsyms_of (cs, $call nm_new ())
  $decl anx $call has_xchunk (cs)
  $decl nch $call chunks.length (cs, 0)
  $decl ks  $call ch_keyed (cs, 0, chunks.nil)
  $decl srt $call ch_sort (ks, nch)
  $decl kd  $call kinds_of (srt, IR.ints.nil)
  $decl fk  $do ($call chunks.free (ks)) ($call chunks.free (srt))
  $decl dx  $call dctx ($call build_store (dm, cs, 0, $call array (nch, proto_dent), xsy, anx),
                dm, $call always_of (cs, 0, IR.ints.nil), nch, xsy, anx, kd)
  $decl fc  $call chunks.free (cs)
  $decl ret   $if ($call P.bval (em_lazy)) {
      $decl sx   $do ($set em_ldx dx) ($set em_lhit ($call strs.val (st.hitps)))
      $decl ret2 $call IR.ofiles.cons ($call IR.ofile ("mpl.h", hdr),
                     $call append_ofiles (mfs, $call IR.ofiles.cons ($call IR.ofile ("main.c",
                         bdy), IR.ofiles.nil)))
    }.ret2 ($call IR.ofiles.cons ($call IR.ofile ("mpl.h", hdr),
                $call append_ofiles ($call decls_all (dx, mfs, $call strs.val (st.hitps),
                    IR.ofiles.nil),
                    $call IR.ofiles.cons ($call decl_one (dx, "main.c", bdy),
                                          IR.ofiles.nil))))
}.ret
