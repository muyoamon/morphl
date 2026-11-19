// `lcheck <file.mpl> [root…]` — INCREMENTAL.md step 3's checking build. Lowers the program
// as `check` does with `lstate.lcheck` set, so `load_items` writes each module's record down
// when the module is loaded (`L.lc_leave`); then renders every record again from the finished
// program and compares the two, the header line by line and the members by name, each type as
// its index in the finished table. A record covers every module a load made itself, its
// file's and the specialisations and block literals it built (`sub`). A difference is a fact
// read of a module from outside it that changed after the module's own lowering; a member
// lowered later, on first projection, is requested code and counted apart. It also prints what
// loading each module added to each whole-program table, which is what a cache hit would
// have to reproduce. The roots default to `stage1` and `.`.
//
// Compiled-only: the work is in `main`, as `cached_bench.mpl`'s is.
$decl C  $import "compiler"
$decl I  $import "infer"
$decl L  $import "lower"
$decl Pa $import "parser"
$decl P  $import "prelude"
$decl T  $import "types"
$decl Y  $import "tyio"
$decl IR $import "ir"
$decl E  $import "emit"
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file

$decl nl  $func ($decl s "") $do ($call print (s)) ($call print ("\n"))
$decl bad $mut $alloc 0
// A thunk's result type that `drop_records` emptied after the module was loaded: expected,
// and counted apart.
$decl emptied $mut $alloc 0
$decl ival $func ($decl x 0) x

// A record's lines before its `T` line, and its types in order.
$decl dec $func ($decl ls I.strs.node, $decl ts T.tys.node) { $decl lines ls  $decl tys ts }
$decl rd_tys $func ($decl cs Y.proto_cst, $decl s "", $decl i 0, $decl n 0, $decl acc T.tys.node)
  $if ($call eq_int (n, 0)) ($call T.tys.reverse (acc, T.tys.nil)) {
    $decl r   $call Y.read_at (cs, s, i)
    $decl ret $call rd_tys (cs, s, r.at, $call sub (n, 1), $call T.tys.cons ($call T.tval (r.val),
                  acc))
  }.ret
$decl min_len $func ($decl s "", $decl i 0)
  $if ($call lt ($call add (i, 2), $call len (s))) ($call add (i, 2)) ($call len (s))
$decl decode $func ($decl s "", $decl i 0, $decl from 0, $decl acc I.strs.node)
  $if ($call P.not ($call lt (i, $call len (s))))
      ($call dec ($call I.strs.reverse (acc, I.strs.nil), T.tys.nil))
      ($if ($call eq_str ($call slice (s, i, $call add (i, 1)), "\n")) {
         $decl l   $call slice (s, from, i)
         $decl ret $call decode (s, $call add (i, 1), $call add (i, 1), $call I.strs.cons (l, acc))
       }.ret
       ($if ($call P.and ($call eq_int (i, from), $call eq_str ($call slice (s, i,
                $call min_len (s, i)), "T\t"))) {
          $decl n   $call Y.read_n (s, $call add (i, 2))
          $decl ret $call dec ($call I.strs.reverse (acc, I.strs.nil),
                        $call rd_tys ($call Y.cst (), s, n.at, n.val, T.tys.nil))
        }.ret ($call decode (s, $call add (i, 1), from, acc))))

$decl report $func ($decl key "", $decl what "")
  $do ($set bad ($call add ($call ival (bad), 1)))
      ($call nl ($call concat ("  DIFF ", $call concat (key, $call concat (": ", what)))))

// How many of the records are of modules a load made besides its file's (`L.lcrec`'s `sub`).
$decl nsubs $mut $alloc 0
// Comparing a record as loaded with it finished, members by name. Every type reference is
// replaced by the type itself (`ty_at`), since a member lowered later shifts every index.
$decl split_tabs $func ($decl s "", $decl i 0, $decl from 0, $decl acc I.strs.node)
  $if ($call P.not ($call lt (i, $call len (s))))
      ($call I.strs.reverse ($call I.strs.cons ($call slice (s, from, i), acc), I.strs.nil))
      ($if ($call eq_str ($call slice (s, i, $call add (i, 1)), "\t"))
           ($call split_tabs (s, $call add (i, 1), $call add (i, 1),
                $call I.strs.cons ($call slice (s, from, i), acc)))
           ($call split_tabs (s, $call add (i, 1), from, acc)))
// A type reference as the type's index in the finished table (`L.intern`): types are one
// index there exactly when `T.same`, and writing them out took 8 GB on the server.
$decl lst $mut $alloc L.proto_lst
$decl ty_at $func ($decl tys T.tys.node, $decl f "", $decl k 0) {
  $decl v   $call str_to_int (f)
  $decl ret $match v (
      $case {$prop tag "some"} ($call concat ("t", $call int_to_str ($call L.intern (lst,
          $call T.tys.nth (tys, $call add (v.v, k)))))),
      $case v f)
}.ret
// Whether field `k` of a line of kind `kd` is a type reference (`L.lc_render`'s format).
$decl is_tyf $func ($decl kd "", $decl k 0, $decl f2 "") $if ($call eq_str (kd, "m"))
    ($if ($call eq_str (f2, "none")) false
         ($call P.or ($call eq_int (k, 3), $call P.or ($call eq_int (k, 12), $call lt (13, k)))))
    ($if ($call eq_str (kd, "r")) ($call eq_int (k, 1))
    ($if ($call eq_str (kd, "F")) ($call P.or ($call eq_int (k, 7), $call lt (8, k)))
    ($if ($call eq_str (kd, "v")) ($call lt (0, k))
    ($if ($call P.or ($call eq_str (kd, "R"), $call eq_str (kd, "q"))) ($call eq_int (k, 2))
         false))))
$decl inl_fields $func ($decl tys T.tys.node, $decl fs I.strs.node, $decl kd "", $decl f2 "",
                        $decl k 0, $decl acc I.strs.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f   fs.head
    $decl v   $if ($call P.or ($call P.and ($call eq_str (kd, "c"), $call eq_int (k, 1)),
                      $call P.and ($call eq_str (kd, "C"), $call eq_int (k, 5))))
                  ($call concat ($call ty_at (tys, f, 0), $call concat (" | ", $call concat (
                  $call ty_at (tys, f, 1), $call concat (" | ", $call concat ($call ty_at (tys, f, 2),
                  $call concat (" | ", $call concat ($call ty_at (tys, f, 3), $call concat (" | ",
                  $call concat ($call ty_at (tys, f, 4), $call concat (" | ",
                  $call ty_at (tys, f, 5))))))))))))
                  ($if ($call is_tyf (kd, k, f2)) ($call ty_at (tys, f, 0)) f)
    $decl ret $call inl_fields (tys, $call I.strs.val (fs.tail), kd, f2, $call add (k, 1),
                  $call I.strs.cons ($call concat (v, "\t"), acc))
  }.ret,
  $case fs ($call P.join_strs ($call I.strs.reverse (acc, I.strs.nil)))
)
$decl inline_all $func ($decl tys T.tys.node, $decl ls I.strs.node, $decl acc I.strs.node)
    $match ls (
  $case {$prop tag "cons"} {
    $decl fs  $call split_tabs (ls.head, 0, 0, I.strs.nil)
    $decl kd  $call I.strs.nth (fs, 0)
    $decl f2  $if ($call lt (2, $call I.strs.length (fs, 0))) ($call I.strs.nth (fs, 2)) ""
    $decl ret $call inline_all (tys, $call I.strs.val (ls.tail),
                  $call I.strs.cons ($call inl_fields (tys, fs, kd, f2, 0, I.strs.nil), acc))
  }.ret,
  $case ls ($call I.strs.reverse (acc, I.strs.nil))
)
// A record's lines split into its header (before the first member) and its members, each
// a member's `m` line with the lines after it, by name.
$decl chunk    $func ($decl n "", $decl t "") { $decl name n  $decl text t }
$decl proto_ch $call chunk ("", "")
$decl chunks   $specialize P.list proto_ch
$decl recp     $func ($decl h I.strs.node, $decl c chunks.node) { $decl head h  $decl mems c }
$decl starts $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))
$decl mname $func ($decl l "") $call I.strs.nth ($call split_tabs (l, 0, 0, I.strs.nil), 1)
$decl split_rec $func ($decl ls I.strs.node, $decl hd I.strs.node, $decl cur "", $decl txt "",
                       $decl acc chunks.node) $match ls (
  $case {$prop tag "cons"}
    $if ($call starts (ls.head, "m\t"))
        ($call split_rec ($call I.strs.val (ls.tail), hd, $call mname (ls.head), ls.head,
             $if ($call eq_str (cur, "")) acc ($call chunks.cons ($call chunk (cur, txt), acc))))
        ($if ($call eq_str (cur, ""))
             ($call split_rec ($call I.strs.val (ls.tail), $call I.strs.cons (ls.head, hd), cur,
                  txt, acc))
             ($call split_rec ($call I.strs.val (ls.tail), hd, cur,
                  $call concat (txt, $call concat ("\n", ls.head)), acc))),
  $case ls ($call recp (hd, $if ($call eq_str (cur, "")) acc
                                ($call chunks.cons ($call chunk (cur, txt), acc))))
)
$decl ch_find $func ($decl xs chunks.node, $decl n "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.name, n)) xs ($call ch_find (xs.tail, n)),
  $case xs xs
)
// Members not lowered when the module was loaded and lowered since (`none` then): a module's
// block or specialisation member lowered on first projection, which is requested code.
$decl later    $mut $alloc 0
// Prop identities registered, and record types settled, after the load.
$decl later_o  $mut $alloc 0
$decl settled  $mut $alloc 0
$decl cmp_head $func ($decl key "", $decl xs I.strs.node, $decl ys I.strs.node,
                      $decl back P.boolean)
    $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call I.mem_str (ys, xs.head)) 0
           ($if back
                ($if ($call starts (xs.head, "o\t"))
                     ($set later_o ($call add ($call ival (later_o), 1)))
                ($if ($call P.and ($call starts (xs.head, "r\t"), $call I.mem_str (ys, "r\t-\t")))
                     ($set settled ($call add ($call ival (settled), 1)))
                     ($call report (key, $call concat ("only when finished: ", xs.head)))))
                ($if ($call P.and ($call eq_str (xs.head, "r\t-\t"), $call P.not (back))) 0
                     ($call report (key, $call concat ("only when loaded: ", xs.head))))))
        ($call cmp_head (key, $call I.strs.val (xs.tail), ys, back)),
  $case xs 0
)
$decl cmp_mems $func ($decl key "", $decl xs chunks.node, $decl ys chunks.node,
                      $decl back P.boolean)
    $match xs (
  $case {$prop tag "cons"} {
    $decl h   $call ch_find (ys, xs.head.name)
    $decl t   xs.head.text
    $decl w   $match h (
        $case {$prop tag "cons"}
          $if ($call P.or (back, $call eq_str (h.head.text, t))) 0
          ($if ($call starts (t, $call concat ("m\t", $call concat (xs.head.name, "\tnone"))))
               ($set later ($call add ($call ival (later), 1)))
          ($if ($call I.mem_str ($call split_tabs (h.head.text, 0, 0, I.strs.nil),
                   $call concat ("t", $call int_to_str ($call L.intern (lst,
                   $call T.t_block (T.fields.nil, T.props.nil))))))
               ($set emptied ($call add ($call ival (emptied), 1)))
               ($call report (key, $call concat ("loaded  ", $call concat (t,
                   $call concat ("\n         finished ", h.head.text))))))),
        $case h ($call report (key, $call concat ($if back "only when finished: "
                     "only when loaded: ", t)))
      )
    $decl ret $call cmp_mems (key, xs.tail, ys, back)
  }.ret,
  $case xs 0
)
$decl cmp_rec $func ($decl key "", $decl a I.strs.node, $decl b I.strs.node) {
  $decl ra  $call split_rec (a, I.strs.nil, "", "", chunks.nil)
  $decl rb  $call split_rec (b, I.strs.nil, "", "", chunks.nil)
  $decl h1  $call cmp_head (key, $call I.strs.val (ra.head), $call I.strs.val (rb.head), false)
  $decl h2  $call cmp_head (key, $call I.strs.val (rb.head), $call I.strs.val (ra.head), true)
  $decl m1  $call cmp_mems (key, $call chunks.val (ra.mems), $call chunks.val (rb.mems), false)
  $decl ret $call cmp_mems (key, $call chunks.val (rb.mems), $call chunks.val (ra.mems), true)
}.ret

$decl check_recs $func ($decl st L.proto_lst, $decl top IR.fns.node, $decl xs L.lcrec_list.node,
                        $decl n 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r    xs.head
    $decl now  $call L.lc_render (st, r.mid, top, true)
    $decl a    $call decode (r.text, 0, 0, I.strs.nil)
    $decl b    $call decode (now, 0, 0, I.strs.nil)
    $decl ns   $if r.sub ($set nsubs ($call add ($call ival (nsubs), 1))) 0
    $decl p    $if r.sub () ($call nl ($call concat (r.key, $call concat ("  ", $call concat (
                   $call int_to_str ($call I.strs.length (a.lines, 0)), $call concat (" lines, ",
                   $call concat ($call int_to_str ($call T.tys.length (a.tys, 0)), $call concat (
                   " types; adds ", r.delta))))))))
    $decl c1   $call cmp_rec (r.key, $call inline_all (a.tys, a.lines, I.strs.nil),
                   $call inline_all (b.tys, b.lines, I.strs.nil))
    $decl ret  $call check_recs (st, top, $call L.lcrec_list.val (xs.tail), $call add (n, 1))
  }.ret,
  $case xs n
)

// Each record read back (`L.lc_load`) into a module of its own in the finished program, in
// the order they were written, and rendered again: it must say what it said. A function,
// module or template a record names must be one an earlier record holds (`L.lcx`).
$decl rt_bad $mut $alloc 0
$decl rt_report $func ($decl key "", $decl what "")
  $do ($set rt_bad ($call add ($call ival (rt_bad), 1)))
      ($call nl ($call concat ("  ROUNDTRIP ", $call concat (key, $call concat (": ", what)))))
$decl rt_cmp $func ($decl key "", $decl xs I.strs.node, $decl ys I.strs.node, $decl what "")
    $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call I.mem_str (ys, xs.head)) 0
             ($call rt_report (key, $call concat (what, xs.head))))
        ($call rt_cmp (key, $call I.strs.val (xs.tail), ys, what)),
  $case xs 0
)
$decl rt_misses $func ($decl key "", $decl xs I.strs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call rt_report (key, $call concat ("names what no record holds: ", xs.head)))
        ($call rt_misses (key, $call I.strs.val (xs.tail))),
  $case xs 0
)
$decl ps_int $func ($decl xs IR.ints.node) $match xs ($case {$prop tag "cons"} xs.head, $case xs -1)
$decl ints_tl $func ($decl xs IR.ints.node) $match xs (
  $case {$prop tag "cons"} ($call IR.ints.val (xs.tail)),
  $case xs xs
)
// Every record's module made first, in the order the records were written, and registered.
$decl rt_make $func ($decl st L.proto_lst, $decl x L.proto_lcx, $decl xs L.lcrec_list.node,
                     $decl acc IR.ints.node) $match xs (
  $case {$prop tag "cons"} {
    $decl m    $call L.lc_mem (st, xs.head.mid)
    $decl sm   $call L.fresh_mod_ic (st, $call L.mprops.val (m.props), $call L.benv.val (m.env),
                   m.base, m.path, m.file, m.isctx, m.bfile)
    $decl w    $call L.lc_reg (x, m.path, sm)
    $decl ret  $call rt_make (st, x, $call L.lcrec_list.val (xs.tail), $call IR.ints.cons (sm, acc))
  }.ret,
  $case xs ($call IR.ints.reverse (acc, IR.ints.nil))
)
$decl round_trip $func ($decl st L.proto_lst, $decl x L.proto_lcx, $decl xs L.lcrec_list.node,
                        $decl sms IR.ints.node, $decl n 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r    xs.head
    $decl sm   $call ps_int (sms)
    $decl m0   $set x.miss I.strs.nil
    $decl k    $call L.lc_load (st, x, sm, r.text, true)
    $decl ms   $call rt_misses (r.key, $call I.strs.reverse ($call I.strs.val (x.miss), I.strs.nil))
    $decl now  $call L.lc_render (st, sm, IR.fns.nil, false)
    $decl a    $call decode (r.text, 0, 0, I.strs.nil)
    $decl b    $call decode (now, 0, 0, I.strs.nil)
    $decl ia   $call inline_all (a.tys, a.lines, I.strs.nil)
    $decl ib   $call inline_all (b.tys, b.lines, I.strs.nil)
    $decl c1   $call rt_cmp (r.key, ia, ib, "lost: ")
    $decl c2   $call rt_cmp (r.key, ib, ia, "gained: ")
    $decl c3   $if ($call eq_int ($call I.strs.length (ia, 0), $call I.strs.length (ib, 0))) 0
                   ($call rt_report (r.key, "a different number of lines"))
    $decl ret  $call round_trip (st, x, $call L.lcrec_list.val (xs.tail), $call ints_tl (sms),
                   $call add (n, 1))
  }.ret,
  $case xs n
)

// The second lowering's check: the program lowered again with every load read from its record
// (`L.lc_replay`) must emit what the first did. A module's own outputs are taken from the first
// emit, as the emitted-text cache would; `main.c` and `mpl_req.c` are emitted and compared.
$decl modof $func ($decl p "", $decl i 0)
  $if ($call lt (i, $call len (p)))
      ($if ($call eq_str ($call slice (p, i, $call add (i, 1)), ".")) ($call slice (p, 0, i))
           ($call modof (p, $call add (i, 1))))
      p
$decl own_out $func ($decl p "") {
  $decl m   $call modof (p, 0)
  $decl ret $if ($call eq_str (m, "main")) false
                ($if ($call eq_str (m, "mpl_req")) false ($call P.not ($call eq_str (m, "mpl"))))
}.ret
$decl files_of $func ($decl fs IR.ofiles.node, $decl m "", $decl acc IR.ofiles.node) $match fs (
  $case {$prop tag "cons"}
    $call files_of ($call IR.ofiles.val (fs.tail), m,
        $if ($call eq_str ($call modof (fs.head.path, 0), m)) ($call IR.ofiles.cons (fs.head, acc))
            acc),
  $case fs ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
)
$decl hits_of $func ($decl all IR.ofiles.node, $decl fs IR.ofiles.node, $decl acc E.ehits.node)
    $match fs (
  $case {$prop tag "cons"} {
    $decl m   $call modof (fs.head.path, 0)
    $decl new $if ($call own_out (fs.head.path))
                  ($call E.ehits.is_nil ($call E.find_hit (acc, m))) false
    $decl ret $call hits_of (all, $call IR.ofiles.val (fs.tail),
                  $if new ($call E.ehits.cons ($call E.ehit (m, $call files_of (all, m,
                      IR.ofiles.nil)), acc)) acc)
  }.ret,
  $case fs acc
)
$decl text_of $func ($decl fs IR.ofiles.node, $decl p "") $match fs (
  $case {$prop tag "cons"}
    $if ($call eq_str (fs.head.path, p)) fs.head.text
        ($call text_of ($call IR.ofiles.val (fs.tail), p)),
  $case fs "(none)"
)
$decl first_diff $func ($decl a "", $decl b "", $decl i 0, $decl ln 1)
  $if ($call P.or ($call P.not ($call lt (i, $call len (a))),
                   $call P.not ($call lt (i, $call len (b))))) ln
      ($if ($call eq_str ($call slice (a, i, $call add (i, 1)),
                         $call slice (b, i, $call add (i, 1))))
           ($call first_diff (a, b, $call add (i, 1),
                $if ($call eq_str ($call slice (a, i, $call add (i, 1)), "\n")) ($call add (ln, 1))
                    ln))
           ln)
// What emit found of a load's functions (`L.lc_facts`): each one of its file's outputs that
// reports a pending call and can be named from outside it (`Y`, by key), and the callee types
// of their indirect tail calls (`G`).
$decl fact_sigs $func ($decl st L.proto_lst, $decl a L.proto_lcacc, $decl sg IR.ints.node)
    $match sg (
  $case {$prop tag "cons"}
    $call fact_sigs (st, $call L.lc_line ($call L.lc_ty (a, $call L.ty_at (st, sg.head)),
        $call L.tj ("G", $call int_to_str (a.n))), $call IR.ints.val (sg.tail)),
  $case sg a
)
$decl fact_walk $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                       $decl fs IR.fns.node, $decl i 0, $decl fl "", $decl a L.proto_lcacc,
                       $decl sg IR.ints.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f    fs.head
    $decl mine $call eq_str ($call P.sval (f.mod), fl)
    $decl a2   $if ($if mine ($if f.pub ($call E.mem_int ($call IR.ints.val (est.reps), i)) false)
                       false)
                   ($call L.lc_line (a, $call L.tj ("Y", $call L.lc_key (st, top, true, i)))) a
    $decl sg2  $if mine ($call E.tail_sigs (est, $call IR.eval (f.body), sg)) sg
    $decl ret  $call fact_walk (st, est, top, $call IR.fns.val (fs.tail), $call add (i, 1), fl, a2,
                   sg2)
  }.ret,
  $case fs ($call fact_sigs (st, a, sg))
)
$decl facts_of $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                      $decl fl "") {
  $decl a   $call fact_walk (st, est, top, top, 0, fl, L.proto_lcacc, IR.ints.nil)
  $decl cs  $call Y.cst ()
  $decl w   $call L.lc_put_tys (cs, $call T.tys.reverse ($call T.tys.val (a.tys), T.tys.nil))
  $decl ret $call concat ($call P.join_strs ($call I.strs.reverse ($call I.strs.val (a.lines),
                I.strs.nil)), $call concat ("T\t", $call concat ($call int_to_str (a.n),
                $call concat (";", $call Y.out_of ($call Y.strs.val (cs.out))))))
}.ret
$decl with_facts $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                        $decl xs L.lcrec_list.node, $decl acc L.lcrec_list.node) $match xs (
  $case {$prop tag "cons"} {
    $decl r   xs.head
    $decl r2  $if r.sub r ($call L.lcrec (r.key, r.text, r.delta, r.ord,
                  $call IR.ints.val (r.blens), $call IR.ints.val (r.alens), r.mid, r.sub, r.reqs,
                  $call facts_of (st, est, top, ($call L.lc_mem (st, r.mid)).file)))
    $decl ret $call with_facts (st, est, top, $call L.lcrec_list.val (xs.tail),
                  $call L.lcrec_list.cons (r2, acc))
  }.ret,
  $case xs ($call L.lcrec_list.reverse (acc, L.lcrec_list.nil))
)
// The second lowering's diagnostics, when the first had none.
$decl rp_errs $func ($decl xs Pa.diags.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call rt_report ("(second lowering)", $call concat (xs.head.file, $call concat (":",
            $call concat ($call int_to_str (xs.head.line), $call concat (": ", xs.head.msg))))))
        ($call rp_errs ($call Pa.diags.val (xs.tail))),
  $case xs 0
)
$decl replayed $mut $alloc 0
$decl rp_cmp $func ($decl a IR.ofiles.node, $decl b IR.ofiles.node) $match a (
  $case {$prop tag "cons"} {
    $decl p   a.head.path
    $decl t2  $call text_of (b, p)
    $decl w   $if ($call own_out (p)) 0
                  ($if ($call eq_str (a.head.text, t2))
                       ($set replayed ($call add ($call ival (replayed), 1)))
                       ($call rt_report (p, $call concat ("emitted differently from line ",
                           $call int_to_str ($call first_diff (a.head.text, t2, 0, 1))))))
    $decl ret $call rp_cmp ($call IR.ofiles.val (a.tail), b)
  }.ret,
  $case a 0
)

// `drop_records` empties a record's thunk that nothing reads, deciding over the whole program.
// A record read only from another output is the case where that makes a module's text depend
// on its importers: without the reader it would be emptied. Each such read is listed.
$decl each_read $func ($decl all IR.fns.node, $decl f IR.proto_fn, $decl rs IR.ints.node, $decl n 0)
    $match rs (
  $case {$prop tag "cons"} {
    $decl c   $call IR.fns.nth (all, rs.head)
    $decl out $call P.not ($call eq_str (c.mod, f.mod))
    $decl w   $if out ($call nl ($call concat ("  record ", $call concat (c.nmod, $call concat (".",
                  $call concat (c.name, $call concat (" (", $call concat (c.mod, $call concat (
                  ") read from ", $call concat (f.mod, $call concat (".", f.name)))))))))))
                  ()
    $decl ret $call each_read (all, f, $call IR.ints.val (rs.tail), $if out ($call add (n, 1)) n)
  }.ret,
  $case rs n
)

$decl outside_reads $func ($decl all IR.fns.node, $decl fs IR.fns.node, $decl cs IR.ints.node,
                           $decl n 0) $match fs (
  $case {$prop tag "cons"} {
    $decl f   fs.head
    $decl rs  $call L.grefs ($call IR.eval (f.body), cs, IR.ints.nil)
    $decl k   $call each_read (all, f, rs, 0)
    $decl ret $call outside_reads (all, $call IR.fns.val (fs.tail), cs, $call add (n, k))
  }.ret,
  $case fs n
)
// Step 3b: every logged read of a table entry written by another load (`L.lc_hit`). An
// entry's writer is the innermost load whose `lc_lens` interval holds its position: the
// largest start, the shortest interval on a tie, else the entry file (-1).
$decl tnames "mods opaqs ctors fdefs wraps fnmemo tmpls specs ldefs recvs recvfns "
$decl word $func ($decl s "", $decl k 0, $decl i 0, $decl from 0)
  $if ($call P.not ($call lt (i, $call len (s)))) "?"
      ($if ($call eq_str ($call slice (s, i, $call add (i, 1)), " "))
           ($if ($call eq_int (k, 0)) ($call slice (s, from, i))
                ($call word (s, $call sub (k, 1), $call add (i, 1), $call add (i, 1))))
           ($call word (s, k, $call add (i, 1), from)))
$decl owner $func ($decl xs L.lcrec_list.node, $decl t 0, $decl p 0, $decl best -1,
                   $decl bb -1, $decl ba 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r   xs.head
    $decl ret $if r.sub ($call owner ($call L.lcrec_list.val (xs.tail), t, p, best, bb, ba)) {
    $decl b   $call IR.ints.nth ($call IR.ints.val (r.blens), t)
    $decl a   $call IR.ints.nth ($call IR.ints.val (r.alens), t)
    $decl in  $call P.and ($call P.not ($call lt (p, b)), $call lt (p, a))
    $decl win $call P.and (in, $call P.or ($call lt (bb, b),
                  $call P.and ($call eq_int (bb, b), $call lt (a, ba))))
    $decl ret2 $if win ($call owner ($call L.lcrec_list.val (xs.tail), t, p, r.ord, b, a))
                   ($call owner ($call L.lcrec_list.val (xs.tail), t, p, best, bb, ba))
    }.ret2
  }.ret,
  $case xs best
)
$decl key_of $func ($decl xs L.lcrec_list.node, $decl o 0) $match xs (
  $case {$prop tag "cons"} $if ($call P.and ($call P.not (xs.head.sub), $call eq_int (xs.head.ord,
                               o))) xs.head.key
                               ($call key_of ($call L.lcrec_list.val (xs.tail), o)),
  $case xs "(entry)"
)
$decl key_of_s $func ($decl xs L.lcrec_list.node, $decl o "") $match xs (
  $case {$prop tag "cons"} $if ($call P.and ($call P.not (xs.head.sub), $call eq_str (
                               $call int_to_str (xs.head.ord), o))) xs.head.key
                               ($call key_of_s ($call L.lcrec_list.val (xs.tail), o)),
  $case xs "(entry)"
)
$decl agg      $func ($decl k "") { $decl key k  $decl n $mut $alloc 0 }
$decl proto_ag $call agg ("")
$decl aggs     $specialize P.list proto_ag
$decl ag_find  $func ($decl xs aggs.node, $decl k "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.key, k)) xs ($call ag_find (xs.tail, k)),
  $case xs xs
)
$decl ag_list $mut $alloc aggs.node
$decl bump $func ($decl k "") {
  $decl hit $call ag_find ($call aggs.val (ag_list), k)
  $decl ret $match hit (
      $case {$prop tag "cons"} $set hit.head.n ($call add ($call ival (hit.head.n), 1)),
      $case hit {
        $decl e    $call agg (k)
        $decl one  $set e.n 1
        $decl add2 $set ag_list ($call aggs.cons (e, $call aggs.val (ag_list)))
        $decl ret2 1
      }.ret2
    )
}.ret
$decl crossed $mut $alloc 0
$decl xranks  $mut $alloc I.strs.node
$decl drop $func ($decl xs IR.ints.node, $decl k 0)
  $if ($call eq_int (k, 0)) xs ($match xs (
      $case {$prop tag "cons"} ($call drop ($call IR.ints.val (xs.tail), $call sub (k, 1))),
      $case xs xs))
$decl walk_log $func ($decl recs L.lcrec_list.node, $decl xs IR.ints.node) $match xs (
  $case {$prop tag "cons"} {
    $decl t   xs.head
    $decl r1  $call IR.ints.val (xs.tail)
    $decl p   $call IR.ints.nth (r1, 0)
    $decl rd  $call IR.ints.nth (r1, 1)
    $decl own $call owner (recs, t, p, -1, -1, 0)
    $decl w   $if ($call eq_int (own, rd)) 0 {
      $decl c    $if ($call eq_int (t, 0)) 0 ($set crossed ($call add ($call ival (crossed), 1)))
      $decl ret2 $call bump ($call concat ($call word (tnames, t, 0, 0), $call concat ("\t",
                     $call concat ($call key_of (recs, own), $call concat (" -> ",
                     $call key_of (recs, rd))))))
    }.ret2
    $decl ret $call walk_log (recs, $call drop (r1, 2))
  }.ret,
  $case xs 0
)
// A rank counter's writer is the load that drew its first rank: the log is walked oldest
// first, and the first load seen for a name is kept (`owners`).
$decl field $func ($decl s "", $decl k 0, $decl i 0, $decl from 0)
  $if ($call P.not ($call lt (i, $call len (s))))
      ($if ($call eq_int (k, 0)) ($call slice (s, from, i)) "?")
      ($if ($call eq_str ($call slice (s, i, $call add (i, 1)), "\t"))
           ($if ($call eq_int (k, 0)) ($call slice (s, from, i))
                ($call field (s, $call sub (k, 1), $call add (i, 1), $call add (i, 1))))
           ($call field (s, k, $call add (i, 1), from)))
$decl own_e  $func ($decl m "", $decl o "") { $decl name m  $decl ord o }
$decl proto_own $call own_e ("", "")
$decl owns   $specialize P.list proto_own
$decl own_of $func ($decl xs owns.node, $decl m "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.name, m)) xs.head.ord
                               ($call own_of (xs.tail, m)),
  $case xs ""
)
$decl walk_ranks $func ($decl recs L.lcrec_list.node, $decl os owns.node, $decl xs I.strs.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl m   $call field (xs.head, 0, 0, 0)
    $decl rd  $call field (xs.head, 2, 0, 0)
    $decl o0  $call own_of (os, m)
    $decl new $call eq_str (o0, "")
    $decl own $if new rd o0
    $decl w   $if ($call eq_str (own, rd)) 0 {
      $decl c    $set crossed ($call add ($call ival (crossed), 1))
      $decl x    $set xranks ($call I.strs.cons ($call concat (m, $call concat ("\t",
                     $call field (xs.head, 1, 0, 0))), $call I.strs.val (xranks)))
      $decl ret2 $call bump ($call concat ("ranks\t", $call concat (m, $call concat (" of ",
                     $call concat ($call key_of_s (recs, own), $call concat (" -> ",
                     $call key_of_s (recs, rd)))))))
    }.ret2
    $decl ret $call walk_ranks (recs, $if new ($call owns.cons ($call own_e (m, rd), os)) os,
                  $call I.strs.val (xs.tail))
  }.ret,
  $case xs 0
)
// Each rank another load drew from a counter (`module\trank`), and how many of the functions
// holding one are placed in a module's own output rather than `mpl_req`: such a function's
// name would depend on which loads ran before it.
$decl xr_out $func ($decl fs IR.fns.node, $decl xs I.strs.node, $decl n 0) $match fs (
  $case {$prop tag "cons"} {
    $decl f   fs.head
    $decl k   $call concat ($call P.sval (f.nmod), $call concat ("\t", $call int_to_str (f.rank)))
    $decl hit $call P.and ($call P.not (f.pub), $call I.mem_str (xs, k))
    $decl out $call P.and (hit, $call P.not ($call eq_str ($call P.sval (f.mod), L.req_file)))
    $decl w   $if out ($call nl ($call concat ("  ranked outside mpl_req: ", $call concat (k,
                  $call concat (" in ", $call P.sval (f.mod)))))) ()
    $decl ret $call xr_out ($call IR.fns.val (fs.tail), xs, $if out ($call add (n, 1)) n)
  }.ret,
  $case fs n
)
$decl print_aggs $func ($decl xs aggs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call nl ($call concat ("  read ", $call concat (xs.head.key, $call concat (": ",
            $call int_to_str ($call ival (xs.head.n)))))))
        ($call print_aggs (xs.tail)),
  $case xs 0
)

$decl roots_of $func ($decl argv $call args (), $decl i 0, $decl acc I.strs.node)
  $if ($call lt (i, $call alen (argv)))
      ($call roots_of (argv, $call add (i, 1), $call I.strs.cons ($call P.sval ($call at (argv, i)),
          acc)))
      ($call I.strs.reverse (acc, I.strs.nil))

$decl main $func () {
  $decl argv  $call args ()
  $decl path  $call P.sval ($call at (argv, 0))
  $decl rs    $call roots_of (argv, 1, I.strs.nil)
  $decl roots $if ($call I.strs.is_nil (rs))
                  ($call I.strs.cons ("stage1", $call I.strs.cons (".", I.strs.nil))) rs
  $decl rf    $call read_file (path)
  $decl src   $match rf ($case {$prop tag "some"} rf.v,
                         $case rf ($call panic ($call concat ("cannot read ", path))))
  $decl p     $call C.parse (src, path, roots)
  $decl ty    $call C.infer (p)
  $decl ne    $call Pa.diags.length (ty.diagnostics, 0)
  $decl ret   $if ($call lt (0, ne)) ($call concat ("check errors: ", $call int_to_str (ne))) {
    $decl st    $call L.lstate ()
    $decl on    $set st.lcheck true
    $decl lon   $set L.lc_on true
    $decl uas   $set st.ualloc ($call I.strs.val (ty.ualloc))
    $decl srs   $set st.srcs ($call Pa.srcs.val (ty.srcs))
    $decl rts   $set st.roots roots
    $decl named $set st.entry ($call Pa.mod_name (p.path, p.base, roots))
    $decl prims $call L.prims_from (I.root_env, L.benv.nil)
    $decl prog  $call L.lower_file (st, $call Pa.nodes.val (p.ast), ty.ty, prims, p.base)
    $decl loff  $set L.lc_on false
    $decl fs    $call IR.fns.val (prog.funcs)
    $decl recs  $call L.lcrec_list.val (st.lcrecs)
    $decl wl    $call walk_log (recs, $call IR.ints.val (L.lc_log))
    $decl rl    $call I.strs.reverse ($call I.strs.val (L.lc_rlog), I.strs.nil)
    $decl wr    $call walk_ranks (recs, owns.nil, rl)
    $decl pa    $call print_aggs ($call aggs.val (ag_list))
    $decl xo    $call xr_out (fs, $call I.strs.val (xranks), 0)
    $decl xr    $call outside_reads (fs, fs, $call L.rec_cands (fs, 0, IR.ints.nil), 0)
    $decl le    $call Pa.diags.length ($call Pa.diags.val (st.errs), 0)
    $decl sl    $set lst st
    $decl n     $call check_recs (st, $call IR.fns.val (prog.funcs),
                    $call L.lcrec_list.reverse ($call L.lcrec_list.val (st.lcrecs),
                        L.lcrec_list.nil), 0)
    $decl rx    $call L.lcx ()
    $decl rrs   $call L.lcrec_list.reverse ($call L.lcrec_list.val (st.lcrecs), L.lcrec_list.nil)
    $decl rt    $call round_trip (st, rx, rrs, $call rt_make (st, rx, rrs, IR.ints.nil), 0)
    // The second lowering, every load read from its record.
    $decl st2   $call L.lstate ()
    $decl ua2   $set st2.ualloc ($call I.strs.val (ty.ualloc))
    $decl sr2   $set st2.srcs ($call Pa.srcs.val (ty.srcs))
    $decl ro2   $set st2.roots roots
    $decl en2   $set st2.entry ($call Pa.mod_name (p.path, p.base, roots))
    $decl est1  $call E.estate ()
    $decl e1f   $call E.emit_program (est1, prog)
    $decl rrs2  $call with_facts (st, est1, $call IR.fns.val (prog.funcs), rrs, L.lcrec_list.nil)
    $decl rx2   $call L.lcx ()
    $decl rp1   $do ($set L.lc_rep true) ($do ($set L.lc_rrecs rrs2) ($set L.lc_x rx2))
    $decl prog2 $call L.lower_file (st2, $call Pa.nodes.val (p.ast), ty.ty, prims, p.base)
    $decl rp0   $set L.lc_rep false
    $decl rms   $call rt_misses ("(second lowering)", $call I.strs.reverse ($call I.strs.val (
                    rx2.miss), I.strs.nil))
    $decl le2   $call Pa.diags.length ($call Pa.diags.val (st2.errs), 0)
    $decl pe2   $if ($call eq_int (le, 0)) ($call rp_errs ($call Pa.diags.val (st2.errs))) 0
    $decl e2    $call C.emit_with (prog2, $call hits_of (e1f, e1f, E.ehits.nil))
    $decl rc    $call rp_cmp (e1f, e2.files)
    $decl lt0   $call nl ($call concat ("after load: members lowered ", $call concat (
                    $call int_to_str ($call ival (later)), $call concat (", identities registered ",
                    $call concat ($call int_to_str ($call ival (later_o)), $call concat (
                    ", record types settled ", $call int_to_str ($call ival (settled))))))))
    $decl ret2  $call concat ("lower errors: ", $call concat ($call int_to_str (le),
                    $call concat (", modules: ", $call concat ($call int_to_str (n), $call concat (
                    " (", $call concat ($call int_to_str ($call ival (nsubs)), $call concat (
                    " made inside a load)",
                    $call concat (", differences: ", $call concat ($call int_to_str ($call ival (bad)),
                    $call concat (", read back differently: ", $call concat (
                    $call int_to_str ($call ival (rt_bad)),
                    $call concat (", lowered again from records with ", $call concat (
                    $call int_to_str (le2), $call concat (" errors, outputs the same: ",
                    $call concat ($call int_to_str ($call ival (replayed)),
                    $call concat (", emptied by drop_records: ", $call concat ($call int_to_str ($call ival (emptied)),
                    $call concat (", records read from another output: ", $call concat (
                    $call int_to_str (xr), $call concat (", reads across loads but mods: ",
                    $call concat ($call int_to_str ($call ival (crossed)), $call concat (
                    ", ranks drawn across loads outside mpl_req: ",
                    $call int_to_str (xo)))))))))))))))))))))))
  }.ret2
  $decl w     $call nl (ret)
  $decl out   ""
}.out
