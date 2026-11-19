// `lcheck <file.mpl> [root…]` — INCREMENTAL.md step 3's checking build. Lowers the program
// as `check` does with `lstate.lcheck` set, so `load_items` writes each module's record down
// when the module is loaded (`L.lc_leave`); then renders every record again from the finished
// program and compares the two, line by line and type by type. A difference is a fact read of
// a module from outside it that changed after the module's own lowering. It also prints what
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

$decl cmp_lines $func ($decl key "", $decl a I.strs.node, $decl b I.strs.node) $match a (
  $case {$prop tag "cons"} $match b (
    $case {$prop tag "cons"}
      $do ($if ($call eq_str (a.head, b.head)) 0
              ($call report (key, $call concat ("loaded  ", $call concat (a.head,
                  $call concat ("\n         finished ", b.head))))))
          ($call cmp_lines (key, $call I.strs.val (a.tail), $call I.strs.val (b.tail))),
    $case b ($call report (key, $call concat ("only when loaded: ", a.head)))
  ),
  $case a $match b (
    $case {$prop tag "cons"} ($call report (key, $call concat ("only when finished: ", b.head))),
    $case b 0
  )
)
$decl cmp_tys $func ($decl key "", $decl a T.tys.node, $decl b T.tys.node, $decl k 0) $match a (
  $case {$prop tag "cons"} $match b (
    $case {$prop tag "cons"}
      $do ($if ($call T.same (a.head, b.head)) 0
           ($if ($call T.same (b.head, $call T.t_block (T.fields.nil, T.props.nil)))
                ($set emptied ($call add ($call ival (emptied), 1)))
              ($call report (key, $call concat ("type ", $call concat ($call int_to_str (k),
                  $call concat (": ", $call concat ($call T.show (a.head),
                  $call concat (" became ", $call T.show (b.head))))))))))
          ($call cmp_tys (key, $call T.tys.val (a.tail), $call T.tys.val (b.tail),
              $call add (k, 1))),
    $case b ($call report (key, "fewer types when finished"))
  ),
  $case a $match b ($case {$prop tag "cons"} ($call report (key, "more types when finished")),
                    $case b 0)
)

$decl check_recs $func ($decl st L.proto_lst, $decl top IR.fns.node, $decl xs L.lcrec_list.node,
                        $decl n 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r    xs.head
    $decl hit  $call L.find_mod_path (st.mods, r.key)
    $decl now  $match hit ($case {$prop tag "cons"} ($call L.lc_render (st, hit.head.id, top, true)),
                           $case hit "")
    $decl a    $call decode (r.text, 0, 0, I.strs.nil)
    $decl b    $call decode (now, 0, 0, I.strs.nil)
    $decl p    $call nl ($call concat (r.key, $call concat ("  ", $call concat ($call int_to_str (
                   $call I.strs.length (a.lines, 0)), $call concat (" lines, ", $call concat (
                   $call int_to_str ($call T.tys.length (a.tys, 0)), $call concat (" types; adds ",
                   r.delta)))))))
    $decl c1   $call cmp_lines (r.key, a.lines, b.lines)
    $decl c2   $call cmp_tys (r.key, a.tys, b.tys, 0)
    $decl ret  $call check_recs (st, top, $call L.lcrec_list.val (xs.tail), $call add (n, 1))
  }.ret,
  $case xs n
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
    $decl uas   $set st.ualloc ($call I.strs.val (ty.ualloc))
    $decl srs   $set st.srcs ($call Pa.srcs.val (ty.srcs))
    $decl rts   $set st.roots roots
    $decl named $set st.entry ($call Pa.mod_name (p.path, p.base, roots))
    $decl prims $call L.prims_from (I.root_env, L.benv.nil)
    $decl prog  $call L.lower_file (st, $call Pa.nodes.val (p.ast), ty.ty, prims, p.base)
    $decl fs    $call IR.fns.val (prog.funcs)
    $decl xr    $call outside_reads (fs, fs, $call L.rec_cands (fs, 0, IR.ints.nil), 0)
    $decl le    $call Pa.diags.length ($call Pa.diags.val (st.errs), 0)
    $decl n     $call check_recs (st, $call IR.fns.val (prog.funcs),
                    $call L.lcrec_list.reverse ($call L.lcrec_list.val (st.lcrecs),
                        L.lcrec_list.nil), 0)
    $decl ret2  $call concat ("lower errors: ", $call concat ($call int_to_str (le),
                    $call concat (", modules: ", $call concat ($call int_to_str (n),
                    $call concat (", differences: ", $call concat ($call int_to_str ($call ival (bad)),
                    $call concat (", emptied by drop_records: ", $call concat ($call int_to_str ($call ival (emptied)),
                    $call concat (", records read from another output: ", $call int_to_str (xr))))))))))
  }.ret2
  $decl w     $call nl (ret)
  $decl out   ""
}.out
