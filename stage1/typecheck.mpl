// Type-check a file: morphlc --run stage1/typecheck.mpl <file.mpl> [-L <dir>]...
// `-L` as `mplc` takes it: §4.14's search roots, after the file's own directory.
//
// §9's pipeline, stopped after `check`: a driver is a build program that calls
// the compiler library and prints what came back (§9.1).
$decl C  $import "compiler"
$decl Pa $import "parser"
$decl P  $import "prelude"
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file

$decl nl $func ($decl s "") $do ($call print (s)) ($call print ("\n"))

$decl argv $call args ()
$decl path $if ($call lt (0, $call alen (argv))) ($call at (argv, 0))
    ($do ($call nl ("usage: morphlc --run stage1/typecheck.mpl <file.mpl>")) ($call panic ("no input")))

$decl rf  $call read_file (path)
$decl src $match rf (
  $case {$prop tag "some"} rf.v,
  $case rf ($call panic ($call concat ("cannot read ", path)))
)

// The `-L <dir>` pairs after the file, in order (`mplc.mpl`'s `lib_roots`).
$decl nargv $call alen (argv)
$decl arg_at $func ($decl i 0) $if ($call lt (i, nargv)) ($call P.sval ($call at (argv, i))) ""
$decl lib_roots $func ($decl i 0, $decl acc Pa.pstrs.node)
  $if ($if ($call eq_str ($call arg_at (i), "-L")) ($call lt ($call add (i, 1), nargv)) false)
      ($call lib_roots ($call add (i, 2),
           $call Pa.pstrs.cons ($call arg_at ($call add (i, 1)), acc)))
      ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil))
$decl roots $call lib_roots (1, Pa.pstrs.nil)

$decl r $call C.infer ($call C.parse (src, path, roots))

$decl show_errs $func ($decl xs Pa.diags.node, $decl p "") $match xs (
  $case {$prop tag "cons"}
    // The diagnostic names its own file; `p` is only the fallback for one that
    // predates the stamp.
    $do ($call nl ($call concat ($if ($call eq_str (xs.head.file, "")) p xs.head.file,
         $call concat (":", $call concat ($call int_to_str (xs.head.line),
         $call concat (":", $call concat ($call int_to_str (xs.head.col),
         $call concat (": ", xs.head.msg)))))))) ($call show_errs (xs.tail, p)),
  $case xs ()
)
$decl ds $call Pa.diags.val (r.diagnostics)
$decl a  $call show_errs (ds, path)
$decl b  $call nl ($call concat ("errors: ", $call int_to_str ($call Pa.diags.length (ds, 0))))
