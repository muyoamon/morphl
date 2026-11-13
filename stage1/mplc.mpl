// `mplc <file.mpl>` — a real command-line driver, emitting C on stdout — and
// `mplc <file.mpl> -o <exe> [cc args…]`, which hands the C to §9.1's `link` instead,
// with every argument after the executable passed on to `cc`. Any number of
// `-L <dir>` and `-I <name>=<path>` right after the file are §4.14's resolver
// (`Pa.resolve_from`, BUILD.md's B1): search roots, tried in order after the file's own
// directory, and map entries, which a logical `$import "<name>"` takes before either.
// Among them, `-W <code>=<level>` sets a warning's level, `off`, `warn` or `error`
// (BUILD.md's B6, `C.levelled`); the last for a code wins.
//
// This is what §8's `args`, `at` and `alen` were missing a C backend for. Until
// they were emitted, no driver could be compiled at all: every one of them opens
// by reading `argv`, and `selfc.mpl` only exists because it works around that by
// reading its target out of a file.
$decl C  $import "compiler"
$decl Pa $import "parser"
$decl P  $import "prelude"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file
$decl array      $primitives.array

$decl argv $call args ()

$decl usage "usage: mplc <file.mpl> [-L <dir> | -I <name>=<path> | -W <code>=<level>]... [-o <exe> [cc args...]]"
$decl nargv $call alen (argv)
$decl arg_at $func ($decl i 0) $if ($call lt (i, nargv)) ($call P.sval ($call at (argv, i))) ""

$decl path $if ($call lt (0, nargv)) ($call arg_at (0)) ($call panic (usage))

// `-I <name>=<path>` as the resolver writes a map entry, `<name>\t<path>`.
$decl eq_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 61)) i ($call eq_at (s, $call add (i, 1)))) -1
$decl map_entry $func ($decl a "") {
  $decl k   $call eq_at (a, 0)
  $decl ret $if ($call lt (k, 1)) ($call panic (usage))
                ($call concat ($call slice (a, 0, k), $call concat ("\t",
                    $call slice (a, $call add (k, 1), $call len (a)))))
}.ret
$decl is_lib $func ($decl a "")
  $if ($call eq_str (a, "-L")) true ($if ($call eq_str (a, "-I")) true ($call eq_str (a, "-W")))
// The `-L <dir>` and `-I <name>=<path>` pairs from position `i` on, in order, and where
// they end; `w` true takes the `-W <code>=<level>` ones instead.
$decl lib_roots $func ($decl i 0, $decl acc Pa.pstrs.node, $decl w P.boolean)
  $if ($call is_lib ($call arg_at (i)))
      ($if ($call lt ($call add (i, 1), nargv)) {
         $decl a    $call arg_at (i)
         $decl v    $call arg_at ($call add (i, 1))
         $decl isw  $call eq_str (a, "-W")
         $decl ret2 $call lib_roots ($call add (i, 2),
             $if ($call eq_int ($if isw 1 0, $if w 1 0))
                 ($call Pa.pstrs.cons ($if ($call eq_str (a, "-I")) ($call map_entry (v)) v, acc))
                 acc, w)
       }.ret2
           ($call panic (usage)))
      ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil))
$decl lib_end $func ($decl i 0)
  $if ($call is_lib ($call arg_at (i))) ($call lib_end ($call add (i, 2))) i

$decl roots  $call lib_roots (1, Pa.pstrs.nil, false)
$decl wlevel $call lib_roots (1, Pa.pstrs.nil, true)
$decl o_at  $call lib_end (1)

// `-o <exe>`, or "" to print the C.
$decl out_path $if ($call lt ($call add (o_at, 1), nargv))
    ($if ($call eq_str ($call arg_at (o_at), "-o")) ($call arg_at ($call add (o_at, 1)))
         ($call panic (usage)))
    ($if ($call lt (o_at, nargv)) ($call panic (usage)) "")

$decl rf  $call read_file (path)
$decl src $match rf (
  $case {$prop tag "some"} rf.v,
  $case rf ($call panic ($call concat ("cannot read ", path)))
)

// The first diagnostic, formatted like stage 0's. `Pa.diag` carries the file
// that raised it, which need not be the file `mplc` was pointed at (§10.7: a
// `$template`'s body is checked at the specialization site).
$decl first_msg $func ($decl ds Pa.diags.node, $decl what "", $decl n 0)
  $match ds (
    $case {$prop tag "cons"}
      ($call concat (what, $call concat (": ", $call concat ($call int_to_str (n),
           $call concat (" error(s), first at ",
           $call concat ($if ($call eq_str (ds.head.file, "")) path ds.head.file,
           // `verify` and `link` have no source position to give (the typed tree
           // carries no spans), so a zero one is left out rather than printed.
           $call concat ($if ($call lt (0, ds.head.line))
               ($call concat (":", $call concat ($call int_to_str (ds.head.line),
                $call concat (":", $call int_to_str (ds.head.col))))) "",
           $call concat (": ", ds.head.msg)))))))),
    $case ds ($call concat (what, ": failed"))
  )

// **A compiler that cannot compile must not print C and exit 0.** It used to:
// `mplc` returned only `out.text`, so a program that did not typecheck got 202
// lines of plausible C, an exit status of 0, and nothing on stderr. §8's `panic`
// is the only route to stderr that is emitted (`mpl_panic_str` writes and
// aborts), so that is what a check or verify failure takes.
//
// So is an emit error: it means a construct was emitted wrongly or not at all — a
// coercion with no C form, an intrinsic with no emission — and the C it came with would
// compile into a program that is wrong, which is the same silent failure one step later.
// Emit's *notes* are not fatal: "no top-level `$decl` named `main`" is not an error for
// a library, which is most of what this compiles, so it is a warning on stderr.
// One line per diagnostic, on stderr. The file comes off the diagnostic, as
// `first_msg`'s does, and an emit diagnostic has no position (the typed tree carries
// no spans), so it has none here either.
$decl warn_all $func ($decl ds Pa.diags.node) $match ds (
  $case {$prop tag "cons"}
    $do ($call eprint ($call concat ($if ($call eq_str (ds.head.file, "")) path ds.head.file,
          $call concat ($if ($call lt (0, ds.head.line))
                            ($call concat (":", $call concat ($call int_to_str (ds.head.line),
                             $call concat (":", $call int_to_str (ds.head.col)))))
                            "",
          $call concat (": warning: ", $call concat (ds.head.msg, "\n"))))))
        ($call warn_all ($call Pa.diags.val (ds.tail))),
  $case ds ()
)

// The arguments after `-o <exe>`, which go to `cc`.
$decl xbase  $call add (o_at, 2)
$decl nextra $if ($call lt (xbase, nargv)) ($call sub (nargv, xbase)) 0
$decl extra  $call array (nextra, "")

$decl fill_extra $func ($decl i 0)
  $if ($call lt (i, nextra))
      ($do {
         $decl c   $call at (extra, i)
         $decl w   $set c ($call arg_at ($call add (i, xbase)))
         $decl ret ()
       }.ret ($call fill_extra ($call add (i, 1))))
      ()

$decl filled $call fill_extra (0)

$decl main $func () {
  // A misspelt `-W` is refused before anything is compiled, not ignored.
  $decl lb  $call C.bad_levels (wlevel)
  $decl g0  $if ($call eq_str (lb, "")) "" ($call panic ($call concat ("mplc: ", lb)))
  $decl ckd $call C.check ($call C.parse (src, path, roots))
  $decl cd  $call Pa.diags.val (ckd.diagnostics)
  $decl nc  $call Pa.diags.length (cd, 0)
  $decl g1  $if ($call lt (0, nc)) ($call panic ($call first_msg (cd, "check", nc))) ""
  $decl bad $call C.verify (ckd.program)
  $decl nv  $call Pa.diags.length (bad, 0)
  $decl g2  $if ($call lt (0, nv)) ($call panic ($call first_msg (bad, "verify", nv))) ""
  $decl out $call C.emit (ckd.program)
  // Emit's notes are not fatal, and they used to be invisible here, because §8 gave a
  // program stdout (the C) and `panic` (fatal) and nothing between. BOOTSTRAP §2's
  // `eprint` is the between. Its errors are, after the notes, so a library that also
  // fails says both. Raised newest first, so reversed for the first one. A note `-W` made
  // an error is one of them, after emit's own; one made `off` is not printed.
  $decl lv  $call C.levelled ($call Pa.diags.val (out.notes), wlevel)
  $decl w   $call warn_all (lv.warnings)
  $decl ed  $call Pa.diags.reverse ($call Pa.diags.val (out.diagnostics), lv.errors)
  $decl ne  $call Pa.diags.length (ed, 0)
  $decl g4  $if ($call lt (0, ne)) ($call panic ($call first_msg (ed, "emit", ne))) ""
  $decl ret $if ($call eq_str (out_path, "")) ($call C.sole_text (out)) {
    // A link failure is fatal, like a check failure: there is no executable.
    $decl lk   $call C.link (out, out_path, extra)
    $decl ld   $call Pa.diags.val (lk.diagnostics)
    $decl nl   $call Pa.diags.length (ld, 0)
    $decl g3   $if ($call lt (0, nl)) ($call panic ($call first_msg (ld, "link", nl))) ""
    $decl ret2 ""
  }.ret2
}.ret
