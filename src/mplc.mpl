// `mplc <file.mpl>` — a real command-line driver, emitting C on stdout — and
// `mplc <file.mpl> -o <exe> [cc args…]`, which hands the C to §9.1's `link` instead,
// with every argument after the executable passed on to `cc`. Any number of
// `-L <dir>` and `-I <name>=<path>` right after the file are §4.14's resolver
// (`Pa.resolve_from`, BUILD.md's B1): search roots, tried in order after the file's own
// directory, and map entries, which a logical `$import "<name>"` takes before either.
// Among them, `-W <code>=<level>` sets a warning's level, `off`, `warn` or `error`
// (BUILD.md's B6, `C.levelled`); the last for a code wins. `-g` among them, or among the `cc`
// arguments, writes `#line` directives into the C, so a debugger names `.mpl` lines
// (`C.set_lines`, BUILD.md's B9); with `-o`, it is passed on to `cc` too.
//
// `mplc build …` and `mplc test …` are `drive.mpl`'s (BUILD.md's B5): a project described
// by its `build.mpl`.
//
// This is what §8's `args`, `at` and `alen` were missing a C backend for. Until
// they were emitted, no driver could be compiled at all: every one of them opens
// by reading `argv`, and `selfc.mpl` only exists because it works around that by
// reading its target out of a file.
$decl C  $import "compiler"
$decl D  $import "drive"
$decl Pa $import "parser"
$decl P  $import "prelude"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file
$decl array      $primitives.array

$decl argv $call args ()

$decl usage "usage: mplc <file.mpl> [-L <dir> | -I <name>=<path> | -W <code>=<level> | -g]... [-o <exe> [cc args...]]\n       mplc build [target...] [-Dname[=value]...] [-L <dir>]...\n       mplc test [target...] [-L <dir>]..."
$decl nargv $call alen (argv)
$decl arg_at $func ($decl i 0) $if ($call lt (i, nargv)) ($call P.sval ($call at (argv, i))) ""

$decl path $if ($call lt (0, nargv)) ($call arg_at (0)) ($call D.fail (usage))
// A subcommand takes the rest of the arguments, and none of what follows reads them.
$decl subcmd $if ($call eq_str (path, "build")) true ($call eq_str (path, "test"))

// `-I <name>=<path>` as the resolver writes a map entry, `<name>\t<path>`.
$decl eq_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 61)) i ($call eq_at (s, $call add (i, 1)))) -1
$decl map_entry $func ($decl a "") {
  $decl k   $call eq_at (a, 0)
  $decl ret $if ($call lt (k, 1)) ($call D.fail (usage))
                ($call concat ($call slice (a, 0, k), $call concat ("\t",
                    $call slice (a, $call add (k, 1), $call len (a)))))
}.ret
$decl is_lib $func ($decl a "")
  $if ($or $call eq_str (a, "-L") $call eq_str (a, "-I")) true ($call eq_str (a, "-W"))
$decl is_g $func ($decl i 0) $call eq_str ($call arg_at (i), "-g")
// The `-L <dir>` and `-I <name>=<path>` pairs from position `i` on, in order, and where
// they end; `w` true takes the `-W <code>=<level>` ones instead.
$decl lib_roots $func ($decl i 0, $decl acc Pa.pstrs.node, $decl w P.boolean)
  $if ($call is_g (i)) ($call lib_roots ($call add (i, 1), acc, w))
  ($if ($call is_lib ($call arg_at (i)))
      ($if ($call lt ($call add (i, 1), nargv)) {
         $decl a    $call arg_at (i)
         $decl v    $call arg_at ($call add (i, 1))
         $decl isw  $call eq_str (a, "-W")
         $decl ret2 $call lib_roots ($call add (i, 2),
             $if ($call eq_int ($if isw 1 0, $if w 1 0))
                 ($call Pa.pstrs.cons ($if ($call eq_str (a, "-I")) ($call map_entry (v)) v, acc))
                 acc, w)
       }.ret2
           ($call D.fail (usage)))
      ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil)))
$decl lib_end $func ($decl i 0)
  $if ($call is_g (i)) ($call lib_end ($call add (i, 1)))
      ($if ($call is_lib ($call arg_at (i))) ($call lib_end ($call add (i, 2))) i)
// Whether `-g` stands among the positions `i` to `j - 1`, a value of `-L`, `-I` or `-W` aside.
$decl g_in $func ($decl i 0, $decl j 0)
  $if ($call lt (i, j))
      ($if ($call is_g (i)) true
           ($call g_in ($call add (i, $if ($call is_lib ($call arg_at (i))) 2 1), j)))
      false

$decl roots  $call lib_roots (1, Pa.pstrs.nil, false)
$decl wlevel $call lib_roots (1, Pa.pstrs.nil, true)
$decl o_at  $call lib_end (1)

// `-o <exe>`, or "" to print the C.
$decl out_path $if subcmd "" ($if ($call lt ($call add (o_at, 1), nargv))
    ($if ($call eq_str ($call arg_at (o_at), "-o")) ($call arg_at ($call add (o_at, 1)))
         ($call D.fail (usage)))
    ($if ($call lt (o_at, nargv)) ($call D.fail (usage)) ""))

$decl rf  $call read_file ($if subcmd "" path)
$decl src $if subcmd "" ($match rf (
  $case {$prop tag "some"} rf.v,
  $case rf ($call D.fail ($call concat ("cannot read ", path)))
))

// **A compiler that cannot compile must not print C and exit 0.** It used to:
// `mplc` returned only `out.text`, so a program that did not typecheck got 202
// lines of plausible C, an exit status of 0, and nothing on stderr. A check or
// verify failure now writes its first message to stderr and exits 1 (`D.fail`).
//
// So is an emit error: it means a construct was emitted wrongly or not at all — a
// coercion with no C form, an intrinsic with no emission — and the C it came with would
// compile into a program that is wrong, which is the same silent failure one step later.
// Emit's *notes* are not fatal: "no top-level `$decl` named `main`" is not an error for
// a library, which is most of what this compiles, so it is a warning on stderr.
// One line per warning on stderr, and the first error (`D.first_msg`, `D.warn_all`): the
// file comes off the diagnostic, which need not be the one named (§10.7), and an emit
// diagnostic has no position (the typed tree carries no spans), so it has none here either.

// The arguments after `-o <exe>`, which go to `cc`.
$decl xbase  $call add (o_at, 2)
$decl nextra $if ($call lt (xbase, nargv)) ($call sub (nargv, xbase)) 0
// `-g` among the options: `cc` is given it too, after the arguments for it.
$decl g_opt  $if subcmd false ($call g_in (1, o_at))
$decl debug  $if subcmd false ($if g_opt true ($call g_in (xbase, nargv)))
$decl extra  $call array ($if g_opt ($call add (nextra, 1)) nextra, "")

$decl fill_extra $func ($decl i 0)
  $if ($call lt (i, nextra))
      ($do {
         $decl c   $call at (extra, i)
         $decl w   $set c ($call arg_at ($call add (i, xbase)))
         $decl ret ()
       }.ret ($call fill_extra ($call add (i, 1))))
      ()

$decl filled $call fill_extra (0)
$decl g_last $if g_opt {
    $decl c   $call at (extra, nextra)
    $decl w   $set c "-g"
    $decl ret ()
  }.ret ()

// The arguments after the subcommand, as a list.
$decl rest_go $func ($decl i 0, $decl acc Pa.pstrs.node)
  $if ($call lt (i, 1)) acc
      ($call rest_go ($call sub (i, 1), $call Pa.pstrs.cons ($call arg_at (i), acc)))

$decl compile_main $func () {
  // A misspelt `-W` is refused before anything is compiled, not ignored.
  $decl lb  $call C.bad_levels (wlevel)
  $decl g0  $if ($call eq_str (lb, "")) "" ($call D.fail ($call concat ("mplc: ", lb)))
  $decl dg  $call C.set_lines (debug)
  $decl pr  $call C.parse (src, path, roots)
  $decl ckd $call C.check (pr)
  // Read by nothing after `check` (RECLAIM.md step 2), as the modules' syntax `check` freed.
  $decl fa  $call Pa.free_items ($call Pa.nodes.val (pr.ast))
  $decl cd  $call Pa.diags.val (ckd.diagnostics)
  $decl nc  $call Pa.diags.length (cd, 0)
  $decl g1  $if ($call lt (0, nc)) ($call D.fail ($call D.first_msg (cd, "check", nc, path))) ""
  $decl bad $call C.verify (ckd.program)
  $decl nv  $call Pa.diags.length (bad, 0)
  $decl g2  $if ($call lt (0, nv)) ($call D.fail ($call D.first_msg (bad, "verify", nv, path))) ""
  // Lazily for stdout: `print_text` puts each output's declarations in front as it prints it.
  $decl out $if ($call eq_str (out_path, "")) ($call C.emit_lazy (ckd.program))
                ($call C.emit (ckd.program))
  // Emit's notes are not fatal, and they used to be invisible here, because §8 gave a
  // program stdout (the C) and `panic` (fatal) and nothing between. BOOTSTRAP §2's
  // `eprint` is the between. Its errors are, after the notes, so a library that also
  // fails says both. Raised newest first, so reversed for the first one. A note `-W` made
  // an error is one of them, after emit's own; one made `off` is not printed.
  $decl lv  $call C.levelled ($call Pa.diags.val (out.notes), wlevel)
  $decl w   $call D.warn_all (lv.warnings, path)
  $decl ed  $call Pa.diags.reverse ($call Pa.diags.val (out.diagnostics), lv.errors)
  $decl ne  $call Pa.diags.length (ed, 0)
  $decl g4  $if ($call lt (0, ne)) ($call D.fail ($call D.first_msg (ed, "emit", ne, path))) ""
  // Printed here, not answered: `main`'s answer would be the whole C joined into one copy.
  $decl ret $if ($call eq_str (out_path, "")) ($do ($call C.print_text (out)) "") {
    // A link failure is fatal, like a check failure: there is no executable.
    $decl lk   $call C.link (out, out_path, extra)
    $decl ld   $call Pa.diags.val (lk.diagnostics)
    $decl nl   $call Pa.diags.length (ld, 0)
    $decl g3   $if ($call lt (0, nl)) ($call D.fail ($call D.first_msg (ld, "link", nl, path))) ""
    $decl ret2 ""
  }.ret2
}.ret

$decl main $func ()
  $if subcmd ($call D.subcommand ($call rest_go ($call sub (nargv, 1), Pa.pstrs.nil),
                            $call eq_str (path, "test")))
             ($call compile_main ())
