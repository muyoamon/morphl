// BOOTSTRAP §2's `make_dir` and `$primitives.list_dir`, both stages against one directory
// tree under /tmp (the emitted binary's working directory is not the project's). A listing
// is each name and a NUL after it, a directory's with `/`, sorted; shown with `|` for NUL.
$decl concat   $primitives.concat
$decl list_dir $primitives.list_dir

$decl root "/tmp/mpl_dirs_fixture"
$decl sub  $call concat (root, "/mid")

$decl show $func ($decl s "", $decl i 0, $decl from 0, $decl acc "")
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 0))
           ($call show (s, $call add (i, 1), $call add (i, 1),
               $call concat (acc, $call concat ($call slice (s, from, i), "|"))))
           ($call show (s, $call add (i, 1), from, acc)))
      acc
$decl listed $func ($decl p "") {
  $decl l   $call list_dir (p)
  $decl ret $match l ($case {$prop tag "some"} $call show (l.v, 0, 0, ""), $case l "none")
}.ret
$decl made $func ($decl p "")
  $match ($call make_dir (p)) ($case {$prop tag "ok"} "ok", $case {$prop tag "err"} "err")

// Made twice: one that is already a directory is `ok`.
$decl m1 $call made (root)
$decl m2 $call made (root)
$decl w1 $call write_file ($call concat (root, "/zeta.txt"), "z")
$decl w2 $call write_file ($call concat (root, "/alpha.txt"), "a")
$decl m3 $call made (sub)
$decl w3 $call write_file ($call concat (sub, "/x"), "x")

$decl main $func () {
  $decl a   $call concat (m1, $call concat (" ", m2))
  $decl b   $call concat (a, $call concat (" ", $call listed (root)))
  $decl c   $call concat (b, $call concat (" ", $call listed (sub)))
  // A file, a path that names nothing, and the empty path are no directory.
  $decl d   $call concat (c, $call concat (" ", $call listed ($call concat (root, "/alpha.txt"))))
  $decl e   $call concat (d, $call concat (" ", $call listed ("/tmp/mpl_dirs_fixture_none")))
  $decl f   $call concat (e, $call concat (" ", $call listed ("")))
  // Something not a directory is there already; the parent is missing; the empty path.
  $decl g   $call concat (f, $call concat (" ", $call made ($call concat (root, "/alpha.txt"))))
  $decl h   $call concat (g, $call concat (" ", $call made ("/tmp/mpl_dirs_fixture_none/y")))
  $decl ret $call concat (h, $call concat (" ", $call made ("")))
}.ret
