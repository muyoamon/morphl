// std/test's failure path: one test passes and one does not, and so do two comparisons and
// two of three `expect_all`s, so the run must report each failure on stderr, with what a
// comparison got and wanted and which items were false, and
// exit with 1 (`zig build test-std` checks both). A runner whose failures went unnoticed
// would make every other test file worthless. Not a `_test.mpl`, which `mplc test` would
// expect to pass.

$decl T $import "std/test"

$decl good { $prop name "good"   $prop run $func () true }
$decl bad  { $prop name "broken" $prop run $func () $call eq (1, 2) }

$decl main $func () {
  $decl r   $call T.suite ()
  $call r.check (good)
  $call r.check (bad)
  $call r.expect ("inline", true)
  $call r.expect_eq ("ints", 1, 2)
  $call r.expect_eq ("strs", "a", "b")
  $call r.expect_all ("several", $array ($call eq (1, 1), $call eq (1, 2), true,
      $call eq (2, 3)))
  $call r.expect_all ("one", $array ($call eq (1, 1), $call eq (1, 2)))
  $call r.expect_all ("all", $array ($call eq (1, 1), true))
  $decl ret $call r.finish ()
}.ret
