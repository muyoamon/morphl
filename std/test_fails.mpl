// std/test's failure path: one test passes and one does not, and so do two comparisons, so
// the run must report each failure on stderr, with what a comparison got and wanted, and
// exit with 1 (`zig build test-std` checks both). A runner whose failures went unnoticed
// would make every other test file worthless. Not a `_test.mpl`, which `mplc test` would
// expect to pass.

$decl T $import "std/test"

$decl good { $prop name "good"   $prop run $func () true }
$decl bad  { $prop name "broken" $prop run $func () $call eq (1, 2) }

$decl main $func () {
  $decl r   $call T.suite ()
  $decl a   $call r.check (good)
  $decl b   $call r.check (bad)
  $decl c   $call r.expect ("inline", true)
  $decl d   $call r.expect_int ("ints", 1, 2)
  $decl e   $call r.expect_str ("strs", "a", "b")
  $decl ret $call r.finish ()
}.ret
