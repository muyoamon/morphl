// One half of `test-stable`'s second pair; `stable_ffi.c` must equal `stable_fb`'s.
$decl U    $import "stable_ffi"
$decl main $func () $call U.run (3)
