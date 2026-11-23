// One half of `test-stable`'s fourth pair; `stable_ctor.c` must equal `stable_cb`'s.
$decl C    $import "stable_ctor"
$decl main $func () $call C.run (5)
