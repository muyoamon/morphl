// One half of `test-stable`'s third pair; `stable_trait.c` must equal `stable_tb`'s.
$decl U    $import "stable_trait"
$decl main $func () $call U.run (5)
