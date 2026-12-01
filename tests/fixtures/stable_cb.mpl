// The other half: `stable_ctor_util` imported first, so `stable_ctor`'s record of it is the
// program's second.
$decl U    $import "stable_ctor_util"
$decl C    $import "stable_ctor"
$decl main $func () $call add ($call C.run (5), ($call U.mk (1)).v)
