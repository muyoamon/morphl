// Two `$extern`s declaring one C symbol two ways, in two modules: refused by emit (§4.16, a
// program declares a symbol one way). One declaration per symbol is all an output can be
// given, so before, the first met was kept and the other dropped, and a module's C followed
// which program it was in.
$decl U    $import "extern_twice_util"
$decl labs $extern "long labs(long)" $func ($decl n 0) 0
$decl main $func () $call add ($call U.abs (-3), $call labs (-4))
