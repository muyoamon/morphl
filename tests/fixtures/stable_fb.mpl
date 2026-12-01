// The other half: an `$extern` and an indirect tail chain of its own, at signatures
// `stable_ffi` never uses — which used to put both into `stable_ffi.c`.
$decl U     $import "stable_ffi"
$decl g     $func ($decl s "", $decl n 0) 0
$decl other $extern "host_other" $func ($decl f g, $decl k 0) 0
$decl c2    $mut $alloc $func ($decl s "", $decl n 0) 0
$decl hop   $func ($decl s "", $decl n 0)
  $if ($call eq_int (n, 0)) 1 ($call c2 (s, $call sub (n, 1)))
$decl w     $set c2 hop
$decl main  $func ()
  $call add ($call U.run (3), $call add ($call hop ("x", 4), $call other (g, 1)))
