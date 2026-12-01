// The shared module of `test-stable`'s second pair: a callback crossing into C, and a
// chain of tail calls through a function value (§4.16, §6a). Its output must be the
// same in `stable_fa` and in `stable_fb`, which has an `$extern` and a chain of its own.
// Both used to reach every output: each output took the program's whole set of
// `$extern`s, and §6a's pending block was a union of every signature the program's
// chains used, with a driver switching over them.
$decl cb   $func ($decl n 0) $call add (n, 1)
$decl host $extern "host_apply" $func ($decl f cb, $decl n 0) 0
$decl cell $mut $alloc $func ($decl n 0) 0
$decl down $func ($decl n 0) $if ($call eq_int (n, 0)) 7 ($call cell ($call sub (n, 1)))
$decl w0   $set cell down
$decl run  $func ($decl n 0) $call add ($call down (n), $call host (cb, n))
