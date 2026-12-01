// §7.6: the root `allocator` is an allocator value — it conforms to a trait of `alloc (size)`
// and `free (addr, size)`, as `std/mem`'s `M.any` is, and to one with `defer_at` too, whose
// deferral its `free` runs. 42 through raw memory, 5 from the deferral, 1 from a trait of
// `alloc` alone: 4251. Compiled only: stage 0 refuses the raw-memory intrinsics.
$decl r    { $prop alloc $func ($decl n 0) 0  $prop free $func ($decl a 0, $decl n 0) () }
$decl any  $traitsof r
$decl rd   {
  $prop alloc    $func ($decl n 0) 0
  $prop defer_at $func ($decl a 0, $decl f $func () ()) ()
  $prop free     $func ($decl a 0, $decl n 0) ()
}
$decl anyd $traitsof rd
$decl ra   { $prop alloc $func ($decl n 0) 0 }
$decl only $traitsof ra
$decl hits $mut $new 0
$decl ival $func ($decl x 0) x
$decl use $func ($decl a any) {
  $decl p   $call a.alloc (16)
  $decl w   $set ($call $primitives.unbox (p, 0)) 41
  $decl v   $call $primitives.unbox (p, 0)
  $decl x   $call add ($call ival (v), 1)
  $decl f   $call a.free (p, 16)
  $decl ret x
}.ret
$decl used $func ($decl a anyd) {
  $decl p   $call a.alloc (8)
  $decl d   $call a.defer_at (p, $func () $set hits 5)
  $decl f   $call a.free (p, 8)
  $decl ret $call ival (hits)
}.ret
// A trait of one member takes the table that one member needs.
$decl one $func ($decl a only) {
  $decl p   $call a.alloc (4)
  $decl f   $call $primitives.raw_free (p)
  $decl ret $if ($call eq (p, 0)) 0 1
}.ret
$decl main $func () {
  $decl x   $call use (allocator)
  $decl y   $call used (allocator)
  $decl z   $call one (allocator)
  $decl ret $call add ($call mul (x, 100), $call add ($call mul (y, 10), z))
}.ret
