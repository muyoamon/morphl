// §4.3's view of a non-root `$alloc` as a result: `$mut $alloc` and `$const $alloc` from a
// local allocator are a call (§8's `alloc_in`) standing in tail position — a thunk's and a
// function's — which lowering left unmarked, and `verify` refused the program. 30 written
// through `mk`'s cell, 5 in `cell`, 400 from `konst`, and 3 allocations counted: 3435.
// Compiled only: stage 0 refuses the raw-memory intrinsics.
$decl raw_alloc $primitives.raw_alloc
$decl hits $mut $new 0
$decl ival $func ($decl x 0) x
$decl arena {
  $prop alloc $func ($decl size 0) {
    $decl h   $set hits ($call add ($call ival (hits), 1))
    $decl ret $call raw_alloc (size)
  }.ret
  $prop free  $func ($decl addr 0, $decl size 0) ()
}
$decl allocator arena
$decl cell  $mut $alloc 5
$decl mk    $func ($decl n 0) $mut $alloc n
$decl konst $func () $const $alloc 400
$decl main $func () {
  $decl c   $call mk (7)
  $decl w   $set c 30
  $decl k   $call konst ()
  $decl ret $call add ($call mul ($call ival (hits), 1000),
                $call add ($call ival (c), $call add ($call ival (cell), $call ival (k))))
}.ret
