// `box_ptr`, `unbox` and `array_ptr` are known by their marker types (`T.ffi_box`), not their
// names, so an alias of one is the intrinsic: at the top level, an alias of an alias, and a
// module's, inside it and projected off it. Lowering used to know one only as the `prim` node
// `$primitives.unbox` lowers to, and inference a module's not at all.
//
// Answer 185: the cell's 41 and 1, the array's 7, 100 when both of its addresses agree, and
// the module's 30 and 6.
$decl U $import "ffi_alias_util"
$decl box_ptr   $primitives.box_ptr
$decl unbox     $primitives.unbox
$decl array_ptr $primitives.array_ptr
$decl array     $primitives.array
$decl bp box_ptr

$decl ival $func ($decl x 0) x
$decl main $func () {
  $decl c   $alloc 41
  $decl a   $call box_ptr (c)
  $decl r   $call unbox (a, 0)
  $decl w   $set r ($call add ($call ival (r), 1))
  $decl a2  $call bp (c)
  $decl xs  $call array (3, 7)
  $decl x   $call unbox ($call add ($call array_ptr (xs), 8), 0)
  $decl d   $alloc 30
  $decl m   $call U.unbox ($call U.box_ptr (d), 0)
  $decl ret $call add ($call add ($call ival (c), $call ival (x)),
                $call add ($if ($call eq (a, a2)) 100 0,
                          $call add ($call ival (m), $call U.bump (1))))
}.ret
