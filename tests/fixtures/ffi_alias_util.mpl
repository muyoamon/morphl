// `ffi_alias.mpl`'s module: aliases of §8's marker-typed intrinsics, called inside the module
// and, as `U.unbox`, from the entry file.
$decl box_ptr $primitives.box_ptr
$decl unbox   $primitives.unbox

$decl ival $func ($decl x 0) x
$decl bump $func ($decl c 0) {
  $decl r   $call unbox ($call box_ptr ($alloc c), 0)
  $decl w   $set r ($call add ($call ival (r), 5))
  $decl ret $call ival (r)
}.ret
