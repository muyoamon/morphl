// DERIVE.md's unions: `$derive` follows an `$impl`'s base through this file's syntax to a
// `$union`, so a union from another module, whose members the parser cannot see, is refused at
// the base. Stage 0 refuses `$derive` itself, at the call that reaches it.
$decl U $import "./derive_union_util"
$decl mk $func ($decl s U.shape) {
  $decl u   $impl s ($traitsof {}) {
    $derive eq
  }
  $decl ret u
}.ret
$decl m    $call mk ({ $prop tag "circle"  $decl r 1 })
$decl main $func () 0
