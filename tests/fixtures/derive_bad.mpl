// DERIVE.md: a field `$derive` cannot compare is refused at that field, as `equal` would
// refuse it written by hand: a union (an option) and a function. `show` is refused the same
// way, through `value`. Stage 0 refuses `$derive` itself, at the call that reaches it.
$decl mk $func ($decl a 0, $decl f $func ($decl n 0) n) {
  $decl w   {
    $decl x a
    $decl o $if ($call lt (a, 0)) none { $prop tag "some"  $decl v a }
    $decl g f
    $derive eq
  }
  $decl ret w
}.ret
$decl m    $call mk (1)
$decl main $func () $if ($call ($call mk (1)).eq ($call mk (2))) 1 0
