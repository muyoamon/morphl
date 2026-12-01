// DERIVE.md: a derived `eq` would shadow §8's for the whole block, so a block that reads it
// is refused, and told to alias it first. Stage 0 refuses `$derive` itself.
$decl mk $func ($decl a 0) {
  $decl w   {
    $decl x a
    $prop zero $func () $call eq (w.x, 0)
    $derive eq
  }
  $decl ret w
}.ret
$decl m    $call mk (0)
$decl main $func () $if ($call ($call mk (0)).zero ()) 1 0
