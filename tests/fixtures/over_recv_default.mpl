// §4.10: no candidate of an `$overload` member may name the receiver in a default.
$decl sq {
  $decl w 3
  $prop by $overload ($func ($decl k sq.w) $call mul (sq.w, k), $func ($decl s "") $call len (s))
}
$decl main $func () $call sq.by (2)
