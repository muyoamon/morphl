// §4.10: an `$overload` member that names its receiver is reached through it, never by
// its bare name from a sibling, which has no receiver to give it.
$decl rect {
  $decl w 3
  $prop scale $overload ($func ($decl k 0) $call mul (rect.w, k), $func ($decl s "") $call len (s))
  $prop twice $func () $call scale (2)
}
$decl main $func () $call rect.twice ()
