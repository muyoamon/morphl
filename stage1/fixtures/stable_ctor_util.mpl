// `test-stable`'s fourth pair: a module with a constructor member, whose value in a record
// of this module is its shim (§5.3a).
$decl hits $mut $alloc 0
$decl mk $func ($decl n 0) $new {
  $decl v n
  $defer $set hits ($call add (hits, 1))
}
