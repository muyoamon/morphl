// A typing whose errors are dropped puts back what it noted of places for §5.3a's walk
// (`notes_put`): typed against a placeholder, a read it cannot type is ⊥, which reads as
// a value coerced to a trait object over its own slot, and the typing after it only adds.
// Both of these were refused.
//
// 7 + 7 = 14.

$decl shape_proto { $prop area $func () 0 }
$decl sq $alloc { $prop area $func () 7 }

// A member naming its receiver is typed first with the receiver untyped, so `b.cell` is ⊥:
// a `$set` of trait storage from it was noted as one storing a frame place.
$decl b {
  $decl cell sq
  $prop put $func ($decl t $mut $new $traitsof shape_proto) $set t b.cell
}

// A body reaching its own specialisation is typed first against a placeholder, so the
// argument is ⊥ there: a tail call passing it was taken for one passing its own place.
$decl use $func ($decl s $traitsof shape_proto) $call s.area ()
$decl box $template T {
  $prop mk    $func () $alloc { $prop area $func () 7 }
  $prop again $func ($decl v T) $call use ($call ($specialize box T).mk ())
}

$decl main $func () {
  $decl t   $mut $new $traitsof shape_proto
  $decl w   $call b.put (t)
  $decl ret $call add ($call t.area (), $call ($specialize box 0).again (1))
}.ret
