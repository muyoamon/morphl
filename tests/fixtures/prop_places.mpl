// §5.3a's provenance, for props typed as one system (§4.10). `infer_block` types the props
// twice, the first time quietly and against placeholders, so a call to a later sibling is ⊥
// there — which `check_one` takes for a value coerced to a trait object over its own slot.
// What that pass noted of places used to survive into the real one, and each prop below,
// written above the constructor it calls, was refused: `go` as a tail call passing its own
// storage, `put` as a `$set` storing a place that ends before the storage. Both pass
// allocated storage.
//
// `put` also takes `$traitsof small_proto`, a name bound to a prop: it lowers to its value,
// which has no storage, so the object refers to fresh frame storage, not an address.
//
// Answer 73: `go`'s 7 and `put`'s 3.
$prop small_proto { $prop b $func () 0 }
$prop via $func ($decl s $traitsof small_proto) $call s.b ()

$prop go $func () $call via ($call mk ())

$prop put $func () {
  $decl s   $mut $new ($traitsof small_proto)
  $decl w   $set s ($call mk3 ())
  $decl ret $call s.b ()
}.ret

$prop mk  $func () $alloc { $prop b $func () 7 }
$prop mk3 $func () $alloc { $prop b $func () 3 }

$decl main $func () $call add ($call mul ($call go (), 10), $call put ())
