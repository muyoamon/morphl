// The other half: a trait and a table with an adapter of its own, at types `stable_trait`
// never uses — which used to put both into `stable_trait.c`.
$decl U       $import "stable_trait"
$decl q_proto { $prop get $func ($decl s "") { $decl x "" } }
$decl impl    $alloc { $decl z 1
  $prop get $func ($decl s "") { $decl x s  $decl y 0  $decl w 7 }
}
$decl useq    $func ($decl m $traitsof q_proto) ($call m.get ("hi")).x
$decl main    $func () $call add ($call U.run (5), $call len ($call useq (impl)))
