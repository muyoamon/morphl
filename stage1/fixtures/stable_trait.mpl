// The shared module of `test-stable`'s third pair: a trait object built here, through a
// table whose entry needs an adapter (the member answers a subtype of the trait's). Its
// output must be the same in `stable_ta` and in `stable_tb`, which builds an object of
// its own. The header's tables, their adapters and the shims those ask for used to be one
// declaration, so an output building any trait object took every table in the program.
$decl maker_proto { $prop make $func ($decl n 0) { $decl a 0 } }

$decl big $alloc { $decl k 2
  $prop make $func ($decl n 0) { $decl a $call add (n, big.k)  $decl b 0  $decl c 0  $decl d 0 }
}

$decl use $func ($decl m $traitsof maker_proto, $decl n 0) {
  $decl r   $call m.make (n)
  $decl ret r.a
}.ret

$decl run $func ($decl n 0) $call use (big, n)
