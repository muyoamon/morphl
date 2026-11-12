// A constructor's deferral may read a `$prop` of the template around it (§4.15a): a prop is
// compile-time, lifted, never a slot of the constructor's frame. `std/vec`'s `new` frees its
// buffer through its template's `bytes`, and the checker refused that where the instance was
// specialised inside a function — the props were not marked as the file's top-level names
// are — with the error hidden whenever `std/mem`'s hint typed the file a second time.
$decl log  $mut $alloc 0
$decl ival $func ($decl x 0) x
$decl say  $func ($decl d 0) $set log ($call add ($call mul ($call ival (log), 10), d))

$decl box $template T {
  $prop twice $func ($decl n 0) $call add (n, n)
  $prop new   $func ($decl n 0) $new {
    $decl v n
    $defer $call say ($call twice (v))
  }
}

$decl run $func () {
  $decl ib  $specialize box 0
  $decl a   $call ib.new (1)
  $decl b   $call ib.new (3)
  $decl ret $call say (1)
}.ret

$decl main $func () $do ($call run ()) ($call ival (log))
