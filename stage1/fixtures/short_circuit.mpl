// `$and` and `$or` (§2.2) evaluate their second operand only when the first does not decide:
// the parser writes them as `$if`s. Each `hit` adds its digit to `c`, so the answer's digits
// say which second operands ran, and a `panic` stands where none may run at all.
$decl c $mut $new 0
$decl boolean $union (true, false)
$decl hit $func ($decl d 0, $decl v boolean) $do ($set c ($call add ($call mul (c, 10), d))) v
$decl main $func () {
  $decl a   $and false ($call panic ("$and ran its second operand"))
  $decl b   $or true ($call panic ("$or ran its second operand"))
  $decl x   $and true ($call hit (1, true))
  $decl y   $or false ($call hit (2, false))
  $decl z   $and ($call hit (3, true)) $or ($call hit (4, false)) ($call hit (5, true))
  $decl ok  $if a 0 ($if b ($if x ($if y 0 ($if z 1 0)) 0) 0)
  $decl ret $call add ($call mul (c, 10), ok)
}.ret
