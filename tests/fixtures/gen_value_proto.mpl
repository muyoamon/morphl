// §4.9: a shared instance's member whose whole body is its generic is a trait member's
// prototype, and lowering lowers such a member only once something reaches it — a call, a
// projection read as a value, one off a parameter — and refuses the read (`gen_value`).
// Inference keeps the read under the prop's identity and reports it at the first projection
// that reaches the member outside every shared body (`gp_say`), once. Stage 0 binds the
// argument and runs it.
$decl five 5
$decl box $template T {
  $prop get $func () T
}
$decl bs $specialize box five
$decl f $func ($decl b bs) $call b.get ()
$decl main $func () {
  $decl g   bs.get
  $decl ret $call f (bs)
}.ret
