// §4.9: a shared instance's member whose whole body is its generic is a trait member's
// prototype to inference (`fn_body`), so only lowering, which lowers the member once it is
// called, refuses the read (`gen_value`). Stage 0 binds the argument and runs it.
// lower_dump.mpl gen_value_proto.mpl
$decl five 5
$decl box $template T {
  $prop get $func () T
}
$decl bs $specialize box five
$decl main $func () $call bs.get ()
