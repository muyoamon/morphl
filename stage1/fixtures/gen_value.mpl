// §4.9: a template whose instances share one value — a body of props, or a `$func` — has its
// generic's type in the memo key and not the site's argument, so a member cannot read it as
// a value: lowered there it was the argument again at every use, its effects repeated and
// `verify` refused the call it put in tail position. Read as a type it is fine (`ok`'s
// default). Stage 0 binds the argument once per `$specialize` and runs it. Inference refuses
// `fn`'s read where it is typed (`gen_read`), and `get`'s, a trait member's prototype, where
// `main` reaches it (`gp_say`, `gen_value_proto.mpl`).
$decl five 5
$decl box $template T {
  $prop ok  $func ($decl x T) x
  $prop get $func () T
}
$decl bs $specialize box five
$decl fn $template T $func () $call add (T, 1)
$decl fs $specialize fn five
$decl main $func () $call add ($call bs.get (), $call add ($call bs.ok (2), $call fs ()))
