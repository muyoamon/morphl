// A specialisation's errors survive its file being typed again for §5.3a's hints:
// `kept_hint` leaves a hint, so this file is typed a second time with its diagnostics
// rolled back — and §4.9's memo still held `bad 0` from the first typing, so the second
// never typed its body and its error was gone: accepted, exit 0. Beside `std/mem`, which
// leaves such a hint, any template's errors could vanish. The second typing now drops the
// specialisations the first one made (`cx.lmemo` keeps what loading modules made).
$decl H $import "kept_hint"
$decl bad $template T { $prop f $func ($decl x T) $call add (x, "s") }
$decl main $func () {
  $decl b   $specialize bad 0
  $decl ret 0
}.ret
