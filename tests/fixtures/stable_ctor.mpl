// The module `test-stable`'s fourth pair compares: its `$import` builds a record of
// `stable_ctor_util`, whose constructor member must be its shim there whether this is the
// first record of that module a program builds (`stable_ca`) or a later one (`stable_cb`).
// Lowering builds a later one from the first's memo (`rec_slots`), which held the
// constructor's own function instead, so this file's C followed the order of the program's
// `$import`s.
$decl U $import "stable_ctor_util"
$decl run $func ($decl n 0) {
  $decl r   $call U.mk (n)
  $decl ret r.v
}.ret
