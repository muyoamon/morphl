// §8's examples are type-only (§5.7): `size_of (T)` and `array_view (…, T)` read `T`'s type
// and evaluate nothing. A props-only body binds its generic to the argument's source, so
// evaluating it re-lowered `$call mk (3)` in each member: its effect ran at every use, and the
// members, emitted with the template's module, called `mk`, a function of this file their
// output has no declaration of — `cc` refused it. std/vec's `size_of (T)` is that shape.
//
// 1016: `mk` runs once, at the `$specialize` (1000); the record is two `Int`s (16); the view
// is empty (0). Evaluating the examples answered 3016, or did not compile.
$decl S $import "./example_util"
$decl n $mut $alloc 0
$decl mk $func ($decl a 0) $do ($set n ($call add (n, 1))) { $decl x a  $decl y a }
$decl bs $specialize S.sized ($call mk (3))
$decl main $func () {
  $decl a   $call bs.size ()
  $decl b   $call bs.empty ()
  $decl c   $call bs.size ()
  $decl ret $call add ($call mul (n, 1000), $call add (c, b))
}.ret
