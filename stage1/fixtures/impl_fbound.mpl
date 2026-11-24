// §4.12: an `$impl`'s trait may name the `$decl` in progress — F-bounded, as `std/core`'s
// `eq_proto` is written — and inference checks the members against it with the `$impl`'s own
// type in the placeholder's place (`infer_impl`'s `self_ph`), which nothing else solves first;
// lowering types the trait with the name bound to that type. It used to be refused: "… but the
// trait wants [v3641] -> …". Over a union and over a block, through a trait written in place
// and one a template makes, and taken by a template bounded by it, specialised at it.
//
// 1111: two shapes equal by `equal`, two that differ unequal, two points the same, and a
// union member compared by `eq` directly.
$decl ieq eq
$decl eq_proto $template T { $prop eq $func ($decl other T) $union (true, false) }
$decl equal $template ($decl T $traitsof ($specialize eq_proto T))
  $func ($decl a T, $decl b T) $call a.eq (b)

$decl shape $union ({ $prop tag "circle"  $decl r 0 }, { $prop tag "rect"  $decl w 0 })
$decl mk $func ($decl s shape) {
  $decl u   $impl s ($traitsof ($specialize eq_proto u)) {
    $prop eq $func ($decl other u) $match u (
      $case {$prop tag "circle"} $match other (
        $case {$prop tag "circle"} $call ieq (u.r, other.r), $case other false),
      $case {$prop tag "rect"} $match other (
        $case {$prop tag "rect"} $call ieq (u.w, other.w), $case other false))
  }
  $decl ret u
}.ret
$decl pt $func ($decl a 0) {
  $decl p   $impl { $decl x a } ($traitsof { $prop same $func ($decl o p) $union (true, false) }) {
    $prop same $func ($decl o p) $call ieq (p.x, o.x)
  }
  $decl ret p
}.ret

$decl eqs $specialize equal ($call mk ({ $prop tag "circle"  $decl r 0 }))

$decl main $func () {
  $decl a   $call mk ({ $prop tag "circle"  $decl r 2 })
  $decl b   $call mk ({ $prop tag "circle"  $decl r 2 })
  $decl c   $call mk ({ $prop tag "rect"  $decl w 2 })
  $decl ret $call add ($if ($call eqs (a, b)) 1 0,
                $call add ($if ($call eqs (a, c)) 0 10,
                    $call add ($if ($call ($call pt (3)).same ($call pt (3))) 100 0,
                              $if ($call c.eq ($call mk ({ $prop tag "rect"  $decl w 2 }))) 1000 0)))
}.ret
