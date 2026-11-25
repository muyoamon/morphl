// A typing whose diagnostics are dropped leaves no specialisation in §4.9's memo
// (`memo_back`): the typing after it would hit the entry, type nothing and report
// nothing. Each `oN` has one error in its body, and each is reached first by one such
// typing — six errors, each of which the checker used to lose, compiling the program.

$decl o1 $template T { $decl bad $call add (T, "x")  $prop inner $template U { $prop g 1 } }
$decl o2 $template T { $decl bad $call add (T, "x")  $prop inner $template U { $prop g U } }
$decl o3 $template T { $decl bad $call add (T, "x")  $prop v 1 }
$decl o4 $template T { $decl bad $call add (T, "x")  $prop v 1 }
$decl o5 $template T { $decl bad $call add (T, "x")  $prop v 1 }
$decl o6 $template T { $decl bad $call add (T, "x")  $prop v 1 }

// A `$specialize`'s target in a prop, asked whether its body has a `$decl` (`spec_runtime_body`).
$decl h1 { $prop p $specialize ($specialize o1 1).inner 2 }

// A `$specialize`'s target in a template's prop, asked for its compile-time generics where
// the template is declared (`ctg_target`).
$decl user $template V { $prop p $specialize ($specialize o2 1).inner V }
$decl u2 $specialize user 3

// A bound, asked of an overload's candidate (`bounds_fit`) and again at specialisation.
$decl ta $template ($decl V ($specialize o3 1).v) { $prop p V }
$decl tb $template ($decl V "") { $prop p 2 }
$decl ov $overload (ta, tb)
$decl u3 $specialize ov 3

// A member naming its receiver, typed provisionally before the block's type exists.
$decl b4 {
  $decl n 4
  $prop get $func () { $decl s $specialize o4 1  $decl ret $call add (b4.n, s.v) }.ret
}

// A `$mut` block's member, tried against a read-only receiver first (`recv_one`).
$decl c5 $mut $new {
  $decl n 4
  $prop get $func () { $decl s $specialize o5 1  $decl ret $call add (c5.n, s.v) }.ret
}

// A body that reaches its own specialisation, whose first pass is rolled back.
$decl box $template T {
  $prop mk $func ($decl v T) { $decl s $specialize o6 1  $decl val $call add (v, s.v) }
  $prop again $func ($decl v T) $call ($specialize box T).mk (v)
}

$decl main $func () {
  $decl a   $call add (h1.p.g, u2.p.g)
  $decl b   $call add ($call add (u3.p, $call b4.get ()), $call c5.get ())
  $decl ret $call add ($call add (a, b), ($call ($specialize box 0).again (4)).val)
}.ret
