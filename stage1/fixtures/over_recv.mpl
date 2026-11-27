// §4.10: an `$overload` member whose candidates name the receiver. The call resolves the
// overload and passes the receiver to the candidate it chose, as for a lone member.

// A read-only receiver, through a value's two candidates.
$decl rect {
  $decl w 3
  $prop scale $overload (
    $func ($decl k 0) $call mul (rect.w, k),
    $func ($decl s "") $call add (rect.w, $call len (s)))
}

// A mutable one, written by each candidate.
$decl acc $mut $new {
  $decl n $mut $new 0
  $prop bump $overload (
    $func ($decl k 0) $set acc.n ($call add (acc.n, k)),
    $func ($decl s "") $set acc.n ($call add (acc.n, $call len (s))))
}

// Through a parameter, whose type carries the prop.
$decl use $func ($decl r rect) $call add ($call r.scale (10), $call r.scale ("xy"))

// A target with an effect is evaluated once.
$decl hits $mut $new 0
$decl mk $func () $do ($set hits ($call add (hits, 1))) rect

$decl main $func () {
  $decl a   $call acc.bump (5)
  $decl b   $call acc.bump ("abcd")
  $decl c   $call use (rect)
  $decl d   $call ($call mk ()).scale (2)
  $decl e   $call add ($call rect.scale (5), $call rect.scale ("abc"))
  // 9 in acc, 35 through the parameter, 6 off the call, 21 directly, one hit.
  $decl ret $call add ($call mul (acc.n, 10000000), $call add ($call mul (c, 100000),
                $call add ($call mul (d, 1000), $call add ($call mul (e, 10), hits))))
}.ret
