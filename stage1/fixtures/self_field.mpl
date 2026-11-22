// A field initialised from its own name reads itself (§4.1): its type is its own placeholder,
// which is reported as such. As `μX.X` it unrolled to itself and a projection looped for ever.
$decl ctx $func ($decl a 0) { $decl a a }
$decl proto $call ctx (0)
$decl hit $func ($decl w proto) w.a.k
