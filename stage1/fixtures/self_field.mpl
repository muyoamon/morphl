// A field initialised from its own name reads itself (§4.1), so its type is its own
// placeholder, `μX.X`, which unrolls to itself; projecting through it looped for ever.
$decl ctx $func ($decl a 0) { $decl a a }
$decl proto $call ctx (0)
$decl hit $func ($decl w proto) w.a.k
