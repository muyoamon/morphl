// A constructed block's deferral belongs to its place, not its value (SPEC §5.3a, §7.6): a
// copy read out of the storage — through an identity function, a value parameter, a record
// field — is a view that copies the fields and no deferral. So a counted handle is sound as
// a library: the constructor counts once, the `$defer` releases once, a copy counts nothing.
// "in:111" is the count read through the handle, a copy and a field; "d0" the one deferral,
// at the end of the handle's scope; "end:0" the count after it.
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl log  $mut $alloc ""
$decl sval $func ($decl x "") x
$decl ival $func ($decl x 0) x
$decl say  $func ($decl s "") $set log ($call concat ($call sval (log), s))
$decl boxc $func ($decl k 0) { $decl n $mut $alloc k }
$decl proto_box $call boxc (0)
// The handle: one count per handle, given back by its deferral.
$decl handle $func ($decl b proto_box) $new {
  $decl box b
  $decl inc $set b.n ($call add ($call ival (b.n), 1))
  $defer $do ($set box.n ($call sub ($call ival (box.n), 1)))
             ($call say ($call concat ("d", $call int_to_str ($call ival (box.n)))))
}
$decl hcopy $func ($decl h $call handle (proto_box)) h
$decl peek  $func ($decl h $call handle (proto_box)) $call ival (h.box.n)
$decl wrap  $func ($decl h $call handle (proto_box)) { $decl inner h }

$decl run $func () {
  $decl b   $call boxc (0)
  $decl a   {
    $decl h    $call handle (b)
    $decl c1   $call hcopy (h)
    $decl r    $call wrap (h)
    $decl p    $call add ($call mul ($call peek (h), 100),
                   $call add ($call mul ($call peek (c1), 10), $call peek (r.inner)))
    $decl ret2 $call say ($call concat (" in:", $call int_to_str (p)))
  }.ret2
  $decl end $call concat (" end:", $call int_to_str ($call ival (b.n)))
  $decl ret $call concat ($call sval (log), end)
}.ret
$decl main $func () $call run ()
