// `rel_import.mpl`'s module, one directory down.
$decl B  $import "./rel_b"
$decl U  $import "../rel_up"
$decl U2 $import "rel_up"
$decl w  $set U.cell 5
$decl v  $call add ($call add (B.v, U.v), $call add (U2.cell, 0))
