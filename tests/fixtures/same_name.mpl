// Two modules with one basename in different directories are two modules with two names
// (`Pa.mod_name`): `sn_a_util` and `sn_b_util`. Named by basename alone they shared their
// functions' symbols and their output, and `cc` refused the program. A store through one's
// cell is not seen through the other's.
$decl A $import "./sn_a/util"
$decl B $import "./sn_b/util"
$decl s $set A.cell 5
$decl main $func ()
  $call add ($call add ($call A.f (1), $call mul ($call B.f (2), 100)),
             $call add ($call mul (B.cell, 10000), $call mul (A.cell, 100000)))
