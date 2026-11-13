// Two files that `Pa.mod_name` names alike — `sn_a/util.mpl` and `sn_a_util.mpl` are both
// `sn_a_util` — would share their symbols and every identity minted in them, so lowering
// refuses the second, naming both files.
$decl A $import "./sn_a/util"
$decl B $import "./sn_a_util"
$decl main $func () $call add (A.v, B.v)
