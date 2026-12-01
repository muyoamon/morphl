// §4.10: an `$overload` member of a constructor's block, whose receiver is the storage the
// call built, and one of a module's block, reached from another output. Compiled only:
// stage 0 refuses a constructor's receiver.
$decl M $import "over_recv_util"

$decl counter $func () $new {
  $decl n $mut $new 0
  $prop put $overload (
    $func ($decl k 0) $set counter.n ($call add (counter.n, k)),
    $func ($decl s "") $set counter.n ($call add (counter.n, $call len (s))))
}

$decl main $func () {
  $decl c   $call counter ()
  $decl a   $call c.put ("hello")
  $decl b   $call c.put (40)
  // 21 from the module, 45 in the counter.
  $decl ret $call add ($call mul ($call M.b.scale (3), 100), c.n)
}.ret
