// std/map: an ordered map, `$specialize M.map (<key example>, <value example>)` per pair of
// types — `$decl ages $specialize M.map ("", 0)` — over `std/vec` (STDLIB.md, D9).
//
//   $decl m $call ages.new (S.less)              // `std/str`'s order on `Str`
//   $call m.put ("ada", 36)          $call m.get ("ada")      // some 36
//
// The keys are kept sorted by `less` in one vec and the values beside them in another, by
// construction, as `sorted_vec` keeps its elements: so a lookup is a binary search, O(log
// n), and needs no precondition. Two keys are the same key when neither is less than the
// other. `put` and `remove` move the entries after the position, O(n) — the right trade for
// a map built once and read often; a balanced tree is the version for one that is not.
// Like a vec it is a constructor (§5.3a), holding its two vecs as parts of its own: a frame map
// is released with its scope and `$alloc` of the call by `$free`, and `from`, an `M.any`, is
// the allocator both vecs draw from.

$decl C $import "std/core"
$decl Q $import "std/seq"
$decl M $import "std/mem"
$decl V $import "std/vec"

$decl map $template (K, V0) {
  $prop kvec $specialize V.vec K
  $prop vvec $specialize V.vec V0

  $prop new $func ($decl l $func ($decl a K, $decl b K) C.bool, $decl from M.any) $new {
    $decl ks   $call kvec.new (0, from)
    $decl vs   $call vvec.new (0, from)
    $decl less l
    $prop length   $func () $call new.ks.length ()
    $prop is_empty $func () $call new.ks.is_empty ()
    // Where `k` is, or would go.
    $prop slot     $func ($decl k K) $call Q.lower_bound_by (new.ks, k, new.less)
    // Whether position `i` holds `k`: `slot` already says it is not less than `k`.
    $prop holds    $func ($decl i 0, $decl k K)
      $if ($call lt (i, $call new.ks.length ()))
          ($call C.not ($call new.less (k, $call new.ks.get (i)))) false
    $prop has      $func ($decl k K) $call new.holds ($call new.slot (k), k)
    $prop get      $func ($decl k K) {
      $decl i   $call new.slot (k)
      $decl ret $if ($call new.holds (i, k)) ($call C.some ($call new.vs.get (i))) none
    }.ret
    $prop get_or   $func ($decl k K, $decl d V0) {
      $decl i   $call new.slot (k)
      $decl ret $if ($call new.holds (i, k)) ($call new.vs.get (i)) d
    }.ret
    // `k` mapped to `v`, replacing what it was mapped to; whether `k` is new.
    $prop put      $func ($decl k K, $decl v V0) {
      $decl i   $call new.slot (k)
      $decl ret $if ($call new.holds (i, k)) ($do ($call new.vs.set (i, v)) false)
                    ($do ($call new.ks.insert_at (i, k)) ($do ($call new.vs.insert_at (i, v)) true))
    }.ret
    // `k` and its value taken out; whether there was one.
    $prop remove   $func ($decl k K) {
      $decl i   $call new.slot (k)
      $decl ret $if ($call new.holds (i, k))
                    ($do ($call new.ks.remove_at (i)) ($do ($call new.vs.remove_at (i)) true))
                    false
    }.ret
    // The entries by position, in key order.
    $prop key_at   $func ($decl i 0) $call new.ks.get (i)
    $prop value_at $func ($decl i 0) $call new.vs.get (i)
    $prop min_key  $func ()
      $if ($call new.ks.is_empty ()) none ($call C.some ($call new.ks.get (0)))
    $prop max_key  $func ()
      $if ($call new.ks.is_empty ()) none
          ($call C.some ($call new.ks.get ($call sub ($call new.ks.length (), 1))))
    // The keys and the values as `std/seq` sequences, in key order.
    $prop keys     $func () $call new.ks.items ()
    $prop values   $func () $call new.vs.items ()
    $prop clear    $func () $do ($call new.ks.clear ()) ($call new.vs.clear ())
  }
}
