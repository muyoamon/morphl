// std/hashmap: a map by hashing, `$specialize HM.map (<key example>, <value example>)` per
// pair of types — `$decl ages $specialize HM.map ("", 0)` — over `std/vec`, beside
// `std/map`'s ordered one.
//
//   $decl m $call ages.new (HM.str_hash, C.str_eq)
//   $call m.put ("ada", 36)          $call m.get ("ada")      // some 36
//
// A key with a `hash` member — `$derive (eq, hash)` writes one (DERIVE.md) — is hashed by it:
//
//   $call pts.new ($func ($decl k pt) $call k.hash (),
//                  $func ($decl a pt, $decl b pt) $call a.eq (b))
//
// `put`, `get`, `has` and `remove` take O(1) expected, where `std/map`'s tree takes O(log n)
// for each; the price is that the entries are in no order a reader can
// rely on — use `std/map` for one. `khash` may be any function of the key that keys `keq` calls
// equal share:
// every hash is mixed by SplitMix64's finaliser before it picks a slot, so a poor one (the
// identity on `Int`s, `int_hash`) still spreads.
//
// The entries are dense, three vecs side by side — keys, values, and each key's mixed hash —
// so `key_at`/`value_at` read them by position and `keys`/`values` as `std/seq` sequences. An
// index of `Int`s, its size a power of two, holds each entry's position plus one at a slot
// near its hash, 0 for none, found by linear probing and kept at most three-quarters full; it
// doubles as it fills. `remove` moves the last entry into the hole and closes the index's gap
// by shifting back what follows it, so nothing is left to step over. Like a vec it is a
// constructor (§5.3a) holding its vecs as parts of its own: a frame map is released with its
// scope and `$alloc` of the call by `$free`, and `from`, an `M.any`, is what they draw from.

$decl C $import "std/core"
$decl M $import "std/mem"
$decl V $import "std/vec"

// ------------------------------------------------------------------ hashing

// SplitMix64's finaliser (as `std/rand` uses it): every input bit moves every output bit.
$decl lshr $func ($decl x 0, $decl n 0)
  $call band ($call shr (x, n), $call sub_wrap ($call shl (1, $call sub (64, n)), 1))
$decl xshr $func ($decl x 0, $decl n 0) $call bxor (x, $call lshr (x, n))
$decl mix  $func ($decl z 0) {
  $decl z1  $call mul_wrap ($call xshr (z, 30), -4658895280553007687)
  $decl z2  $call mul_wrap ($call xshr (z1, 27), -7723592293110705685)
  $decl ret $call xshr (z2, 31)
}.ret

// FNV-1a over the bytes, 64 bits.
$decl str_hash_at $func ($decl s "", $decl i 0, $decl h 0)
  $if ($call lt (i, $call len (s)))
      ($call str_hash_at (s, $call add (i, 1),
           $call mul_wrap ($call bxor (h, $call byte (s, i)), 1099511628211)))
      h
$decl str_hash $func ($decl s "") $call str_hash_at (s, 0, -3750763034362895579)
// An `Int` as its own hash: the mix does the spreading.
$decl int_hash $func ($decl n 0) n
$decl bool_hash $func ($decl b C.bool) $if b 1 0

// A value's hash, as a derived `hash` takes each field's (DERIVE.md): an `Int`, a `Str` or a
// `Bool` by the functions above, and anything with a `hash` member — derived or written —
// by that, chosen at compile time like `std/core`'s `equal`. Not a `Float`: `eq` calls `0.0`
// and `-0.0` equal and NaN unequal to itself, which no hash of the bits agrees with.
$decl hash_proto  { $prop hash $func () 0 }
$decl member_hash $template ($decl X $traitsof hash_proto) $func ($decl x X) $call x.hash ()
$decl hash        $overload (int_hash, str_hash, bool_hash, member_hash)
// Two hashes into one, in order: `hash_mix (hash_mix (s, a), b)` is not `… (s, b), a)`.
$decl hash_mix $func ($decl h 0, $decl x 0) $call mix ($call add_wrap ($call mul_wrap (h, 31), x))

// --------------------------------------------------------------------- map

// A probe's answer: whether it stopped, at which slot, and the entry there or -1.
$decl probe_r $func ($decl st C.bool, $decl sl 0, $decl a 0)
  { $decl stop st  $decl slot sl  $decl at a }

$decl map $template (K, V0) {
  $prop kvec $specialize V.vec K
  $prop vvec $specialize V.vec V0
  $prop ivec $specialize V.vec 0

  $prop new $func ($decl khash $func ($decl k K) 0,
                   $decl keq $func ($decl a K, $decl b K) C.bool, $decl from M.any) $new {
    $decl ks   $call kvec.new (0, from)
    $decl vs   $call vvec.new (0, from)
    $decl hs   $call ivec.new (0, from)
    // The index: entry + 1 per slot, 0 for an empty one; `mask` is its size less one. It is
    // made by the first `put` (`room`).
    $decl ix   $call ivec.new (0, from)
    $decl mask $mut $new 7
    $decl hf   khash
    $decl same keq

    $prop length   $func () $call new.ks.length ()
    $prop is_empty $func () $call new.ks.is_empty ()
    $prop capacity $func () $call add ($call C.ival (new.mask), 1)

    // `k`'s slot, and its entry or -1: the probe from `h`'s slot ends at `k` or at a hole.
    $prop probe $func ($decl k K, $decl h 0, $decl i 0) {
      $decl e   $call new.ix.get (i)
      $decl hit $if ($call eq (e, 0)) false
                    ($if ($call eq ($call new.hs.get ($call sub (e, 1)), h))
                         ($call new.same ($call new.ks.get ($call sub (e, 1)), k)) false)
      $decl ret $call probe_r ($call C.or ($call eq (e, 0), hit), i,
                               $if hit ($call sub (e, 1)) -1)
    }.ret
    $prop find_go $func ($decl k K, $decl h 0, $decl r $call probe_r (true, 0, -1))
      $if r.stop r
          ($call new.find_go (k, h, $call new.probe (k, h,
               $call band ($call add (r.slot, 1), $call C.ival (new.mask)))))
    $prop find $func ($decl k K, $decl h 0)
      $if ($call new.ix.is_empty ()) ($call probe_r (true, 0, -1))
          ($call new.find_go (k, h,
               $call new.probe (k, h, $call band (h, $call C.ival (new.mask)))))

    $prop has $func ($decl k K)
      $call lt (-1, ($call new.find (k, $call mix ($call new.hf (k)))).at)
    $prop get $func ($decl k K) {
      $decl r   $call new.find (k, $call mix ($call new.hf (k)))
      $decl ret $if ($call lt (-1, r.at)) ($call C.some ($call new.vs.get (r.at))) none
    }.ret
    $prop get_or $func ($decl k K, $decl d V0) {
      $decl r   $call new.find (k, $call mix ($call new.hf (k)))
      $decl ret $if ($call lt (-1, r.at)) ($call new.vs.get (r.at)) d
    }.ret

    // The first empty slot from `i`, for an entry the index does not hold.
    $prop hole $func ($decl i 0)
      $if ($call eq ($call new.ix.get (i), 0)) i
          ($call new.hole ($call band ($call add (i, 1), $call C.ival (new.mask))))
    // Entries `e` and on placed in the index, which is empty.
    $prop place $func ($decl e 0)
      $if ($call lt (e, $call new.ks.length ())) {
        $decl s    $call new.hole ($call band ($call new.hs.get (e), $call C.ival (new.mask)))
        $decl w    $call new.ix.set (s, $call add (e, 1))
        $decl ret2 $call new.place ($call add (e, 1))
      }.ret2 ()
    $prop zeros $func ($decl n 0)
      $if ($call lt (0, n)) ($do ($call new.ix.push (0)) ($call new.zeros ($call sub (n, 1)))) ()
    // The index made at its size, the first time, or rebuilt at twice it once `n` entries
    // would fill more than three-quarters.
    $prop room $func ($decl n 0) {
      $decl cap  $call add ($call C.ival (new.mask), 1)
      $decl full $call lt ($call mul (cap, 3), $call mul (n, 4))
      $decl ret  $if ($call C.or ($call new.ix.is_empty (), full)) {
          $decl size $if full ($call mul (cap, 2)) cap
          $decl c    $call new.ix.clear ()
          $decl z    $call new.zeros (size)
          $decl m    $set new.mask ($call sub (size, 1))
          $decl ret2 $call new.place (0)
        }.ret2 ()
    }.ret

    // `k` mapped to `v`, replacing what it was mapped to; whether `k` is new.
    $prop put $func ($decl k K, $decl v V0) {
      $decl h   $call mix ($call new.hf (k))
      $decl r   $call new.find (k, h)
      $decl ret $if ($call lt (-1, r.at)) ($do ($call new.vs.set (r.at, v)) false) {
          $decl n    $call new.ks.length ()
          $decl g    $call new.room ($call add (n, 1))
          $decl s    $call new.hole ($call band (h, $call C.ival (new.mask)))
          $decl pk   $call new.ks.push (k)
          $decl pv   $call new.vs.push (v)
          $decl ph   $call new.hs.push (h)
          $decl w    $call new.ix.set (s, $call add (n, 1))
          $decl ret2 true
        }.ret2
    }.ret

    // The index's gap at `s` closed: each entry after it whose own slot is not between the
    // gap and where it sits moves back into the gap, which moves to where it was.
    $prop close $func ($decl s 0, $decl i 0) {
      $decl e   $call new.ix.get (i)
      $decl m   $call C.ival (new.mask)
      $decl ret $if ($call eq (e, 0)) ($do ($call new.ix.set (s, 0)) ()) {
          $decl home $call band ($call new.hs.get ($call sub (e, 1)), m)
          $decl back $call C.not ($call lt ($call band ($call sub (i, home), m),
                                            $call band ($call sub (i, s), m)))
          $decl mv   $if back ($call new.ix.set (s, e)) 0
          $decl ret2 $call new.close ($if back i s, $call band ($call add (i, 1), m))
        }.ret2
    }.ret
    // The slot whose entry is `e`, for an entry the index holds.
    $prop slot_of $func ($decl e 0, $decl i 0)
      $if ($call eq ($call new.ix.get (i), $call add (e, 1))) i
          ($call new.slot_of (e, $call band ($call add (i, 1), $call C.ival (new.mask))))
    // `k` and its value taken out; whether there was one.
    $prop remove $func ($decl k K) {
      $decl r   $call new.find (k, $call mix ($call new.hf (k)))
      $decl ret $if ($call lt (r.at, 0)) false {
          $decl c    $call new.close (r.slot, $call band ($call add (r.slot, 1),
                                                         $call C.ival (new.mask)))
          $decl last $call sub ($call new.ks.length (), 1)
          // The last entry moved into the hole, and its slot pointed at it there.
          $decl mv   $if ($call eq (r.at, last)) () {
              $decl ls   $call new.slot_of (last, $call band ($call new.hs.get (last),
                                                             $call C.ival (new.mask)))
              $decl w1   $call new.ks.set (r.at, $call new.ks.get (last))
              $decl w2   $call new.vs.set (r.at, $call new.vs.get (last))
              $decl w3   $call new.hs.set (r.at, $call new.hs.get (last))
              $decl w4   $call new.ix.set (ls, $call add (r.at, 1))
              $decl ret3 ()
            }.ret3
          $decl p1   $call new.ks.pop ()
          $decl p2   $call new.vs.pop ()
          $decl p3   $call new.hs.pop ()
          $decl ret2 true
        }.ret2
    }.ret

    // The entries by position, in no particular order, and as `std/seq` sequences.
    $prop key_at   $func ($decl i 0) $call new.ks.get (i)
    $prop value_at $func ($decl i 0) $call new.vs.get (i)
    $prop keys     $func () $call new.ks.items ()
    $prop values   $func () $call new.vs.items ()
    // Empty, keeping its room.
    $prop clear $func () {
      $decl c1  $call new.ks.clear ()
      $decl c2  $call new.vs.clear ()
      $decl c3  $call new.hs.clear ()
      $decl ret $call new.ix.clear ()
    }.ret
  }
}
