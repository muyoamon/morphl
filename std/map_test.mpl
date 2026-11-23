// std/map's tests, as inline checks run by `std/test`: `mplc std/map_test.mpl -L . -o …`
// from the repository root. A failure is reported on stderr and aborts; `main` answers how
// many passed, which `zig build test-std` compares.

$decl C $import "std/core"
$decl L $import "std/list"
$decl M $import "std/map"
$decl Q $import "std/seq"
$decl R $import "std/rand"
$decl S $import "std/str"
$decl T $import "std/test"
$decl V $import "std/vec"

$decl strs $specialize L.list ""
$decl ages $specialize M.map ("", 0)
$decl imap $specialize M.map (0, 0)
$decl ilt  lt
$decl less $func ($decl a 0, $decl b 0) $call ilt (a, b)

// i * 389 mod 1000 mapped to i, for i in 0 .. 999: every key once, in no order.
$decl fill $func ($decl m ($call imap.new (less)), $decl i 0)
  $if ($call lt (i, 1000))
      ($do ($call m.put ($call mod ($call mul (i, 389), 1000), i))
           ($call fill (m, $call add (i, 1))))
      ()
// Whether every key `k` maps to the `i` it was put with.
$decl right $func ($decl m ($call imap.new (less)), $decl i 0)
  $if ($call lt (i, 1000))
      ($if ($call eq ($call m.get_or ($call mod ($call mul (i, 389), 1000), -1), i))
           ($call right (m, $call add (i, 1))) false)
      true
// An allocator that counts the bytes it has handed out and not had back (an `M.any`), so a
// test can see a map's two vecs released with it.
$decl live  $mut $new 0
$decl tally {
  $prop alloc $func ($decl size 0)
    $do ($set live ($call add ($call C.ival (live), size))) ($call $primitives.raw_alloc (size))
  $prop free  $func ($decl addr 0, $decl size 0)
    $do ($set live ($call sub ($call C.ival (live), size)))
        ($do ($call $primitives.raw_free (addr)) ())
}
// A frame map of a thousand entries: two vecs of room for 1024 `Int`s while it lives.
$decl frame_live $func () {
  $decl m   $call imap.new (less, tally)
  $decl f   $call fill (m, 0)
  $decl ret $call C.ival (live)
}.ret
// Keys `i` .. n - 1 in steps of `d` put, mapped to themselves, or taken out.
$decl up_from $func ($decl m ($call imap.new (less)), $decl i 0, $decl n 0, $decl d 0)
  $if ($call lt (i, n)) ($do ($call m.put (i, i)) ($call up_from (m, $call add (i, d), n, d)))
      ()
$decl out_from $func ($decl m ($call imap.new (less)), $decl i 0, $decl n 0, $decl d 0)
  $if ($call lt (i, n)) ($do ($call m.remove (i)) ($call out_from (m, $call add (i, d), n, d)))
      ()
// Whether position `i` on holds `i * d + o`, to the end.
$decl steps $func ($decl m ($call imap.new (less)), $decl i 0, $decl d 0, $decl o 0)
  $if ($call lt (i, $call m.length ()))
      ($if ($call eq ($call m.key_at (i), $call add ($call mul (i, d), o)))
           ($call steps (m, $call add (i, 1), d, o)) false)
      true

// The reference: a vec of 300 values, -1 for a key that is absent.
$decl ivec $specialize V.vec 0
$decl blank $func ($decl v ($call ivec.new (0)), $decl n 0)
  $if ($call lt (0, n)) ($do ($call v.push (-1)) ($call blank (v, $call sub (n, 1)))) ()
// `k` random operations on keys 0 .. 299 — a put, a remove or a get, a third each — on the
// map and on the reference, which must agree on every answer.
$decl agree $func ($decl g $call R.new (0), $decl m ($call imap.new (less)),
                   $decl v ($call ivec.new (0)), $decl k 0)
  $if ($call eq (k, 0)) true {
    $decl op   $call g.below (3)
    $decl key  $call g.below (300)
    $decl x    $call g.below (1000000)
    $decl was  $call v.get (key)
    $decl ok   $if ($call eq (op, 0))
                   ($call eq ($call m.put (key, x),
                             $do ($call v.set (key, x)) ($call eq (was, -1))))
                   ($if ($call eq (op, 1))
                        ($call eq ($call m.remove (key),
                                   $do ($call v.set (key, -1)) ($call C.not ($call eq (was, -1)))))
                        ($call eq ($call m.get_or (key, -1), was)))
    $decl ret2 $if ok ($call agree (g, m, v, $call sub (k, 1))) false
  }.ret2
// Whether the map's entries, by position, are the reference's present keys in order, from key
// `j` and position `i`.
$decl same_as $func ($decl m ($call imap.new (less)), $decl v ($call ivec.new (0)),
                     $decl i 0, $decl j 0)
  $if ($call eq (j, 300)) ($call eq (i, $call m.length ()))
      ($if ($call eq ($call v.get (j), -1)) ($call same_as (m, v, i, $call add (j, 1)))
           ($if ($call C.and ($call eq ($call m.key_at (i), j),
                              $call C.and ($call eq ($call m.value_at (i), $call v.get (j)),
                                           $call eq ($call m.slot (j), i))))
                ($call same_as (m, v, $call add (i, 1), $call add (j, 1))) false))

$decl at_or $func ($decl o $union (none, { $prop tag "some"  $decl v 0 })) $call C.or_else (o, -1)

$decl main $func () {
  $decl r   $call T.results ()
  $decl m   $call ages.new (S.less)
  $decl c1  $call T.expect (r, "new is empty", $call m.is_empty ())
  $decl p1  $call m.put ("grace", 85)
  $decl p2  $call m.put ("ada", 36)
  $decl c2  $call T.expect (r, "put is new", $call m.put ("alan", 41))
  $decl c3  $call T.expect (r, "get", $call eq ($call at_or ($call m.get ("ada")), 36))
  $decl c4  $call T.expect (r, "get of an absent key", $call C.is_none ($call m.get ("bob")))
  $decl c5  $call T.expect (r, "put again replaces",
                $call C.and ($call C.not ($call m.put ("ada", 37)),
                             $call C.and ($call eq ($call m.get_or ("ada", 0), 37),
                                         $call eq ($call m.length (), 3))))
  $decl c6  $call T.expect (r, "has", $call C.and ($call m.has ("alan"), $call C.not ($call m.has ("al"))))
  $decl c7  $call T.expect (r, "keys in order",
                $call eq ($call S.concat_all ($call Q.to_list ($call m.keys (),
                                                               $call strs.empty ())),
                          "adaalangrace"))
  $decl c8  $call T.expect (r, "values in key order",
                $call eq ($call Q.fold ($call m.values (), 0,
                    $func ($decl a 0, $decl v 0) $call add ($call mul (a, 100), v)), 374185))
  $decl c9  $call T.expect (r, "key_at and value_at",
                $call C.and ($call eq ($call m.key_at (2), "grace"),
                             $call eq ($call m.value_at (1), 41)))
  $decl c10 $call T.expect (r, "remove", $call C.and ($call m.remove ("alan"),
                                                      $call eq ($call m.length (), 2)))
  $decl c11 $call T.expect (r, "...of an absent key", $call C.not ($call m.remove ("alan")))
  $decl c12 $call T.expect (r, "min_key and max_key",
                $call C.and ($call eq ($call C.or_else ($call m.min_key (), ""), "ada"),
                             $call eq ($call C.or_else ($call m.max_key (), ""), "grace")))
  $decl n   $call imap.new (less)
  $decl f   $call fill (n, 0)
  $decl c13 $call T.expect (r, "a thousand keys in no order", $call C.and ($call eq ($call n.length (), 1000),
                                                                          $call right (n, 0)))
  $decl c14 $call T.expect (r, "...kept sorted", $call Q.all ($call n.keys (), $func ($decl k 0)
                $call eq ($call n.key_at (k), k)))
  $decl u   n
  $decl w   $call u.put (5000, 1)
  $decl c15 $call T.expect (r, "a name bound to it is the map", $call n.has (5000))
  $decl cl  $call n.clear ()
  $decl c16 $call T.expect (r, "clear",
                $call C.and ($call n.is_empty (), $call C.is_none ($call n.get (5))))
  $decl c17 $call T.expect (r, "a frame map's vecs, released with it",
                $call C.and ($call eq ($call frame_live (), 40960),
                             $call eq ($call C.ival (live), 0)))
  // In order, the worst case for a tree that does not balance: 10,000 keys would be a path.
  $decl a   $call imap.new (less)
  $decl fa  $call up_from (a, 0, 10000, 1)
  $decl c18 $call T.expect (r, "10,000 keys put in order stay balanced",
                $call C.and ($call eq ($call a.length (), 10000),
                             $call C.and ($call steps (a, 0, 1, 0),
                                          $call C.not ($call lt (32, $call a.height ())))))
  $decl oa  $call out_from (a, 0, 10000, 2)
  $decl c19 $call T.expect (r, "...and with every even one taken out",
                $call C.and ($call eq ($call a.length (), 5000),
                             $call C.and ($call steps (a, 0, 2, 1),
                                          $call C.not ($call lt (30, $call a.height ())))))
  $decl ob  $call out_from (a, 1, 10000, 2)
  $decl c20 $call T.expect (r, "...and every odd one, which leaves it empty",
                $call C.and ($call a.is_empty (),
                             $call C.and ($call eq ($call a.height (), 0),
                                          $call C.is_none ($call a.min_key ()))))
  $decl v   $call ivec.new (0)
  $decl bl  $call blank (v, 300)
  $decl b   $call imap.new (less)
  $decl c21 $call T.expect (r, "20,000 random operations agree with a reference",
                $call agree ($call R.new (7), b, v, 20000))
  $decl c22 $call T.expect (r, "...as do its entries by position, and slot",
                $call same_as (b, v, 0, 0))
  $decl ret $call T.finish (r)
}.ret
