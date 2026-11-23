// std/hashmap's tests: `mplc std/hashmap_test.mpl -L . -o …` from the repository root, run
// with no arguments. A failure is reported on stderr and aborts; `main` answers how many passed.

$decl C  $import "std/core"
$decl HM $import "std/hashmap"
$decl M  $import "std/map"
$decl Q  $import "std/seq"
$decl R  $import "std/rand"
$decl T  $import "std/test"
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str

$decl ages $specialize HM.map ("", 0)
$decl ints $specialize HM.map (0, 0)
$decl ref  $specialize M.map (0, 0)

$decl int_eq $func ($decl a 0, $decl b 0) $call eq (a, b)
$decl int_lt $func ($decl a 0, $decl b 0) $call lt (a, b)
// Every key in one place: each operation probes past all the others.
$decl same_hash $func ($decl n 0) 7

$decl some_is $func ($decl o $union (none, $call C.some (0)), $decl v 0)
  $match o ($case {$prop tag "some"} $call eq (o.v, v), $case o false)

// Keys 0 .. n - 1, each mapped to its square.
$decl fill $func ($decl m $call ints.new (HM.int_hash, int_eq), $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      $do ($call m.put (i, $call mul (i, i))) ($call fill (m, $call add (i, 1), n))
      ()
// Whether keys `i` .. n - 1 in steps of `d` are all mapped to their squares (`want`), or all
// absent.
$decl all_are $func ($decl m $call ints.new (HM.int_hash, int_eq), $decl i 0, $decl n 0,
                     $decl d 0, $decl want C.bool)
  $if ($call C.not ($call lt (i, n))) true
      ($if ($if want ($call some_is ($call m.get (i), $call mul (i, i)))
                ($call C.not ($call m.has (i))))
           ($call all_are (m, $call add (i, d), n, d, want)) false)
$decl remove_from $func ($decl m $call ints.new (HM.int_hash, int_eq), $decl i 0, $decl n 0,
                         $decl d 0)
  $if ($call lt (i, n)) $do ($call m.remove (i)) ($call remove_from (m, $call add (i, d), n, d))
      ()

// `k` random operations on keys 0 .. 299 — a put, a remove or a get, a third each — on the
// hash map and on `std/map`'s ordered one, which must agree on every answer and length.
$decl agree $func ($decl g $call R.new (0), $decl h $call ints.new (HM.int_hash, int_eq),
                   $decl o $call ref.new (int_lt), $decl k 0)
  $if ($call eq (k, 0)) ($call eq ($call h.length (), $call o.length ())) {
    $decl op   $call g.below (3)
    $decl key  $call g.below (300)
    $decl v    $call g.next ()
    $decl ok   $if ($call eq (op, 0)) ($call eq ($call h.put (key, v), $call o.put (key, v)))
                   ($if ($call eq (op, 1)) ($call eq ($call h.remove (key), $call o.remove (key)))
                        ($call eq ($call h.get_or (key, -1), $call o.get_or (key, -1))))
    $decl same $call C.and (ok, $call eq ($call h.length (), $call o.length ()))
    $decl ret  $if same ($call agree (g, h, o, $call sub (k, 1))) false
  }.ret

// `n` string keys, `k<i>`.
$decl skey $func ($decl i 0) $call concat ("k", $call int_to_str (i))
$decl sfill $func ($decl m $call ages.new (HM.str_hash, C.str_eq), $decl i 0, $decl n 0)
  $if ($call lt (i, n)) $do ($call m.put ($call skey (i), i)) ($call sfill (m, $call add (i, 1), n))
      ()
$decl sall $func ($decl m $call ages.new (HM.str_hash, C.str_eq), $decl i 0, $decl n 0)
  $if ($call lt (i, n))
      ($if ($call eq ($call m.get_or ($call skey (i), -1), i)) ($call sall (m, $call add (i, 1), n))
           false)
      true

// An allocator counting what it has handed out and not had back (as `std/vec_test` has it).
$decl live  $mut $new 0
$decl tally {
  $prop alloc $func ($decl size 0)
    $do ($set live ($call add ($call C.ival (live), size))) ($call $primitives.raw_alloc (size))
  $prop free  $func ($decl addr 0, $decl size 0)
    $do ($set live ($call sub ($call C.ival (live), size)))
        ($do ($call $primitives.raw_free (addr)) ())
}
// A frame map of 1,000 entries drawing from `tally`, released when the call returns: what it
// had outstanding while it lived.
$decl frame_live $func () {
  $decl m   $call ints.new (HM.int_hash, int_eq, tally)
  $decl f   $call fill (m, 0, 1000)
  $decl ret $call C.ival (live)
}.ret

$decl main $func () {
  $decl r   $call T.results ()

  $decl a   $call ages.new (HM.str_hash, C.str_eq)
  $decl c1  $call T.expect (r, "a new map is empty",
                $call C.and ($call a.is_empty (), $call C.not ($call a.has ("ada"))))
  $decl c2  $call T.expect (r, "put answers whether the key is new",
                $call C.and ($call a.put ("ada", 36), $call C.not ($call a.put ("ada", 37))))
  $decl p2  $call a.put ("bob", 20)
  $decl c3  $call T.expect (r, "get reads the latest value",
                $call C.and ($call some_is ($call a.get ("ada"), 37),
                             $call eq ($call a.get_or ("eve", -1), -1)))
  $decl c4  $call T.expect (r, "remove answers whether it was there",
                $call C.and ($call a.remove ("ada"), $call C.not ($call a.remove ("ada"))))
  $decl c5  $call T.expect (r, "...and leaves the rest",
                $call C.and ($call eq ($call a.length (), 1),
                             $call C.and ($call C.not ($call a.has ("ada")),
                                          $call eq ($call a.get_or ("bob", 0), 20))))
  $decl c6  $call T.expect (r, "key_at and value_at read the entries",
                $call C.and ($call eq ($call a.key_at (0), "bob"),
                             $call eq ($call a.value_at (0), 20)))

  $decl m   $call ints.new (HM.int_hash, int_eq)
  $decl f1  $call fill (m, 0, 10000)
  $decl c7  $call T.expect (r, "10,000 keys, each found",
                $call C.and ($call eq ($call m.length (), 10000),
                             $call all_are (m, 0, 10000, 1, true)))
  $decl c8  $call T.expect (r, "the index grew and stays at most three-quarters full",
                $call C.not ($call lt ($call mul ($call m.capacity (), 3), $call mul (10000, 4))))
  $decl rm  $call remove_from (m, 0, 10000, 2)
  $decl c9  $call T.expect (r, "every even key removed, every odd one kept",
                $call C.and ($call eq ($call m.length (), 5000),
                             $call C.and ($call all_are (m, 0, 10000, 2, false),
                                          $call all_are (m, 1, 10000, 2, true))))
  $decl f2  $call fill (m, 0, 10000)
  $decl c10 $call T.expect (r, "...and put back", $call all_are (m, 0, 10000, 1, true))
  $decl c11 $call T.expect (r, "keys and values are every entry once",
                $call C.and ($call eq ($call Q.fold ($call m.keys (), 0,
                                 $func ($decl s 0, $decl x 0) $call add (s, x)), 49995000),
                             $call eq ($call Q.count ($call m.values (), 0), 10000)))
  $decl cl  $call m.clear ()
  $decl c12 $call T.expect (r, "clear empties it, and it fills again",
                $call C.and ($call C.and ($call m.is_empty (), $call C.not ($call m.has (5))),
                             $do ($call fill (m, 0, 100)) ($call all_are (m, 0, 100, 1, true))))

  $decl g   $call R.new (11)
  $decl h   $call ints.new (HM.int_hash, int_eq)
  $decl o   $call ref.new (int_lt)
  $decl c13 $call T.expect (r, "20,000 random operations agree with std/map",
                $call agree (g, h, o, 20000))

  // Every key in one slot's run: a probe and every gap closed walks all of them.
  $decl w   $call ints.new (same_hash, int_eq)
  $decl f3  $call fill (w, 0, 300)
  $decl r3  $call remove_from (w, 0, 300, 3)
  $decl c14 $call T.expect (r, "one hash for every key still finds each, and removes",
                $call C.and ($call eq ($call w.length (), 200),
                             $call C.and ($call all_are (w, 0, 300, 3, false),
                                 $call C.and ($call all_are (w, 1, 300, 3, true),
                                             $call all_are (w, 2, 300, 3, true)))))

  $decl s   $call ages.new (HM.str_hash, C.str_eq)
  $decl f4  $call sfill (s, 0, 5000)
  $decl c15 $call T.expect (r, "5,000 string keys", $call sall (s, 0, 5000))
  $decl c16 $call T.expect (r, "str_hash is FNV-1a",
                $call C.and ($call eq ($call HM.str_hash (""), -3750763034362895579),
                             $call eq ($call HM.str_hash ("a"), -5808556873153909620)))

  $decl l0  $call C.ival (live)
  $decl fl  $call frame_live ()
  $decl c17 $call T.expect (r, "a frame map's buffers are in use while it lives, and given back",
                $call C.and ($call lt (l0, fl), $call eq ($call C.ival (live), l0)))
  $decl ret $call T.finish (r)
}.ret
