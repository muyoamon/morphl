// `$derive`'s members (DERIVE.md), compiled, through the library they conform to: `mplc
// std/derive_test.mpl -L . -o …` from the repository root. A failure is reported on stderr and
// aborts; `main` answers how many passed. Here rather than among the fixtures because the
// expansion names `std/core` and `std/fmt`, which a program reaches through a root.

$decl C $import "std/core"
$decl F $import "std/fmt"
$decl HM $import "std/hashmap"
$decl L $import "std/list"
$decl Q $import "std/seq"
$decl T $import "std/test"
$decl concat $primitives.concat

// A value of a type with many values: the function names its block.
$decl mk $func ($decl a 0, $decl b "") {
  $decl w   {
    $decl x    a
    $decl name b
    $derive (eq, lt, show, hash)
  }
  $decl ret w
}.ret
$decl ada $call mk (1, "ada")

// A nested derived block, compared and written by its own members.
$decl pair $func ($decl p ada, $decl q ada) {
  $decl v   {
    $decl first  p
    $decl second q
    $derive (eq, lt, show)
  }
  $decl ret v
}.ret

// Storage, compared and written by what it holds (D4).
$decl cell $func ($decl n 0) {
  $decl c   {
    $decl k $mut $alloc n
    $derive (eq, show)
  }
  $decl ret c
}.ret

// A top-level block, and one with no fields.
$decl point {
  $decl x 3
  $decl y 4
  $derive (eq, show)
}
$decl nothing {
  $derive (eq, lt, show)
}

// A union with members (DERIVE.md's addendum): `$derive` in the override of the `$impl` that
// gives it them, its base followed to the `$union` — `none`, a member named, one written.
$decl circle { $prop tag "circle"  $decl r 0 }
$decl shape  $union (none, circle, { $prop tag "rect"  $decl w 0  $decl h 0 })
$decl sh $func ($decl s shape) {
  $decl u   $impl s ($traitsof {}) {
    $derive (eq, lt, show, hash)
  }
  $decl ret u
}.ret
$decl circ $func ($decl n 0) $call sh ({ $prop tag "circle"  $decl r n })
$decl rect $func ($decl a 0, $decl b 0) $call sh ({ $prop tag "rect"  $decl w a  $decl h b })
$decl shs   $specialize L.list ($call sh (none))
$decl drawn $func ($decl xs ($call shs.empty ()))
  $call Q.fold (xs, "", $func ($decl acc "", $decl x ($call sh (none)))
      $call concat ($if ($call eq ($call len (acc), 0)) acc ($call concat (acc, ", ")),
                    $call F.render (x)))

// Keys of `std/hashmap`'s map by their derived members.
$decl by_name $specialize HM.map (ada, 0)
$decl nothing_sh $call sh (none)
$decl by_shape $specialize HM.map (nothing_sh, "")
$decl or_m1 $func ($decl o $union (none, { $prop tag "some"  $decl v 0 })) $call C.or_else (o, -1)
$decl or_no $func ($decl o $union (none, { $prop tag "some"  $decl v "" })) $call C.or_else (o, "-")

$decl ws    $specialize L.list ada
$decl names $func ($decl xs ($call ws.empty ()))
  $call Q.fold (xs, "", $func ($decl acc "", $decl w ada) $call concat (acc, w.name))

$decl main $func () {
  $decl r   $call T.results ()
  $decl bob $call mk (1, "bob")
  $decl zed $call mk (0, "zed")
  $decl c1  $call T.expect (r, "eq compares every field",
                $call C.and ($call ada.eq ($call mk (1, "ada")),
                    $call C.and ($call C.not ($call ada.eq (bob)),
                                 $call C.not ($call ada.eq ($call mk (2, "ada"))))))
  $decl c2  $call T.expect (r, "C.equal takes the derived eq",
                $call C.and ($call C.equal (bob, $call mk (1, "bob")),
                             $call C.not ($call C.equal (ada, zed))))
  $decl c3  $call T.expect (r, "lt is lexicographic in field order",
                $call C.and ($call ada.lt (bob),
                    $call C.and ($call zed.lt (ada),
                        $call C.and ($call C.not ($call bob.lt (ada)),
                                     $call C.not ($call ada.lt ($call mk (1, "ada")))))))
  $decl c4  $call T.expect (r, "C.less and C.max_ord take the derived lt",
                $call C.and ($call C.less (zed, bob),
                             $call eq (($call C.max_ord (ada, bob)).name, "bob")))
  $decl xs  $call ($call ($call ($call ws.empty ()).push (bob)).push (ada)).push (zed)
  $decl c5  $call T.expect (r, "Q.sort sorts by it",
                $call eq ($call names ($call Q.sort (xs)), "zedadabob"))
  $decl c6  $call T.expect (r, "show writes the fields, a Str quoted",
                $call eq ($call F.render (ada), "{x = 1, name = \"ada\"}"))
  $decl p   $call pair (ada, bob)
  $decl c7  $call T.expect (r, "a nested derived block, by its own members",
                $call C.and ($call p.eq ($call pair ($call mk (1, "ada"), bob)),
                    $call C.and ($call C.not ($call p.eq ($call pair (bob, ada))),
                        $call C.and ($call p.lt ($call pair (bob, ada)),
                            $call eq ($call F.render (p),
                                "{first = {x = 1, name = \"ada\"}, second = {x = 1, name = \"bob\"}}")))))
  $decl k1  $call cell (5)
  $decl k2  $call cell (5)
  $decl c8  $call T.expect (r, "storage by what it holds",
                $call C.and ($call k1.eq (k2), $call eq ($call F.render (k1), "{k = 5}")))
  $decl s   $set k2.k 6
  $decl c9  $call T.expect (r, "...which a $set changes", $call C.not ($call k1.eq (k2)))
  $decl c10 $call T.expect (r, "a top-level block",
                $call C.and ($call point.eq (point), $call eq ($call F.render (point), "{x = 3, y = 4}")))
  $decl c11 $call T.expect (r, "no fields: equal, not less, {}",
                $call C.and ($call nothing.eq (nothing),
                    $call C.and ($call C.not ($call nothing.lt (nothing)),
                                 $call eq ($call F.render (nothing), "{}"))))
  $decl r23 $call rect (2, 3)
  $decl c12 $call T.expect (r, "a union: the same member by its fields, any other unequal",
                $call C.and ($call r23.eq ($call rect (2, 3)),
                    $call C.and ($call C.not ($call r23.eq ($call rect (2, 4))),
                        $call C.and ($call C.not ($call C.equal ($call circ (2), r23)),
                                     $call C.equal ($call sh (none), $call sh (none))))))
  $decl r20 $call rect (2, 0)
  $decl c1o $call circ (1)
  $decl c13 $call T.expect (r, "...ordered by written member, then fields",
                $call C.and ($call C.less ($call sh (none), $call circ (9)),
                    $call C.and ($call C.less ($call circ (9), $call rect (0, 0)),
                        $call C.and ($call C.less ($call rect (1, 9), r20),
                            $call C.and ($call C.not ($call r20.lt (c1o)),
                                         $call C.not ($call c1o.lt ($call circ (1))))))))
  $decl us  $call ($call ($call ($call ($call shs.empty ()).push ($call rect (2, 3))).push (
                $call sh (none))).push ($call circ (1))).push ($call rect (1, 9))
  $decl c14 $call T.expect (r, "...which Q.sort sorts by",
                $call eq ($call drawn ($call Q.sort (us)),
                          "none, circle {r = 1}, rect {w = 1, h = 9}, rect {w = 2, h = 3}"))
  $decl c15 $call T.expect (r, "...and written by its tag and fields, the tag alone with none",
                $call C.and ($call eq ($call F.render ($call sh (none)), "none"),
                             $call eq ($call F.render ($call circ (4)), "circle {r = 4}")))
  $decl c16 $call T.expect (r, "hash: equal values alike, the fields in order",
                $call C.and ($call eq ($call ada.hash (), $call ($call mk (1, "ada")).hash ()),
                    $call C.and ($call C.not ($call eq ($call ada.hash (), $call bob.hash ())),
                                 $call C.not ($call eq ($call ($call mk (1, "")).hash (),
                                                       $call ($call mk (0, "")).hash ())))))
  $decl m   $call by_name.new ($func ($decl k ada) $call k.hash (),
                $func ($decl a ada, $decl b ada) $call a.eq (b))
  $decl p1  $call m.put (ada, 36)
  $decl p2  $call m.put (bob, 7)
  $decl p3  $call m.put ($call mk (1, "ada"), 37)
  $decl c17 $call T.expect (r, "...which keys a hash map",
                $call C.and ($call eq ($call m.length (), 2),
                    $call C.and ($call eq ($call or_m1 ($call m.get ($call mk (1, "ada"))), 37),
                        $call C.and ($call eq ($call or_m1 ($call m.get (bob)), 7),
                                     $call eq ($call or_m1 ($call m.get (zed)), -1)))))
  $decl n   $call by_shape.new ($func ($decl k ($call sh (none))) $call k.hash (),
                $func ($decl a ($call sh (none)), $decl b ($call sh (none))) $call a.eq (b))
  $decl q1  $call n.put ($call sh (none), "none")
  $decl q2  $call n.put ($call circ (0), "circle")
  $decl q3  $call n.put ($call rect (0, 0), "rect")
  $decl c18 $call T.expect (r, "...and a union's, from its member: no two members alike",
                $call C.and ($call eq ($call n.length (), 3),
                    $call C.and ($call eq ($call or_no ($call n.get ($call circ (0))), "circle"),
                        $call C.and ($call eq ($call or_no ($call n.get ($call sh (none))), "none"),
                                     $call eq ($call or_no ($call n.get ($call circ (1))), "-")))))
  $decl ret $call T.finish (r)
}.ret
