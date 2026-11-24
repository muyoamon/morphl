// `$derive`'s members (DERIVE.md), compiled, through the library they conform to: `mplc
// std/derive_test.mpl -L . -o …` from the repository root. A failure is reported on stderr and
// aborts; `main` answers how many passed. Here rather than among the fixtures because the
// expansion names `std/core` and `std/fmt`, which a program reaches through a root.

$decl C $import "std/core"
$decl F $import "std/fmt"
$decl L $import "std/list"
$decl Q $import "std/seq"
$decl T $import "std/test"
$decl concat $primitives.concat

// A value of a type with many values: the function names its block.
$decl mk $func ($decl a 0, $decl b "") {
  $decl w   {
    $decl x    a
    $decl name b
    $derive (eq, lt, show)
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
  $decl ret $call T.finish (r)
}.ret
