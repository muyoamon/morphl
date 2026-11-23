// std/rand's tests: `mplc std/rand_test.mpl -L . -o …` from the repository root, run with no
// arguments. A failure is reported on stderr and aborts; `main` answers how many passed.

$decl C $import "std/core"
$decl R $import "std/rand"
$decl T $import "std/test"

// Whether `k` draws of `below (n)` all land in 0 .. n - 1.
$decl below_ok $func ($decl g $call R.new (0), $decl n 0, $decl k 0)
  $if ($call eq (k, 0)) true {
    $decl x   $call g.below (n)
    $decl ret $if ($call C.and ($call C.not ($call lt (x, 0)), $call lt (x, n)))
                  ($call below_ok (g, n, $call sub (k, 1))) false
  }.ret

// How many of `k` draws of `below (n)` are `face`.
$decl hits $func ($decl g $call R.new (0), $decl n 0, $decl face 0, $decl k 0, $decl acc 0)
  $if ($call eq (k, 0)) acc
      ($call hits (g, n, face, $call sub (k, 1),
           $if ($call eq ($call g.below (n), face)) ($call add (acc, 1)) acc))

// Each face of a fair die, over 60,000 rolls from seed 7, within 10% of 10,000.
$decl fair_from $func ($decl face 0)
  $if ($call eq (face, 6)) true {
    $decl g   $call R.new (7)
    $decl h   $call hits (g, 6, face, 60000, 0)
    $decl ret $if ($call C.and ($call lt (9000, h), $call lt (h, 11000)))
                  ($call fair_from ($call add (face, 1))) false
  }.ret

// How many of `k` draws of `below (n)` fall under `t`.
$decl under $func ($decl g $call R.new (0), $decl n 0, $decl t 0, $decl k 0, $decl acc 0)
  $if ($call eq (k, 0)) acc
      ($call under (g, n, t, $call sub (k, 1),
           $if ($call lt ($call g.below (n), t)) ($call add (acc, 1)) acc))

// Whether `k` draws of `range (lo, hi)` stay in lo .. hi - 1, and both ends are seen.
$decl range_go $func ($decl g $call R.new (0), $decl lo 0, $decl hi 0, $decl k 0,
                      $decl low C.bool, $decl high C.bool)
  $if ($call eq (k, 0)) ($call C.and (low, high)) {
    $decl x   $call g.range (lo, hi)
    $decl ret $if ($call C.and ($call C.not ($call lt (x, lo)), $call lt (x, hi)))
                  ($call range_go (g, lo, hi, $call sub (k, 1),
                       $call C.or (low, $call eq (x, lo)),
                       $call C.or (high, $call eq (x, $call sub (hi, 1)))))
                  false
  }.ret

// The sum of `k` draws of `float ()`, or -1.0 once one falls outside [0, 1).
$decl float_sum $func ($decl g $call R.new (0), $decl k 0, $decl acc 0.0)
  $if ($call eq (k, 0)) acc {
    $decl x   $call g.float ()
    $decl ret $if ($call C.and ($call C.not ($call lt (x, 0.0)), $call lt (x, 1.0)))
                  ($call float_sum (g, $call sub (k, 1), $call add (acc, x))) -1.0
  }.ret

// How many of `k` coins come up `true`.
$decl heads $func ($decl g $call R.new (0), $decl k 0, $decl acc 0)
  $if ($call eq (k, 0)) acc
      ($call heads (g, $call sub (k, 1), $if ($call g.coin ()) ($call add (acc, 1)) acc))

$decl main $func () {
  $decl r   $call T.results ()

  // SplitMix64 from seed 0, as its reference implementation gives it (OS.md).
  $decl g0  $call R.new (0)
  $decl a1  $call g0.next ()
  $decl a2  $call g0.next ()
  $decl a3  $call g0.next ()
  $decl c1  $call T.expect (r, "seed 0's first three numbers are SplitMix64's",
                $call C.and ($call eq (a1, -2152535657050944081),
                             $call C.and ($call eq (a2, 7960286522194355700),
                                          $call eq (a3, 487617019471545679))))
  $decl ga  $call R.new (42)
  $decl gb  $call R.new (42)
  $decl b1  $call ga.next ()
  $decl b2  $call gb.next ()
  $decl b3  $call ga.next ()
  $decl b4  $call gb.next ()
  $decl c2  $call T.expect (r, "one seed gives one sequence",
                $call C.and ($call eq (b1, b2), $call eq (b3, b4)))
  $decl gc  $call R.new (43)
  $decl c3  $call T.expect (r, "another seed another",
                $call C.not ($call eq ($call gc.next (), b1)))
  $decl c4  $call T.expect (r, "two generators keep their own state",
                $call C.not ($call eq (b1, b3)))

  $decl gd  $call R.new (1)
  $decl c5  $call T.expect (r, "below (7) stays in 0 .. 6", $call below_ok (gd, 7, 10000))
  $decl c6  $call T.expect (r, "below (1) is always 0", $call below_ok (gd, 1, 1000))
  // Just over 2^62: nearly half the 63-bit draws fall in the partial span and are drawn again.
  $decl c7  $call T.expect (r, "below of a bound past 2^62 stays below it",
                $call below_ok (gd, 4611686018427387905, 1000))
  $decl c8  $call T.expect (r, "a fair die is fair", $call fair_from (0))
  // 3 · 2^61: a 63-bit draw past 2^63 - 2^61 is drawn again, so a third of the answers are
  // under 2^61. Taking it mod `n` instead would put half of them there.
  $decl lo3 $call under (gd, 6917529027641081856, 2305843009213693952, 30000, 0)
  $decl c15 $call T.expect (r, "below rejects the partial span",
                $call C.and ($call lt (9500, lo3), $call lt (lo3, 10500)))

  $decl ge  $call R.new (2)
  $decl c9  $call T.expect (r, "range (10, 20) stays in 10 .. 19 and reaches both",
                $call range_go (ge, 10, 20, 2000, false, false))
  $decl c10 $call T.expect (r, "range over negatives",
                $call range_go (ge, -5, 0, 2000, false, false))

  $decl gf  $call R.new (3)
  $decl sum $call float_sum (gf, 100000, 0.0)
  $decl c11 $call T.expect (r, "float stays in [0, 1) and averages a half",
                $call C.and ($call lt (49000.0, sum), $call lt (sum, 51000.0)))
  $decl hd  $call heads (gf, 100000, 0)
  $decl c12 $call T.expect (r, "a coin is fair", $call C.and ($call lt (49000, hd), $call lt (hd, 51000)))

  $decl s1  $call R.secure ()
  $decl s2  $call R.secure ()
  $decl c13 $call T.expect (r, "secure differs call to call", $call C.not ($call eq (s1, s2)))
  $decl gs  $call R.new ($call R.seed ())
  $decl c14 $call T.expect (r, "a generator from seed () draws", $call below_ok (gs, 100, 100))
  $decl ret $call T.finish (r)
}.ret
