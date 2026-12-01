// The prelude's scratch arena and `slist` (RECLAIM.md, step 3): cells drawn from the arena
// whoever conses, given back by `release` to a `mark`, marks nested; a list copied to the root
// (`keep`) outlives its mark. Each round builds 3,000 cells under an outer mark and
// 2,000 more under an inner one, releases the inner, builds 1,000 again, keeps the first
// list and releases the outer: a million cells over 200 rounds, in `build.zig`'s 20 MB cap,
// so the run fails if a release gives nothing back. Per round: 3000 + 2000 + 1000 + the kept
// list's 3000 and its head, 3000, = 12000.

$decl P $import "../../src/prelude"
$decl S $specialize P.slist 0
$decl R $specialize P.list 0

// Reversed in scratch first, so the backwards copy goes with the mark.
$decl keep_to $func ($decl xs S.node, $decl acc R.node) $match xs (
  $case {$prop tag "cons"} $call keep_to (xs.tail, $call R.cons (xs.head, acc)),
  $case xs acc
)
$decl keep $func ($decl xs S.node) $call keep_to ($call S.reverse (xs, S.nil), R.nil)

$decl build $func ($decl i 0, $decl n 0, $decl acc S.node)
  $if ($call lt (n, i)) acc ($call build ($call add (i, 1), n, $call S.cons (i, acc)))

$decl round $func ($decl k 0, $decl acc 0)
  $if ($call eq_int (k, 0)) acc {
    $decl outer $call P.scratch.mark ()
    $decl a     $call build (1, 3000, S.nil)
    $decl inner $call P.scratch.mark ()
    $decl b     $call build (1, 2000, S.nil)
    $decl nb    $call S.length (b, 0)
    $decl r1    $call P.scratch.release (inner)
    $decl c     $call build (1, 1000, S.nil)
    $decl nc    $call S.length (c, 0)
    $decl kept  $call keep (a)
    $decl na    $call S.length (a, 0)
    $decl r2    $call P.scratch.release (outer)
    $decl here  $call add ($call add ($call add (na, nb), nc),
                  $call add ($call R.length (kept, 0), $call R.nth (kept, 0)))
    $decl gone  $call R.free (kept)
    $decl ret   $call round ($call sub (k, 1), $call add (acc, here))
  }.ret

$decl main $func () $call round (200, 0)
