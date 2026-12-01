// The prelude's `list.rev_free` (BOOTSTRAP §0.3, the first feature graduated past the bootstrap
// subset): a list built newest first, put in order while its cells are given back. A million
// cells, in `build.zig`'s 20 MB cap, which the backwards copies kept could not meet — as
// `reverse` keeps them — so the run fails if a cell is not released. Each round builds 10,000
// cells, orders them, reads the first, the last and the count, and frees the ordered list with
// `free`, so a wrong order or a lost cell moves the answer: (1 + 10000 + 10000) * 100.

$decl P $import "../../src/prelude"
$decl L $specialize P.list 0

$decl build $func ($decl i 0, $decl n 0, $decl acc L.node)
  $if ($call lt (n, i)) acc ($call build ($call add (i, 1), n, $call L.cons (i, acc)))

$decl last $func ($decl xs L.node, $decl v 0) $match xs (
  $case {$prop tag "cons"} $call last (xs.tail, xs.head),
  $case xs v
)

$decl round $func ($decl k 0, $decl acc 0)
  $if ($call eq_int (k, 0)) acc {
    $decl xs   $call L.rev_free ($call build (1, 10000, L.nil), L.nil)
    $decl here $call add ($call add ($call L.nth (xs, 0), $call last (xs, 0)),
                          $call L.length (xs, 0))
    $decl gone $call L.free (xs)
    $decl ret  $call round ($call sub (k, 1), $call add (acc, here))
  }.ret

$decl main $func () $call round (100, 0)
