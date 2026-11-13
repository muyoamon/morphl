// §8's `$array (e, …)`: an array written in place, its elements typed at the first item and
// evaluated left to right (BUILD.md's B2). One expression is one element, since `(e)` is `e`.
$decl sum $func ($decl a $call $primitives.array (0, 0), $decl i 0, $decl acc 0)
  $if ($call lt (i, $call alen (a)))
      ($call sum (a, $call add (i, 1), $call add (acc, $call at (a, i)))) acc
$decl lens $func ($decl a $call $primitives.array (0, ""), $decl i 0, $decl acc 0)
  $if ($call lt (i, $call alen (a)))
      ($call lens (a, $call add (i, 1), $call add (acc, $call len ($call at (a, i))))) acc

$decl cnt  $mut $alloc 0
$decl bump $func () $set cnt ($call add (cnt, 1))

$decl xs   $array (1, 2, 3)
$decl one  $array 5
$decl ys   $array ($call bump (), $call bump (), $call bump ())
$decl ss   $array ("a", "bc", "def")
$decl nest $array ($array (1, 2), $array (3, 4, 5))
// A later item is a subtype of the first (§5.1's prefix), and is stored as the first's type.
$decl bs   $array ({ $decl a 1  $decl b 2 }, { $decl a 3  $decl b 4  $decl c 5 })

// The intrinsics it is made of are the root's, whatever the scope calls `at` and `array`.
$decl shadowed $func () {
  $decl at    7
  $decl array 8
  $decl r     $call add ($call alen ($array (at, array)), at)
}.r
// A new array each time it is evaluated, its elements storage as `array`'s are.
$decl written $func () {
  $decl zs $array (1, 2)
  $decl w  $set ($call at (zs, 0)) 9
  $decl r  $call sum (zs, 0, 0)
}.r

$decl dig $func ($decl acc 0, $decl d 0, $decl w 10) $call add ($call mul (acc, w), d)
$decl main $func () {
  $decl a1 $call dig (0, $call sum (xs, 0, 0))
  $decl a2 $call dig (a1, $call alen (one))
  $decl a3 $call dig (a2, $call at (one, 0))
  $decl a4 $call dig (a3, $call add ($call mul (10, $call at (ys, 0)), $call at (ys, 2)), 100)
  $decl a5 $call dig (a4, $call lens (ss, 0, 0))
  $decl a6 $call dig (a5, $call alen ($call at (nest, 1)))
  $decl a7 $call dig (a6, $call at ($call at (nest, 1), 2))
  $decl a8 $call dig (a7, ($call at (bs, 1)).a)
  $decl a9 $call dig (a8, $call shadowed ())
  $decl r  $call dig (a9, $call written (), 100)
}.r
