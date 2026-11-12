// TEXT.md step 7: `$primitives.array` allocates and is never freed, so what a program owns
// is built from raw memory — `size_of (example)` sizes it and `array_view (addr, n, example)`
// is the `[T]` over it, nothing copied. Five squares in raw memory (30), three sevens from
// `array` (21), and the size of a `{Int, Str}` element (24): 2130 * 100 + 24. The view's
// memory is freed after its last read. Compiled only: stage 0 refuses both members.
$decl array  $primitives.array
$decl sz     $primitives.size_of
$decl ralloc $primitives.raw_alloc
$decl rfree  $primitives.raw_free

$decl fill $func ($decl a $call array (0, 0), $decl i 0)
  $if ($call lt (i, $call alen (a)))
      ($do ($set ($call at (a, i)) ($call mul (i, i))) ($call fill (a, $call add (i, 1)))) ()
$decl sum $func ($decl a $call array (0, 0), $decl i 0, $decl acc 0)
  $if ($call lt (i, $call alen (a)))
      ($call sum (a, $call add (i, 1), $call add (acc, $call at (a, i)))) acc

$decl main $func () {
  $decl n    5
  $decl p    $call ralloc ($call mul (n, $call sz (0)))
  $decl v    $call $primitives.array_view (p, n, 0)
  $decl f    $call fill (v, 0)
  $decl b    $call array (3, 7)
  $decl s    $call add ($call sum (v, 0, 0), $call mul ($call sum (b, 0, 0), 100))
  $decl x    $call rfree (p)
  $decl pair $call sz ({ $decl a 0  $decl b "" })
  $decl ret  $call add ($call mul (s, 100), pair)
}.ret
