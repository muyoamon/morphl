// §8: `args ()` is one array for the whole program, so its elements are read-only — a
// `const [Str]`, which `at` reads through as `&const Str`. Writing one is refused, and so is
// passing it where a `[Str]`, whose elements may be written, is wanted; `$const` makes the
// parameter one that takes both.
$decl write_first $func () $set ($call at ($call args (), 0)) "changed"
$decl count $func ($decl a $call $primitives.array (0, "")) $call alen (a)
$decl n $call count ($call args ())
$decl reads $func ($decl a $const ($call $primitives.array (0, ""))) $call alen (a)
$decl m $call reads ($call args ())
