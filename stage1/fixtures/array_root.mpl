// TEXT.md step 7: the root block binds no `array` — it allocates and is never freed, so it
// is `$primitives`' — and `size_of` and `array_view` take an example.
$decl a $call array (3, 0)
$decl b $call $primitives.size_of ()
$decl c $call $primitives.array_view (0, 1)
