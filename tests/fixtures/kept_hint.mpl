// `kept_errs.mpl`'s module that leaves §5.3a a hint: `f` passes its parameter to `g`, which
// is typed after `f` closes and lets it escape, so the file importing this is typed again.
$fwd g
$decl f $func ($decl h $func () ()) $call g (h)
$decl g $func ($decl h $func () ()) { $decl c $alloc h  $decl ret 0 }.ret
