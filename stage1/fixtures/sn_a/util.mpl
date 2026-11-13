// One of two modules with the basename `util`, in directories of their own
// (`same_name.mpl`). Their members share names too, so they share ranks.
$decl v    30
$decl f    $func ($decl x 0) $call add (x, v)
$decl cell $mut $alloc 1
