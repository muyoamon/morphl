// An emit error: the entry point is called with no arguments, so a `main` taking one has
// nothing to be called with. The C it made used to call it with none, which `cc` refused
// as "too few arguments" — `drive.mpl`'s first `main (args, testing)` emitted alone.
$decl main $func ($decl n 0) n
