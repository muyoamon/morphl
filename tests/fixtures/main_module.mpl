// A module's member named `main` is not the program's entry point: this file has none,
// so it is a library and says so. It used to take the module's, and answer 7.
$decl M $import "./main_module_util"
$decl x $call M.main ()
