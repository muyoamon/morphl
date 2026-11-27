// The repository's own build (BUILD.md's step 7): the language server and the standard
// library's tests, for `mplc build` and `mplc test` run here. `zig build` keeps stage 0, the
// bootstrap, its regeneration and the compiler's own tests, and runs these as `lsp`,
// `test-lsp` and `test-std`.
$decl B $import "std/build"

$decl main $func () {
  $decl p   $call B.project ()
  // `std/` modules import one another as "std/core", from the repository's root.
  $decl r   $call p.roots ($array ".")
  // `-Dasan`: every target under ASan and UBSan.
  $decl s   $if ($call p.flag ("asan"))
                ($call p.cc ($array ("-fsanitize=address,undefined", "-fno-omit-frame-pointer")))
                ()
  // `-Dg`: `#line` in every target's C and `-g` for `cc` (BUILD.md's B9), so `gdb` names a
  // test's `.mpl` lines. At -O1: only an optimising `cc` makes a C sibling call a jump, and a
  // deep tail call between functions overflows the stack at -O0.
  $decl gd  $if ($call p.flag ("g")) ($call p.cc ($array ("-g", "-O1"))) ()
  // It imports the compiler as "compiler", so the compiler's own imports resolve alike.
  $decl l   $call p.exe ("morphl-lsp", "lsp/morphl_lsp.mpl")
  $decl l1  $call l.roots ($array "stage1")
  // Each `tests/std/*_test.mpl`: its `main` answers how many checks passed, and a failing one
  // exits with 1, so the exit status is the verdict.
  $decl t   $call p.tests ("tests/std", "_test.mpl")
  $decl ret $call p.done ()
}.ret
