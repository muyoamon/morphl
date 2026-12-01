// `mplc build`'s test project (BUILD.md's B5, `zig build test-build`): run from this
// directory with `-L ../../..`, where `std/build` is.
$decl B $import "std/build"

$decl main $func () {
  $decl p   $call B.project ()
  $decl r   $call p.roots ($array "lib")
  $decl h   $call p.exe ("hello", "src/hello.mpl")
  $decl c   $call h.cc ($array "-O1")
  // A module whose typing records what lowering needs (`open_util`'s member facts), so a
  // second build reading its interface from the cache has to replay them to compile nothing.
  $decl o   $call p.exe ("open", "../open_mod.mpl")
  // A target there only under `-Dextra`.
  $decl x   $if ($call p.flag ("extra")) ($call p.exe ("extra", "src/extra.mpl")) ()
  // §9.2's passes (B8), under `-Dpasses`: `fold` and the project's own `passes/mark`, each
  // verified after, then one that breaks the tree and is caught by the `verify` after the
  // passes. Their driver imports the compiler, so its `src/` (`../../../src`) is a root of
  // the target.
  $decl ps  $if ($call p.flag ("passes")) {
      $decl f    $call p.exe ("folded", "src/arith.mpl")
      $decl f1   $call f.roots ($array "../../../src")
      $decl f2   $call f.passes ($array ("fold", "passes/mark"))
      $decl f3   $call f.verify (true)
      $decl g    $call p.exe ("twice", "src/arith.mpl")
      $decl g1   $call g.roots ($array "../../../src")
      $decl g2   $call g.passes ($array "passes/twice")
      $decl ret2 ()
    }.ret2 ()
  $decl t   $call p.tests ("tests", "_test.mpl")
  $decl ok  $call p.command ("ok", $array "true")
  $decl w   $call p.warning ("group-first-item", B.off)
  $decl ret $call p.done ()
}.ret
