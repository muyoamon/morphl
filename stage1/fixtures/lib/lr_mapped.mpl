// `mplc -I` (BUILD.md's B1): the map is asked before the entry's directory, so
// `mplc stage1/fixtures/lib/lr_mapped.mpl -I lr_pick=stage1/fixtures/lr_pick` takes the
// fixtures' `lr_pick` (1) over the one beside this file (100), and `-I twice=…` gives a
// name no file is called. A map's path is from the working directory. 1 + 10 = 11.
$decl K    $import "lr_pick"
$decl W    $import "twice"
$decl main $func () $call add (K.which, $call W.twice (5))
