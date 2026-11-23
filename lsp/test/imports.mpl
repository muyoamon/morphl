// The buffer of build.zig's `--imports` checks: a fix's `$decl` goes after the last top-level
// `$import`, line 3 counting from 0. It does not check, and is not meant to: `HM` is unbound.
$decl C $import "std/core"
$decl main $func () $call HM.str_hash ("a")
