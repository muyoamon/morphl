// A wrong pass, for `test-build` (BUILD.md's B8): every function twice over, so node indices
// repeat (§9.3) and the `verify` after it is what stops the build.
$decl IR $import "ir"

$decl twice $func ($decl fs IR.fns.node)
  $call IR.fns.reverse ($call IR.fns.reverse (fs, IR.fns.nil), fs)
$decl run $func ($decl p IR.proto_program)
  $call IR.program (p.types, $call twice ($call IR.fns.val (p.funcs)), p.groups, p.entry, p.effs,
                    p.fnbase)
