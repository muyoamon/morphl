// A pass for `test-build` (BUILD.md's B8): the program unchanged, and a line on stderr
// saying it ran in the build, between `check` and `emit`.
$decl IR $import "ir"

$decl run $func ($decl p IR.proto_program) $do ($call eprint ("passes/mark: ran\n")) p
