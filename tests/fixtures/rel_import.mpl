// BUILD.md's B1: `./` and `../` are relative to the importing file, every other name is
// logical. `rel_a` sits in a directory of its own and imports its sibling with `./rel_b`
// and this directory's `rel_up` both as `../rel_up` and by its logical name, which resolves
// from the entry's directory: one module, so the cell `rel_a` writes through one is the cell
// it reads through the other. 47; 42 if they were two modules, and refused when `./rel_b`
// resolved from the entry's directory.
$decl A $import "./rel_dir/rel_a"
$decl main $func () $call add (A.v, 0)
