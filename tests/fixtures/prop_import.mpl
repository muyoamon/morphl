// A module first reached by a `$prop` member's `$import` is loaded during the quiet
// provisional pass over the block's props, and nothing loads it again: loaded quietly, a
// module with a type error checked clean and one that could not be read said only
// "cannot project". `load_module` types a module aloud, whatever its importer is in.
$decl w {
  $prop g $func () ($import "./prop_import_util").a
  $prop h $func () $call ($import "./prop_import_none").f ()
}
$decl main $func () $call w.g ()
