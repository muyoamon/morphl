// A module's errors survive its importer being typed again (§5.3a's hints): `kept_hint`
// leaves a hint, so this file is typed a second time with its diagnostics rolled back, and
// `kept_bad`, loaded by the first typing and not by the second, kept nothing — the program
// was accepted with no error and exit 0. `std/mem` leaves such a hint, so every program
// importing `std/str` or anything over it hid its modules' errors.
$decl B $import "kept_bad"
$decl H $import "kept_hint"
$decl main $func () 0
