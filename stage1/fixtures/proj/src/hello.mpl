// The project's executable: a module through the project's root (`lib`), and one beside it.
$decl G $import "greet"
$decl N $import "./name"
$decl main $func () $call G.greet (N.who)
