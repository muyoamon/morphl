// BOOTSTRAP §2's `exit (code)`: the program ends with that status, and what it printed
// first is still printed — stdout to a pipe is buffered. A top-level deferral does not run,
// as none does for `panic`. With an argument the code is 300, which panics: a host keeps
// only a status's low byte, and taking it silently would make 256 a success.
$decl argv $call args ()
$decl code $if ($call lt (0, $call alen (argv))) 300 3
$defer $call print ("deferred\n")
$decl main $func () $do ($call print ("before\n")) ($do ($call exit (code)) 0)
