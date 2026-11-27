// std/test: §9's test interface and a runner for it (STDLIB.md, D8).
//
// "Tests are a structural interface: any block conforming to `$traitsof {$prop name ""
// $prop run $func () true}` (§6) … The runner is library code." A test is a block with a
// `name` and a `run` answering whether it passed — `run` answers `C.bool`, since §3.2
// makes `true` a type of its own and a test that can fail answers either. Metadata is
// more props, which the trait ignores.
//
// A run is a `suite`, which constructs: its counters are built in the caller's frame
// (§5.3a), and its members check a test or an assertion written inline.
//
//   $decl T $import "std/test"
//   $decl adds { $prop name "adds"  $prop run $func () $call eq ($call add (1, 1), 2) }
//   $decl main $func () {
//     $decl r   $call T.suite ()
//     $decl a   $call r.check (adds)
//     $decl b   $call r.expect ("inline", $call lt (1, 2))
//     $decl c   $call r.expect_int ("sum", $call add (2, 2), 4)
//     $decl d   $call r.expect_str ("join", $call concat ("a", "b"), "ab")
//     $decl ret $call r.finish ()
//   }.ret
//
// A function that checks things for its caller takes the suite as `$decl r T.proto_suite`.
//
// There is no discovery: §9 keeps reflection to the build, so a test file hands its tests
// to the runner itself, one at a time.
//
// A failure is reported on stderr as it happens — `FAIL <name>`, and for `expect_int` and
// `expect_str` what they got and wanted — and `finish` exits with status 1 if there was one
// (BOOTSTRAP §2's `exit`), so the exit status is the verdict. It was a `panic`, which §7.8
// makes an abort: 134, a crash's status, for a failed check. Nothing is printed on success,
// so `main`'s answer — the number that passed — is the whole of stdout.

$decl C $import "std/core"
$decl int_to_str $primitives.int_to_str
$decl concat_all $primitives.concat_all

$decl proto { $prop name ""  $prop run $func () C.bool }
$decl test  $traitsof proto

// One check's outcome into a suite's counters, answering whether it passed; `why` follows
// its name on a failure. A function of the cells and not a member: a sibling reached
// through the receiver is typed against its placeholder, and by name it is refused.
$decl tally $func ($decl passed $mut $new 0, $decl failed $mut $new 0, $decl name "",
                   $decl ok C.bool, $decl why "")
  $if ok ($do ($set passed ($call add ($call C.ival (passed), 1))) true)
      ($do ($call eprint ($call concat_all ($array ("FAIL ", name, why, "\n"))))
           ($do ($set failed ($call add ($call C.ival (failed), 1))) false))

// What a failed comparison says. Called only once one has failed: §7.1 makes morphl strict,
// so a message bound beside the check would be rendered for every one that passes.
$decl got_int $func ($decl got 0, $decl want 0)
  $call concat_all ($array (": got ", $call int_to_str (got), ", want ", $call int_to_str (want)))
$decl got_str $func ($decl got "", $decl want "")
  $call concat_all ($array (": got \"", got, "\", want \"", want, "\""))

// `expect_int` and `expect_str` are two names and not one `$overload`: a member that names
// its receiver is reached only through it, and an overload's candidates must be constants,
// which the receiver is not (§4.10).
$decl suite $func () $new {
  $decl passed $mut $new 0
  $decl failed $mut $new 0
  // One test, through §9's interface.
  $prop check  $func ($decl t test)
    $call tally (suite.passed, suite.failed, t.name, $call t.run (), "")
  // A check written inline, for an assertion that is not worth a block of its own.
  $prop expect $func ($decl name "", $decl ok C.bool)
    $call tally (suite.passed, suite.failed, name, ok, "")
  $prop expect_int $func ($decl name "", $decl got 0, $decl want 0)
    $if ($call eq (got, want)) ($call tally (suite.passed, suite.failed, name, true, ""))
        ($call tally (suite.passed, suite.failed, name, false, $call got_int (got, want)))
  $prop expect_str $func ($decl name "", $decl got "", $decl want "")
    $if ($call eq (got, want)) ($call tally (suite.passed, suite.failed, name, true, ""))
        ($call tally (suite.passed, suite.failed, name, false, $call got_str (got, want)))
  // The verdict: the number that passed, or how many did not on stderr and status 1.
  $prop finish $func () {
    $decl p   $call C.ival (suite.passed)
    $decl f   $call C.ival (suite.failed)
    $decl ret $if ($call eq (f, 0)) p
                  ($do ($call eprint ($call concat_all ($array ($call int_to_str (f), " of ",
                            $call int_to_str ($call add (p, f)), " checks failed\n"))))
                       ($call exit (1)))
  }.ret
}
$decl proto_suite $call suite ()
