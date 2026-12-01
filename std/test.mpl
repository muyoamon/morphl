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
//     $call r.check (adds)
//     $call r.expect ("inline", $call lt (1, 2))
//     $call r.expect_all ("bounds", $array ($call lt (0, 1), $call lt (1, 2)))
//     $call r.expect_eq ("sum", $call add (2, 2), 4)
//     $call r.expect_eq ("join", $call concat ("a", "b"), "ab")
//     $decl ret $call r.finish ()
//   }.ret
//
// Each check is an item run for its effect (SPEC §3.3), so it needs no name.
//
// A function that checks things for its caller takes the suite as `$decl r T.proto_suite`.
//
// There is no discovery: §9 keeps reflection to the build, so a test file hands its tests
// to the runner itself, one at a time.
//
// A failure is reported on stderr as it happens — `FAIL <name>`, for `expect_eq` what it got
// and wanted, and for `expect_all` which items were false (`FAIL bounds: item 2 of 2`) — and
// `finish` exits with status 1 if there was one (BOOTSTRAP §2's `exit`), so the exit status
// is the verdict. It was a `panic`, which §7.8 makes an abort: 134, a crash's status, for a
// failed check. Nothing is printed on success, so `main`'s answer — the number that passed —
// is the whole of stdout.
//
// `expect_all`'s items are an `$array`, typed at its first item (§8), so a literal `true` or
// `false` must not come first: `$array (true, b)` is an array of `true` alone.

$decl C $import "std/core"
$decl int_to_str $primitives.int_to_str
$decl concat_all $primitives.concat_all
$decl array      $primitives.array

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

// How many of `oks`' items up to `i` are false, and their positions from 1, `", "`-separated
// before `acc`. `$const`, so an array written in place (`$array`) is taken.
$decl n_false $func ($decl oks $const ($call array (0, C.bool)), $decl i 0, $decl k 0)
  $if ($call lt (i, 0)) k
      ($call n_false (oks, $call sub (i, 1),
           $if ($call C.bval ($call at (oks, i))) k ($call add (k, 1))))
$decl false_at $func ($decl oks $const ($call array (0, C.bool)), $decl i 0, $decl acc "")
  $if ($call lt (i, 0)) acc
      ($call false_at (oks, $call sub (i, 1),
           $if ($call C.bval ($call at (oks, i))) acc
               ($call concat_all ($array ($call int_to_str ($call add (i, 1)),
                    $if ($call eq (acc, "")) "" ", ", acc)))))
$decl got_items $func ($decl oks $const ($call array (0, C.bool))) {
  $decl last $call sub ($call alen (oks), 1)
  $decl ret  $call concat_all ($array ($if ($call eq ($call n_false (oks, last, 0), 1)) ": item "
                 ": items ", $call false_at (oks, last, ""), " of ", $call int_to_str ($call alen (oks))))
}.ret

// `expect_eq` is an `$overload` member (§4.10): the call chooses the candidate for its
// arguments' type and passes the suite to it.
$decl suite $func () $new {
  $decl passed $mut $new 0
  $decl failed $mut $new 0
  // One test, through §9's interface.
  $prop check  $func ($decl t test)
    $call tally (suite.passed, suite.failed, t.name, $call t.run (), "")
  // A check written inline, for an assertion that is not worth a block of its own.
  $prop expect $func ($decl name "", $decl ok C.bool)
    $call tally (suite.passed, suite.failed, name, ok, "")
  // Several assertions under one name, counted as one check: the failure says which items
  // were false, as a `C.and` of them could not.
  $prop expect_all $func ($decl name "", $decl oks $const ($call array (0, C.bool)))
    $if ($call eq ($call n_false (oks, $call sub ($call alen (oks), 1), 0), 0))
        ($call tally (suite.passed, suite.failed, name, true, ""))
        ($call tally (suite.passed, suite.failed, name, false, $call got_items (oks)))
  $prop expect_eq $overload (
    $func ($decl name "", $decl got 0, $decl want 0)
      $if ($call eq (got, want)) ($call tally (suite.passed, suite.failed, name, true, ""))
          ($call tally (suite.passed, suite.failed, name, false, $call got_int (got, want))),
    $func ($decl name "", $decl got "", $decl want "")
      $if ($call eq (got, want)) ($call tally (suite.passed, suite.failed, name, true, ""))
          ($call tally (suite.passed, suite.failed, name, false, $call got_str (got, want))))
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
