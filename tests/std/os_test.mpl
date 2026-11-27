// std/os's tests: `mplc tests/std/os_test.mpl -L . -o …` from the repository root, run with no
// arguments. A failure is reported on stderr and fails the run; `main` answers how many passed.

$decl C $import "std/core"
$decl O $import "std/os"
$decl T $import "std/test"

$decl var "MORPHL_STD_OS_TEST"

$decl is_ok  $func ($decl x O.done) $match x ($case C.ok true, $case x false)
$decl err_is $func ($decl x O.done, $decl code 0)
  $match x ($case {$prop tag "err"} $call eq (x.e, code), $case x false)
$decl has_value $func ($decl o $call O.get (""), $decl s "")
  $match o ($case {$prop tag "some"} $call eq (o.v, s), $case o false)
$decl starts $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq ($call slice (s, 0, $call len (p)), p))

$decl main $func () {
  $decl r   $call T.suite ()

  // The environment.
  $decl u0  $call O.unset (var)
  $decl c1  $call r.expect ("a variable not set is none", $call C.is_none ($call O.get (var)))
  $decl c2  $call r.expect_str ("get_or answers the default for it",
                $call O.get_or (var, "dflt"), "dflt")
  $decl c3  $call r.expect ("set answers ok", $call is_ok ($call O.set (var, "one")))
  $decl c4  $call r.expect ("...and get reads it back", $call has_value ($call O.get (var), "one"))
  $decl s2  $call O.set (var, "two \u{e9}")
  $decl c5  $call r.expect ("set replaces, and keeps UTF-8",
                $call has_value ($call O.get (var), "two \u{e9}"))
  $decl c6  $call r.expect ("an empty value is set, not unset",
                $call C.and ($call is_ok ($call O.set (var, "")),
                             $call has_value ($call O.get (var), "")))
  $decl c7  $call r.expect ("unset answers ok", $call is_ok ($call O.unset (var)))
  $decl c8  $call r.expect ("...and the variable is gone", $call C.is_none ($call O.get (var)))
  $decl c9  $call r.expect ("unsetting what is not set is ok", $call is_ok ($call O.unset (var)))
  $decl c10 $call r.expect ("a name holding = is EINVAL", $call err_is ($call O.set ("A=B", "x"), 22))

  // The clocks.
  $decl t0  $call O.mono ()
  $decl t1  $call O.mono ()
  $decl c11 $call r.expect ("mono never goes back", $call C.not ($call lt (t1, t0)))
  $decl w0  $call O.mono ()
  $decl sl  $call O.sleep_ms (20)
  $decl w1  $call O.mono ()
  $decl c12 $call r.expect ("sleep_ms (20) takes at least 20 ms",
                $call C.not ($call lt ($call sub (w1, w0), 20000000)))
  $decl c13 $call r.expect ("sleep_ms of 0 or less returns", $do ($call O.sleep_ms (-5)) true)
  $decl nw  $call O.now ()
  // 2023-11-14, well before this was written.
  $decl c14 $call r.expect ("now is after 2023 and its ns is under a second",
                $call C.and ($call lt (1700000000, nw.sec),
                             $call C.and ($call C.not ($call lt (nw.ns, 0)),
                                          $call lt (nw.ns, 1000000000))))

  // The process.
  $decl c15 $call r.expect ("pid is positive", $call lt (0, $call O.pid ()))
  $decl home $call C.or_else ($call O.cwd (), "")
  $decl c16 $call r.expect ("cwd is an absolute path", $call starts (home, "/"))
  $decl c17 $call r.expect ("chdir answers ok", $call is_ok ($call O.chdir ("/")))
  $decl c18 $call r.expect ("...and cwd follows it", $call has_value ($call O.cwd (), "/"))
  $decl c19 $call r.expect ("chdir to a missing directory is ENOENT",
                $call err_is ($call O.chdir ("/nonexistent/morphl/dir"), 2))
  $decl c20 $call r.expect ("chdir back", $call is_ok ($call O.chdir (home)))
  $decl c21 $call r.expect ("...and cwd is where it was", $call has_value ($call O.cwd (), home))

  // A cell holding 258 has 2 first exactly when the machine stores the low byte first.
  $decl cell $new 258
  $decl b0  $call $primitives.of_u8 ($call $primitives.unbox (
                $call $primitives.box_ptr (cell), $primitives.u8))
  $decl c22 $call r.expect ("little_endian agrees with a cell's first byte",
                $if O.little_endian ($call eq (b0, 2)) ($call eq (b0, 0)))
  $decl ret $call r.finish ()
}.ret
