// std/proc's tests: `mplc tests/std/proc_test.mpl -L . -o …` from the repository root, run with no
// arguments. A failure is reported on stderr and fails the run; `main` answers how many passed.

$decl C $import "std/core"
$decl P $import "std/proc"
$decl T $import "std/test"
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl list_dir   $primitives.list_dir

$decl answer $call P.ran (P.status, "", "")

// What a capture answered, in one comparable string: `exit <code> <out>|<err>`,
// `signal <sig> <out>|<err>`, or `error <errno>`.
$decl shown $func ($decl r answer) $match r (
  $case {$prop tag "ok"} {
    $decl st   r.status
    $decl head $match st ($case {$prop tag "exited"} $call concat ("exit ", $call int_to_str (st.code)),
                          $case {$prop tag "signaled"}
                            $call concat ("signal ", $call int_to_str (st.sig)))
    $decl ret2 $call concat (head,
                   $call concat (" ", $call concat (r.out, $call concat ("|", r.err))))
  }.ret2,
  $case {$prop tag "err"} $call concat ("error ", $call int_to_str (r.e)))

$decl sh $func ($decl script "", $decl input "")
  $call shown ($call P.capture ($array ("sh", "-c", script), input))

// The output's length, or -1 when the capture failed.
$decl out_len $func ($decl r answer)
  $match r ($case {$prop tag "ok"} $call len (r.out), $case r -1)

// 2^k copies of `s`.
$decl doubled $func ($decl s "", $decl k 0)
  $if ($call eq (k, 0)) s ($call doubled ($call concat (s, s), $call sub (k, 1)))

// `n` captures in a row, each `true` exiting 0.
$decl many $func ($decl n 0)
  $if ($call eq (n, 0)) true
      ($if ($call P.succeeded ($call P.capture ($array ("true"))))
           ($call many ($call sub (n, 1))) false)

// The descriptors this process has open: the entries of `/proc/self/fd`, each name ended by a
// NUL in `list_dir`'s answer.
$decl nuls $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($call lt (i, $call len (s)))
      ($call nuls (s, $call add (i, 1),
           $if ($call eq ($call byte (s, i), 0)) ($call add (acc, 1)) acc))
      acc
$decl open_fds $func () $call nuls ($call C.or_else ($call list_dir ("/proc/self/fd"), ""), 0, 0)

// Whether this process has no child left: `waitpid (-1, …, WNOHANG)` says ECHILD (10).
$decl c_waitpid $extern "int waitpid(int, int *, int)"
                  $func ($decl pid 0, $decl st 0, $decl opts 0) 0
$decl no_children $func () {
  $decl c   $new 0
  $decl rc  $call c_waitpid (-1, $call $primitives.box_ptr (c), 1)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl ret $call eq (e, 10)
}.ret

$decl main $func () {
  $decl r   $call T.suite ()
  $decl c1  $call r.expect_str ("stdout and stderr kept apart, and the exit code",
                $call sh ("printf out; printf err >&2; exit 3", ""), "exit 3 out|err")
  $decl c2  $call r.expect_str ("an exit code of 255",
                $call sh ("exit 255", ""), "exit 255 |")
  $decl c3  $call r.expect_str ("a program killed by a signal",
                $call sh ("kill -9 $$", ""), "signal 9 |")
  $decl c4  $call r.expect ("succeeded is an exit of 0",
                $call C.and ($call P.succeeded ($call P.capture ($array ("true"))),
                             $call C.not ($call P.succeeded ($call P.capture ($array ("false"))))))
  $decl c5  $call r.expect_str ("a program that is not there is ENOENT",
                $call shown ($call P.capture ($array ("/nonexistent/morphl/prog"))), "error 2")
  $decl c6  $call r.expect_str ("a file that may not be run is EACCES",
                $call shown ($call P.capture ($array ("/etc/passwd"))), "error 13")
  $decl c7  $call r.expect_str ("an empty argv is ENOENT",
                $call shown ($call P.capture ($call $primitives.array (0, ""))), "error 2")
  $decl c8  $call r.expect_str ("the program is found on PATH, and its arguments are its own",
                $call shown ($call P.capture ($array ("printf", "%s-%s", "a b", "$c"))), "exit 0 a b-$c|")

  // Input.
  $decl c9  $call r.expect_str ("input reaches stdin",
                $call sh ("cat", "hello"), "exit 0 hello|")
  $decl c10 $call r.expect_str ("no input is an empty stdin, not the caller's",
                $call sh ("cat", ""), "exit 0 |")
  $decl mib $call doubled ("x", 20)
  // Both pipes fill while the input is still being written: one at a time, this never ends.
  $decl big $call P.capture ($array ("sh", "-c",
                "cat; head -c 1048576 /dev/zero | tr '\\0' y >&2"), mib)
  $decl c11 $call r.expect ("1 MiB in, 1 MiB out and 1 MiB of stderr",
                $match big ($case {$prop tag "ok"}
                    $call C.and ($call eq (big.out, mib), $call eq ($call len (big.err), 1048576)),
                  $case big false))
  $decl c12 $call r.expect_str ("a program that does not read its input",
                $call sh ("exit 4", mib), "exit 4 |")

  // Where it runs, and its stderr.
  $decl c13 $call r.expect_str ("dir is the program's working directory",
                $call shown ($call P.capture ($array ("pwd"), "", "/")), "exit 0 /\n|")
  $decl c14 $call r.expect_str ("a dir that is not there is ENOENT",
                $call shown ($call P.capture ($array ("pwd"), "", "/nonexistent/morphl")), "error 2")
  $decl c15 $call r.expect_str ("merged writes stderr into out in order",
                $call shown ($call P.capture ($array ("sh", "-c",
                                           "printf a; printf b >&2; printf c"), "", "", P.merged)), "exit 0 abc|")
  $decl c16 $call r.expect_str ("inherited captures no stderr",
                $call shown ($call P.capture ($array ("sh", "-c", "printf a"), "", "",
                                                        P.inherited)), "exit 0 a|")

  // What comes back.
  $decl c17 $call r.expect_str ("output that is not UTF-8 is EILSEQ",
                $call sh ("printf '\\377'", ""), "error 84")
  $decl c18 $call r.expect_int ("a NUL is kept",
                $call out_len ($call P.capture ($array ("printf", "a\\0b"))), 3)
  $decl f0  $call open_fds ()
  $decl c19 $call r.expect ("400 captures in a row", $call many (400))
  $decl c20 $call r.expect ("...leave no descriptor open", $call eq ($call open_fds (), f0))
  $decl c21 $call r.expect ("...and no child unreaped", $call no_children ())
  $decl ret $call r.finish ()
}.ret
