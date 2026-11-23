// std/proc: running another program and taking what it prints (OS.md). `capture` starts the
// program `argv` names — its first element, searched on `PATH` — with the array as its
// arguments and no shell between, so nothing needs quoting; writes `input` to its stdin; and
// answers its status, its stdout and its stderr once it has exited.
//
//   $decl P $import "std/proc"
//   $decl r $call P.capture ($array ("git", "status", "--short"))
//   $match r ($case {$prop tag "ok"} … r.status … r.out …, $case r … I.describe (r.e) …)
//
// The answer is `{tag ok, status, out, err}`, or `{tag err, e <errno>}` when the program could
// not be started — `ENOENT` (2) for one that is not there, `EACCES` (13) for one that may not
// be run — or the output is not UTF-8 (`EILSEQ`, 84). `status` is `{tag exited, code}` or
// `{tag signaled, sig}`. The strings are the caller's, the root's raw memory — but an empty one
// is the literal `""`, so give back only one that is not empty.
//
// Over `$extern` (§4.16): pipes, `fork`, `execvp` and `waitpid`, with both outputs read under
// `poll`, since reading one and then the other stops for good once the child fills the other
// pipe. The input is written by a second child of its own, which a program that exits without
// reading it all kills with `SIGPIPE` instead of the caller.

$decl C $import "std/core"
$decl I $import "std/io"
$decl O $import "std/os"
$decl S $import "std/str"

$decl str_ptr      $primitives.str_ptr
$decl str_from_ptr $primitives.str_from_ptr
$decl raw_alloc    $primitives.raw_alloc
$decl raw_free     $primitives.raw_free
$decl box_ptr      $primitives.box_ptr
$decl unbox        $primitives.unbox
$decl view         $primitives.view

// What `$extern` reaches. `waitpid` is declared by the headers every program includes, so it
// spells their prototype; the others are declared only here.
$decl c_pipe2   $extern "int pipe2(void *, int)" $func ($decl p 0, $decl flags 0) 0
$decl c_fork    $extern "int fork(void)" $func () 0
// gcc knows `execvp` as a builtin, so its prototype is the exact one.
$decl c_execvp  $extern "int execvp(const char *, char *const *)"
                  $func ($decl file 0, $decl argv 0) 0
$decl c_dup2    $extern "int dup2(int, int)" $func ($decl a 0, $decl b 0) 0
$decl c_chdir   $extern "int chdir(const char *)" $func ($decl p 0) 0
$decl c_exit    $extern "void _exit(int)" $func ($decl code 0) ()
$decl c_waitpid $extern "int waitpid(int, int *, int)"
                  $func ($decl pid 0, $decl st 0, $decl opts 0) 0
$decl c_poll    $extern "int poll(void *, unsigned long, int)"
                  $func ($decl fds 0, $decl n 0, $decl timeout 0) 0

// Linux's numbers (OS.md, "Platform").
$decl o_cloexec 524288
$decl o_rdonly  0
$decl e_intr    4
$decl e_again   11
$decl e_ilseq   84
$decl pollin    1
$decl chunk     65536

// ------------------------------------------------------------------ answers

$decl exited   $func ($decl c 0) { $prop tag "exited"  $decl code c }
$decl signaled $func ($decl s 0) { $prop tag "signaled"  $decl sig s }
$decl status   $union ($call exited (0), $call signaled (0))

// POSIX's encoding of `waitpid`'s status: the low seven bits are the signal that ended the
// child, or 0 when it exited, and then its code is the byte above them.
$decl status_of $func ($decl st 0)
  $if ($call eq ($call band (st, 127), 0))
      ($union ($call exited ($call band ($call shr (st, 8), 255)), $call signaled (0)))
      ($union ($call signaled ($call band (st, 127)), $call exited (0)))

$decl ran $func ($decl st status, $decl o "", $decl e "")
  $union ({ $prop tag "ok"  $decl status st  $decl out o  $decl err e }, $call I.fail (0))
$decl not_run $func ($decl code 0)
  $union ($call I.fail (code), $call ran (status, "", ""))

// What happens to the program's stderr: kept apart (`captured`, the default), left as the
// caller's (`inherited`), or written into `out` as it comes (`merged`, a shell's `2>&1`).
$decl captured  { $prop tag "captured" }
$decl inherited { $prop tag "inherited" }
$decl merged    { $prop tag "merged" }
$decl stderr_mode $union (captured, inherited, merged)

// ---------------------------------------------------------------- C's ints

// A C `int` is four bytes; two of them, or an `int` and a `short` pair, come back in one
// 8-byte cell, ordered as the machine orders bytes.
$decl lo32 $func ($decl v 0) $call band (v, 4294967295)
$decl hi32 $func ($decl v 0) $call band ($call shr (v, 32), 4294967295)
$decl first_int  $func ($decl v 0) $if O.little_endian ($call lo32 (v)) ($call hi32 (v))
$decl second_int $func ($decl v 0) $if O.little_endian ($call hi32 (v)) ($call lo32 (v))
$decl word_at  $func ($decl a 0) $call C.ival ($call unbox (a, 0))
$decl word_put $func ($decl a 0, $decl v 0) $set ($call unbox (a, 0)) v

// `pipe2`'s two descriptors, close-on-exec, so a program sees only the ones moved onto 0, 1
// and 2; `rd` is -1, and `code` the errno, when it fails.
$decl pipe $func () {
  $decl c   $new 0
  $decl rc  $call c_pipe2 ($call box_ptr (c), o_cloexec)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl v   $call C.ival (c)
  $decl ret $if ($call lt (rc, 0)) { $decl rd -1  $decl wr -1  $decl code e }
                { $decl rd $call first_int (v)  $decl wr $call second_int (v)  $decl code 0 }
}.ret

$decl close $func ($decl fd 0) $if ($call lt (fd, 0)) () ($do ($call I.c_close (fd)) ())

// ------------------------------------------------------------------- argv

// `argv` as C's `char *[]`: each element a NUL-ended copy, then a null pointer.
$decl argv_fill $func ($decl av ($const $call $primitives.array (0, "")), $decl base 0,
                       $decl i 0)
  $if ($call lt (i, $call alen (av)))
      $do ($call word_put ($call add (base, $call mul (i, 8)),
               $call I.c_path ($call C.sval ($call at (av, i)))))
          ($call argv_fill (av, base, $call add (i, 1)))
      ($call word_put ($call add (base, $call mul (i, 8)), 0))
$decl argv_c $func ($decl av ($const $call $primitives.array (0, ""))) {
  $decl base $call raw_alloc ($call mul ($call add ($call alen (av), 1), 8))
  $decl f    $call argv_fill (av, base, 0)
  $decl ret  base
}.ret
$decl argv_free $func ($decl base 0, $decl i 0)
  $if ($call eq ($call word_at ($call add (base, $call mul (i, 8))), 0))
      ($call raw_free (base))
      $do ($call raw_free ($call word_at ($call add (base, $call mul (i, 8)))))
          ($call argv_free (base, $call add (i, 1)))

// ----------------------------------------------------------------- children

// The program's side of the fork, which never returns: its descriptors moved onto 0, 1 and
// 2, its directory changed if one is given, and the program run; when that fails the errno
// goes back on the status pipe, eight bytes, and the child exits.
$decl report $func ($decl fd 0) {
  $decl c   $new $call errno ()
  $decl w   $call I.c_write (fd, $call box_ptr (c), 8)
  $decl ret $call c_exit (127)
}.ret
$decl program $func ($decl infd 0, $decl outw 0, $decl errw 0, $decl stw 0, $decl dir 0,
                     $decl file 0, $decl argv 0) {
  $decl d0  $call c_dup2 (infd, 0)
  $decl d1  $call c_dup2 (outw, 1)
  $decl d2  $if ($call lt (errw, 0)) 0 ($call c_dup2 (errw, 2))
  $decl cd  $if ($call eq (dir, 0)) 0 ($call c_chdir (dir))
  $decl ex  $if ($call lt (cd, 0)) -1 ($call c_execvp (file, argv))
  $decl ret $call report (stw)
}.ret

// The writer's side: `input` written to the pipe, resumed after a signal, then gone. A
// program that closes its stdin first ends this child with `SIGPIPE`, which is the point.
$decl write_all $func ($decl fd 0, $decl p 0, $decl n 0)
  $if ($call lt (0, n)) {
    $decl k   $call I.c_write (fd, p, n)
    $decl e   $if ($call lt (k, 0)) ($call errno ()) 0
    $decl ret $if ($call lt (0, k)) k ($if ($call eq (e, e_intr)) 0 -1)
  }.ret -1
$decl write_go $func ($decl fd 0, $decl p 0, $decl n 0, $decl k 0)
  $if ($call lt (k, 0)) ($call c_exit (1))
      ($if ($call eq (k, n)) ($call c_exit (0))
           ($call write_go (fd, $call add (p, k), $call sub (n, k),
                $call write_all (fd, $call add (p, k), $call sub (n, k)))))
$decl writer $func ($decl fd 0, $decl s "")
  $call write_go (fd, $call str_ptr (s), $call len (s), 0)

// What the status pipe says once the program's side has run: -1 that it was started (the
// pipe closed on `exec`), or the errno it could not be started with.
$decl status_try $func ($decl fd 0) {
  $decl c   $new 0
  $decl n   $call I.c_read (fd, $call box_ptr (c), 8)
  $decl e   $if ($call lt (n, 0)) ($call errno ()) 0
  $decl ret { $decl again $call C.and ($call lt (n, 0), $call eq (e, e_intr))
              $decl v $if ($call eq (n, 8)) ($call C.ival (c)) -1 }
}.ret
$fwd started
$decl started_next $func ($decl fd 0, $decl r $call status_try (-1))
  $if r.again ($call started (fd)) r.v
$decl started $func ($decl fd 0) $call started_next (fd, $call status_try (fd))

// `waitpid`'s status, resumed after a signal.
$decl wait_try $func ($decl pid 0) {
  $decl c   $new 0
  $decl rc  $call c_waitpid (pid, $call box_ptr (c), 0)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl ret { $decl again $call C.and ($call lt (rc, 0), $call eq (e, e_intr))
              $decl st $call first_int ($call C.ival (c)) }
}.ret
$fwd wait
$decl wait_next $func ($decl pid 0, $decl r $call wait_try (-1))
  $if r.again ($call wait (pid)) r.st
$decl wait $func ($decl pid 0) $call wait_next (pid, $call wait_try (pid))

// ----------------------------------------------------------------- reading

// `struct pollfd` is an `int` and two `short`s: the descriptor, then the events asked for
// (POLLIN), then the events that came, which is what `revents` reads back. A descriptor of
// -1 is skipped.
$decl pfd_put $func ($decl a 0, $decl fd 0)
  $call word_put (a, $if O.little_endian
      ($call bor ($call lo32 (fd), $call shl (pollin, 32)))
      ($call bor ($call shl ($call lo32 (fd), 32), $call shl (pollin, 16))))
$decl revents $func ($decl a 0)
  $if O.little_endian ($call band ($call shr ($call word_at (a), 48), 65535))
      ($call band ($call word_at (a), 65535))

// One read from `fd` into `t`: `fd` again while there may be more, -1 once it has ended (or
// failed), when it is closed.
$decl drain $func ($decl fd 0, $decl t S.proto_text, $decl buf 0) {
  $decl n   $call I.c_read (fd, buf, chunk)
  $decl e   $if ($call lt (n, 0)) ($call errno ()) 0
  $decl w   $if ($call lt (0, n)) ($call t.write ($call view (buf, n))) ()
  $decl gone $call C.and ($call C.not ($call lt (0, n)),
                          $call C.not ($call C.or ($call eq (e, e_intr), $call eq (e, e_again))))
  $decl c   $if gone ($call close (fd)) ()
  $decl ret $if gone -1 fd
}.ret

// One `poll` over both outputs and a read from each that is ready.
$decl pump_once $func ($decl pf 0, $decl ofd 0, $decl efd 0, $decl ot S.proto_text,
                       $decl et S.proto_text, $decl buf 0) {
  $decl p0  $call pfd_put (pf, ofd)
  $decl p1  $call pfd_put ($call add (pf, 8), efd)
  $decl n   $call c_poll (pf, 2, -1)
  $decl e   $if ($call lt (n, 0)) ($call errno ()) 0
  // A failure other than a signal leaves nothing to wait for: both are closed.
  $decl lost $call C.and ($call lt (n, 0), $call C.not ($call eq (e, e_intr)))
  $decl o2  $if lost ($do ($call close (ofd)) -1)
                ($if ($call C.and ($call lt (-1, ofd), $call lt (0, $call revents (pf))))
                     ($call drain (ofd, ot, buf)) ofd)
  $decl e2  $if lost ($do ($call close (efd)) -1)
                ($if ($call C.and ($call lt (-1, efd),
                                   $call lt (0, $call revents ($call add (pf, 8)))))
                     ($call drain (efd, et, buf)) efd)
  $decl ret { $decl o o2  $decl e e2 }
}.ret
$fwd pump
$decl pump_next $func ($decl pf 0, $decl ot S.proto_text, $decl et S.proto_text, $decl buf 0,
                       $decl r { $decl o 0  $decl e 0 })
  $call pump (pf, r.o, r.e, ot, et, buf)
$decl pump $func ($decl pf 0, $decl ofd 0, $decl efd 0, $decl ot S.proto_text,
                  $decl et S.proto_text, $decl buf 0)
  $if ($call C.and ($call lt (ofd, 0), $call lt (efd, 0))) ()
      ($call pump_next (pf, ot, et, buf, $call pump_once (pf, ofd, efd, ot, et, buf)))

// A text's bytes as a `Str` of its own, or `none` when they are not UTF-8. Nothing is
// allocated for no bytes, so an empty one is the literal `""`.
$decl text_str $func ($decl t S.proto_text) {
  $decl v   $call t.view ()
  $decl n   $call S.view_len (v)
  $decl ret $if ($call eq (n, 0)) ($call C.some (""))
                ($call str_from_ptr ($call S.view_addr (v), n))
}.ret
// One of `text_str`'s strings given back: an empty one is a literal.
$decl give_back $func ($decl s "")
  $if ($call eq ($call len (s), 0)) () ($do ($call raw_free ($call str_ptr (s))) ())

// ----------------------------------------------------------------- capture

// Everything the program's side needs, made before the fork, since the child may run nothing
// but `$extern` calls on what is already there.
$decl spawned $func ($decl infd 0, $decl outw 0, $decl errw 0, $decl stw 0, $decl dir 0,
                     $decl argv 0) {
  $decl pid $call c_fork ()
  $decl ch  $if ($call eq (pid, 0))
                ($call program (infd, outw, errw, stw, dir, $call word_at (argv), argv)) ()
  $decl ret pid
}.ret
$decl writer_spawned $func ($decl fd 0, $decl s "") {
  $decl pid $call c_fork ()
  $decl ch  $if ($call eq (pid, 0)) ($call writer (fd, s)) ()
  $decl ret pid
}.ret

// The outputs read to their ends, the children waited for, and the answer.
$decl collected $func ($decl pid 0, $decl wpid 0, $decl outr 0, $decl errr 0, $decl werr 0) {
  $decl ot  $call S.text ()
  $decl et  $call S.text ()
  $decl buf $call raw_alloc (chunk)
  $decl pf  $call raw_alloc (16)
  $decl pm  $call pump (pf, outr, errr, ot, et, buf)
  $decl fb  $call raw_free (buf)
  $decl fp  $call raw_free (pf)
  $decl st  $call wait (pid)
  $decl ws  $if ($call lt (0, wpid)) ($call wait (wpid)) 0
  $decl o   $call text_str (ot)
  $decl e   $call text_str (et)
  $decl ret $if ($call lt (0, werr)) ($call not_run (werr)) ($match o (
      $case {$prop tag "some"} $match e (
          $case {$prop tag "some"} $call ran ($call status_of (st), o.v, e.v),
          $case e $do ($call give_back (o.v)) ($call not_run (e_ilseq))),
      $case o $do ($match e ($case {$prop tag "some"} $call give_back (e.v), $case e ()))
                  ($call not_run (e_ilseq))))
}.ret

// The pipes made, or the errno of the first that could not be.
$decl capture_with $func ($decl av ($const $call $primitives.array (0, "")), $decl input "",
                          $decl dir "", $decl mode stderr_mode) {
  $decl fl  $call I.c_fflush (0)
  $decl piped $call lt (0, $call len (input))
  $decl ip  $if piped ($call pipe ()) { $decl rd -1  $decl wr -1  $decl code 0 }
  $decl np  $call I.c_path ("/dev/null")
  $decl nul $if piped -1 ($call I.c_open (np, $call bor (o_rdonly, o_cloexec)))
  $decl ne  $if ($call lt (nul, 0)) ($call errno ()) 0
  $decl fn  $call raw_free (np)
  $decl infd $if piped ip.rd nul
  $decl op  $call pipe ()
  $decl ep  $match mode ($case {$prop tag "captured"} $call pipe (),
                         $case mode { $decl rd -1  $decl wr -1  $decl code 0 })
  $decl sp  $call pipe ()
  $decl bad $if ($call lt (infd, 0)) ($if piped ip.code ne)
                ($if ($call lt (op.rd, 0)) op.code
                     ($if ($call lt (0, ep.code)) ep.code
                          ($if ($call lt (sp.rd, 0)) sp.code 0)))
  $decl errw $match mode ($case {$prop tag "captured"} ep.wr,
                          $case {$prop tag "merged"} op.wr, $case mode -1)
  $decl dp  $if ($call eq ($call len (dir), 0)) 0 ($call I.c_path (dir))
  $decl argv $call argv_c (av)
  $decl pid $if ($call lt (0, bad)) -1 ($call spawned (infd, op.wr, errw, sp.wr, dp, argv))
  $decl fe  $if ($call lt (pid, 0)) ($call errno ()) 0
  // The parent keeps only the reading ends, and the input pipe's writing end for the writer.
  $decl c1  $do ($call close (infd)) ($do ($call close (op.wr))
                ($do ($call close (ep.wr)) ($call close (sp.wr))))
  $decl fa  $call argv_free (argv, 0)
  $decl fd  $if ($call eq (dp, 0)) () ($call raw_free (dp))
  $decl why $if ($call lt (0, bad)) bad ($if ($call lt (pid, 0)) fe ($call started (sp.rd)))
  $decl c2  $call close (sp.rd)
  $decl ret $if ($call lt (0, why)) {
      // Not started: the program's side, if there was one, has exited.
      $decl w    $if ($call lt (0, pid)) ($call wait (pid)) 0
      $decl c3   $do ($call close (ip.wr)) ($do ($call close (op.rd)) ($call close (ep.rd)))
      $decl ret2 $call not_run (why)
    }.ret2 {
      $decl wpid $if piped ($call writer_spawned (ip.wr, input)) 0
      $decl we   $if ($call lt (wpid, 0)) ($call errno ()) 0
      $decl c3   $call close (ip.wr)
      $decl ret2 $call collected (pid, wpid, op.rd, ep.rd, we)
    }.ret2
}.ret

$decl capture $func ($decl argv ($const $call $primitives.array (0, "")), $decl input "",
                     $decl dir "", $decl stderr stderr_mode)
  $if ($call eq ($call alen (argv), 0)) ($call not_run (2))
      ($call capture_with (argv, input, dir, stderr))

// Whether a capture ran and exited with 0.
$decl succeeded $func ($decl r $call ran (status, "", ""))
  $match r ($case {$prop tag "ok"} {
      $decl st   r.status
      $decl ret2 $match st ($case {$prop tag "exited"} $call eq (st.code, 0), $case st false)
    }.ret2, $case r false)
