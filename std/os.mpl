// std/os: what a program asks of the operating system beyond files and `args` (OS.md) — its
// environment, the clocks and sleeping, its process id, and its working directory — over
// `$extern` (§4.16), as `std/io`'s streams are. A failure that is expected is a value
// (§4.15): an option where the only failure is absence, and otherwise `std/io`'s answers —
// `I.wrote` (`ok`) or `{tag err, e <errno>}`, whose text is `I.describe (e)`. A `Str`
// answered is the caller's, the root's raw memory, given back with `raw_free (str_ptr (s))`;
// nothing here keeps memory a call made.
//
//   $decl O $import "std/os"
//   $decl home $call O.get_or ("HOME", "/")
//   $decl t0   $call O.mono ()

$decl C $import "std/core"
$decl I $import "std/io"

$decl str_from_ptr $primitives.str_from_ptr
$decl raw_alloc    $primitives.raw_alloc
$decl raw_free     $primitives.raw_free
$decl box_ptr      $primitives.box_ptr

// What `$extern` reaches, as C declares it. `getenv`, `setenv` and `unsetenv` are declared by
// the headers every program includes, so these spell the same prototypes; the others are
// declared only here.
$decl c_getenv        $extern "char *getenv(const char *)" $func ($decl name 0) 0
$decl c_setenv        $extern "int setenv(const char *, const char *, int)"
                        $func ($decl name 0, $decl v 0, $decl over 0) 0
$decl c_unsetenv      $extern "int unsetenv(const char *)" $func ($decl name 0) 0
$decl c_clock_gettime $extern "int clock_gettime(int, void *)" $func ($decl clk 0, $decl ts 0) 0
$decl c_nanosleep     $extern "int nanosleep(const void *, void *)"
                        $func ($decl req 0, $decl rem 0) 0
$decl c_getpid        $extern "int getpid(void)" $func () 0
$decl c_getcwd        $extern "char *getcwd(char *, unsigned long)" $func ($decl b 0, $decl n 0) 0
$decl c_chdir         $extern "int chdir(const char *)" $func ($decl p 0) 0

// Linux's numbers, kept together (OS.md, "Platform").
$decl clock_realtime  0
$decl clock_monotonic 1
$decl e_intr          4
$decl e_range         34
$decl ns_per_s        1000000000

// The answers: `done` is success and `failed (e)` a failure carrying its errno, both at the
// type `std/io`'s writes answer, so one `$match` reads either module's.
$decl done   I.wrote
$decl failed $func ($decl e 0) $call I.write_failed (e)
$decl answer $func ($decl rc 0, $decl e 0) $if ($call lt (rc, 0)) ($call failed (e)) done

// ------------------------------------------------------------- environment

// A variable's value, or `none` when it is not set or is not UTF-8 (§3.1). The value is a
// copy: `getenv`'s answer belongs to the environment, which a later `set` may change.
$decl get $func ($decl name "") {
  $decl cn  $call I.c_path (name)
  $decl p   $call c_getenv (cn)
  $decl ret $if ($call eq (p, 0)) none ($call str_from_ptr (p, $call I.c_strlen (p)))
  $decl fc  $call raw_free (cn)
}.ret
$decl get_or $func ($decl name "", $decl d "") $call C.or_else ($call get (name), d)

// Set, replacing what was there; `EINVAL` (22) for an empty name or one holding `=`. The C
// library keeps copies of both, so the ones made here are given back.
$decl set $func ($decl name "", $decl value "") {
  $decl cn  $call I.c_path (name)
  $decl cv  $call I.c_path (value)
  $decl rc  $call c_setenv (cn, cv, 1)
  // `errno` is read before `free`, which may set it.
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl fn  $call raw_free (cn)
  $decl fv  $call raw_free (cv)
  $decl ret $call answer (rc, e)
}.ret

// Removed; a variable that was not set is no failure.
$decl unset $func ($decl name "") {
  $decl cn  $call I.c_path (name)
  $decl rc  $call c_unsetenv (cn)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl fn  $call raw_free (cn)
  $decl ret $call answer (rc, e)
}.ret

// ------------------------------------------------------------------- clocks

// `struct timespec` is two 64-bit words on every LP64 system, and §4.16 lays this block out
// as exactly that, so the C library writes into it through its address.
$decl timespec $func ($decl s 0, $decl n 0) { $decl sec s  $decl ns n }

// The wall clock: seconds and nanoseconds since 1970-01-01 UTC. It can jump when the system's
// time is set, so measure with `mono`.
$decl now $func () {
  $decl ts  $new $call timespec (0, 0)
  $decl rc  $call c_clock_gettime (clock_realtime, $call box_ptr (ts))
  $decl ret { $decl sec ts.sec  $decl ns ts.ns }
}.ret

// Nanoseconds on a clock that never goes back, from an unspecified start; only differences
// mean anything. One `Int` holds 292 years of them.
$decl mono $func () {
  $decl ts  $new $call timespec (0, 0)
  $decl rc  $call c_clock_gettime (clock_monotonic, $call box_ptr (ts))
  $decl ret $call add ($call mul (ts.sec, ns_per_s), ts.ns)
}.ret
$decl mono_ms $func () $call div ($call mono (), 1000000)

// One `nanosleep`, answering what is left of `n` when a signal cut it short, and 0 when it
// ran out or failed otherwise.
$decl sleep_once $func ($decl n 0) {
  $decl req $new $call timespec ($call div (n, ns_per_s), $call mod (n, ns_per_s))
  $decl rem $new $call timespec (0, 0)
  $decl rc  $call c_nanosleep ($call box_ptr (req), $call box_ptr (rem))
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl ret $if ($call eq (e, e_intr)) ($call add ($call mul (rem.sec, ns_per_s), rem.ns)) 0
}.ret

// At least `n` nanoseconds, resumed after a signal; nothing for `n` of 0 or less.
$decl sleep_ns $func ($decl n 0)
  $if ($call lt (0, n)) ($call sleep_ns ($call sleep_once (n))) ()
$decl sleep_ms $func ($decl n 0) $call sleep_ns ($call mul (n, 1000000))

// ------------------------------------------------------------------ process

$decl pid $func () $call c_getpid ()

// The working directory, or `none` when it cannot be read — removed, say, or not UTF-8.
// `getcwd` wants a buffer big enough, so one twice as big is tried while it says `ERANGE`.
$decl cwd_try $func ($decl cap 0) {
  $decl b   $call raw_alloc (cap)
  $decl p   $call c_getcwd (b, cap)
  $decl e   $if ($call eq (p, 0)) ($call errno ()) 0
  $decl s   $if ($call eq (p, 0)) none ($call str_from_ptr (b, $call I.c_strlen (b)))
  $decl fb  $call raw_free (b)
  $decl ret { $decl again $call eq (e, e_range)  $decl v s }
}.ret
$fwd cwd_at
$decl cwd_next $func ($decl cap 0, $decl r $call cwd_try (0))
  $if r.again ($call cwd_at ($call mul (cap, 2))) r.v
$decl cwd_at $func ($decl cap 0) $call cwd_next (cap, $call cwd_try (cap))
$decl cwd    $func () $call cwd_at (256)

$decl chdir $func ($decl path "") {
  $decl cp  $call I.c_path (path)
  $decl rc  $call c_chdir (cp)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl fc  $call raw_free (cp)
  $decl ret $call answer (rc, e)
}.ret

// Whether the machine stores an `Int`'s low byte first: read off a cell holding 1. A C
// structure of narrower fields read as one 8-byte cell (`struct pollfd`, a pair of `int`s)
// depends on it.
$decl probe         $new 1
$decl little_endian $call eq ($call $primitives.of_u8 ($call $primitives.unbox (
                        $call box_ptr (probe), $primitives.u8)), 1)
