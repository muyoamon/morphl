# The operating system from morphl: design note

A sketch of `std/os` and two siblings: what a program needs from the operating system beyond
files and `args` — its environment, the clock, randomness, and processes it can talk to.
Status: **all three are in** (`tests/std/os_test.mpl`, 22; `tests/std/proc_test.mpl`, 21;
`tests/std/rand_test.mpl`, 15).
The decisions at the end were taken as recommended.

## Why

The root block gives a program `print`/`eprint`, whole files, `args`, `list_dir`/`make_dir`,
`exit`, and `run`, which waits and answers an exit status. A real program wants more, and the
language server shows which: it declares its own `getenv`, `setenv` and `getpid` through
`$extern`, and its children answer through temporary files because `run` cannot capture what a
child prints — a file written, read back and unlinked per request.

Nothing here needs the compiler. SPEC §4.16 makes `$extern` the door to the platform, and every
piece below is library code over it, as `std/io`'s streams are. Like the rest of `std/`
(STDLIB.md, D8) it is compiled-only: stage 0 refuses `$extern`, and nothing in `stage1/` will
import it, so no regeneration is involved.

## Modules

| module | contents |
|---|---|
| `std/os` | environment, clocks and sleeping, process id, working directory |
| `std/proc` | running a program with its output captured, and its status |
| `std/rand` | a seeded generator (pure morphl) and bytes from the kernel |

Three rather than one, as `std/` already is (`fmt`, `io`, `mem` …): `std/rand` is nearly all
arithmetic and `std/proc` is the one with real machinery, and a program wanting the time should
not pull in either.

## Conventions, as `std/io` has them

- An expected failure is a value (§4.15): an option where the only failure is absence, and
  `{tag err, e <errno>}` otherwise, so `$try … err` hands it up and `I.describe` is its text.
- A `Str` answered is the caller's: root raw memory, given back with
  `raw_free (str_ptr (s))` (the language server's `release`). Nothing in these modules keeps
  memory per call; each gives back its `c_path` copies and buffers before it answers, and
  `std/*_test.mpl` runs under `test-asan`, which says so.
- Paths and names cross as `I.c_path` copies: NUL-terminated, freed after the call, `errno`
  read first.
- Every `$extern` uses the prototype form. **A prototype must match what the runtime's
  headers already declare**: `getenv`, `setenv`, `unsetenv`, `waitpid`, `kill`, `signal` and
  `sigaction` are declared there, so their `$extern` must spell the same signature
  (`pid_t` as `int` is compatible, `void *` for `struct sigaction *` is not). gcc holds
  `execvp` to its own prototype as a builtin too, so it is spelt
  `int execvp(const char *, char *const *)`.
  `clock_gettime`, `nanosleep`, `getrandom`, `fork`, `execvp`, `dup2`, `pipe2`, `poll`,
  `_exit`, `getcwd`, `chdir` and `getpid` are not declared, so their `$extern` is the only one.

## `std/os`

```
$decl O $import "std/os"

$call O.get ("HOME")            // option Str
$call O.get_or ("EDITOR", "vi") // Str
$call O.set ("MODE", "fast")    // ok, or {tag err, e}
$call O.unset ("MODE")

$call O.now ()                  // {sec, ns}: wall-clock time since the epoch
$call O.mono ()                 // Int: monotonic nanoseconds, for measuring
$call O.sleep_ms (250)

$call O.pid ()
$call O.cwd ()                  // option Str
$call O.chdir ("/tmp")          // ok, or {tag err, e}
```

- **Environment.** `get` is `getenv` and a copy by `str_from_ptr`, which also makes a value
  that is not UTF-8 `none`. Listing every variable is left out: it is `environ`, a C variable,
  and `$extern` names functions.
- **Clocks.** `clock_gettime (int, void *)` into `$new {$decl sec 0 $decl ns 0}` through
  `box_ptr`: §4.16 lays that block out as `struct timespec` on every LP64 system. `mono` is
  `CLOCK_MONOTONIC` folded into one `Int` of nanoseconds (it overflows in 292 years).
  `sleep_ms`/`sleep_ns` are `nanosleep`, retried with the remainder on `EINTR`.
- **Working directory.** `getcwd` into raw memory, doubling the buffer on `ERANGE`.
- **Byte order.** `O.little_endian`, read off a probe cell as the language server's `waiting`
  does, since `std/proc` reads 32-bit C `int`s out of 8-byte cells. The server would use this
  one.

## `std/proc`

```
$decl P $import "std/proc"

// argv: a `[Str]` or a `const [Str]` — `$array (…)`, `args ()`, a `std/vec`'s `as_array`
$decl r $call P.capture ($array ("git", "status", "--short"))
// {tag ok, status, out, err}, or {tag err, e} when it could not be started
$decl st r.status
$match st
  ($case {$prop tag "exited"}   … st.code …)
  ($case {$prop tag "signaled"} … st.sig …)
```

`capture (argv, input)` runs the program the first element names, searched on `PATH`, with no
shell between, so nothing needs quoting. It writes `input` to the program's stdin and answers
its exit status, stdout and stderr. Its options are parameters with defaults:
`capture (argv, input, dir, stderr)` — `input` `""` (stdin is `/dev/null`), `dir` `""` (the
caller's), and `stderr` one of `P.captured` (the default), `P.inherited` (the caller's stderr)
or `P.merged` (written into `out` as it comes, a shell's `2>&1`). `P.succeeded (r)` is whether
it ran and exited with 0.

How it works, all over `$extern`:

1. **Flush stdio** (`fflush (NULL)`), as `run` does, so what the parent has printed comes
   first.
2. **Three pipes** made with `pipe2 (…, O_CLOEXEC)` — out, err, and a status pipe. Each pair
   of C `int`s comes back in one 8-byte cell and is read by byte order.
3. **`argv`** as a `char *[]` in raw memory: each element an `I.c_path` copy, the pointers
   written with `unbox` and `$set`, a null at the end.
4. **`fork`.** The child `dup2`s the pipes onto 1 and 2 and `/dev/null` (or the input, below)
   onto 0, `chdir`s if `dir` is given, and calls `execvp`. If that returns, it writes its
   `errno` to the status pipe and calls `_exit (127)`. The status pipe is close-on-exec, so
   the parent reading end-of-file there means the program started, and four bytes there mean
   it did not — the `{tag err, e}` answer, with `ENOENT` for a missing program, where `run`
   can only say `none`.
5. **Input** comes from a second child that writes `input` to a pipe and exits. A parent
   writing a child's stdin is killed by `SIGPIPE` when the child exits without reading it all,
   and ignoring the signal needs `sigaction`, whose `struct` the prototype form cannot spell.
   A writer of its own takes the signal instead. Empty input is `/dev/null` and needs no
   writer.
6. **Read both pipes until both end**, under `poll` (`struct pollfd` as 8-byte cells, the
   server's trick, `revents` read by byte order), into two `std/str` texts through one 64 KiB
   raw buffer, as the server reads its input. Reading them one after the other deadlocks as
   soon as the child fills the other pipe.
7. **`waitpid`**, retried on `EINTR`, for the child and the writer. The status is decoded by
   POSIX's encoding: low seven bits zero is `exited` with `(st >> 8) & 255`, otherwise
   `signaled` with `st & 127`. It is a pair of members rather than `run`'s `128 + signal`, so
   a program exiting 137 and one killed by signal 9 are told apart.
8. **Give everything back**: the `argv` copies, the buffer, every descriptor.

Output that is not UTF-8 answers `{tag err, e 84}` (`EILSEQ`), as `read_file` answers `none`
for such a file. A byte-preserving form waits on a type for bytes beyond `u8` (TEXT.md T7).

Not in the first cut: `spawn` answering a handle (`pid`, `wait`, `kill`) for a child left
running; an environment of the child's own (`execvpe`); a pipeline of several programs.

## `std/rand`

```
$decl R $import "std/rand"

$decl g $call R.new ($call R.seed ())   // or R.new (42), reproducibly
$call g.next ()                         // any 64-bit Int
$call g.below (6)                       // uniform in 0 .. 5
$call g.range (10, 20)                  // uniform in 10 .. 19
$call g.float ()                        // uniform in [0, 1)
$call g.coin ()                         // true or false
$call R.secure ()                       // an Int from the kernel, for a token
```

- **The generator** is SplitMix64 — one cell of state, a constructor like `std/vec`'s, so it
  lives in its caller's frame or is `$alloc`ed. It is written with §8's wrapping and bitwise
  arithmetic; the constants are the signed forms of SplitMix's (`-7046029254386353131`, …). A
  logical right shift is `shr` with the sign bits masked (`band` with `2^(64-n) - 1`). It is
  not for cryptography.
- **`below (n)`** takes 63 bits and draws again while they fall in the last partial span of
  `n`, so every value is equally likely. `n` must be positive; anything else panics.
- **`float`** is the top 53 bits times `2^-53`.
- **`seed` and `secure`** are `getrandom` into an 8-byte cell, which needs no byte order: any
  64 bits will do. A signal before it begins is retried; any other failure panics, since there
  is nothing random to answer instead.

SplitMix64 from seed 0 answers `-2152535657050944081`, `7960286522194355700`,
`487617019471545679` (computed in Python), which pins the arithmetic.

## What else this changes

- **The language server** takes `O.get_or` for its `env_or`. Its `env_or` passes an
  `I.c_path` copy it never frees, a few bytes once at startup. It also takes `O.pid` and
  `O.little_endian`. Its children now read their document on stdin and answer on stdout
  through `P.capture`, and `find` is captured rather than run through `sh` into a file. The
  measurement said time is not the gain — hover and a check of `types.mpl` take about 0.19s
  either way, since `$XDG_RUNTIME_DIR` is memory — but no file is written per request.
- **`run` stays in the root.** The compiler calls it and runs under stage 0, which has no
  `$extern`.
- **STDLIB.md's D1 table** gains the three rows.

## Platform

The constants are Linux's: `CLOCK_MONOTONIC` 1, `O_CLOEXEC` `0o2000000`, `ENOENT` 2, `EINTR` 4,
`ERANGE` 34, `EILSEQ` 84, `POLLIN` 1, `POLLHUP` 16. They are kept in one place in each module.
Another Unix needs that table, and Windows needs a different module; neither is planned. That
is the state the rest of the project is in already: §4.16's mapping assumes LP64 and SysV.

## Tests

`tests/std/os_test.mpl`, `tests/std/proc_test.mpl` and `tests/std/rand_test.mpl`, run by `zig build test-std` and
`test-asan`:

- **Environment**: set, get, unset and get again.
- **Clocks**: `mono` never goes back, and `sleep_ms (20)` takes at least 20 ms by it.
- **`capture`** with `sh -c`:
  - stdout and stderr kept apart, and the exit code, 255 included;
  - a `kill -9 $$` reading `signaled` 9;
  - a missing program answering `ENOENT`, one that may not be run `EACCES`, and an empty
    `argv` `ENOENT`;
  - arguments passed as they are, with no shell (`printf "%s-%s" "a b" "$c"`);
  - `dir`, and one that is not there;
  - `merged` and `inherited`;
  - output that is not UTF-8 answering `EILSEQ`, and a NUL kept;
  - 1 MiB in, 1 MiB out and 1 MiB of stderr at once, which never ends when the outputs are
    read one at a time (checked: it hangs), and 1 MiB to a program that never reads it, which
    would kill a parent writing it;
  - 400 captures, after which `/proc/self/fd` holds what it held before and
    `waitpid (-1, WNOHANG)` says there is no child: the status pipe left open fails the first,
    and the writer left unwaited the second (both checked). The descriptor limit here is
    524,288, so running out could not have been the check.
- **Generator**: the three SplitMix64 values above; `below` never reaches `n`; and over 60,000
  draws each face of `below (6)` lands within 10% of 10,000. With `n` = 3 · 2^61, a third of
  the draws are under 2^61, where taking 63 bits mod `n` would put half of them; this is the
  check that fails without the rejection.

## Plan

1. `std/os` and its test.
2. `std/rand` and its test.
3. `std/proc`: `capture`, its input, `dir` and `stderr`.
4. STDLIB.md's table. The language server takes `O.get_or`, `O.pid` and `O.little_endian`.

## Decisions

| | options | taken |
|---|---|---|
| modules | one `std/os`; or `os`, `proc`, `rand` | three |
| process output | text, refusing bytes that are not UTF-8; or bytes | text, until a byte type |
| stdin for `capture` | a writer child; or the parent writing under `poll` with `SIGPIPE` ignored | a writer child |
| status | `exited`/`signaled` members; or `run`'s `128 + signal` | members |
| generator | SplitMix64; or xoshiro256** (four cells, better statistics) | SplitMix64, swappable behind the same members |
