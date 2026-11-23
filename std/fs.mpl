// std/fs: the file system beyond reading and writing a file (`std/io`, §8's `read_file` and
// `write_file`) — directories listed, walked, made and removed, files removed and renamed,
// and what a path names — over BOOTSTRAP §2's `list_dir` and `$extern` (§4.16), as `std/os`
// is. A failure that is expected is a value (§4.15), with `std/os`'s answers: `O.done` (`ok`)
// or `{tag err, e <errno>}`, whose text is `I.describe (e)`; a question (`exists`, `is_dir`)
// is a `Bool`, false when it cannot be answered.
//
//   $decl F $import "std/fs"
//   $decl srcs $call F.walk ("src", false)          // every file under src/, hidden ones not
//   $decl w    $call F.make_dirs ("out/obj")
//
// Nothing here reads `struct stat`: `<sys/stat.h>`, which every program includes, declares
// `stat` with a type no `$extern` prototype can spell, and its layout is the platform's. So
// a directory is what `opendir` opens, a file's size is where `lseek` ends it, and a link is
// what `readlink` reads. A `Str` answered is the caller's; a listing's names share its one
// buffer, which nothing gives back.

$decl C $import "std/core"
$decl I $import "std/io"
$decl L $import "std/list"
$decl O $import "std/os"

$decl list_dir  $primitives.list_dir
$decl concat    $primitives.concat
$decl raw_alloc $primitives.raw_alloc
$decl raw_free  $primitives.raw_free

// What `$extern` reaches. `opendir`, `closedir`, `mkdir` and `rename` are declared by the
// headers every program includes, so these spell the same prototypes; the others are
// declared only here.
$decl c_access   $extern "int access(const char *, int)" $func ($decl p 0, $decl m 0) 0
$decl c_opendir  $extern "DIR *opendir(const char *)" $func ($decl p 0) 0
$decl c_closedir $extern "int closedir(DIR *)" $func ($decl d 0) 0
$decl c_readlink $extern "long readlink(const char *, char *, unsigned long)"
                   $func ($decl p 0, $decl b 0, $decl n 0) 0
$decl c_lseek    $extern "long lseek(int, long, int)" $func ($decl fd 0, $decl o 0, $decl w 0) 0
$decl c_mkdir    $extern "int mkdir(const char *, unsigned int)" $func ($decl p 0, $decl m 0) 0
$decl c_rmdir    $extern "int rmdir(const char *)" $func ($decl p 0) 0
$decl c_unlink   $extern "int unlink(const char *)" $func ($decl p 0) 0
$decl c_rename   $extern "int rename(const char *, const char *)" $func ($decl a 0, $decl b 0) 0

// Linux's numbers (OS.md, "Platform").
$decl e_perm   1
$decl e_exist  17
$decl e_isdir  21
$decl seek_end 2

$decl strs $specialize L.list ""

// `f` of a path as C wants it, its copy given back after; `errno` read before `free`, which
// may set it.
$decl with_path $func ($decl p "", $decl f $func ($decl cp 0) 0) {
  $decl cp  $call I.c_path (p)
  $decl rc  $call f (cp)
  $decl fc  $call raw_free (cp)
  $decl ret rc
}.ret
$decl answer_of $func ($decl p "", $decl f $func ($decl cp 0) 0) {
  $decl cp  $call I.c_path (p)
  $decl rc  $call f (cp)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl fc  $call raw_free (cp)
  $decl ret $call O.answer (rc, e)
}.ret

// ------------------------------------------------------------------- paths

// `b` under `a`: `b` itself when it is absolute or `a` is empty.
$decl join $func ($decl a "", $decl b "")
  $if ($call C.or ($call eq ($call len (a), 0),
                   $call C.and ($call lt (0, $call len (b)), $call eq ($call byte (b, 0), 47))))
      b
      ($if ($call eq ($call byte (a, $call sub ($call len (a), 1)), 47)) ($call concat (a, b))
           ($call concat (a, $call concat ("/", b))))
// The last `/` in `p` before `i`, or -1.
$decl slash_before $func ($decl p "", $decl i 0)
  $if ($call lt (i, 1)) -1
      ($if ($call eq ($call byte (p, $call sub (i, 1)), 47)) ($call sub (i, 1))
           ($call slash_before (p, $call sub (i, 1))))
// `p` without the `/`s it ends with, but a lone `/`.
$decl trimmed $func ($decl p "")
  $if ($call C.and ($call lt (1, $call len (p)),
                    $call eq ($call byte (p, $call sub ($call len (p), 1)), 47)))
      ($call trimmed ($call slice (p, 0, $call sub ($call len (p), 1)))) p
// The last part of a path, `c` of `a/b/c` and of `a/b/c/`.
$decl base_name $func ($decl p0 "") {
  $decl p   $call trimmed (p0)
  $decl s   $call slash_before (p, $call len (p))
  $decl ret $call slice (p, $call add (s, 1), $call len (p))
}.ret
// The path of what holds it, `a/b` of `a/b/c`: `.` for a name alone and `/` for one under it.
$decl dir_name $func ($decl p0 "") {
  $decl p   $call trimmed (p0)
  $decl s   $call slash_before (p, $call len (p))
  $decl ret $if ($call lt (s, 0)) "." ($if ($call eq (s, 0)) "/" ($call slice (p, 0, s)))
}.ret
// The base name's extension with its `.`, `.mpl` of `a/b.mpl`; "" for none, and for a name
// that only starts with one, as `.profile` does.
$decl dot_before $func ($decl p "", $decl i 0)
  $if ($call lt (i, 1)) -1
      ($if ($call eq ($call byte (p, $call sub (i, 1)), 46)) ($call sub (i, 1))
           ($call dot_before (p, $call sub (i, 1))))
$decl ext $func ($decl p "") {
  $decl b   $call base_name (p)
  $decl d   $call dot_before (b, $call len (b))
  $decl ret $if ($call lt (0, d)) ($call slice (b, d, $call len (b))) ""
}.ret

// --------------------------------------------------------------- questions

// Whether the path names anything, a dangling link not counted.
$decl exists $func ($decl p "")
  $call eq ($call with_path (p, $func ($decl cp 0) $call c_access (cp, 0)), 0)
// Whether it names a directory, through links.
$decl is_dir $func ($decl p "") {
  $decl d   $call with_path (p, $func ($decl cp 0) $call c_opendir (cp))
  $decl ret $if ($call eq (d, 0)) false ($do ($call c_closedir (d)) true)
}.ret
$decl is_file $func ($decl p "") $if ($call exists (p)) ($call C.not ($call is_dir (p))) false
// Whether it is a symbolic link, whatever the link names.
// Not through `with_path`: a `$func` capturing the buffer, passed as a value, keeps its
// environment on the heap, and nothing frees it.
$decl is_link $func ($decl p "") {
  $decl b   $call raw_alloc (1)
  $decl cp  $call I.c_path (p)
  $decl n   $call c_readlink (cp, b, 1)
  $decl fc  $call raw_free (cp)
  $decl fb  $call raw_free (b)
  $decl ret $call C.not ($call lt (n, 0))
}.ret
// A file's size in bytes, through links; `none` for a directory or what cannot be opened.
$decl size $func ($decl p "")
  $if ($call is_dir (p)) none {
    $decl fd   $call with_path (p, $func ($decl cp 0) $call I.c_open (cp, 0))
    $decl n    $if ($call lt (fd, 0)) -1 ($call c_lseek (fd, 0, seek_end))
    $decl fc   $if ($call lt (fd, 0)) 0 ($call I.c_close (fd))
    $decl ret2 $if ($call lt (n, 0)) none ($call C.some (n))
  }.ret2

// -------------------------------------------------------------- directories

// A directory's entry: its name, and whether it is a directory itself (through a link).
$decl entry $func ($decl n "", $decl d C.bool) { $decl name n  $decl dir d }
$decl entries $specialize L.list ($call entry ("", false))
// `list_dir`'s answer split, from byte `i`, the name in progress from `from`; a directory's
// ends with `/`. Each step a tail call, so a directory of any size is a loop (§7.7).
$decl entry_at $func ($decl s "", $decl from 0, $decl i 0) {
  $decl d   $call C.and ($call lt (from, i), $call eq ($call byte (s, $call sub (i, 1)), 47))
  $decl ret $call entry ($call slice (s, from, $if d ($call sub (i, 1)) i), d)
}.ret
$decl split_go $func ($decl s "", $decl i 0, $decl from 0, $decl acc ($call entries.empty ()))
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 0))
           ($call split_go (s, $call add (i, 1), $call add (i, 1),
                $call acc.push ($call entry_at (s, from, i))))
           ($call split_go (s, $call add (i, 1), from, acc)))
      ($call acc.reverse ())
// The entries of a directory, sorted bytewise by name, `.` and `..` and a name that is not
// UTF-8 left out (§3.1); `none` when it cannot be read as one.
$decl list $func ($decl p "") {
  $decl l   $call list_dir (p)
  $decl ret $match l ($case {$prop tag "some"} $call C.some ($call split_go (l.v, 0, 0,
                                                                 $call entries.empty ())),
                      $case l none)
}.ret
// The names alone, empty when it cannot be read.
$decl names_go $func ($decl xs ($call entries.empty ()), $decl acc ($call strs.empty ()))
  $if ($call xs.is_empty ()) ($call acc.reverse ())
      ($call names_go ($call xs.rest (), $call acc.push (($call xs.head ()).name)))
$decl names $func ($decl p "") {
  $decl l   $call list (p)
  $decl ret $match l ($case {$prop tag "some"} $call names_go (l.v, $call strs.empty ()),
                      $case l $call strs.empty ())
}.ret

// A walk frees what it makes as it goes — each listing, each directory's path — so what it
// answers is all it leaves: the paths, each the caller's, and the list's cells (`free_paths`).
$decl free_str $func ($decl x "") $call raw_free ($call $primitives.str_ptr (x))
$decl ends_with $func ($decl s "", $decl t "")
  $if ($call lt ($call len (s), $call len (t))) false
      ($call eq_str ($call slice (s, $call sub ($call len (s), $call len (t)), $call len (s)), t))
$fwd walk_dir
// The entry of `dir`'s listing `s` from byte `from` to its NUL at `i` taken into `acc` (newest
// first), `ds` being `dir/`: a directory is walked, not listed, unless it is a link, which is
// listed and not followed, as `find` does; a name starting with `.` is passed over unless
// `hidden`, and a file — or a link — whose name does not end with `suffix`.
$decl walk_down $func ($decl p "", $decl hidden C.bool, $decl suffix "",
                       $decl acc ($call strs.empty ())) {
  $decl r   $call walk_dir (p, hidden, suffix, acc)
  $decl f   $call free_str (p)
  $decl ret r
}.ret
$decl walk_ent $func ($decl ds "", $decl s "", $decl from 0, $decl i 0, $decl hidden C.bool,
                      $decl suffix "", $decl acc ($call strs.empty ())) {
  $decl d    $call C.and ($call lt (from, i), $call eq ($call byte (s, $call sub (i, 1)), 47))
  $decl nm   $call slice (s, from, $if d ($call sub (i, 1)) i)
  $decl ok   $call ends_with (nm, suffix)
  $decl keep $if ($if hidden false ($call eq ($call byte (nm, 0), 46))) false ($call C.or (d, ok))
  $decl p    $if keep ($call concat (ds, nm)) ""
  $decl down $if ($call C.and (keep, d)) ($call C.not ($call is_link (p))) false
  $decl ret  $if down ($call walk_down (p, hidden, suffix, acc))
                 ($if ($call C.and (keep, ok)) ($call acc.push (p))
                      ($if keep ($do ($call free_str (p)) acc) acc))
}.ret
$decl walk_buf $func ($decl ds "", $decl s "", $decl i 0, $decl from 0, $decl hidden C.bool,
                      $decl suffix "", $decl acc ($call strs.empty ()))
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 0))
           ($call walk_buf (ds, s, $call add (i, 1), $call add (i, 1), hidden, suffix,
                            $call walk_ent (ds, s, from, i, hidden, suffix, acc)))
           ($call walk_buf (ds, s, $call add (i, 1), from, hidden, suffix, acc)))
      acc
$decl walk_dir $func ($decl dir "", $decl hidden C.bool, $decl suffix "",
                      $decl acc ($call strs.empty ())) {
  $decl l   $call list_dir (dir)
  $decl ret $match l (
    $case {$prop tag "some"} {
      $decl ds   $call concat (dir, "/")
      $decl r    $call walk_buf (ds, l.v, 0, 0, hidden, suffix, acc)
      $decl f1   $call free_str (ds)
      // `list_dir` allocates even an empty listing.
      $decl f2   $call free_str (l.v)
      $decl ret2 r
    }.ret2,
    $case l acc)
}.ret
// Every file under `dir` whose name ends with `suffix`, at any depth, each as `dir/…/name`,
// in the order of the sorted listings: a directory's files where its name falls. A link to a
// directory is a file here. Hidden names (from `.`) are passed over unless `hidden`.
$decl walk_with $func ($decl dir "", $decl hidden C.bool, $decl suffix "") {
  $decl xs  $call walk_dir (dir, hidden, suffix, $call strs.empty ())
  $decl ret $call strs.of ($call strs.cell.rev_free (xs.cells, strs.nil))
}.ret
$decl walk $func ($decl dir "", $decl hidden C.bool) $call walk_with (dir, hidden, "")
// A walk's answer given back, paths and cells.
$decl free_each $func ($decl xs ($call strs.empty ()))
  $if ($call xs.is_empty ()) ()
      ($do ($call free_str ($call xs.head ())) ($call free_each ($call xs.rest ())))
$decl free_paths $func ($decl xs ($call strs.empty ()))
  $do ($call free_each (xs)) ($call xs.free ())

// One directory, its parent already there; one that is a directory already is no failure.
$decl make_dir $func ($decl p "") {
  $decl r   $call answer_of (p, $func ($decl cp 0) $call c_mkdir (cp, 511))
  $decl ret $match r (
    $case {$prop tag "err"} $if ($call C.and ($call eq (r.e, e_exist), $call is_dir (p))) O.done r,
    $case r r)
}.ret
// A directory and every one above it that is missing.
$decl make_dirs $func ($decl p "")
  $if ($call C.or ($call eq ($call len (p), 0), $call is_dir (p))) O.done {
    $decl up   $call dir_name (p)
    $decl r    $if ($call eq_str (up, p)) O.done ($call make_dirs (up))
    $decl ret2 $match r ($case {$prop tag "err"} r, $case r ($call make_dir (p)))
  }.ret2

// ------------------------------------------------------------------ removing

// A file, or a link, never what it names.
$decl remove $func ($decl p "") $call answer_of (p, $func ($decl cp 0) $call c_unlink (cp))
// An empty directory.
$decl remove_dir $func ($decl p "") $call answer_of (p, $func ($decl cp 0) $call c_rmdir (cp))
$fwd remove_all
$decl remove_each $func ($decl dir "", $decl xs ($call strs.empty ()))
  $if ($call xs.is_empty ()) ()
      ($do ($call remove_all ($call join (dir, $call xs.head ())))
           ($call remove_each (dir, $call xs.rest ())))
// What the path names and, for a directory, everything under it; a link is removed and not
// followed. Its answer is the last step's: a directory that kept something cannot be removed.
$decl remove_all $func ($decl p "") {
  $decl r   $call remove (p)
  $decl ret $match r (
    $case {$prop tag "err"}
      // Linux says EISDIR for a directory; POSIX allows EPERM.
      $if ($call C.or ($call eq (r.e, e_isdir), $call eq (r.e, e_perm)))
          ($do ($call remove_each (p, $call names (p))) ($call remove_dir (p))) r,
    $case r r)
}.ret

// `from` renamed `to`, replacing a file there; within one file system.
$decl rename $func ($decl from "", $decl to "") {
  $decl ca  $call I.c_path (from)
  $decl cb  $call I.c_path (to)
  $decl rc  $call c_rename (ca, cb)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl fa  $call raw_free (ca)
  $decl fb  $call raw_free (cb)
  $decl ret $call O.answer (rc, e)
}.ret
