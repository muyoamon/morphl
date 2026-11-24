// morphl-lsp: a language server for morphl over stdio (LSP 3.17), reporting diagnostics.
//
//   mplc lsp/morphl_lsp.mpl -L . -L stage1 -o zig-out/bin/morphl-lsp      (`zig build lsp`)
//
// The editor opens a document and the server checks it as it changes — parse and inference,
// §9.1's `parse` and `infer`, on the editor's text rather than the file's — and publishes what
// the checker says. `$import`s resolve as `mplc`'s do: beside the file, then each root, which
// are the workspace's root folder and `initializationOptions.roots` (relative to the root).
//
// **Each check is a process of its own.** The compiled runtime frees nothing a program does
// not `$free` (§7.6), and the checker's work is nearly all garbage, so a server that checked in
// its own process would grow by every check it ran. So the server is two programs in one
// binary: with `--check <buffer> <path> <out> [roots…]` it checks the text in `<buffer>` as if
// it were the file `<path>` and writes the diagnostics to `<out>` as JSON; with no arguments it
// is the server, which runs itself that way through §8's `run` — `/proc/self/exe`, so Linux —
// and reads the answer back. What the server itself keeps is the documents' latest text.
//
// A position is a line and a UTF-16 column (LSP's default encoding); the checker's columns are
// bytes, so each is converted against the document's text. A diagnostic carries a start and
// the server widens it to the token there. One raised in another file — an imported module,
// or a `$template`'s body checked where it is used (§10.7) — is shown at the top of the
// document, naming where it is.

$decl C  $import "compiler"
$decl Pa $import "parser"
$decl Co $import "std/core"
$decl F  $import "std/fmt"
$decl Fs $import "std/fs"
$decl I  $import "std/io"
$decl J  $import "std/json"
$decl Lx $import "lexer"
$decl Pr $import "prelude"
$decl M  $import "std/map"
$decl O  $import "std/os"
$decl P  $import "std/proc"
$decl S  $import "std/str"
$decl V  $import "std/vec"

$decl array $primitives.array

$decl c_unlink $extern "int unlink(const char *)" $func ($decl p 0) 0
$decl c_poll   $extern "int poll(void *, unsigned long, int)"
                 $func ($decl fds 0, $decl n 0, $decl timeout 0) 0
$decl c_lseek  $extern "long lseek(int, long, int)" $func ($decl fd 0, $decl off 0, $decl wh 0) 0

$decl argv   $call args ()
$decl nargv  $call alen (argv)
$decl arg_at $func ($decl i 0) $if ($call lt (i, nargv)) ($call Co.sval ($call at (argv, i))) ""

// §9's interface cache for the children: under `$XDG_RUNTIME_DIR/morphl-lsp-cache`, made if
// it is not there, so a module that did not change since the last check is read rather than
// typed — most of a check of a file importing the compiler. The directory is this binary's
// (`C.cache_for`, which removes every other's): a rebuilt server never reads what an older
// one stored. None without `$XDG_RUNTIME_DIR`: `/tmp` is shared, and a stored interface is
// trusted as the module's type.
$decl cache_in $func ($decl rt "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (rt)
  $decl w2  $call t.write ("/morphl-lsp-cache")
  // `$XDG_RUNTIME_DIR` is the user's alone, so what is made inside it is too.
  $decl ret $call C.cache_for ($call S.copy_out ($call t.view ()))
}.ret
$decl cache_find $func () {
  $decl rt  $call O.get_or ("XDG_RUNTIME_DIR", "")
  $decl ret $if ($call eq_str (rt, "")) "" ($call cache_in (rt))
}.ret
// The server finds it once and hands it to its children in `$MORPHL_LSP_CACHE`, so a child
// does not sum the binary again; a child run by hand finds it itself.
$decl cache_var "MORPHL_LSP_CACHE"
$decl cache_dir $func () {
  $decl v   $call O.get_or (cache_var, "")
  $decl ret $if ($call eq_str (v, "")) ($call cache_find ()) v
}.ret
$decl cache_export $func () {
  $decl d   $call cache_find ()
  $decl r   $call O.set (cache_var, d)
  $decl ret ()
}.ret

// ---------------------------------------------------------------- the checker

// The arguments from `i` on, as `C.parse`'s search roots.
$decl roots_from $func ($decl i 0, $decl acc Pa.pstrs.node)
  $if ($call lt (i, nargv))
      ($call roots_from ($call add (i, 1), $call Pa.pstrs.cons ($call arg_at (i), acc)))
      ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil))

// A diagnostic as `{line, col, file, msg}`: `line` and `col` count from 1, `col` in bytes, and
// both are 0 for one with no position. A diagnostic with no file is the checked file's.
$decl diag_obj $func ($decl d ($call Pa.diag ("", 0, 0, "")), $decl path "") {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("line", $call J.num (d.line))
  $decl w2  $call o.put ("col", $call J.num (d.col))
  $decl w3  $call o.put ("file", $call J.str ($if ($call eq_str (d.file, "")) path d.file))
  $decl w4  $call o.put ("msg", $call J.str (d.msg))
  $decl ret $call o.build ()
}.ret
// A builder's type, for a parameter taking one: `std/json`'s builders are constructors, made
// where they are used and lent to what fills them.
$decl abuild $call J.array_of ()
$decl obuild $call J.object ()
$decl diags_json $func ($decl ds Pa.diags.node, $decl path "", $decl a abuild) $match ds (
  $case {$prop tag "cons"}
    $do ($call a.push ($call diag_obj (ds.head, path))) ($call diags_json (ds.tail, path, a)),
  $case ds ()
)

$decl check_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call Co.or_else ($call I.read ($call arg_at (1)), "")
  $decl t    $call C.infer ($call C.cached ($call C.parse (src, path,
                 $call roots_from (4, Pa.pstrs.nil)), $call cache_dir ()))
  $decl a    $call J.array_of ()
  $decl w    $call diags_json (t.diagnostics, path, a)
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret  ()
}.ret

// `--index <buffer> <path> <out> <line> <roots…>`: what hover and go-to-definition read, the
// names read or bound on line `<line>` (from 1) of the buffer with their types and their
// definitions (`C.infer_index`), written to `<out>` as a JSON array of the checker's
// tab-separated entries. One line, so a request costs about what a check does and the server
// keeps nothing of it: the compiled runtime frees nothing a program does not `$free`.
$decl uses_json $func ($decl us C.I.strs.node, $decl a abuild) $match us (
  $case {$prop tag "cons"}
    $do ($call a.push ($call J.str (us.head))) ($call uses_json ($call C.I.strs.val (us.tail), a)),
  $case us ()
)
$decl index_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call Co.or_else ($call I.read ($call arg_at (1)), "")
  $decl line $call Co.or_else ($call str_to_int ($call arg_at (4)), 0)
  $decl t    $call C.infer_index ($call C.cached ($call C.parse (src, path,
                 $call roots_from (5, Pa.pstrs.nil)), $call cache_dir ()), line)
  $decl a    $call J.array_of ()
  $decl w    $call uses_json (t.uses, a)
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret  ()
}.ret

// ------------------------------------------------------------------ the state

$decl docs_t $specialize M.map ("", "")
$decl docs   $call docs_t.new (S.less)
// The open documents changed since their last check, checked once the input is quiet: a
// check of a large file takes most of a second, and one per keystroke, each before the next
// message is read, left a request waiting behind every one (lsp/README.md).
$decl dirty  $call docs_t.new (S.less)
$decl st {
  $decl down  $mut $alloc $union (false, true)
  $decl roots $mut $alloc Pa.pstrs.node
  // The workspace's root folder, which rename searches for the files a name is used in.
  $decl base  $mut $alloc ""
}

// Where workspace symbols' `--wsym` child finds the open documents, one file each (`ws_docs`;
// every other child reads its document on stdin): in `$XDG_RUNTIME_DIR`, which only its user
// can reach, since a name another user could guess and link elsewhere would have `write_file`
// write through the link; `/tmp` when it is not set.
$decl tmp_dir $call O.get_or ("XDG_RUNTIME_DIR", "/tmp")
// `<dir>/morphl-lsp-<pid><ext>`.
$decl tmp_name $func ($decl ext "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (tmp_dir)
  $decl w2  $call t.write ("/morphl-lsp-")
  $decl w3  $call F.int (t, $call O.pid ())
  $decl w4  $call t.write (ext)
  $decl ret $call S.copy_out ($call t.view ())
}.ret

// The path's NUL-ended copy is given back after the call, as `std/io` does its own.
$decl unlink $func ($decl p "") {
  $decl cp  $call I.c_path (p)
  $decl rc  $call c_unlink (cp)
  $decl ret $call $primitives.raw_free (cp)
}.ret

// ----------------------------------------------------------- reading messages
//
// A message is headers, a blank line and `Content-Length` bytes of JSON. The input is read
// into `carry`, and what is read past a message is kept there for the next one: the messages
// before `cpos` are read, and `carry` is emptied when it holds no more, or moved down once
// `cpos` passes 64 KiB, so it holds about a read and the message in it: input read whole from a
// file is rarely drained at a message's end, and moving it down at 1 MiB grew `carry` to that.
// Copying what follows each message out and back in made a burst of small messages keep up to
// 64 KiB each, since the compiled runtime frees no `Str`.

$decl carry $call S.text ()
$decl cpos  $mut $alloc 0

// ------------------------------------------------------------ deferred checks
//
// Whether more input is waiting: what was read past the last message, or fd 0 readable now,
// asked of `poll` with no wait. Its `struct pollfd` is one 8-byte cell — `fd` 0 in its first
// four bytes, `events` POLLIN (1) in the short after — so `events` is 2^32 in it on a
// little-endian machine and 2^16 on a big-endian one (`O.little_endian`).
$decl pfd    $mut $alloc $if O.little_endian 4294967296 65536
$decl waiting $func ()
  $if ($call lt (cpos, $call carry.size ())) true
      ($call lt (0, $call c_poll ($call $primitives.box_ptr (pfd), 1, 0)))
// A recording — stdin a file, as `zig build test-lsp` plays one — is checked as each change
// arrives, so its replies are a function of the messages alone: a file is always readable,
// and an editor's pipe is not seekable.
$decl seekable $call Co.not ($call lt ($call c_lseek (0, 0, 1), 0))

// Up to 64 KiB of the input at a time, read into memory of the server's own and copied into
// `carry` from there: `std/io`'s reader answers each chunk as a `Str` of its own, which the
// compiled runtime never frees, so every byte the editor sent was kept once. What is read may
// end inside a code point, which `carry` holds as bytes; a message's body is checked as UTF-8
// when it is copied out.
$decl inbuf  $call $primitives.raw_alloc (65536)
$decl e_intr 4

// A `Str` of the server's own given back: a document's text, a message's body, anything copied
// out (`S.copy_out`) or read (`I.read`), all the root's raw memory. An empty one is skipped,
// since it may be a literal's.
$decl release $func ($decl t "")
  $if ($call eq ($call len (t), 0)) () ($call $primitives.raw_free ($call $primitives.str_ptr (t)))
// `uri_path (uri)`'s answer given back: it is `uri` itself for no `file:` URI.
$decl release_path $func ($decl p "", $decl uri "")
  $if ($call eq ($call $primitives.str_ptr (p), $call $primitives.str_ptr (uri))) ()
      ($call release (p))
// A file's text, the server's own, to give back with `release`; "" when it cannot be read. An
// empty file's buffer is given back here, since `release` skips an empty `Str`.
$decl read_text $func ($decl p "") {
  $decl r   $call I.read (p)
  $decl ret $match r (
    $case {$prop tag "some"}
      $if ($call eq ($call len (r.v), 0))
          ($do ($call $primitives.raw_free ($call $primitives.str_ptr (r.v))) "") r.v,
    $case r "")
}.ret

// A `Pa.pstrs` list's cells given back, as `std/list`'s `free` gives its own (the cells are
// laid out alike: each tail an `$alloc` of the root's) — and the first `own` strings with them,
// which are the server's (`int_to_str`'s, say). Nothing may use the list after, nor a list
// `cons`ed onto it. `rev_free` is `reverse` freeing the cells it reads.
$fwd strs_free
$decl strs_free_at $func ($decl xs Pa.pstrs.node, $decl a 0, $decl own 0)
  $do ($call $primitives.raw_free (a)) ($call strs_free (xs, own))
$decl strs_free $func ($decl xs Pa.pstrs.node, $decl own 0) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call lt (0, own)) ($call release (xs.head)) ())
        ($call strs_free_at ($call Pa.pstrs.val (xs.tail), $call $primitives.box_ptr (xs.tail),
            $call sub (own, 1))),
  $case xs ()
)
$fwd strs_rev_free
$decl strs_rev_free_at $func ($decl xs Pa.pstrs.node, $decl a 0, $decl acc Pa.pstrs.node)
  $do ($call $primitives.raw_free (a)) ($call strs_rev_free (xs, acc))
$decl strs_rev_free $func ($decl xs Pa.pstrs.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call strs_rev_free_at ($call Pa.pstrs.val (xs.tail), $call $primitives.box_ptr (xs.tail),
        $call Pa.pstrs.cons (xs.head, acc)),
  $case xs acc
)
// A copy of `s` of the server's own, for what is kept past the message `s` is part of.
$decl own $func ($decl s "")
  $call Co.or_else ($call $primitives.str_from_ptr ($call $primitives.str_ptr (s), $call len (s)),
                    "")

// More of the input added to `carry`; `false` at its end or a failure.
$decl more $func () {
  $decl n   $call I.c_read (0, inbuf, 65536)
  $decl ret $if ($call lt (0, n)) ($do ($call carry.write ($call $primitives.view (inbuf, n))) true)
      ($if ($call Co.and ($call lt (n, 0), $call eq ($call errno (), e_intr))) ($call more ())
           false)
}.ret

// Where the headers end (the blank line's offset), or -1 at the end of the input.
$decl read_head $func () {
  $decl f   $call S.find ($call carry.view (), "\u{d}\n\u{d}\n", cpos)
  $decl ret $match f (
    $case {$prop tag "some"} f.v,
    $case f $if ($call more ()) ($call read_head ()) -1)
}.ret

// Whether `h` starts with `k` from byte `i`, an ASCII capital in `h` read as small, as header
// names are compared (RFC 9110); `k` is small already.
$decl small $func ($decl c 0)
  $if ($call Co.and ($call lt (64, c), $call lt (c, 91))) ($call add (c, 32)) c
$decl starts_nocase $func ($decl h "", $decl k "", $decl i 0)
  $if ($call lt (i, $call len (k)))
      ($if ($call lt (i, $call len (h)))
           ($if ($call eq ($call small ($call byte (h, i)), $call byte (k, i)))
                ($call starts_nocase (h, k, $call add (i, 1))) false)
           false)
      true

// The `Content-Length` among the header lines, or 0.
$decl length_of $func ($decl hs ($call S.split ("", "\n")).cells) $match hs (
  $case {$prop tag "cons"} {
    $decl h    $call S.trim (hs.head)
    $decl k    "content-length:"
    $decl ret2 $if ($call starts_nocase (h, k, 0))
                   ($call Co.or_else ($call str_to_int ($call S.trim ($call slice (h,
                       $call len (k), $call len (h)))), 0))
                   ($call length_of ($call S.cl.val (hs.tail)))
  }.ret2,
  $case hs 0
)

// The input read into `carry` until it holds `need` bytes; `false` if it ends first.
$decl fill $func ($decl need 0)
  $if ($call lt ($call carry.size (), need)) ($if ($call more ()) ($call fill (need)) false) true

// `carry` with the messages before `k` read: emptied when nothing follows them, moved down
// when they pass 64 KiB, and otherwise only `cpos` moved.
$decl consumed $func ($decl k 0)
  $if ($call eq (k, $call carry.size ())) ($do ($call carry.clear ()) ($set cpos 0))
  ($if ($call lt (k, 65536)) ($set cpos k) {
    // Through a frame text, which copies bytes and frees its buffer: the rest may end inside
    // a code point, which a `Str` may not.
    $decl rest $call S.text ()
    $decl w1   $call rest.write ($call S.slice ($call carry.view (), k, $call carry.size ()))
    $decl c    $call carry.clear ()
    $decl w2   $call carry.write ($call rest.view ())
    $decl ret  $set cpos 0
  }.ret)

// The next message's body, or `none` at the end of the input, copied out of `carry`; `serve`
// gives it back once it is answered.
$decl read_message $func () {
  $decl h   $call read_head ()
  $decl ret $if ($call lt (h, 0)) none {
    // Read in place: `carry` does not change before the headers are read.
    $decl hd   $call S.raw_str ($call S.slice ($call carry.view (), cpos, h))
    $decl hs   $call S.split (hd, "\n")
    $decl n    $call Co.max ($call length_of (hs.cells), 0)
    $decl fh   $call hs.free ()
    $decl need $call add (h, $call add (4, n))
    $decl ret2 $if ($call fill (need)) {
        $decl body $call S.copy_out ($call S.slice ($call carry.view (), $call add (h, 4), need))
        $decl c    $call consumed (need)
        $decl ret3 $call Co.some (body)
      }.ret3 none
  }.ret2
}.ret

// ----------------------------------------------------------- writing messages

// A message: its body written first, since the header gives its length.
$decl send $func ($decl v J.null) {
  $decl body $call S.text ()
  $decl wb   $call J.write (body, v)
  $decl head $call S.text ()
  $decl h1   $call head.write ("Content-Length: ")
  $decl h2   $call F.int (head, $call body.size ())
  $decl h3   $call head.write ("\u{d}\n\u{d}\n")
  $decl w1   $call print ($call S.raw_str ($call head.view ()))
  $decl w2   $call print ($call S.raw_str ($call body.view ()))
  $decl f    $call I.stdout.flush ()
  $decl ret  ()
}.ret

// A message's first member, put into the builder made for it.
$decl envelope $func ($decl o obuild) $call o.put ("jsonrpc", $call J.str ("2.0"))
// A reply, and its tree given back once sent — all but `id`, which is the request's and goes
// with it. So a result may hold no part of the request, nor one subtree twice.
$decl respond $func ($decl id J.null, $decl result J.null) {
  $decl o   $call J.object ()
  $decl e0  $call envelope (o)
  $decl w1  $call o.put ("id", id)
  $decl w2  $call o.put ("result", result)
  $decl v   $call o.build ()
  $decl s   $call send (v)
  $decl f1  $call J.free (result)
  $decl ret $call J.free_top (v)
}.ret
$decl respond_err $func ($decl id J.null, $decl code 0, $decl msg "") {
  $decl e   $call J.object ()
  $decl e1  $call e.put ("code", $call J.num (code))
  $decl e2  $call e.put ("message", $call J.str (msg))
  $decl ev  $call e.build ()
  $decl o   $call J.object ()
  $decl e0  $call envelope (o)
  $decl w1  $call o.put ("id", id)
  $decl w2  $call o.put ("error", ev)
  $decl v   $call o.build ()
  $decl s   $call send (v)
  $decl f1  $call J.free (ev)
  $decl ret $call J.free_top (v)
}.ret
// A notification, and its tree given back once sent: `params` too, which is the server's own
// and in nothing else.
$decl notify $func ($decl method "", $decl params J.null) {
  $decl o   $call J.object ()
  $decl e0  $call envelope (o)
  $decl w1  $call o.put ("method", $call J.str (method))
  $decl w2  $call o.put ("params", params)
  $decl v   $call o.build ()
  $decl s   $call send (v)
  $decl ret $call J.free (v)
}.ret

// --------------------------------------------------------------- positions

// The two hex digits at `i` of `s` as a number, or -1.
$decl hex2 $func ($decl s "", $decl i 0)
  $if ($call lt ($call len (s), $call add (i, 2))) -1 {
    $decl hi   $call J.hex_val ($call byte (s, i))
    $decl lo   $call J.hex_val ($call byte (s, $call add (i, 1)))
    $decl ret2 $if ($call Co.or ($call lt (hi, 0), $call lt (lo, 0))) -1
                   ($call add ($call mul (hi, 16), lo))
  }.ret2

// The byte the escape `%XX` at `i` stands for, or -1 when there is none there.
$decl esc_byte $func ($decl s "", $decl i 0)
  $if ($call Co.and ($call lt (i, $call len (s)), $call eq ($call byte (s, i), 37)))
      ($call hex2 (s, $call add (i, 1))) -1

// A URI's escapes are bytes (RFC 3986), and a `Str` is UTF-8 (§3.1): a code point past
// U+007F is the escapes of its encoding, one lead byte and its continuation bytes, which
// `utf8_at` reads back from the escape after the lead, `k` still to come. `{cp, next}`, the
// code point and where its last escape ends, or `cp` -1 when a continuation byte is not one.
$decl utf8_go $func ($decl s "", $decl i 0, $decl k 0, $decl acc 0)
  $if ($call eq (k, 0)) { $decl cp acc  $decl next i } {
    $decl c    $call esc_byte (s, i)
    $decl ret2 $if ($call Co.and ($call lt (127, c), $call lt (c, 192)))
                   ($call utf8_go (s, $call add (i, 3), $call sub (k, 1),
                                   $call add ($call mul (acc, 64), $call sub (c, 128))))
                   { $decl cp -1  $decl next i }
  }.ret2
// The code point whose lead byte `c` is the escape at `i`, or `cp` -1 when the escapes from
// there are not a well-formed encoding of one: a stray continuation byte, a lead with too
// few after it, more bytes than the code point needs, a surrogate, or past U+10FFFF.
$decl utf8_at $func ($decl s "", $decl i 0, $decl c 0) {
  $decl w   $if ($call lt (c, 194)) 0 ($if ($call lt (c, 224)) 2
                ($if ($call lt (c, 240)) 3 ($if ($call lt (c, 245)) 4 0)))
  $decl lo  $if ($call eq (w, 2)) 128 ($if ($call eq (w, 3)) 2048 65536)
  $decl r   $if ($call eq (w, 0)) { $decl cp -1  $decl next i }
                ($call utf8_go (s, $call add (i, 3), $call sub (w, 1),
                    $call band (c, $if ($call eq (w, 2)) 31 ($if ($call eq (w, 3)) 15 7))))
  $decl ok  $call Co.and ($call Co.not ($call lt (r.cp, lo)),
                $call Co.and ($call lt (r.cp, 1114112),
                    $call Co.not ($call Co.and ($call lt (55295, r.cp), $call lt (r.cp, 57344)))))
  $decl ret $if ok r { $decl cp -1  $decl next i }
}.ret

// The file a `file://` URI names, with its `%XX` escapes decoded; anything else as it is,
// an escape that does not stand for UTF-8 included.
$decl unescape_go $func ($decl s "", $decl i 0, $decl start 0, $decl b S.proto_text)
  $if ($call lt (i, $call len (s))) {
    $decl c    $call esc_byte (s, i)
    $decl u    $if ($call lt (127, c)) ($call utf8_at (s, i, c))
                   { $decl cp c  $decl next $call add (i, 3) }
    $decl ret2 $if ($call lt (u.cp, 0)) ($call unescape_go (s, $call add (i, 1), start, b))
        ($do ($call b.write ($call slice (s, start, i)))
             ($do ($call b.code (u.cp)) ($call unescape_go (s, u.next, u.next, b))))
  }.ret2
      ($call b.write ($call slice (s, start, i)))
$decl uri_path $func ($decl uri "")
  $if ($call S.starts_with (uri, "file://")) {
      $decl t    $call S.text ()
      $decl w    $call unescape_go ($call slice (uri, 7, $call len (uri)), 0, 0, t)
      $decl ret2 $call S.copy_out ($call t.view ())
    }.ret2
      uri

// The byte where line `l` (from 1) starts, and where the line at `i` ends.
$decl c_nl 10
$decl line_start $func ($decl s "", $decl l 0, $decl i 0)
  $if ($call Co.or ($call lt (l, 2), $call Co.not ($call lt (i, $call len (s))))) i
      ($call line_start (s, $if ($call eq ($call byte (s, i), c_nl)) ($call sub (l, 1)) l,
                         $call add (i, 1)))
$decl line_end $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), c_nl)) i ($call line_end (s, $call add (i, 1)))) i

// A token ends at white space or punctuation.
$decl is_delim $func ($decl c 0)
  $if ($call S.is_space (c)) true
  ($if ($call eq (c, 40)) true ($if ($call eq (c, 41)) true ($if ($call eq (c, 44)) true
  ($if ($call eq (c, 123)) true ($if ($call eq (c, 125)) true ($call eq (c, 34)))))))
$decl tok_end $func ($decl s "", $decl i 0, $decl e 0)
  $if ($call lt (i, e))
      ($if ($call is_delim ($call byte (s, i))) i ($call tok_end (s, $call add (i, 1), e))) i

// The UTF-16 units the bytes `i` to `e` of `s` take: a code point beyond U+FFFF takes two,
// and a byte continuing a code point none.
$decl units_of $func ($decl b 0)
  $if ($call lt (b, 128)) 1 ($if ($call lt (b, 192)) 0 ($if ($call lt (b, 240)) 1 2))
$decl units $func ($decl s "", $decl i 0, $decl e 0, $decl acc 0)
  $if ($call lt (i, e))
      ($call units (s, $call add (i, 1), e, $call add (acc, $call units_of ($call byte (s, i)))))
      acc

$decl position $func ($decl l 0, $decl ch 0) {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("line", $call J.num (l))
  $decl w2  $call o.put ("character", $call J.num (ch))
  $decl ret $call o.build ()
}.ret
$decl range $func ($decl a J.null, $decl b J.null) {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("start", a)
  $decl w2  $call o.put ("end", b)
  $decl ret $call o.build ()
}.ret

// The range of the token at line `l`, byte column `c` (both from 1) of `text`; a position
// past the end of its line is that line's end, and one with no line the document's start.
$decl token_range $func ($decl text "", $decl l 0, $decl c 0)
  $if ($call lt (l, 1)) ($call range ($call position (0, 0), $call position (0, 0))) {
    $decl ls   $call line_start (text, l, 0)
    $decl le   $call line_end (text, ls)
    $decl sb0  $call Co.min ($call add (ls, $call Co.max ($call sub (c, 1), 0)), le)
    $decl te   $call tok_end (text, sb0, le)
    $decl tb   $if ($call Co.and ($call eq (te, sb0), $call lt (sb0, le)))
                   ($call Co.min ($call add (sb0, $call S.width ($call byte (text, sb0))), le)) te
    $decl ret2 $call range ($call position ($call sub (l, 1), $call units (text, ls, sb0, 0)),
                            $call position ($call sub (l, 1), $call units (text, ls, tb, 0)))
  }.ret2

// ---------------------------------------------------------------- checking

$decl diagnostic $func ($decl r J.null, $decl msg "") {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("range", r)
  $decl w2  $call o.put ("severity", $call J.num (1))
  $decl w3  $call o.put ("source", $call J.str ("morphl"))
  $decl w4  $call o.put ("message", $call J.str (msg))
  $decl ret $call o.build ()
}.ret

// A diagnostic raised in another file, as `file:line:col: msg`, or `file: msg` with no line.
$decl elsewhere $func ($decl file "", $decl l 0, $decl c 0, $decl msg "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (file)
  $decl w2  $if ($call lt (0, l))
                ($do ($call t.write (":"))
                     ($do ($call F.int (t, l)) ($do ($call t.write (":")) ($call F.int (t, c))))) ()
  $decl w3  $call t.write (": ")
  $decl w4  $call t.write (msg)
  $decl ret $call S.copy_out ($call t.view ())
}.ret

// One checker diagnostic as LSP's, against the document `text` at `path`.
$decl lsp_diag $func ($decl d J.null, $decl path "", $decl text "") {
  $decl l    $call J.int_or ($call J.get (d, "line"), 0)
  $decl c    $call J.int_or ($call J.get (d, "col"), 0)
  $decl file $call J.str_or ($call J.get (d, "file"), path)
  $decl msg  $call J.str_or ($call J.get (d, "msg"), "")
  $decl ret  $if ($call eq_str (file, path))
      ($call diagnostic ($call token_range (text, l, c), msg))
      ($call diagnostic ($call token_range (text, 0, 0), $call elsewhere (file, l, c, msg)))
}.ret
$decl lsp_diags $func ($decl ds J.values.node, $decl path "", $decl text "", $decl a abuild)
  $match ds (
  $case {$prop tag "cons"}
    $do ($call a.push ($call lsp_diag (ds.head, path, text)))
        ($call lsp_diags (ds.tail, path, text, a)),
  $case ds ()
)

$decl put_at $func ($decl av $call array (0, ""), $decl i 0, $decl v "") {
  $decl c   $call at (av, i)
  $decl w   $set c v
  $decl ret ()
}.ret
$decl put_all $func ($decl av $call array (0, ""), $decl i 0, $decl xs Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call put_at (av, i, xs.head)) ($call put_all (av, $call add (i, 1), xs.tail)),
  $case xs ()
)
// `/proc/self/exe <mode> <buffer> <path> <out> <args…> <roots…>`, the mode `--check` or
// `--index`, which takes the line as its one argument. The buffer is the child's stdin and
// its answer its stdout, which `P.capture` writes and reads: no file is written per request.
$decl child_argv $func ($decl mode "", $decl path "", $decl more Pa.pstrs.node) {
  $decl rs  $call Pa.pstrs.val (st.roots)
  $decl nm  $call Pa.pstrs.length (more, 0)
  $decl av  $call array ($call add (5, $call add (nm, $call Pa.pstrs.length (rs, 0))), "")
  $decl w1  $call put_at (av, 0, "/proc/self/exe")
  $decl w2  $call put_at (av, 1, mode)
  $decl w3  $call put_at (av, 2, "/dev/stdin")
  $decl w4  $call put_at (av, 3, path)
  $decl w5  $call put_at (av, 4, "/dev/stdout")
  $decl w6  $call put_all (av, 5, more)
  $decl w7  $call put_all (av, $call add (5, nm), rs)
  $decl ret av
}.ret
// The child run over `text`: what it printed, the server's own (`release`), and its exit
// status — 128 plus the signal that ended it, as a shell reports one, or -1 when it could not
// be started. Its stderr and the arguments' array are given back.
$decl child_ran $func ($decl o "", $decl c 0) { $decl out o  $decl code c }
$decl run_child $func ($decl mode "", $decl path "", $decl text "", $decl more Pa.pstrs.node) {
  $decl av  $call child_argv (mode, path, more)
  $decl r   $call P.capture (av, text)
  $decl f   $call $primitives.raw_free ($call $primitives.array_ptr (av))
  $decl ret $match r (
    $case {$prop tag "ok"} {
      $decl fe   $call release (r.err)
      $decl st   r.status
      $decl ret2 $call child_ran (r.out, $match st (
                     $case {$prop tag "exited"} st.code,
                     $case {$prop tag "signaled"} $call add (128, st.sig)))
    }.ret2,
    $case r $call child_ran ("", -1))
}.ret

$decl failed_msg $func ($decl code 0) {
  $decl t   $call S.text ()
  $decl w1  $call t.write ("morphl-lsp: the checker failed (exit status ")
  $decl w2  $call F.int (t, code)
  $decl w3  $call t.write (")")
  $decl ret $call S.copy_out ($call t.view ())
}.ret

$decl publish $func ($decl uri "", $decl ds J.null) {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("uri", $call J.str (uri))
  $decl w2  $call o.put ("diagnostics", ds)
  $decl ret $call notify ("textDocument/publishDiagnostics", $call o.build ())
}.ret

// The diagnostics of `text` as the file `path`, published for `uri`: the checker's, or one
// saying it failed. What the checker wrote is given back after, and its tree: the reply holds
// its messages.
$decl check_text $func ($decl uri "", $decl path "", $decl text "") {
  $decl rc   $call run_child ("--check", path, text, Pa.pstrs.nil)
  $decl code rc.code
  // Nothing printed parses as no value, which is a failure too.
  $decl out  rc.out
  $decl got  $call J.parse (out)
  $decl a    $call J.array_of ()
  $decl w    $match got (
    $case {$prop tag "ok"} $call lsp_diags ($call J.items (got.v), path, text, a),
    $case got $call a.push ($call diagnostic ($call token_range (text, 0, 0),
        $call failed_msg (code))))
  $decl p    $call publish (uri, $call a.build ())
  $decl f1   $match got ($case {$prop tag "ok"} $call J.free_parsed (got.v, out), $case got ())
  $decl ret  $call release (out)
}.ret

$decl check_doc $func ($decl uri "") {
  $decl t   $call docs.get (uri)
  $decl ret $match t (
    $case {$prop tag "some"} {
      $decl p    $call uri_path (uri)
      $decl c    $call check_text (uri, p, t.v)
      $decl ret2 $call release_path (p, uri)
    }.ret2,
    $case t ())
}.ret
// A document to check: now, playing a recording; otherwise once the input is quiet, under the
// key `docs` holds, since `uri` is the message's and goes with it. One not open has nothing
// to check.
$decl to_check $func ($decl uri "") {
  $decl i   $call docs.slot (uri)
  $decl ret $if seekable ($call check_doc (uri))
      ($if ($call docs.holds (i, uri)) ($do ($call dirty.put ($call docs.key_at (i), "")) ()) ())
}.ret
$decl flush_go $func ($decl i 0)
  $if ($call lt (i, $call dirty.length ()))
      ($do ($call check_doc ($call dirty.key_at (i))) ($call flush_go ($call add (i, 1)))) ()
$decl flush $func () $do ($call flush_go (0)) ($call dirty.clear ())

// `--complete <buffer> <path> <out> <line> <col> <roots…>`: what could stand at line `<line>`,
// byte column `<col>` (both from 1) — the names in scope there, or after a `.` the target's
// members — that start with the word typed before it (`C.infer_complete`), written to
// `<out>` as a JSON array of `<name>\t<kind>\t<type>`. The word is replaced by a name no
// program binds, and the buffer checked with it; text being typed often does not parse, so
// when it does not, the line is replaced by that name alone, after the `a.b.` it follows.
$decl sentinel "mpl__cursor__"
$decl is_word $func ($decl c 0)
  $if ($call Co.or ($call Co.and ($call lt (96, c), $call lt (c, 123)),
                    $call Co.and ($call lt (64, c), $call lt (c, 91)))) true
      ($if ($call Co.and ($call lt (47, c), $call lt (c, 58))) true ($call eq (c, 95)))
// Where the run of word bytes (and, `dots`, dots) ending at `i` starts, not before `lo`.
$decl word_from $func ($decl s "", $decl i 0, $decl lo 0, $decl dots $union (false, true))
  $if ($call Co.and ($call lt (lo, i),
                     $call Co.or ($call is_word ($call byte (s, $call sub (i, 1))),
                         $call Co.and (dots, $call eq ($call byte (s, $call sub (i, 1)), 46)))))
      ($call word_from (s, $call sub (i, 1), lo, dots)) i
$decl word_end $func ($decl s "", $decl i 0, $decl e 0)
  $if ($call Co.and ($call lt (i, e), $call is_word ($call byte (s, i))))
      ($call word_end (s, $call add (i, 1), e)) i
$decl spliced $func ($decl a "", $decl b "", $decl c "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (a)
  $decl w2  $call t.write (b)
  $decl w3  $call t.write (c)
  $decl ret $call S.copy_out ($call t.view ())
}.ret
$decl parses $func ($decl p ($call C.parse ("", "", Pa.pstrs.nil)))
  $call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics))
$decl complete_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call read_text ($call arg_at (1))
  $decl l    $call Co.or_else ($call str_to_int ($call arg_at (4)), 1)
  $decl c    $call Co.or_else ($call str_to_int ($call arg_at (5)), 1)
  $decl rs   $call roots_from (6, Pa.pstrs.nil)
  $decl ls   $call line_start (src, l, 0)
  $decl le   $call line_end (src, ls)
  $decl cur  $call Co.min ($call add (ls, $call Co.max ($call sub (c, 1), 0)), le)
  $decl ws   $call word_from (src, cur, ls, false)
  $decl pre  $call slice (src, ws, cur)
  // What follows the cursor in the same word goes too.
  $decl tail $call word_end (src, cur, le)
  $decl p1   $call C.parse ($call spliced ($call slice (src, 0, ws), sentinel,
                 $call slice (src, tail, $call len (src))), path, rs)
  $decl cs   $call word_from (src, ws, ls, true)
  $decl p2   $call C.parse ($call spliced ($call slice (src, 0, ls),
                 $call spliced ($call slice (src, cs, ws), sentinel, ""),
                 $call slice (src, le, $call len (src))), path, rs)
  $decl cd   $call cache_dir ()
  $decl got  $if ($call parses (p1))
                 ($call C.infer_complete ($call C.cached (p1, cd), sentinel, pre))
                 ($if ($call parses (p2))
                      ($call C.infer_complete ($call C.cached (p2, cd), sentinel, pre))
                      C.I.strs.nil)
  $decl a    $call J.array_of ()
  $decl w    $call uses_json (got, a)
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret  ()
}.ret

// ------------------------------------------------------------------ the index

// What the children answered while a message is handled — each one's text and its tree — kept
// until the message is answered, since the reply holds slices of the text, and then given
// back (`give_back`, from `handle_text`).
$decl taken_t $mut $alloc J.strs.node
$decl taken_v $mut $alloc J.values.node
$decl take $func ($decl t "", $decl v J.null)
  $do ($set taken_t ($call J.cl.cons (t, $call J.cl.val (taken_t))))
      ($do ($set taken_v ($call J.vl.cons (v, $call J.vl.val (taken_v)))) ())
// `t` taken, and answered: a string of the server's that something of the reply holds.
$decl took $func ($decl t "") $do ($call take (t, J.null)) t
$decl give_go $func ($decl ts J.strs.node, $decl vs J.values.node) $match ts (
  $case {$prop tag "cons"}
    $do ($call J.free_parsed ($call J.vl.head (vs), ts.head))
        ($do ($call release (ts.head))
             ($call give_go ($call J.cl.val (ts.tail), $call J.vl.rest (vs)))),
  $case ts ()
)
$decl give_back $func () {
  $decl ts  $call J.cl.val (taken_t)
  $decl vs  $call J.vl.val (taken_v)
  $decl g   $call give_go (ts, vs)
  $decl f1  $call J.cl.free (ts)
  $decl f2  $call J.vl.free (vs)
  $decl c1  $set taken_t J.strs.nil
  $decl ret $set taken_v J.values.nil
}.ret

// A child's answer for the document `uri`, whose text is `text`: the JSON it wrote, or
// null when it fails. Valid until the message is answered (`take`). `more`'s cells are given
// back once it has run, and its first `own` strings (`strs_free`).
$decl child_json $func ($decl mode "", $decl uri "", $decl text "", $decl more Pa.pstrs.node,
                        $decl own 0) {
  $decl p   $call uri_path (uri)
  $decl rc  $call run_child (mode, p, text, more)
  $decl fm  $call strs_free (more, own)
  $decl fp  $call release_path (p, uri)
  $decl out rc.out
  $decl got $call J.parse (out)
  $decl ret $match got (
    $case {$prop tag "ok"} $do ($call take (out, got.v)) got.v,
    $case got $do ($call release (out)) J.null)
}.ret

// What an `--index` child says of line `l` (from 1) of the document: nothing when it fails,
// which answers the request with null.
$decl index_of $func ($decl uri "", $decl text "", $decl l 0)
  $call J.items ($call child_json ("--index", uri, text,
      $call Pa.pstrs.cons ($call $primitives.int_to_str (l), Pa.pstrs.nil), 1))

// Field `k` of an entry, its fields separated by tabs.
$decl c_tab 9
$decl tab_from $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), c_tab)) i ($call tab_from (s, $call add (i, 1)))) i
$decl field_at $func ($decl s "", $decl k 0, $decl i 0) {
  $decl e   $call tab_from (s, i)
  $decl ret $if ($call eq (k, 0)) ($call slice (s, i, e))
                ($if ($call lt (e, $call len (s))) ($call field_at (s, $call sub (k, 1),
                     $call add (e, 1))) "")
}.ret
$decl int_at $func ($decl s "", $decl k 0)
  $call Co.or_else ($call str_to_int ($call field_at (s, k, 0)), 0)

// The byte column (from 1) of UTF-16 unit `ch` of line `l` (from 0): LSP counts a
// position in units, the checker in bytes.
$decl byte_go $func ($decl s "", $decl i 0, $decl e 0, $decl u 0)
  $if ($call Co.and ($call lt (i, e), $call lt (0, u)))
      ($call byte_go (s, $call add (i, $call S.width ($call byte (s, i))), e,
                      $call sub (u, $call units_of ($call byte (s, i)))))
      i
$decl byte_col $func ($decl text "", $decl l 0, $decl ch 0) {
  $decl ls  $call line_start (text, $call add (l, 1), 0)
  $decl ret $call add ($call sub ($call byte_go (text, ls, $call line_end (text, ls), ch), ls), 1)
}.ret

// What the buffer holds where a use is (`<line>\t<col>\t<len>`, from 1): the name, where the
// source writes it. Not where the parser wrote a node of its own — `$derive`'s members name the
// block and their parameters at columns of the `$derive` (DERIVE.md) — which a use at that place
// does not spell, so references and highlights leave it out.
$decl spelt_at $func ($decl src "", $decl e "") {
  $decl i   $call add ($call line_start (src, $call int_at (e, 0), 0),
                $call sub ($call int_at (e, 1), 1))
  $decl j   $call add (i, $call int_at (e, 2))
  $decl ret $if ($call lt ($call len (src), j)) "" ($call slice (src, i, j))
}.ret
// Whether the text holds the entry's name (its last field, `note_lc`) where the entry is.
$decl spelt $func ($decl text "", $decl e "")
  $call eq_str ($call spelt_at (text, e), $call field_at (e, 8, 0))
// The first entry whose name covers line `l`, byte column `c` (both from 1), or "".
$decl entry_hit $func ($decl e "", $decl l 0, $decl c 0) {
  $decl ec  $call int_at (e, 1)
  $decl ret $call Co.and ($call eq ($call int_at (e, 0), l),
                $call Co.and ($call Co.not ($call lt (c, ec)),
                              $call lt (c, $call add (ec, $call int_at (e, 2)))))
}.ret
$decl entry_at $func ($decl us Pa.pstrs.node, $decl l 0, $decl c 0) $match us (
  $case {$prop tag "cons"}
    $if ($call entry_hit (us.head, l, c)) us.head ($call entry_at (us.tail, l, c)),
  $case us ""
)
// The same over a child's answer, as the server reads it.
// A use the document does not spell where it is, a node the parser wrote, is not one.
$decl entry_in $func ($decl us J.values.node, $decl l 0, $decl c 0, $decl text "") $match us (
  $case {$prop tag "cons"} {
    $decl e    $call J.str_or (us.head, "")
    $decl ret2 $if ($if ($call entry_hit (e, l, c)) ($call spelt (text, e)) false) e
                   ($call entry_in (us.tail, l, c, text))
  }.ret2,
  $case us ""
)

// `--refs <buffer> <path> <out> <line> <col> <roots…>`: the uses of the name at line `<line>`,
// byte column `<col>` (both from 1) — every name in the file whose definition is that name's
// (`C.infer_uses`, the whole file, no types) — written to `<out>` as a JSON array whose first
// element is the definition's site and the rest each use's `<line>\t<col>\t<len>`.
$decl site_of $func ($decl e "")
  $if ($call eq_str ($call field_at (e, 4, 0), "")) ""
      ($call spliced ($call field_at (e, 4, 0), "\t", $call spliced ($call field_at (e, 5, 0), "\t",
           $call field_at (e, 6, 0))))
$decl pos_of $func ($decl e "")
  $call spliced ($call field_at (e, 0, 0), "\t", $call spliced ($call field_at (e, 1, 0), "\t",
      $call field_at (e, 2, 0)))
$decl to_pstrs $func ($decl xs C.I.strs.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call to_pstrs ($call C.I.strs.val (xs.tail), $call Pa.pstrs.cons (xs.head, acc)),
  $case xs ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil))
)
$decl refs_go $func ($decl us Pa.pstrs.node, $decl site "", $decl nm "", $decl src "",
                     $decl seen Pa.pstrs.node, $decl a abuild) $match us (
  $case {$prop tag "cons"} {
    $decl p    $call pos_of (us.head)
    // Nested, not `Co.and`: finding the place walks the buffer, so only for this name's uses.
    $decl hit  $if ($call Co.and ($call eq_str ($call site_of (us.head), site),
                        $call Co.not ($call Pa.mem_pstr (seen, p))))
                   ($call eq_str ($call spelt_at (src, us.head), nm)) false
    $decl w    $if hit ($call a.push ($call J.str (p))) ()
    $decl ret2 $call refs_go (us.tail, site, nm, src, $if hit ($call Pa.pstrs.cons (p, seen)) seen,
                   a)
  }.ret2,
  $case us ()
)
$decl refs_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call read_text ($call arg_at (1))
  $decl l    $call Co.or_else ($call str_to_int ($call arg_at (4)), 1)
  $decl c    $call Co.or_else ($call str_to_int ($call arg_at (5)), 1)
  $decl us   $call to_pstrs (($call C.infer_uses ($call C.cached ($call C.parse (src, path,
                 $call roots_from (6, Pa.pstrs.nil)), $call cache_dir ()))).uses, Pa.pstrs.nil)
  $decl hit  $call entry_at (us, l, c)
  $decl site $call site_of (hit)
  $decl a    $call J.array_of ()
  $decl w0   $call a.push ($call J.str (site))
  $decl w    $if ($call eq_str (site, "")) ()
                 ($call refs_go (us, site, $call spelt_at (src, hit), src, Pa.pstrs.nil, a))
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret  ()
}.ret

// `--symbols <buffer> <path> <out>`: the buffer's top-level `$decl`s and `$prop`s, parsed and
// not typed, each `{name, kind, line, col, children}` with a block's members as its
// children — LSP's kinds: 2 a module, 5 a template, 12 a function, 13 a value, 14 a prop,
// 19 a block.
$decl sym_kind $func ($decl init Pa.proto_node, $decl isprop $union (false, true))
  $if ($call Pa.is_kw (init, "func")) 12 ($if ($call Pa.is_kw (init, "import")) 2
  ($if ($call Pa.is_kw (init, "template")) 5
  ($match init ($case {$prop tag "block"} 19, $case init ($if isprop 14 13)))))
$decl block_items $func ($decl n Pa.proto_node) $match n (
  $case {$prop tag "block"} $call Pa.nodes.val (n.items),
  $case n Pa.nodes.nil
)
$fwd syms_json
$decl sym_obj $func ($decl it Pa.proto_node) {
  $decl nn   $call Pa.operand (it, 0)
  $decl init $call Pa.operand (it, 1)
  $decl kids $call J.array_of ()
  $decl wk   $call syms_json ($call block_items (init), kids)
  $decl o    $call J.object ()
  $decl w1   $call o.put ("name", $call J.str ($call Pa.name_text (nn)))
  $decl w2   $call o.put ("kind", $call J.num ($call sym_kind (init, $call Pa.is_kw (it, "prop"))))
  $decl w3   $call o.put ("line", $call J.num (nn.line))
  $decl w4   $call o.put ("col", $call J.num (nn.col))
  $decl w5   $call o.put ("children", $call kids.build ())
  $decl ret  $call o.build ()
}.ret
$decl syms_json $func ($decl xs Pa.nodes.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($if ($call Co.or ($call Pa.is_kw (xs.head, "decl"), $call Pa.is_kw (xs.head, "prop")))
             ($call a.push ($call sym_obj (xs.head))) ())
        ($call syms_json ($call Pa.nodes.val (xs.tail), a)),
  $case xs ()
)
$decl symbols_mode $func () {
  $decl src $call read_text ($call arg_at (1))
  $decl p   $call Pa.parse (src)
  $decl a   $call J.array_of ()
  $decl w   $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.errs)))
                ($call syms_json ($call Pa.nodes.val (p.exprs), a)) ()
  $decl wr  $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret ()
}.ret

// `--fold <buffer> <path> <out>`: the buffer's folding ranges, `{s, e, k}` by line from 1, `k`
// 0 for code, 1 for comments and 2 for imports. A bracket's range is from the line it opens
// to the one it closes, a top-level item's from its first token's line to its last's (so
// trailing comments are not in it), a run of `$import` items' and a run of `//` lines' theirs.
// A range ending on a line whose first token closes a bracket stops above it, so a `}.ret`
// stays in sight, and of the ranges starting on one line the longest is kept. Parsed only for
// the items, and only when the parse is clean; the brackets and comments come regardless.
$decl fold_ints $specialize V.vec 0
$decl fold_lines $specialize Pr.list 0
$decl fpos $func ($decl l 0, $decl c 0) { $decl line l  $decl col c }
$decl fposes $specialize Pr.list ($call fpos (0, 0))
// Per line, the longest range's end (0 for none) and its kind, and whether the line's first
// token closes a bracket.
$decl fold_st $func ($decl n 0) $new {
  $decl ends  $call fold_ints.new (n)
  $decl kinds $call fold_ints.new (n)
  $decl shut  $call fold_ints.new (n)
}
$decl fold_zero $func ($decl f ($call fold_st (0)), $decl n 0)
  $if ($call lt (0, n))
      ($do ($call f.ends.push (0)) ($do ($call f.kinds.push (0))
           ($do ($call f.shut.push (0)) ($call fold_zero (f, $call sub (n, 1))))))
      ()
// The range from line `s` to line `l`, of kind `k`, kept if it is the longest from `s`.
$decl fold_put $func ($decl f ($call fold_st (0)), $decl s 0, $decl l 0, $decl k 0) {
  $decl e   $if ($call eq ($call f.shut.get (l), 1)) ($call sub (l, 1)) l
  $decl ret $if ($call Co.and ($call lt (0, s),
                               $call Co.and ($call lt (s, e), $call lt ($call f.ends.get (s), e))))
                ($do ($call f.ends.set (s, e)) ($call f.kinds.set (s, k))) 0
}.ret

$decl fold_top $func ($decl xs fold_lines.node) $match xs (
  $case {$prop tag "cons"} xs.head,
  $case xs 0
)
$decl fold_pop $func ($decl xs fold_lines.node) $match xs (
  $case {$prop tag "cons"} $call fold_lines.val (xs.tail),
  $case xs xs
)
// Whether token `t` is at or after the next item's start.
$decl fold_reached $func ($decl ss fposes.node, $decl t Lx.proto_token) $match ss (
  $case {$prop tag "cons"}
    $call Co.or ($call lt (ss.head.line, t.line),
                 $call Co.and ($call eq (ss.head.line, t.line),
                               $call Co.not ($call lt (t.col, ss.head.col)))),
  $case ss false
)
$decl fold_rest $func ($decl ss fposes.node) $match ss (
  $case {$prop tag "cons"} $call fposes.val (ss.tail),
  $case ss ss
)
// One token's effect: the open brackets' lines, the item starts still to come, and the line
// the current item starts on.
$decl fold_r $func ($decl o fold_lines.node, $decl s fposes.node, $decl c 0)
  { $decl open o  $decl ss s  $decl cur c }
$decl fold_step $func ($decl f ($call fold_st (0)), $decl t Lx.proto_token,
                       $decl open fold_lines.node, $decl ss fposes.node, $decl cur 0,
                       $decl prev 0, $decl last 0) {
  $decl k   t.kind
  $decl op  $call Co.or ($call eq_str (k, "lparen"), $call eq_str (k, "lbrace"))
  $decl cl  $call Co.or ($call eq_str (k, "rparen"), $call eq_str (k, "rbrace"))
  $decl nx  $call fold_reached (ss, t)
  $decl w0  $if nx ($call fold_put (f, cur, last, 0)) 0
  $decl c2  $match ss ($case {$prop tag "cons"} $if nx ss.head.line cur, $case ss cur)
  $decl fl  $if ($call lt (prev, t.line)) ($call f.shut.set (t.line, $if cl 1 0)) 0
  $decl w1  $if cl ($call fold_put (f, $call fold_top (open), t.line, 0)) 0
  $decl ret $call fold_r ($if op ($call fold_lines.cons (t.line, open))
                              ($if cl ($call fold_pop (open)) open),
                          $if nx ($call fold_rest (ss)) ss, c2)
}.ret
$fwd fold_walk
$decl fold_next $func ($decl r ($call fold_r (fold_lines.nil, fposes.nil, 0)),
                       $decl ts Lx.toks.node,
                       $decl f ($call fold_st (0)), $decl line 0)
  $call fold_walk (ts, f, r.open, r.ss, r.cur, line, line)
$decl fold_walk $func ($decl ts Lx.toks.node, $decl f ($call fold_st (0)),
                       $decl open fold_lines.node, $decl ss fposes.node, $decl cur 0,
                       $decl prev 0, $decl last 0) $match ts (
  $case {$prop tag "cons"}
    $if ($call eq_str (ts.head.kind, "eof")) ($call fold_put (f, cur, last, 0))
        ($call fold_next ($call fold_step (f, ts.head, open, ss, cur, prev, last),
                          $call Lx.toks.val (ts.tail), f, ts.head.line)),
  $case ts $call fold_put (f, cur, last, 0)
)

// The top-level items' starts, in order.
$decl fold_starts $func ($decl xs Pa.nodes.node, $decl acc fposes.node) $match xs (
  $case {$prop tag "cons"}
    $call fold_starts ($call Pa.nodes.val (xs.tail),
                       $call fposes.cons ($call fpos (($call Pr.span_of (xs.head)).line,
                                                      ($call Pr.span_of (xs.head)).col), acc)),
  $case xs $call fposes.reverse (acc, fposes.nil)
)
$decl is_import $func ($decl it Pa.proto_node)
  $if ($call Pa.is_kw (it, "decl")) ($call Pa.is_kw ($call Pa.operand (it, 1), "import")) false
// Each run of `$import` items, from `rs` (0 outside one) to the last one's line `rl`.
$decl fold_imports $func ($decl f ($call fold_st (0)), $decl xs Pa.nodes.node, $decl rs 0,
                          $decl rl 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call is_import (xs.head))
        ($call fold_imports (f, $call Pa.nodes.val (xs.tail), $if ($call eq (rs, 0))
             ($call Pr.span_of (xs.head)).line rs, ($call Pr.span_of (xs.head)).line))
        ($do ($call fold_put (f, rs, rl, 2)) ($call fold_imports (f, $call Pa.nodes.val (xs.tail),
             0, 0))),
  $case xs $do ($call fold_put (f, rs, rl, 2)) ()
)

// Each run of lines whose first non-blank bytes are `//`, the line at byte `i` being `l`.
$decl skip_blank $func ($decl s "", $decl i 0)
  $if ($call Co.and ($call lt (i, $call len (s)),
                     $call Co.or ($call eq ($call byte (s, i), 32),
                                  $call eq ($call byte (s, i), 9))))
      ($call skip_blank (s, $call add (i, 1))) i
$decl next_line $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 10)) ($call add (i, 1))
           ($call next_line (s, $call add (i, 1))))
      i
$decl is_comment $func ($decl s "", $decl i 0) {
  $decl j   $call skip_blank (s, i)
  $decl ret $if ($call lt ($call add (j, 1), $call len (s)))
                ($call Co.and ($call eq ($call byte (s, j), 47),
                               $call eq ($call byte (s, $call add (j, 1)), 47))) false
}.ret
$decl fold_comments $func ($decl f ($call fold_st (0)), $decl s "", $decl i 0, $decl l 1,
                           $decl rs 0)
  $if ($call Co.not ($call lt (i, $call len (s))))
      ($do ($call fold_put (f, rs, $call sub (l, 1), 1)) ())
      ($if ($call is_comment (s, i))
           ($call fold_comments (f, s, $call next_line (s, i), $call add (l, 1),
                                 $if ($call eq (rs, 0)) l rs))
           ($do ($call fold_put (f, rs, $call sub (l, 1), 1))
                ($call fold_comments (f, s, $call next_line (s, i), $call add (l, 1), 0))))

$decl fold_one $func ($decl f ($call fold_st (0)), $decl l 0, $decl a abuild) {
  $decl e   $call f.ends.get (l)
  $decl ret $if ($call lt (0, e)) {
      $decl o    $call J.object ()
      $decl o1   $call o.put ("s", $call J.num (l))
      $decl o2   $call o.put ("e", $call J.num (e))
      $decl o3   $call o.put ("k", $call J.num ($call f.kinds.get (l)))
      $decl w    $call a.push ($call o.build ())
      $decl ret2 ()
    }.ret2 ()
}.ret
$decl fold_json $func ($decl f ($call fold_st (0)), $decl l 0, $decl a abuild)
  $if ($call lt (l, $call f.ends.length ()))
      ($do ($call fold_one (f, l, a)) ($call fold_json (f, $call add (l, 1), a))) ()
$decl count_lines $func ($decl s "", $decl i 0, $decl n 1)
  $if ($call lt (i, $call len (s)))
      ($call count_lines (s, $call add (i, 1), $if ($call eq ($call byte (s, i), 10))
                                                   ($call add (n, 1)) n))
      n
$decl fold_mode $func () {
  $decl src $call read_text ($call arg_at (1))
  $decl n   $call add ($call count_lines (src, 0, 1), 2)
  $decl f   $call fold_st (n)
  $decl z   $call fold_zero (f, n)
  $decl p   $call Pa.parse (src)
  $decl ok  $call Pa.diags.is_nil ($call Pa.diags.val (p.errs))
  $decl xs  $if ok ($call Pa.nodes.val (p.exprs)) Pa.nodes.nil
  $decl w1  $call fold_walk ($call Lx.tokenize (src), f, fold_lines.nil,
                             $call fold_starts (xs, fposes.nil), 0, 0, 0)
  $decl w2  $call fold_imports (f, xs, 0, 0)
  $decl w3  $call fold_comments (f, src, 0, 1, 0)
  $decl a   $call J.array_of ()
  $decl w4  $call fold_json (f, 1, a)
  $decl wr  $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret ()
}.ret

// `--semtok <buffer> <path> <out> <roots…>`: the buffer's semantic tokens, a flat JSON array
// of `line, col, len, type, mods` per token, by line and byte column from 1 and in bytes, in
// order. Keywords, literals and comments come from the text; a name is classed by its
// definition — the site `C.infer_uses` gives it, looked up among the binders of the file it
// is in (`sem_kinds`), parsed for it — and marked a declaration where it is its own site.
// A name the root block binds has no site, and is a library function after a `$call` and a
// library value otherwise. A buffer that does not parse has no names classed.
// The types, LSP's legend in `semtok_legend`'s order; the modifiers are bits.
$decl sk_namespace 0
$decl sk_type      1
$decl sk_tparam    2
$decl sk_param     3
$decl sk_variable  4
$decl sk_property  5
$decl sk_function  6
$decl sk_method    7
$decl sk_keyword   8
$decl sk_string    9
$decl sk_number    10
$decl sk_comment   11
$decl sm_decl      1
$decl sm_library   2

$decl sem_tok $func ($decl l 0, $decl c 0, $decl n 0, $decl t 0, $decl m 0)
  { $decl line l  $decl col c  $decl len n  $decl ty t  $decl mods m }
$decl sem_toks $specialize Pr.list ($call sem_tok (0, 0, 0, 0, 0))
$decl kmap $specialize M.map ("", 0)
$decl smap $specialize M.map ("", "")

// Each binder of file `f` by its name's `<file>\t<line>\t<col>`: `ctx` 1 among a `$func`'s
// parameters, 2 among a `$template`'s generics.
$decl sem_key $func ($decl f "", $decl l 0, $decl c 0)
  $call spliced (f, "\t", $call spliced ($call $primitives.int_to_str (l), "\t",
      $call $primitives.int_to_str (c)))
$decl init_kind $func ($decl init Pa.proto_node)
  $if ($call Pa.is_kw (init, "func")) sk_function
  ($if ($call Pa.is_kw (init, "import")) sk_namespace
  ($if ($call Pa.is_kw (init, "template")) sk_type sk_variable))
$decl binder_kind $func ($decl n Pa.proto_node, $decl ctx 0)
  $if ($call eq (ctx, 1)) sk_param ($if ($call eq (ctx, 2)) sk_tparam
  ($if ($call Pa.is_kw (n, "fwd")) sk_function
  ($if ($call Pa.is_kw (n, "prop"))
       ($if ($call Pa.is_kw ($call Pa.operand (n, 1), "func")) sk_method sk_property)
       ($call init_kind ($call Pa.operand (n, 1))))))
$decl kind_put $func ($decl m ($call kmap.new (S.less)), $decl f "", $decl nm Pa.proto_node,
                      $decl k 0)
  $call m.put ($call sem_key (f, ($call Pr.span_of (nm)).line, ($call Pr.span_of (nm)).col), k)
$fwd sem_kinds
$decl sem_kinds_list $func ($decl m ($call kmap.new (S.less)), $decl f "", $decl xs Pa.nodes.node,
                            $decl ctx 0) $match xs (
  $case {$prop tag "cons"}
    $do ($call sem_kinds (m, f, xs.head, ctx)) ($call sem_kinds_list (m, f,
                                                    $call Pa.nodes.val (xs.tail), ctx)),
  $case xs ()
)
$decl sem_kinds $func ($decl m ($call kmap.new (S.less)), $decl f "", $decl n Pa.proto_node,
                       $decl ctx 0) $match n (
  $case {$prop tag "form"} {
    $decl k    n.keyword
    $decl ops  $call Pa.nodes.val (n.operands)
    $decl bind $call Co.or ($call eq_str (k, "decl"),
                            $call Co.or ($call eq_str (k, "prop"), $call eq_str (k, "fwd")))
    $decl ret  $if bind
        ($do ($call kind_put (m, f, $call Pa.operand (n, 0), $call binder_kind (n, ctx)))
             ($match ops ($case {$prop tag "cons"}
                              $call sem_kinds_list (m, f, $call Pa.nodes.val (ops.tail), 0),
                          $case ops ())))
        ($if ($call eq_str (k, "func"))
             ($do ($call sem_kinds (m, f, $call Pa.operand (n, 0), 1))
                  ($call sem_kinds (m, f, $call Pa.operand (n, 1), 0)))
        ($if ($call eq_str (k, "template"))
             ($do ($call sem_kinds (m, f, $call Pa.operand (n, 0), 2))
                  ($call sem_kinds (m, f, $call Pa.operand (n, 1), 0)))
             ($call sem_kinds_list (m, f, ops, 0))))
  }.ret,
  $case {$prop tag "group"} $call sem_kinds_list (m, f, $call Pa.nodes.val (n.items), ctx),
  $case {$prop tag "block"} $call sem_kinds_list (m, f, $call Pa.nodes.val (n.items), 0),
  $case {$prop tag "name"}
    $if ($call eq (ctx, 2)) ($do ($call kind_put (m, f, n, sk_tparam)) ()) (),
  $case {$prop tag "proj_name"} $call sem_kinds (m, f, n.target, 0),
  $case {$prop tag "proj_index"} $call sem_kinds (m, f, n.target, 0),
  $case n ()
)
// The binders of each file a use's site names that is not the buffer's, read and parsed once.
$decl sem_files $func ($decl m ($call kmap.new (S.less)), $decl us Pa.pstrs.node, $decl me "")
    $match us (
  $case {$prop tag "cons"} $do {
    $decl f    $call field_at (us.head, 4, 0)
    $decl mark $call spliced ("\u{1}", "", f)
    $decl go   $call Co.not ($call Co.or ($call eq_str (f, ""),
                   $call Co.or ($call eq_str (f, me), $call m.has (mark))))
    $decl w    $if go {
        $decl d    $call m.put (mark, 0)
        $decl p    $call Pa.parse ($call read_text (f))
        $decl ret3 $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.errs)))
                       ($call sem_kinds_list (m, f, $call Pa.nodes.val (p.exprs), 0)) ()
      }.ret3 ()
    $decl ret2 ()
  }.ret2 ($call sem_files (m, us.tail, me)),
  $case us ()
)


// The comments, from byte `i` of `s`, line `l` starting at byte `ls`, newest first; a block
// comment is a token per line, since a token may not span lines. A string is stepped over
// whole (it cannot hold a newline, §2.1), so a `//` in one is not a comment.
$decl str_close $func ($decl s "", $decl i 0)
  $if ($call Co.not ($call lt (i, $call len (s)))) i
  ($if ($call eq ($call byte (s, i), 92)) ($call str_close (s, $call add (i, 2)))
  ($if ($call Co.or ($call eq ($call byte (s, i), 34), $call eq ($call byte (s, i), 10))) i
       ($call str_close (s, $call add (i, 1)))))
$decl at2 $func ($decl s "", $decl i 0, $decl a 0, $decl b 0)
  $if ($call lt ($call add (i, 1), $call len (s)))
      ($call Co.and ($call eq ($call byte (s, i), a),
                     $call eq ($call byte (s, $call add (i, 1)), b)))
      false
$fwd sem_comments
// Inside a block comment from byte `i`, its piece on this line starting at `from`.
$decl sem_block $func ($decl s "", $decl i 0, $decl l 0, $decl ls 0, $decl from 0,
                       $decl acc sem_toks.node)
  $if ($call Co.not ($call lt (i, $call len (s))))
      ($call sem_toks.cons ($call sem_tok (l, $call add ($call sub (from, ls), 1),
                                           $call sub (i, from), sk_comment, 0), acc))
  ($if ($call at2 (s, i, 42, 47))
       ($call sem_comments (s, $call add (i, 2), l, ls,
            $call sem_toks.cons ($call sem_tok (l, $call add ($call sub (from, ls), 1),
                $call sub ($call add (i, 2), from), sk_comment, 0), acc)))
  ($if ($call eq ($call byte (s, i), 10))
       ($call sem_block (s, $call add (i, 1), $call add (l, 1), $call add (i, 1),
            $call add (i, 1), $if ($call lt (from, i))
                ($call sem_toks.cons ($call sem_tok (l, $call add ($call sub (from, ls), 1),
                     $call sub (i, from), sk_comment, 0), acc)) acc))
       ($call sem_block (s, $call add (i, 1), l, ls, from, acc))))
$decl sem_comments $func ($decl s "", $decl i 0, $decl l 0, $decl ls 0, $decl acc sem_toks.node)
  $if ($call Co.not ($call lt (i, $call len (s)))) acc
  ($if ($call eq ($call byte (s, i), 34))
       ($call sem_comments (s, $call add ($call str_close (s, $call add (i, 1)), 1), l, ls, acc))
  ($if ($call at2 (s, i, 47, 47))
       ($call sem_comments (s, $call line_end (s, i), l, ls,
            $call sem_toks.cons ($call sem_tok (l, $call add ($call sub (i, ls), 1),
                $call sub ($call line_end (s, i), i), sk_comment, 0), acc)))
  ($if ($call at2 (s, i, 47, 42)) ($call sem_block (s, $call add (i, 2), l, ls, i, acc))
  ($if ($call eq ($call byte (s, i), 10))
       ($call sem_comments (s, $call add (i, 1), $call add (l, 1), $call add (i, 1), acc))
       ($call sem_comments (s, $call add (i, 1), l, ls, acc))))))

// Each use by `<line>\t<col>`, the first kept.
$decl sem_index $func ($decl um ($call smap.new (S.less)), $decl us Pa.pstrs.node) $match us (
  $case {$prop tag "cons"} {
    $decl k    $call spliced ($call field_at (us.head, 0, 0), "\t", $call field_at (us.head, 1, 0))
    $decl w    $if ($call um.has (k)) false ($call um.put (k, us.head))
    $decl ret2 ()
  }.ret2,
  $case us ()
)
$decl sem_index_all $func ($decl um ($call smap.new (S.less)), $decl us Pa.pstrs.node)
    $match us (
  $case {$prop tag "cons"}
    $do ($call sem_index (um, us)) ($call sem_index_all (um, us.tail)),
  $case us ()
)
// The use of a name at line `l`, byte column `c`, or "".
$decl use_at $func ($decl um ($call smap.new (S.less)), $decl l 0, $decl c 0)
  $call um.get_or ($call spliced ($call $primitives.int_to_str (l), "\t",
                                  $call $primitives.int_to_str (c)), "")
// A name's token, from its use `e`: its type by the binder at its site, a projection's
// variable a property; or none, with no use.
$decl sem_name $func ($decl ks ($call kmap.new (S.less)), $decl e "", $decl path "", $decl l 0,
                      $decl c 0, $decl n 0, $decl call $union (false, true),
                      $decl proj $union (false, true), $decl acc sem_toks.node)
  $if ($call eq_str (e, "")) acc {
    $decl site $call site_of (e)
    $decl k0   $call ks.get_or (site, sk_variable)
    $decl k    $if ($call Co.and (proj, $call eq (k0, sk_variable))) sk_property k0
    // With no site: the root block's, or a field read through a value, which nothing names.
    $decl ret2 $call sem_toks.cons ($if ($call eq_str (site, ""))
        ($if proj ($call sem_tok (l, c, n, $if call sk_method sk_property, 0))
             ($call sem_tok (l, c, n, $if call sk_function sk_variable, sm_library)))
        ($call sem_tok (l, c, n, k,
             $if ($call eq_str (site, $call sem_key (path, l, c))) sm_decl 0)),
        acc)
  }.ret2
// Token `t`'s semantic token, if it has one, in front of `acc`; `ls` its line's first byte.
$decl sem_add $func ($decl t Lx.proto_token, $decl s "", $decl path "",
                     $decl um ($call smap.new (S.less)), $decl ks ($call kmap.new (S.less)),
                     $decl ls 0, $decl call $union (false, true), $decl acc sem_toks.node) {
  $decl k   t.kind
  $decl ret $if ($call eq_str (k, "keyword"))
      ($call sem_toks.cons ($call sem_tok (t.line, t.col, $call add ($call len (t.text), 1),
                                           sk_keyword, 0), acc))
    ($if ($call Co.or ($call eq_str (k, "true"), $call eq_str (k, "false")))
      ($call sem_toks.cons ($call sem_tok (t.line, t.col, $call len (t.text), sk_keyword, 0), acc))
    ($if ($call Co.or ($call eq_str (k, "int"), $call eq_str (k, "float")))
      ($call sem_toks.cons ($call sem_tok (t.line, t.col, $call len (t.text), sk_number, 0), acc))
    ($if ($call eq_str (k, "str")) {
        $decl o    $call add (ls, $call sub (t.col, 1))
        $decl ret2 $call sem_toks.cons ($call sem_tok (t.line, t.col,
                       $call sub ($call add ($call str_close (s, $call add (o, 1)), 1), o),
                       sk_string, 0), acc)
      }.ret2
    ($if ($call eq_str (k, "name"))
      ($call sem_name (ks, $call use_at (um, t.line, t.col), path, t.line, t.col,
                       $call len (t.text), call, false, acc))
    ($if ($call eq_str (k, "proj_name")) {
        $decl e1   $call use_at (um, t.line, $call add (t.col, 1))
        $decl e    $if ($call eq_str (e1, "")) ($call use_at (um, t.line, t.col)) e1
        $decl ret2 $call sem_name (ks, e, path, t.line, $call add (t.col, 1), $call len (t.text),
                                   call, true, acc)
      }.ret2 acc)))))
}.ret
// The first byte of line `l`, from line `cl` starting at `ls`.
$decl ls_at $func ($decl s "", $decl cl 0, $decl ls 0, $decl l 0)
  $if ($call lt (cl, l))
      ($call ls_at (s, $call add (cl, 1), $call add ($call line_end (s, ls), 1), l)) ls
// Whether the token after `t` is in a `$call`'s callee: right after the keyword, and on
// through the names and projections the callee is written with (`b.get`).
$decl in_callee $func ($decl t Lx.proto_token, $decl call $union (false, true))
  $if ($call eq_str (t.kind, "keyword")) ($call eq_str (t.text, "call"))
      ($if call ($call Co.or ($call eq_str (t.kind, "name"), $call eq_str (t.kind, "proj_name")))
           false)
$fwd sem_walk
$decl sem_step $func ($decl ts Lx.toks.node, $decl t Lx.proto_token, $decl s "", $decl path "",
                      $decl um ($call smap.new (S.less)), $decl ks ($call kmap.new (S.less)),
                      $decl ls 0, $decl call $union (false, true), $decl acc sem_toks.node)
  $call sem_walk (ts, s, path, um, ks, t.line, ls, $call in_callee (t, call),
                  $call sem_add (t, s, path, um, ks, ls, call, acc))
$decl sem_walk $func ($decl ts Lx.toks.node, $decl s "", $decl path "",
                      $decl um ($call smap.new (S.less)), $decl ks ($call kmap.new (S.less)),
                      $decl cl 0, $decl ls 0, $decl call $union (false, true),
                      $decl acc sem_toks.node) $match ts (
  $case {$prop tag "cons"}
    $call sem_step ($call Lx.toks.val (ts.tail), ts.head, s, path, um, ks,
                    $call ls_at (s, cl, ls, ts.head.line), call, acc),
  $case ts acc
)
// Two lists, each newest first, as one oldest first.
$decl sem_later $func ($decl a sem_toks.node, $decl b sem_toks.node) $match a (
  $case {$prop tag "cons"} $match b (
    $case {$prop tag "cons"}
      $call Co.or ($call lt (b.head.line, a.head.line),
                   $call Co.and ($call eq (b.head.line, a.head.line),
                                 $call lt (b.head.col, a.head.col))),
    $case b true),
  $case a false
)
$decl sem_merge $func ($decl a sem_toks.node, $decl b sem_toks.node, $decl acc sem_toks.node)
  $match a (
    $case {$prop tag "cons"}
      $if ($call sem_later (a, b))
          ($call sem_merge ($call sem_toks.val (a.tail), b, $call sem_toks.cons (a.head, acc)))
          ($call sem_merge (b, a, acc)),
    $case a ($call sem_toks.reverse (b, acc))
  )
$decl sem_json $func ($decl xs sem_toks.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"} $do {
    $decl t    xs.head
    $decl w1   $call a.push ($call J.num (t.line))
    $decl w2   $call a.push ($call J.num (t.col))
    $decl w3   $call a.push ($call J.num (t.len))
    $decl w4   $call a.push ($call J.num (t.ty))
    $decl ret2 $call a.push ($call J.num (t.mods))
  }.ret2 ($call sem_json ($call sem_toks.val (xs.tail), a)),
  $case xs ()
)
$decl semtok_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call read_text ($call arg_at (1))
  $decl p    $call Pa.parse (src)
  $decl ok   $call Pa.diags.is_nil ($call Pa.diags.val (p.errs))
  $decl us   $if ok ($call to_pstrs (($call C.infer_uses ($call C.cached ($call C.parse (src, path,
                 $call roots_from (4, Pa.pstrs.nil)), $call cache_dir ()))).uses, Pa.pstrs.nil))
                 Pa.pstrs.nil
  $decl ks   $call kmap.new (S.less)
  $decl w1   $if ok ($call sem_kinds_list (ks, path, $call Pa.nodes.val (p.exprs), 0)) ()
  $decl w2   $call sem_files (ks, us, path)
  $decl um   $call smap.new (S.less)
  $decl w3   $call sem_index_all (um, us)
  $decl toks $call sem_walk ($call Lx.tokenize (src), src, path, um, ks, 1, 0, false,
                             sem_toks.nil)
  $decl cms  $call sem_comments (src, 0, 1, 0, sem_toks.nil)
  $decl a    $call J.array_of ()
  $decl w4   $call sem_json ($call sem_merge (toks, cms, sem_toks.nil), a)
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret  ()
}.ret

// `--imports <buffer> <path> <out> <field> <n> <file>… <roots…>`: what an `$import` adding a
// module with a top-level `<field>` would name, among the `n` files: `{line, names}`, `line`
// (from 0) where the `$decl` goes — after the buffer's last top-level `$import`, or before its
// first item — and the names, shortest first, at most `imp_max`. A file is named by its path
// under the deepest root holding it, less `.mpl`, as `$import` resolves a name through the
// roots; one under no root, the buffer's own, and a program — a file binding `main`, a test
// or an example — are not offered. A file is parsed only if its text holds the field's name.
$decl imp_max 8
// The deepest of the roots `rs` holding `f`, as the name it gives `f`; "" for none.
$decl imp_name $func ($decl f "", $decl rs Pa.pstrs.node, $decl best "") $match rs (
  $case {$prop tag "cons"} {
    $decl pre  $call spliced (rs.head, "/", "")
    $decl ok   $call Co.and ($call S.starts_with (f, pre), $call S.ends_with (f, ".mpl"))
    $decl nm   $if ok ($call slice (f, $call len (pre), $call sub ($call len (f), 4))) ""
    $decl ret2 $call imp_name (f, rs.tail,
                   $if ($call Co.and (ok, $call Co.or ($call eq_str (best, ""),
                           $call lt ($call len (nm), $call len (best))))) nm best)
  }.ret2,
  $case rs best
)
// Whether a top-level item of `xs` binds `nm`.
$decl binds_top $func ($decl xs Pa.nodes.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($if ($call Co.or ($call Pa.is_kw (xs.head, "decl"),
                           $call Co.or ($call Pa.is_kw (xs.head, "prop"),
                                        $call Pa.is_kw (xs.head, "fwd"))))
             ($call eq_str ($call Pa.name_text ($call Pa.operand (xs.head, 0)), nm)) false)
        true ($call binds_top ($call Pa.nodes.val (xs.tail), nm)),
  $case xs false
)
$decl defines $func ($decl f "", $decl nm "") {
  $decl src $call read_text (f)
  $decl p   $if ($call S.contains (src, nm)) ($call Pa.parse (src)) ($call Pa.parse (""))
  $decl xs  $call Pa.nodes.val (p.exprs)
  $decl ret $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.errs)))
                ($if ($call binds_top (xs, nm)) ($call Co.not ($call binds_top (xs, "main"))) false)
                false
}.ret
// Names in order of length, then of bytes, none twice.
$decl imp_before $func ($decl a "", $decl b "")
  $if ($call lt ($call len (a), $call len (b))) true
      ($if ($call eq ($call len (a), $call len (b))) ($call S.less (a, b)) false)
$decl imp_insert $func ($decl x "", $decl xs Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (x, xs.head)) xs
        ($if ($call imp_before (x, xs.head)) ($call Pa.pstrs.cons (x, xs))
             ($call Pa.pstrs.cons (xs.head, $call imp_insert (x, xs.tail)))),
  $case xs ($call Pa.pstrs.cons (x, xs))
)
$decl imp_files $func ($decl i 0, $decl k 0, $decl field "", $decl me "", $decl rs Pa.pstrs.node,
                       $decl acc Pa.pstrs.node)
  $if ($call lt (0, k)) {
    $decl f    $call arg_at (i)
    $decl nm   $call imp_name (f, rs, "")
    $decl hit  $if ($call Co.or ($call eq_str (nm, ""), $call eq_str (f, me))) false
                   ($call defines (f, field))
    $decl ret2 $call imp_files ($call add (i, 1), $call sub (k, 1), field, me, rs,
                   $if hit ($call imp_insert (nm, acc)) acc)
  }.ret2 acc
// Where the new `$decl` goes: the line after the last top-level `$import`, else the first
// item's, both from 0.
$decl imp_line $func ($decl xs Pa.nodes.node, $decl first -1, $decl last -1) $match xs (
  $case {$prop tag "cons"} {
    $decl l    ($call Pr.span_of (xs.head)).line
    $decl imp  $call is_import (xs.head)
    $decl ret2 $call imp_line ($call Pa.nodes.val (xs.tail), $if ($call lt (first, 0)) l first,
                               $if imp l last)
  }.ret2,
  $case xs $if ($call lt (0, last)) last ($if ($call lt (0, first)) ($call sub (first, 1)) 0)
)
$decl imp_json $func ($decl xs Pa.pstrs.node, $decl k 0, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (k, imp_max)) ($do ($call a.push ($call J.str (xs.head)))
                                     ($call imp_json (xs.tail, $call add (k, 1), a))) (),
  $case xs ()
)
$decl imports_mode $func () {
  $decl path  $call arg_at (2)
  $decl field $call arg_at (4)
  $decl n     $call Co.or_else ($call str_to_int ($call arg_at (5)), 0)
  $decl rs    $call roots_from ($call add (6, n), Pa.pstrs.nil)
  $decl names $call imp_files (6, n, field, path, rs, Pa.pstrs.nil)
  $decl p     $call Pa.parse ($call read_text ($call arg_at (1)))
  $decl ok    $call Pa.diags.is_nil ($call Pa.diags.val (p.errs))
  $decl a     $call J.array_of ()
  $decl w     $call imp_json (names, 0, a)
  $decl o     $call J.object ()
  $decl o1    $call o.put ("line", $call J.num ($if ok ($call imp_line ($call Pa.nodes.val (p.exprs),
                  -1, -1)) 0))
  $decl o2    $call o.put ("names", $call a.build ())
  $decl wr    $call write_file ($call arg_at (3), $call J.text ($call o.build ()))
  $decl ret   ()
}.ret

// `--wsym <buffer> <path> <out> <query> <n> [<label> <file>]… <roots…>`: workspace symbols. Each
// of the `n` files is parsed, and the names `--symbols` lists — a block's members under their
// block's — whose name holds the query's characters in order, case aside, are written as
// `<line>\t<start>\t<end>\t<kind>\t<name>\t<container>\t<label>`, the line from 0 and the
// columns in UTF-16 units, at most `ws_max` of them. A file that does not parse has none, as
// with `--symbols`. The buffer and path are unused.
$decl ws_max 500
$decl lower_b $func ($decl c 0)
  $if ($call Co.and ($call lt (64, c), $call lt (c, 91))) ($call add (c, 32)) c
// Whether `q`'s characters from `i` occur in order in `s` from `j`.
$decl subseq $func ($decl q "", $decl s "", $decl i 0, $decl j 0)
  $if ($call eq (i, $call len (q))) true
      ($if ($call eq (j, $call len (s))) false
           ($call subseq (q, s,
               $if ($call eq ($call lower_b ($call byte (q, i)), $call lower_b ($call byte (s, j))))
                   ($call add (i, 1)) i,
               $call add (j, 1))))
$decl ws_hit $func ($decl src "", $decl label "", $decl it Pa.proto_node, $decl cont "",
                    $decl a abuild) {
  $decl nn   $call Pa.operand (it, 0)
  $decl nm   $call Pa.name_text (nn)
  $decl ls   $call line_start (src, nn.line, 0)
  $decl b    $call add (ls, $call sub (nn.col, 1))
  $decl e    $call units (src, ls, b, 0)
  $decl t    $call S.text ()
  $decl w1   $call F.int (t, $call sub (nn.line, 1))
  $decl w2   $call t.write ("\t")
  $decl w3   $call F.int (t, e)
  $decl w4   $call t.write ("\t")
  $decl w5   $call F.int (t, $call add (e, $call units (src, b, $call add (b, $call len (nm)), 0)))
  $decl w6   $call t.write ("\t")
  $decl w7   $call F.int (t, $call sym_kind ($call Pa.operand (it, 1), $call Pa.is_kw (it, "prop")))
  $decl w8   $call t.write ("\t")
  $decl w9   $call t.write (nm)
  $decl w10  $call t.write ("\t")
  $decl w11  $call t.write (cont)
  $decl w12  $call t.write ("\t")
  $decl w13  $call t.write (label)
  $decl ret  $call a.push ($call J.str ($call S.copy_out ($call t.view ())))
}.ret
// The names of `xs` and their blocks' members matching `q`, after `n` found already; how many
// are found then.
$decl ws_walk $func ($decl q "", $decl src "", $decl label "", $decl xs Pa.nodes.node,
                     $decl cont "", $decl a abuild, $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call Co.not ($call lt (n, ws_max))) n {
      $decl it   xs.head
      $decl sym  $call Co.or ($call Pa.is_kw (it, "decl"), $call Pa.is_kw (it, "prop"))
      $decl nm   $if sym ($call Pa.name_text ($call Pa.operand (it, 0))) ""
      $decl hit  $if sym ($call subseq (q, nm, 0, 0)) false
      $decl h    $if hit ($call ws_hit (src, label, it, cont, a)) ()
      $decl n1   $if hit ($call add (n, 1)) n
      // A `$fwd` has one operand, so a block's members are asked only of a binding.
      $decl kids $if sym ($call block_items ($call Pa.operand (it, 1))) Pa.nodes.nil
      $decl n2   $call ws_walk (q, src, label, kids, nm, a, n1)
      $decl ret2 $call ws_walk (q, src, label, $call Pa.nodes.val (xs.tail), cont, a, n2)
    }.ret2,
  $case xs n
)
// The `k` files from argument `i`, as `<label> <file>` pairs.
$decl ws_files_go $func ($decl q "", $decl i 0, $decl k 0, $decl a abuild, $decl n 0)
  $if ($call Co.or ($call lt (k, 1), $call Co.not ($call lt (n, ws_max)))) () {
    $decl src  $call read_text ($call arg_at ($call add (i, 1)))
    $decl p    $call Pa.parse (src)
    $decl n1   $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.errs)))
                   ($call ws_walk (q, src, $call arg_at (i), $call Pa.nodes.val (p.exprs), "", a,
                       n))
                   n
    $decl ret2 $call ws_files_go (q, $call add (i, 2), $call sub (k, 1), a, n1)
  }.ret2
$decl wsym_mode $func () {
  $decl k   $call Co.or_else ($call str_to_int ($call arg_at (5)), 0)
  $decl a   $call J.array_of ()
  $decl w   $call ws_files_go ($call arg_at (4), 6, k, a, 0)
  $decl wr  $call write_file ($call arg_at (3), $call J.text ($call a.build ()))
  $decl ret ()
}.ret

// `--uses <buffer> <path> <out> <name> <file> <line> <col> <roots…>`: rename's question of one
// file. Every place the buffer writes the name `<name>` — a name token, or one after a `.` —
// is classed by what `C.infer_uses` says is there: a use of the definition at `<file>`,
// `<line>`, `<col>` (`uses`), a field of a value, whose type does not say where the field was
// written (`fields`), nothing at all (`unknown`: a name the checker did not resolve), or
// another definition's, which is left out. A `$template`'s body is typed where it is used
// (§10.7) and, for this, once more at its generics' bounds (`C.infer_uses`), so a template the
// file never specialises is resolved too. Each as `<line>\t<col>`, with the
// checker's error count and whether the definition is one of this file's top-level names:
// `{errors, top, uses, fields, unknown}`. A name written alone (not after a `.`) with no
// definition is the root block's, or unknown when the root binds no such name: every other
// binder marks its definition, and one that did not — a template's own name in its body,
// once — read as a field and was left out of a rename of a top-level name.
$decl entry_exact $func ($decl us Pa.pstrs.node, $decl l 0, $decl c 0) $match us (
  $case {$prop tag "cons"}
    $if ($call Co.and ($call eq ($call int_at (us.head, 0), l),
                       $call eq ($call int_at (us.head, 1), c)))
        us.head ($call entry_exact (us.tail, l, c)),
  $case us ""
)
$decl lc_str $func ($decl l 0, $decl c 0)
  $call spliced ($call $primitives.int_to_str (l), "\t", $call $primitives.int_to_str (c))
$decl occ_walk $func ($decl ts Lx.toks.node, $decl nm "", $decl us Pa.pstrs.node, $decl site "",
                      $decl root Co.bool, $decl ua abuild, $decl fa abuild, $decl ka abuild)
    $match ts (
  $case {$prop tag "cons"} {
    $decl t    ts.head
    $decl pj   $call eq_str (t.kind, "proj_name")
    $decl isn  $call Co.and ($call eq_str (t.text, nm), $call Co.or (pj, $call eq_str (t.kind, "name")))
    $decl c    $if pj ($call add (t.col, 1)) t.col
    $decl e    $if isn ($call entry_exact (us, t.line, c)) ""
    $decl p    $call J.str ($call lc_str (t.line, c))
    $decl w    $if isn
                   ($if ($call eq_str (e, "")) ($call ka.push (p))
                   ($if ($call eq_str ($call site_of (e), site)) ($call ua.push (p))
                   ($if ($call eq_str ($call site_of (e), ""))
                        ($if ($call Co.or (pj, root)) ($call fa.push (p)) ($call ka.push (p)))
                        ()))) ()
    $decl ret2 $call occ_walk ($call Lx.toks.val (ts.tail), nm, us, site, root, ua, fa, ka)
  }.ret2,
  $case ts ()
)
// Whether a top-level `$decl` or `$prop` binds its name at line `l`, column `c`.
$decl top_at $func ($decl xs Pa.nodes.node, $decl l 0, $decl c 0) $match xs (
  $case {$prop tag "cons"} {
    $decl it   xs.head
    $decl hit  $if ($call Co.or ($call Pa.is_kw (it, "decl"), $call Pa.is_kw (it, "prop"))) {
                   $decl nn   $call Pa.operand (it, 0)
                   $decl ret3 $call Co.and ($call eq (nn.line, l), $call eq (nn.col, c))
                 }.ret3 false
    $decl ret2 $if hit true ($call top_at ($call Pa.nodes.val (xs.tail), l, c))
  }.ret2,
  $case xs false
)
$decl uses_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call read_text ($call arg_at (1))
  $decl nm   $call arg_at (4)
  $decl site $call spliced ($call arg_at (5), "\t", $call spliced ($call arg_at (6), "\t",
                 $call arg_at (7)))
  $decl p    $call C.parse (src, path, $call roots_from (8, Pa.pstrs.nil))
  $decl r    $call C.infer_uses ($call C.cached (p, $call cache_dir ()))
  $decl us   $call to_pstrs (r.uses, Pa.pstrs.nil)
  $decl ua   $call J.array_of ()
  $decl fa   $call J.array_of ()
  $decl ka   $call J.array_of ()
  $decl root ($call C.I.lookup (C.I.root_env, nm)).ok
  $decl w    $call occ_walk ($call Lx.tokenize (src), nm, us, site, root, ua, fa, ka)
  $decl top  $call Co.and ($call eq_str ($call arg_at (5), path),
                 $call top_at (p.ast, $call Co.or_else ($call str_to_int ($call arg_at (6)), 0),
                     $call Co.or_else ($call str_to_int ($call arg_at (7)), 0)))
  $decl o    $call J.object ()
  $decl o1   $call o.put ("errors", $call J.num ($call Pa.diags.length (r.diagnostics, 0)))
  $decl o2   $call o.put ("top", $call J.boolean (top))
  $decl o3   $call o.put ("uses", $call ua.build ())
  $decl o4   $call o.put ("fields", $call fa.build ())
  $decl o5   $call o.put ("unknown", $call ka.build ())
  $decl wr   $call write_file ($call arg_at (3), $call J.text ($call o.build ()))
  $decl ret  ()
}.ret

// ------------------------------------------------------------- signature help
//
// `--sig <buffer> <path> <out> <line> <col> <roots…>`: the call whose arguments the cursor at
// line `<line>`, byte column `<col>` (both from 1) is among — the innermost `$call <callee> (`
// not yet closed before it — and the argument it is at, counted by the commas between. The
// callee's type comes from `C.infer_index` on its line: each signature's result and parameters,
// rendered apart (`I.use_sigs`, the entry's last field), and, when its definition is a `$func`
// the site names, the parameters' names. Text being typed rarely parses, so a buffer that does
// not is checked again with the call's arguments, up to the end of the cursor's line, replaced
// by as many `)` as keep it balanced and the line breaks they held — and then, if that does
// not parse either, by what closes every bracket still open around the call. Written to
// `<out>` as `{active, name, sigs, names}`, `sigs` an array of `[result, param…]`; `null`
// outside a call.
$decl frame $func ($decl iscall $union (false, true), $decl nl 0, $decl nc 0, $decl pl 0,
                   $decl pc 0, $decl k 0, $decl callee "", $decl isbrace $union (false, true))
  { $decl call iscall  $decl l nl  $decl c nc  $decl pline pl  $decl pcol pc  $decl args k
    $decl name callee  $decl brace isbrace }
$decl frames $specialize Pr.list ($call frame (false, 0, 0, 0, 0, 0, "", false))
$decl before $func ($decl t Lx.proto_token, $decl l 0, $decl c 0)
  $call Co.or ($call lt (t.line, l), $call Co.and ($call eq (t.line, l), $call lt (t.col, c)))
$decl bump_args $func ($decl fs frames.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f    fs.head
    $decl ret2 $call frames.cons ($call frame (f.call, f.l, f.c, f.pline, f.pcol,
                   $call add (f.args, 1), f.name, f.brace), fs.tail)
  }.ret2,
  $case fs fs
)
$decl pop_frame $func ($decl fs frames.node) $match fs (
  $case {$prop tag "cons"} $call frames.val (fs.tail),
  $case fs fs
)
// `pend` is 1 after a `$call` and 2 in the callee's name, `nm` as far as it is written, its
// last name at `nl`, `nc`.
$decl sig_walk $func ($decl ts Lx.toks.node, $decl l 0, $decl c 0, $decl fs frames.node,
                      $decl pend 0, $decl nm "", $decl nl 0, $decl nc 0) $match ts (
  $case {$prop tag "cons"} {
    $decl t    ts.head
    $decl k    t.kind
    $decl rest $call Lx.toks.val (ts.tail)
    $decl ret2 $if ($call Co.not ($call before (t, l, c))) fs
      ($if ($call eq_str (k, "lparen"))
           ($call sig_walk (rest, l, c, $call frames.cons ($call frame ($call eq (pend, 2), nl, nc,
                t.line, t.col, 0, nm, false), fs), 0, "", 0, 0))
      ($if ($call eq_str (k, "lbrace"))
           ($call sig_walk (rest, l, c, $call frames.cons ($call frame (false, 0, 0, t.line, t.col,
                0, "", true), fs), 0, "", 0, 0))
      ($if ($call Co.or ($call eq_str (k, "rparen"), $call eq_str (k, "rbrace")))
           ($call sig_walk (rest, l, c, $call pop_frame (fs), 0, "", 0, 0))
      ($if ($call eq_str (k, "comma"))
           ($call sig_walk (rest, l, c, $call bump_args (fs), 0, "", 0, 0))
      ($if ($call Co.and ($call eq_str (k, "keyword"), $call eq_str (t.text, "call")))
           ($call sig_walk (rest, l, c, fs, 1, "", 0, 0))
      ($if ($call Co.and ($call eq_str (k, "name"), $call eq (pend, 1)))
           ($call sig_walk (rest, l, c, fs, 2, t.text, t.line, t.col))
      ($if ($call Co.and ($call eq_str (k, "proj_name"), $call eq (pend, 2)))
           ($call sig_walk (rest, l, c, fs, 2, $call spliced (nm, ".", t.text), t.line,
                $call add (t.col, 1)))
           ($call sig_walk (rest, l, c, fs, 0, "", 0, 0)))))))))
  }.ret2,
  $case ts fs
)
// The frames from the nearest that is a call outward; none when no frame is a call.
$decl from_call $func ($decl fs frames.node) $match fs (
  $case {$prop tag "cons"} $if fs.head.call fs ($call from_call ($call frames.val (fs.tail))),
  $case fs fs
)
$decl call_frame $func ($decl fs frames.node) $match fs (
  $case {$prop tag "cons"} fs.head,
  $case fs ($call frame (false, 0, 0, 0, 0, 0, "", false))
)
// What closes each of the frames, innermost first.
$decl closers $func ($decl fs frames.node, $decl t S.proto_text) $match fs (
  $case {$prop tag "cons"}
    $do ($call t.write ($if fs.head.brace "}" ")")) ($call closers ($call frames.val (fs.tail), t)),
  $case fs ()
)
// How many more brackets the tokens after line `pl`, column `pc` and up to line `l` open than
// close.
$decl after_paren $func ($decl t Lx.proto_token, $decl pl 0, $decl pc 0)
  $call Co.or ($call lt (pl, t.line), $call Co.and ($call eq (t.line, pl), $call lt (pc, t.col)))
$decl balance $func ($decl ts Lx.toks.node, $decl pl 0, $decl pc 0, $decl l 0, $decl acc 0)
    $match ts (
  $case {$prop tag "cons"} {
    $decl t    ts.head
    $decl k    t.kind
    $decl d    $if ($call Co.not ($call Co.and ($call after_paren (t, pl, pc),
                       $call Co.not ($call lt (l, t.line))))) 0
                   ($if ($call Co.or ($call eq_str (k, "lparen"), $call eq_str (k, "lbrace"))) 1
                   ($if ($call Co.or ($call eq_str (k, "rparen"), $call eq_str (k, "rbrace"))) -1 0))
    $decl ret2 $if ($call lt (l, t.line)) acc
                   ($call balance ($call Lx.toks.val (ts.tail), pl, pc, l, $call add (acc, d)))
  }.ret2,
  $case ts acc
)
$decl repeat $func ($decl s "", $decl n 0, $decl t S.proto_text)
  $if ($call lt (0, n)) ($do ($call t.write (s)) ($call repeat (s, $call sub (n, 1), t))) ()
$decl split_by $func ($decl s "", $decl b 0, $decl i 0, $decl from 0, $decl acc Pa.pstrs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), b))
           ($call split_by (s, b, $call add (i, 1), $call add (i, 1),
                $call Pa.pstrs.cons ($call slice (s, from, i), acc)))
           ($call split_by (s, b, $call add (i, 1), from, acc)))
      ($call Pa.pstrs.reverse ($call Pa.pstrs.cons ($call slice (s, from, i), acc), Pa.pstrs.nil))
// The parameters' names of the `$func` a `$decl` or `$prop` at line `l`, column `c` binds,
// in order; none when there is no such binder or it binds something else.
$fwd def_params
$decl def_list $func ($decl xs Pa.nodes.node, $decl l 0, $decl c 0) $match xs (
  $case {$prop tag "cons"} {
    $decl r    $call def_params (xs.head, l, c)
    $decl ret2 $if ($call Pa.pstrs.is_nil (r)) ($call def_list ($call Pa.nodes.val (xs.tail), l, c))
                   r
  }.ret2,
  $case xs Pa.pstrs.nil
)
$decl def_params $func ($decl n Pa.proto_node, $decl l 0, $decl c 0) $match n (
  $case {$prop tag "form"} {
    $decl nn   $call Pa.operand (n, 0)
    $decl here $call Co.and ($call Co.or ($call Pa.is_kw (n, "decl"), $call Pa.is_kw (n, "prop")),
                   $call Co.and ($call eq (nn.line, l), $call eq (nn.col, c)))
    $decl ret2 $if here {
                   $decl init $call Pa.operand (n, 1)
                   $decl ret3 $if ($call Pa.is_kw (init, "func"))
                       ($call Pa.pstrs.reverse ($call Pa.param_binders ($call Pa.operand (init, 0)),
                            Pa.pstrs.nil))
                       Pa.pstrs.nil
                 }.ret3
                   ($call def_list ($call Pa.nodes.val (n.operands), l, c))
  }.ret2,
  $case {$prop tag "group"} $call def_list ($call Pa.nodes.val (n.items), l, c),
  $case {$prop tag "block"} $call def_list ($call Pa.nodes.val (n.items), l, c),
  $case n Pa.pstrs.nil
)
$decl strs_json $func ($decl xs Pa.pstrs.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call J.str (xs.head))) ($call strs_json (xs.tail, a)),
  $case xs ()
)
$decl sigs_json $func ($decl xs Pa.pstrs.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"} {
    $decl one  $call J.array_of ()
    $decl w    $call strs_json ($call split_by (xs.head, 31, 0, 0, Pa.pstrs.nil), one)
    $decl w2   $call a.push ($call one.build ())
    $decl ret2 $call sigs_json (xs.tail, a)
  }.ret2,
  $case xs ()
)
$decl sig_mode $func () {
  $decl path $call arg_at (2)
  $decl src  $call read_text ($call arg_at (1))
  $decl l    $call Co.or_else ($call str_to_int ($call arg_at (4)), 1)
  $decl c    $call Co.or_else ($call str_to_int ($call arg_at (5)), 1)
  $decl rs   $call roots_from (6, Pa.pstrs.nil)
  $decl ts   $call Lx.tokenize (src)
  $decl fs   $call from_call ($call sig_walk (ts, l, c, frames.nil, 0, "", 0, 0))
  $decl f    $call call_frame (fs)
  $decl out  $if ($call Co.not (f.call)) "null" {
    $decl po   $call add ($call line_start (src, f.pline, 0), f.pcol)
    $decl le   $call line_end (src, $call line_start (src, l, 0))
    $decl b    $call balance (ts, f.pline, f.pcol, l, 0)
    $decl t    $call S.text ()
    $decl w1   $call t.write ($call slice (src, 0, po))
    $decl w2   $call repeat (")", $call Co.max (1, $call sub (0, b)), t)
    $decl w3   $call repeat ("\n", $call sub (l, f.pline), t)
    $decl w4   $call t.write ($call slice (src, $call Co.max (le, po), $call len (src)))
    // And with every bracket still open around the call closed there too: a call typed
    // inside another that is not finished either.
    $decl t2   $call S.text ()
    $decl v1   $call t2.write ($call slice (src, 0, po))
    $decl v2   $call closers (fs, t2)
    $decl v3   $call repeat ("\n", $call sub (l, f.pline), t2)
    $decl v4   $call t2.write ($call slice (src, $call Co.max (le, po), $call len (src)))
    $decl p1   $call C.parse (src, path, rs)
    $decl p2   $call C.parse ($call S.copy_out ($call t.view ()), path, rs)
    $decl p    $if ($call parses (p1)) p1 ($if ($call parses (p2)) p2
                   ($call C.parse ($call S.copy_out ($call t2.view ()), path, rs)))
    $decl ix   $call C.infer_index ($call C.cached (p, $call cache_dir ()), f.l)
    $decl us   $call to_pstrs (ix.uses, Pa.pstrs.nil)
    $decl e    $call entry_exact (us, f.l, f.c)
    $decl df   $call field_at (e, 4, 0)
    $decl dl   $call int_at (e, 5)
    $decl dc   $call int_at (e, 6)
    $decl ast  $if ($call eq_str (df, "")) Pa.nodes.nil
                   ($if ($call eq_str (df, path)) ($call Pa.nodes.val (p.ast))
                        ($call Pa.nodes.val (($call Pa.parse ($call Co.or_else ($call I.read (df),
                             ""))).exprs)))
    $decl o    $call J.object ()
    $decl sa   $call J.array_of ()
    $decl ws   $call sigs_json ($call split_by ($call field_at (e, 7, 0), 30, 0, 0, Pa.pstrs.nil),
                   sa)
    $decl na   $call J.array_of ()
    $decl wn   $call strs_json ($call def_list (ast, dl, dc), na)
    $decl o1   $call o.put ("active", $call J.num (f.args))
    $decl o2   $call o.put ("name", $call J.str (f.name))
    $decl o3   $call o.put ("sigs", $call sa.build ())
    $decl o4   $call o.put ("names", $call na.build ())
    $decl ret2 $call J.text ($call o.build ())
  }.ret2
  $decl wr   $call write_file ($call arg_at (3), out)
  $decl ret  ()
}.ret

// The range of `n` bytes from line `l`, byte column `c` (both from 1) of `text`.
$decl span_range $func ($decl text "", $decl l 0, $decl c 0, $decl n 0) {
  $decl ls  $call line_start (text, l, 0)
  $decl a   $call add (ls, $call sub (c, 1))
  $decl ret $call range ($call position ($call sub (l, 1), $call units (text, ls, a, 0)),
                         $call position ($call sub (l, 1), $call units (text, ls,
                             $call add (a, n), 0)))
}.ret

// The entry under a request's position in its document, or "" — with the document's text.
$decl request_at $func ($decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl pos  $call J.get (ps, "position")
  $decl l    $call J.int_or ($call J.get (pos, "line"), -1)
  $decl ch   $call J.int_or ($call J.get (pos, "character"), 0)
  $decl open $call docs.has (uri)
  $decl text $call docs.get_or (uri, "")
  $decl e    $if ($call Co.and (open, $call Co.not ($call lt (l, 0))))
                 ($call entry_in ($call index_of (uri, text, $call add (l, 1)),
                     $call add (l, 1), $call byte_col (text, l, ch), text))
                 ""
  $decl ret  { $decl entry e  $decl doc uri  $decl body text }
}.ret

// LSP's hover: the name and its type, over the name.
$decl hover $func ($decl id J.null, $decl ps J.null) {
  $decl r   $call request_at (ps)
  $decl e   r.entry
  $decl ret $call respond (id, $if ($call eq_str (e, "")) J.null {
    $decl l    $call int_at (e, 0)
    $decl c    $call int_at (e, 1)
    $decl n    $call int_at (e, 2)
    $decl ls   $call line_start (r.body, l, 0)
    $decl nm   $call slice (r.body, $call add (ls, $call sub (c, 1)),
                   $call add ($call add (ls, $call sub (c, 1)), n))
    $decl t    $call S.text ()
    $decl w1   $call t.write ("```morphl\n")
    $decl w2   $call t.write (nm)
    $decl w3   $call t.write (": ")
    $decl w4   $call t.write ($call field_at (e, 3, 0))
    $decl w5   $call t.write ("\n```")
    $decl mc   $call J.object ()
    $decl m1   $call mc.put ("kind", $call J.str ("markdown"))
    $decl m2   $call mc.put ("value", $call J.str_own ($call S.copy_out ($call t.view ())))
    $decl o    $call J.object ()
    $decl o1   $call o.put ("contents", $call mc.build ())
    $decl o2   $call o.put ("range", $call span_range (r.body, l, c, n))
    $decl ret2 $call o.build ()
  }.ret2)
}.ret

// LSP's completion: an `--complete` child's names for the position, each with its kind and,
// as its detail, its type. Nothing when the document is not open or the child fails.
$decl comp_item $func ($decl e "") {
  $decl o   $call J.object ()
  $decl w1  $call o.put ("label", $call J.str ($call field_at (e, 0, 0)))
  $decl w2  $call o.put ("kind", $call J.num ($call int_at (e, 1)))
  $decl w3  $call o.put ("detail", $call J.str ($call field_at (e, 2, 0)))
  $decl ret $call o.build ()
}.ret
$decl comp_items $func ($decl xs J.values.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call comp_item ($call J.str_or (xs.head, ""))))
        ($call comp_items (xs.tail, a)),
  $case xs ()
)
$decl completion $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl pos  $call J.get (ps, "position")
  $decl l    $call J.int_or ($call J.get (pos, "line"), -1)
  $decl ch   $call J.int_or ($call J.get (pos, "character"), 0)
  $decl text $call docs.get_or (uri, "")
  $decl xs   $if ($call Co.and ($call docs.has (uri), $call Co.not ($call lt (l, 0))))
                 ($call J.items ($call child_json ("--complete", uri, text,
                     $call Pa.pstrs.cons ($call $primitives.int_to_str ($call add (l, 1)),
                         $call Pa.pstrs.cons ($call $primitives.int_to_str ($call byte_col (text, l,
                             ch)), Pa.pstrs.nil)), 2)))
                 J.values.nil
  $decl a    $call J.array_of ()
  $decl w    $call comp_items (xs, a)
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's signature help: a `--sig` child's signatures for the call around the position, each
// labelled `<callee> (<name>: <type>, …) -> <result>` (a parameter with no name known is its
// type alone), its parameters as offsets into the label, in UTF-16 units. The active one is
// the first signature with more parameters than the argument the cursor is at, else the
// first. Null outside a call, or when the callee's type is not a function's.
$decl ulen $func ($decl s "") $call units (s, 0, $call len (s), 0)
$decl sig_params $func ($decl ps J.values.node, $decl ns J.values.node, $decl t S.proto_text,
                        $decl at 0, $decl first $union (true, false), $decl a abuild) $match ps (
  $case {$prop tag "cons"} {
    $decl nm   $match ns ($case {$prop tag "cons"} $call J.str_or (ns.head, ""), $case ns "")
    $decl ty   $call J.str_or (ps.head, "")
    $decl one  $if ($call eq_str (nm, "")) ty ($call spliced (nm, ": ", ty))
    $decl sep  $if first "" ", "
    $decl w1   $call t.write (sep)
    $decl from $call add (at, $call ulen (sep))
    $decl w2   $call t.write (one)
    $decl to   $call add (from, $call ulen (one))
    $decl off  $call J.array_of ()
    $decl f1   $call off.push ($call J.num (from))
    $decl f2   $call off.push ($call J.num (to))
    $decl pi   $call J.object ()
    $decl p1   $call pi.put ("label", $call off.build ())
    $decl w3   $call a.push ($call pi.build ())
    $decl ret2 $call sig_params (ps.tail, $match ns ($case {$prop tag "cons"} ns.tail,
                   $case ns ns), t, to, false, a)
  }.ret2,
  $case ps ()
)
$decl sig_info $func ($decl name "", $decl sg J.null, $decl ns J.values.node) {
  $decl xs   $call J.items (sg)
  $decl res  $match xs ($case {$prop tag "cons"} $call J.str_or (xs.head, ""), $case xs "")
  $decl ps   $match xs ($case {$prop tag "cons"} xs.tail, $case xs xs)
  $decl t    $call S.text ()
  $decl w1   $call t.write (name)
  $decl w2   $call t.write (" (")
  $decl pa   $call J.array_of ()
  $decl w3   $call sig_params (ps, ns, t, $call add ($call ulen (name), 2), true, pa)
  $decl w4   $call t.write (") -> ")
  $decl w5   $call t.write (res)
  $decl o    $call J.object ()
  $decl o1   $call o.put ("label", $call J.str_own ($call S.copy_out ($call t.view ())))
  $decl o2   $call o.put ("parameters", $call pa.build ())
  $decl ret  $call o.build ()
}.ret
$decl sig_infos $func ($decl name "", $decl sgs J.values.node, $decl ns J.values.node,
                       $decl a abuild) $match sgs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call sig_info (name, sgs.head, ns)))
        ($call sig_infos (name, sgs.tail, ns, a)),
  $case sgs ()
)
$decl count $func ($decl xs J.values.node, $decl n 0) $match xs (
  $case {$prop tag "cons"} $call count (xs.tail, $call add (n, 1)),
  $case xs n
)
// The first of the signatures with more than `k` parameters, counting from `i`; 0 for none.
$decl sig_pick $func ($decl sgs J.values.node, $decl k 0, $decl i 0) $match sgs (
  $case {$prop tag "cons"}
    $if ($call lt ($call add (k, 1), $call count ($call J.items (sgs.head), 0))) i
        ($call sig_pick (sgs.tail, k, $call add (i, 1))),
  $case sgs 0
)
$decl signature_help $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl pos  $call J.get (ps, "position")
  $decl l    $call J.int_or ($call J.get (pos, "line"), -1)
  $decl ch   $call J.int_or ($call J.get (pos, "character"), 0)
  $decl text $call docs.get_or (uri, "")
  $decl got  $if ($call Co.and ($call docs.has (uri), $call Co.not ($call lt (l, 0))))
                 ($call child_json ("--sig", uri, text,
                     $call Pa.pstrs.cons ($call $primitives.int_to_str ($call add (l, 1)),
                         $call Pa.pstrs.cons ($call $primitives.int_to_str ($call byte_col (text, l,
                             ch)), Pa.pstrs.nil)), 2))
                 J.null
  $decl sgs  $call J.items ($call J.get (got, "sigs"))
  $decl k    $call J.int_or ($call J.get (got, "active"), 0)
  $decl ret  $call respond (id, $if ($call eq ($call count (sgs, 0), 0)) J.null {
    $decl a    $call J.array_of ()
    $decl w    $call sig_infos ($call J.str_or ($call J.get (got, "name"), ""), sgs,
                   $call J.items ($call J.get (got, "names")), a)
    $decl o    $call J.object ()
    $decl o1   $call o.put ("signatures", $call a.build ())
    $decl o2   $call o.put ("activeSignature", $call J.num ($call sig_pick (sgs, k, 0)))
    $decl o3   $call o.put ("activeParameter", $call J.num (k))
    $decl ret2 $call o.build ()
  }.ret2)
}.ret

// LSP's find-references: the uses in the document of the name under the position — the
// definition among them unless `context.includeDeclaration` is false.
$decl ref_locs $func ($decl xs J.values.node, $decl uri "", $decl text "", $decl skip "",
                      $decl a abuild) $match xs (
  $case {$prop tag "cons"} {
    $decl r    $call J.str_or (xs.head, "")
    $decl here $call spliced ($call field_at (r, 0, 0), "\t", $call field_at (r, 1, 0))
    $decl o    $call J.object ()
    $decl o1   $call o.put ("uri", $call J.str (uri))
    $decl o2   $call o.put ("range", $call span_range (text, $call int_at (r, 0), $call int_at (r, 1),
                   $call int_at (r, 2)))
    $decl w    $if ($call eq_str (here, skip)) () ($call a.push ($call o.build ()))
    $decl ret2 $call ref_locs (xs.tail, uri, text, skip, a)
  }.ret2,
  $case xs ()
)
// What a `--refs` child says of the name at the request's position in the document `uri`:
// the definition's site, then each use in the document — none when it is not open.
$decl refs_at $func ($decl uri "", $decl text "", $decl ps J.null) {
  $decl pos  $call J.get (ps, "position")
  $decl l    $call J.int_or ($call J.get (pos, "line"), -1)
  $decl ch   $call J.int_or ($call J.get (pos, "character"), 0)
  $decl ok   $call Co.and ($call docs.has (uri), $call Co.not ($call lt (l, 0)))
  $decl ret  $call J.items ($if ok
                 ($call child_json ("--refs", uri, text,
                     $call Pa.pstrs.cons ($call $primitives.int_to_str ($call add (l, 1)),
                         $call Pa.pstrs.cons ($call $primitives.int_to_str ($call byte_col (text, l,
                             ch)), Pa.pstrs.nil)), 2))
                 J.null)
}.ret
// `<line>\t<col>` of the definition at `site`, `<file>\t<line>\t<col>`, when the file is the
// document's; "" when it is elsewhere.
$decl def_here $func ($decl uri "", $decl site "") {
  $decl p   $call uri_path (uri)
  $decl ret $if ($call eq_str ($call field_at (site, 0, 0), p))
                ($call spliced ($call field_at (site, 1, 0), "\t", $call field_at (site, 2, 0))) ""
  $decl f   $call release_path (p, uri)
}.ret

$decl references $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl incl $call J.bool_or ($call J.get ($call J.get (ps, "context"), "includeDeclaration"), true)
  $decl text $call docs.get_or (uri, "")
  $decl xs   $call refs_at (uri, text, ps)
  $decl a    $call J.array_of ()
  $decl w    $match xs (
    $case {$prop tag "cons"} {
      // The definition, as `<file>\t<line>\t<col>`: left out, when asked, where it is in
      // this document.
      $decl skip $if incl "" ($call def_here (uri, $call J.str_or (xs.head, "")))
      $decl ret2 $call ref_locs (xs.tail, uri, text, skip, a)
    }.ret2,
    $case xs ())
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's document highlight: the name under the position wherever the document uses it, as
// `references` finds it, the definition marked as written (3) and every other use as text (1)
// — a use the checker reports does not say whether it reads or writes.
$decl highlights $func ($decl xs J.values.node, $decl text "", $decl def "", $decl a abuild)
  $match xs (
  $case {$prop tag "cons"} {
    $decl r    $call J.str_or (xs.head, "")
    $decl here $call spliced ($call field_at (r, 0, 0), "\t", $call field_at (r, 1, 0))
    $decl o    $call J.object ()
    $decl o1   $call o.put ("range", $call span_range (text, $call int_at (r, 0), $call int_at (r, 1),
                   $call int_at (r, 2)))
    $decl o2   $call o.put ("kind", $call J.num ($if ($call eq_str (here, def)) 3 1))
    $decl w    $call a.push ($call o.build ())
    $decl ret2 $call highlights (xs.tail, text, def, a)
  }.ret2,
  $case xs ()
)
$decl highlight $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl text $call docs.get_or (uri, "")
  $decl xs   $call refs_at (uri, text, ps)
  $decl a    $call J.array_of ()
  $decl w    $match xs (
    $case {$prop tag "cons"}
      $call highlights (xs.tail, text, $call def_here (uri, $call J.str_or (xs.head, "")), a),
    $case xs ())
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's document symbols: an `--symbols` child's top-level names, as `DocumentSymbol`s with
// the name's range for both ranges, since the AST keeps where a form starts and not where it
// ends.
$fwd doc_syms
$decl doc_sym $func ($decl v J.null, $decl text "") {
  $decl nm   $call J.str_or ($call J.get (v, "name"), "")
  $decl l    $call J.int_or ($call J.get (v, "line"), 1)
  $decl c    $call J.int_or ($call J.get (v, "col"), 1)
  $decl kids $call J.array_of ()
  $decl wk   $call doc_syms ($call J.items ($call J.get (v, "children")), text, kids)
  $decl o    $call J.object ()
  $decl o1   $call o.put ("name", $call J.str (nm))
  $decl o2   $call o.put ("kind", $call J.num ($call J.int_or ($call J.get (v, "kind"), 13)))
  // Two ranges, not one twice: a reply's tree is freed, and a shared part would be twice.
  $decl o3   $call o.put ("range", $call span_range (text, l, c, $call len (nm)))
  $decl o4   $call o.put ("selectionRange", $call span_range (text, l, c, $call len (nm)))
  $decl o5   $call o.put ("children", $call kids.build ())
  $decl ret  $call o.build ()
}.ret
$decl doc_syms $func ($decl xs J.values.node, $decl text "", $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call doc_sym (xs.head, text))) ($call doc_syms (xs.tail, text, a)),
  $case xs ()
)
$decl symbols $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl text $call docs.get_or (uri, "")
  $decl got  $if ($call docs.has (uri)) ($call child_json ("--symbols", uri, text, Pa.pstrs.nil))
                 J.null
  $decl a    $call J.array_of ()
  $decl w    $call doc_syms ($call J.items (got), text, a)
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's folding ranges: a `--fold` child's, its lines from 1 made from 0. A range of code has
// no kind; the others are "comment" and "imports".
$decl fold_ranges $func ($decl xs J.values.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"} $do {
    $decl v    xs.head
    $decl k    $call J.int_or ($call J.get (v, "k"), 0)
    $decl o    $call J.object ()
    $decl o1   $call o.put ("startLine", $call J.num ($call sub ($call J.int_or ($call J.get (v, "s"),
                   1), 1)))
    $decl o2   $call o.put ("endLine", $call J.num ($call sub ($call J.int_or ($call J.get (v, "e"),
                   1), 1)))
    $decl o3   $if ($call eq (k, 0)) ()
                   ($call o.put ("kind", $call J.str ($if ($call eq (k, 1)) "comment" "imports")))
    $decl ret2 $call a.push ($call o.build ())
  }.ret2 ($call fold_ranges (xs.tail, a)),
  $case xs ()
)
$decl folding $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl text $call docs.get_or (uri, "")
  $decl got  $if ($call docs.has (uri)) ($call child_json ("--fold", uri, text, Pa.pstrs.nil))
                 J.null
  $decl a    $call J.array_of ()
  $decl w    $call fold_ranges ($call J.items (got), a)
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's semantic tokens: a `--semtok` child's, each made relative to the one before — its
// line's distance, and its start's on the same line — with columns and lengths in UTF-16
// units. The legend is `sk_*`'s order.
$decl semtok_legend $func () {
  $decl ts  $call J.array_of ()
  $decl t0  $call ts.push ($call J.str ("namespace"))
  $decl t1  $call ts.push ($call J.str ("type"))
  $decl t2  $call ts.push ($call J.str ("typeParameter"))
  $decl t3  $call ts.push ($call J.str ("parameter"))
  $decl t4  $call ts.push ($call J.str ("variable"))
  $decl t5  $call ts.push ($call J.str ("property"))
  $decl t6  $call ts.push ($call J.str ("function"))
  $decl t7  $call ts.push ($call J.str ("method"))
  $decl t8  $call ts.push ($call J.str ("keyword"))
  $decl t9  $call ts.push ($call J.str ("string"))
  $decl t10 $call ts.push ($call J.str ("number"))
  $decl t11 $call ts.push ($call J.str ("comment"))
  $decl ms  $call J.array_of ()
  $decl m1  $call ms.push ($call J.str ("declaration"))
  $decl m2  $call ms.push ($call J.str ("defaultLibrary"))
  $decl o   $call J.object ()
  $decl o1  $call o.put ("tokenTypes", $call ts.build ())
  $decl o2  $call o.put ("tokenModifiers", $call ms.build ())
  $decl ret $call o.build ()
}.ret
$decl jn $func ($decl xs J.values.node, $decl k 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call eq (k, 0)) ($call J.int_or (xs.head, 0)) ($call jn (xs.tail, $call sub (k, 1))),
  $case xs 0
)
$decl jdrop $func ($decl xs J.values.node, $decl k 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq (k, 0)) xs ($call jdrop (xs.tail, $call sub (k, 1))),
  $case xs xs
)
$decl sem_at $func ($decl l 0, $decl ls 0, $decl s16 0)
  { $decl line l  $decl lstart ls  $decl col s16 }
// One token's five numbers pushed, relative to the token at line `pl`, unit `pc`.
$decl sem_one $func ($decl xs J.values.node, $decl text "", $decl cl 0, $decl ls 0, $decl pl 0,
                     $decl pc 0, $decl a abuild) {
  $decl l   $call jn (xs, 0)
  $decl ls2 $call ls_at (text, cl, ls, l)
  $decl b   $call add (ls2, $call sub ($call jn (xs, 1), 1))
  $decl s16 $call units (text, ls2, b, 0)
  $decl w1  $call a.push ($call J.num ($call sub (l, pl)))
  $decl w2  $call a.push ($call J.num ($if ($call eq (l, pl)) ($call sub (s16, pc)) s16))
  $decl w3  $call a.push ($call J.num ($call units (text, b, $call add (b, $call jn (xs, 2)), 0)))
  $decl w4  $call a.push ($call J.num ($call jn (xs, 3)))
  $decl w5  $call a.push ($call J.num ($call jn (xs, 4)))
  $decl ret $call sem_at (l, ls2, s16)
}.ret
$fwd sem_out
$decl sem_next $func ($decl r ($call sem_at (0, 0, 0)), $decl xs J.values.node, $decl text "",
                      $decl a abuild)
  $call sem_out ($call jdrop (xs, 5), text, r.line, r.lstart, r.line, r.col, a)
$decl sem_out $func ($decl xs J.values.node, $decl text "", $decl cl 0, $decl ls 0, $decl pl 0,
                     $decl pc 0, $decl a abuild) $match xs (
  $case {$prop tag "cons"} $call sem_next ($call sem_one (xs, text, cl, ls, pl, pc, a), xs, text, a),
  $case xs ()
)
$decl semantic_tokens $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl text $call docs.get_or (uri, "")
  $decl got  $if ($call docs.has (uri)) ($call child_json ("--semtok", uri, text, Pa.pstrs.nil))
                 J.null
  $decl a    $call J.array_of ()
  $decl w    $call sem_out ($call J.items (got), text, 1, 0, 1, 0, a)
  $decl o    $call J.object ()
  $decl o1   $call o.put ("data", $call a.build ())
  $decl ret  $call respond (id, $call o.build ())
}.ret

// A `file://` URI for a path: every byte but an unreserved one and `/` escaped (RFC 3986).
$decl hex_digit $func ($decl d 0) $call slice ("0123456789ABCDEF", d, $call add (d, 1))
$decl plain_byte $func ($decl b 0)
  $if ($call Co.or ($call Co.and ($call lt (96, b), $call lt (b, 123)),
                    $call Co.and ($call lt (64, b), $call lt (b, 91)))) true
  ($if ($call Co.and ($call lt (47, b), $call lt (b, 58))) true
  ($if ($call eq (b, 45)) true ($if ($call eq (b, 46)) true ($if ($call eq (b, 95)) true
  ($if ($call eq (b, 126)) true ($call eq (b, 47)))))))
$decl uri_go $func ($decl p "", $decl i 0, $decl t S.proto_text)
  $if ($call lt (i, $call len (p))) {
    $decl b    $call byte (p, i)
    $decl w    $if ($call plain_byte (b)) ($call t.write ($call slice (p, i, $call add (i, 1))))
                   ($do ($call t.write ("%"))
                        ($do ($call t.write ($call hex_digit ($call div (b, 16))))
                             ($call t.write ($call hex_digit ($call mod (b, 16))))))
    $decl ret2 $call uri_go (p, $call add (i, 1), t)
  }.ret2 ()
$decl uri_of $func ($decl p "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write ("file://")
  $decl w2  $call uri_go (p, 0, t)
  $decl ret $call S.copy_out ($call t.view ())
}.ret

// LSP's go-to-definition: where the name under the position was bound, or null for one the
// root block binds or that is not a name.
$decl definition $func ($decl id J.null, $decl ps J.null) {
  $decl r   $call request_at (ps)
  $decl e   r.entry
  $decl f   $if ($call eq_str (e, "")) "" ($call field_at (e, 4, 0))
  $decl ret $if ($call eq_str (f, "")) ($call respond (id, J.null)) {
    $decl mine $call eq_str (f, $call uri_path (r.doc))
    // Another file is read from disk, and given back once its range is measured.
    $decl body $if mine r.body ($call read_text (f))
    $decl o    $call J.object ()
    $decl o1   $call o.put ("uri", $if mine ($call J.str (r.doc)) ($call J.str_own ($call uri_of (f))))
    $decl o2   $call o.put ("range", $call span_range (body, $call int_at (e, 5),
                   $call int_at (e, 6), $call int_at (e, 2)))
    $decl rp   $call respond (id, $call o.build ())
    $decl ret2 $if mine () ($call release (body))
  }.ret2
}.ret

// ------------------------------------------------------------------ rename
//
// LSP's rename: every use of the definition the name at the position has, in every file of
// the workspace that can name it, rewritten — or a refusal, saying why, when that cannot be
// done safely. The definition's file and the document are asked, and, for a file's top-level
// name, each `.mpl` file under the workspace's root that holds the name and imports a module
// named as the definition's file is (`std/vec.mpl` from `"std/vec"`, `"vec"` or
// `"compiler"`'s kind). Each through an `--uses` child, on the editor's text where the file is
// open and the disk's where it is not. It refuses:
//
// - a new name that is not one (§2.1);
// - a name with no definition: the root block's, or a field of a value;
// - a file where the name is written somewhere the checker does not resolve, or, for a
//   definition that is not a file's top-level name, a field of a value — either might be
//   this definition, and a rename that missed one would break the program quietly;
// - a rename that changes what any name in the definition's file means: the file renamed is
//   checked again, and must bind exactly the renamed places to the definition, write the new
//   name nowhere the checker does not resolve, and have no more errors than before. That is
//   what catches the new name shadowing a binding or being shadowed by one, and §4.1's one
//   binding per block.
//
// A projection `x.f` whose `x` is a module reached other than through its `$import`'s name
// is a field of a value to the checker, and is not followed for a top-level name.

$decl keys $specialize Pr.list 0
$decl key_mul 1000000

// A `keys` list's cells given back, as `strs_free` gives a `Pa.pstrs` list's.
$fwd keys_free
$decl keys_free_at $func ($decl xs keys.node, $decl a 0)
  $do ($call $primitives.raw_free (a)) ($call keys_free (xs))
$decl keys_free $func ($decl xs keys.node) $match xs (
  $case {$prop tag "cons"}
    $call keys_free_at ($call keys.val (xs.tail), $call $primitives.box_ptr (xs.tail)),
  $case xs ()
)
$fwd keys_rev_free
$decl keys_rev_free_at $func ($decl xs keys.node, $decl a 0, $decl acc keys.node)
  $do ($call $primitives.raw_free (a)) ($call keys_rev_free (xs, acc))
$decl keys_rev_free $func ($decl xs keys.node, $decl acc keys.node) $match xs (
  $case {$prop tag "cons"}
    $call keys_rev_free_at ($call keys.val (xs.tail), $call $primitives.box_ptr (xs.tail),
        $call keys.cons (xs.head, acc)),
  $case xs acc
)

$decl valid_name $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($if ($call eq (i, 0)) ($call Lx.is_ident_start ($call byte (s, i)))
                ($call Lx.is_ident_cont ($call byte (s, i))))
           ($call valid_name (s, $call add (i, 1))) false)
      ($call Co.and ($call lt (0, $call len (s)),
          $call Co.not ($call Co.or ($call eq_str (s, "true"), $call eq_str (s, "false")))))

// The name around byte `b` of `text`: where it starts and ends, `s` = `e` for none.
$decl word_back $func ($decl t "", $decl ls 0, $decl i 0)
  $if ($call Co.and ($call lt (ls, i), $call Lx.is_ident_cont ($call byte (t, $call sub (i, 1)))))
      ($call word_back (t, ls, $call sub (i, 1))) i
$decl word_fwd $func ($decl t "", $decl i 0)
  $if ($call Co.and ($call lt (i, $call len (t)), $call Lx.is_ident_cont ($call byte (t, i))))
      ($call word_fwd (t, $call add (i, 1))) i
$decl word_at $func ($decl text "", $decl l 0, $decl ch 0) {
  $decl ls  $call line_start (text, $call add (l, 1), 0)
  $decl b   $call add (ls, $call sub ($call byte_col (text, l, ch), 1))
  $decl s0  $call word_back (text, ls, b)
  $decl ret { $decl ls0 ls  $decl s s0  $decl e $call word_fwd (text, s0) }
}.ret

// The name under a request's position and its definition's site, `<file>\t<line>\t<col>`
// ("" for none), from an `--refs` child.
$decl rename_target $func ($decl ps J.null) {
  $decl u    $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl pos  $call J.get (ps, "position")
  $decl l    $call J.int_or ($call J.get (pos, "line"), -1)
  $decl ch   $call J.int_or ($call J.get (pos, "character"), 0)
  $decl tx   $call docs.get_or (u, "")
  $decl ok   $call Co.and ($call docs.has (u), $call Co.not ($call lt (l, 0)))
  $decl w    $call word_at (tx, $if ok l 0, ch)
  $decl nm   $call slice (tx, w.s, w.e)
  $decl got  $if ($call Co.and (ok, $call lt (w.s, w.e)))
                 ($call child_json ("--refs", u, tx,
                     $call Pa.pstrs.cons ($call $primitives.int_to_str ($call add (l, 1)),
                         $call Pa.pstrs.cons ($call $primitives.int_to_str (
                             $call add ($call sub (w.s, w.ls0), 1)), Pa.pstrs.nil)), 2))
                 J.null
  $decl its  $call J.items (got)
  $decl st0  $match its ($case {$prop tag "cons"} $call J.str_or (its.head, ""), $case its "")
  // The name's place, which `prepare_rename` makes a range of: a tree nothing sends is never
  // given back.
  $decl ret  { $decl uri u  $decl text tx  $decl name nm  $decl site st0
               $decl line $call add (l, 1)  $decl col $call add ($call sub (w.s, w.ls0), 1)
               $decl n $call sub (w.e, w.s) }
}.ret

// Whether the document `uri` is the file `path`, the path made for it given back.
$decl same_path $func ($decl uri "", $decl path "") {
  $decl p   $call uri_path (uri)
  $decl ret $call eq_str (p, path)
  $decl f   $call release_path (p, uri)
}.ret
// The open document whose file is `path`, or "".
$decl doc_for $func ($decl path "", $decl i 0)
  $if ($call lt (i, $call docs.length ()))
      ($if ($call same_path ($call docs.key_at (i), path)) ($call docs.key_at (i))
           ($call doc_for (path, $call add (i, 1))))
      ""

// The paths of a walk, each kept for the message (`take`), consed onto `acc`: the walk's
// cells are given back.
$decl took_paths $func ($decl xs ($call Fs.strs.empty ()), $decl acc Pa.pstrs.node)
  $if ($call xs.is_empty ()) acc
      ($call took_paths ($call xs.rest (),
                         $call Pa.pstrs.cons ($call took ($call xs.head ()), acc)))
// The `.mpl` files under the workspace's root, hidden directories left out, each kept until
// the message is answered (`std/fs`'s walk, which `find` was).
$decl ws_files $func ()
  $if ($call eq_str ($call Co.sval (st.base), "")) Pa.pstrs.nil {
    $decl xs   $call Fs.walk_with ($call Co.sval (st.base), false, ".mpl")
    $decl ret2 $call took_paths (xs, Pa.pstrs.nil)
    $decl fc   $call xs.free ()
  }.ret2

// What `import` names the file `path` by, as it ends a string: its base name less `.mpl`
// and the closing quote, `vec"` for `std/vec.mpl`.
$decl base_from $func ($decl p "", $decl i 0)
  $if ($call lt (0, i))
      ($if ($call eq ($call byte (p, $call sub (i, 1)), 47)) i
           ($call base_from (p, $call sub (i, 1))))
      0
$decl import_key $func ($decl path "") {
  $decl e   $if ($call S.ends_with (path, ".mpl")) ($call sub ($call len (path), 4)) ($call len (path))
  $decl ret $call spliced ($call slice (path, $call base_from (path, e), e), "\"", "")
}.ret

// A file's answer, as rename uses it.
$decl key_of $func ($decl v J.null)
  $call add ($call mul ($call int_at ($call J.str_or (v, ""), 0), key_mul),
             $call int_at ($call J.str_or (v, ""), 1))
// `xs` is the caller's to consume: the cells before `k`'s place are read into `acc` and freed,
// and `acc`'s as it is put back in order.
$fwd ins_key
$decl ins_key_at $func ($decl k 0, $decl xs keys.node, $decl a 0, $decl acc keys.node)
  $do ($call $primitives.raw_free (a)) ($call ins_key (k, xs, acc))
$decl ins_key $func ($decl k 0, $decl xs keys.node, $decl acc keys.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head, k))
        ($call ins_key_at (k, $call keys.val (xs.tail), $call $primitives.box_ptr (xs.tail),
            $call keys.cons (xs.head, acc)))
        ($call keys_rev_free (acc, $if ($call eq (xs.head, k)) xs ($call keys.cons (k, xs)))),
  $case xs ($call keys_rev_free (acc, $call keys.cons (k, keys.nil)))
)
// A file's places, sorted by position and each once.
$decl keys_of $func ($decl vs J.values.node, $decl acc keys.node) $match vs (
  $case {$prop tag "cons"}
    $call keys_of (vs.tail, $call ins_key ($call key_of (vs.head), acc, keys.nil)),
  $case vs acc
)
$decl same_keys $func ($decl a keys.node, $decl b keys.node) $match a (
  $case {$prop tag "cons"} $match b (
    $case {$prop tag "cons"}
      $if ($call eq (a.head, b.head))
          ($call same_keys ($call keys.val (a.tail), $call keys.val (b.tail)))
          false,
    $case b false),
  $case a $match b ($case {$prop tag "cons"} false, $case b true)
)

$decl file_ans $func ($decl path "", $decl text "", $decl nm "", $decl site "")
  $call child_json ("--uses", path, text,
      $call Pa.pstrs.cons (nm, $call Pa.pstrs.cons ($call field_at (site, 0, 0),
          $call Pa.pstrs.cons ($call field_at (site, 1, 0),
          $call Pa.pstrs.cons ($call field_at (site, 2, 0), Pa.pstrs.nil)))))

// `<path>:<line>:<col>` of the first of a file's places.
$decl first_at $func ($decl path "", $decl vs J.values.node) $match vs (
  $case {$prop tag "cons"} {
    $decl r    $call J.str_or (vs.head, "")
    $decl lc   $call spliced ($call field_at (r, 0, 0), ":", $call field_at (r, 1, 0))
    $decl ret2 $call spliced (path, ":", lc)
    $decl f    $call release (lc)
    $decl t    $call take (ret2, J.null)
  }.ret2,
  $case vs path
)
// Kept until the message is answered (`take`), as a refusal's reason must be to be sent.
$decl why $func ($decl a "", $decl b "", $decl c "", $decl d "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (a)
  $decl w2  $call t.write (b)
  $decl w3  $call t.write (c)
  $decl w4  $call t.write (d)
  $decl ret $call S.copy_out ($call t.view ())
  $decl tk  $call take (ret, J.null)
}.ret

// Why a file's answer refuses the rename of `nm`, or "": `top` is whether the definition is
// a file's top-level name.
$decl refusal $func ($decl path "", $decl v J.null, $decl nm "", $decl top Co.bool)
  $if ($call J.is_null (v)) ($call why ("cannot rename '", nm, "': the checker failed on ", path)) {
    $decl xs   $call J.items ($call J.get (v, "unknown"))
    $decl ys   $call J.items ($call J.get (v, "fields"))
    $decl ret2 $match xs (
      $case {$prop tag "cons"}
        $call why ("cannot rename '", nm, "': at ", $call why ($call first_at (path, xs),
            " the checker resolves it to no definition, so it may be this one", "", "")),
      $case xs $if top ""
        ($match ys (
          $case {$prop tag "cons"}
            $call why ("cannot rename '", nm, "': at ", $call why ($call first_at (path, ys),
                " it is a field of a value, and a value's type does not say where its fields ",
                "were written", "")),
          $case ys "")))
  }.ret2

// The edits of one file into `ch`, as `{range, newText}`, under its URI.
$decl edits_go $func ($decl vs J.values.node, $decl text "", $decl old "", $decl nw "",
                      $decl a abuild) $match vs (
  $case {$prop tag "cons"} {
    $decl r    $call J.str_or (vs.head, "")
    $decl o    $call J.object ()
    $decl o1   $call o.put ("range", $call span_range (text, $call int_at (r, 0), $call int_at (r, 1),
                   $call len (old)))
    $decl o2   $call o.put ("newText", $call J.str (nw))
    $decl w    $call a.push ($call o.build ())
    $decl ret2 $call edits_go (vs.tail, text, old, nw, a)
  }.ret2,
  $case vs ()
)

// `text` with `old` at each of the places `ks` replaced by `nw`, and where the places and the
// definition's are then: `{txt, places, def}`.
$decl renamed_go $func ($decl text "", $decl ks keys.node, $decl old "", $decl nw "",
                        $decl line 0, $decl lstart 0, $decl prev 0, $decl nth 0, $decl dk 0,
                        $decl t S.proto_text, $decl acc keys.node, $decl dacc 0) $match ks (
  $case {$prop tag "cons"} {
    $decl l    $call div (ks.head, key_mul)
    $decl c    $call mod (ks.head, key_mul)
    $decl ls   $if ($call eq (l, line)) lstart
                   ($call line_start (text, $call add ($call sub (l, line), 1), lstart))
    $decl k    $if ($call eq (l, line)) nth 0
    $decl off  $call add (ls, $call sub (c, 1))
    $decl d    $call sub ($call len (nw), $call len (old))
    $decl nk   $call add (ks.head, $call mul (k, d))
    $decl w1   $call t.write ($call slice (text, prev, off))
    $decl w2   $call t.write (nw)
    $decl ret2 $call renamed_go (text, $call keys.val (ks.tail), old, nw, l, ls,
                   $call add (off, $call len (old)), $call add (k, 1), dk, t,
                   $call keys.cons (nk, acc), $if ($call eq (ks.head, dk)) nk dacc)
  }.ret2,
  $case ks {
    $decl w      $call t.write ($call slice (text, prev, $call len (text)))
    $decl txt    $call S.copy_out ($call t.view ())
    $decl places $call keys_rev_free (acc, keys.nil)
    $decl def    dacc
  }
)

// Why renaming the definition at `site` in its own file, `path`, from `old` to `nw` changes
// what a name there means, or "". `v` is the file's answer before.
$decl clash $func ($decl path "", $decl text "", $decl v J.null, $decl site "", $decl old "",
                   $decl nw "") {
  $decl dk   $call add ($call mul ($call int_at (site, 1), key_mul), $call int_at (site, 2))
  $decl ks   $call keys_of ($call J.items ($call J.get (v, "uses")), keys.nil)
  $decl r    $call renamed_go (text, ks, old, nw, 1, 0, 0, 0, dk, $call S.text (), keys.nil, dk)
  $decl fk   $call keys_free (ks)
  $decl dl   $call $primitives.int_to_str ($call div (r.def, key_mul))
  $decl dc   $call $primitives.int_to_str ($call mod (r.def, key_mul))
  $decl ns   $call why (path, "\t", dl, $call why ("\t", dc, "", ""))
  $decl fd   $do ($call release (dl)) ($call release (dc))
  $decl v2   $call file_ans (path, r.txt, nw, ns)
  $decl fr   $call release (r.txt)
  $decl xs   $call J.items ($call J.get (v2, "unknown"))
  $decl ks2  $call keys_of ($call J.items ($call J.get (v2, "uses")), keys.nil)
  $decl ok   $call Co.and ($call Co.not ($call J.is_null (v2)), $call same_keys (ks2, r.places))
  $decl fk2  $do ($call keys_free (ks2)) ($call keys_free (r.places))
  $decl ret  $if ($call Co.not (ok))
                 ($call why ("cannot rename '", old, "' to '", $call why (nw, "': in ", path,
                     ", that changes which definition some name means")))
             ($match xs (
               $case {$prop tag "cons"}
                 $call why ("cannot rename '", old, "' to '", $call why (nw, "': ",
                     $call first_at (path, xs), " writes it where the checker does not resolve it")),
               $case xs
                 $if ($call lt ($call J.int_or ($call J.get (v, "errors"), 0),
                               $call J.int_or ($call J.get (v2, "errors"), 0)))
                     ($call why ("cannot rename '", old, "' to '", $call why (nw, "': ", path,
                         " has more errors after it")))
                     ""))
}.ret

// Each file in `ps`, asked and its edits put in `ch` — until one refuses, whose reason is
// the answer ("" when none did). `done` holds the files already asked.
$decl rename_files $func ($decl ps Pa.pstrs.node, $decl old "", $decl nw "", $decl site "",
                          $decl top Co.bool, $decl ch obuild, $decl done Pa.pstrs.node)
  $match ps (
  $case {$prop tag "cons"}
    $if ($call Pa.mem_pstr (done, ps.head))
        ($call rename_files (ps.tail, old, nw, site, top, ch, done)) {
      $decl uri  $call doc_for (ps.head, 0)
      $decl text $if ($call eq_str (uri, "")) ($call read_text (ps.head))
                     ($call docs.get_or (uri, ""))
      $decl v    $call file_ans (ps.head, text, old, site)
      $decl no   $call refusal (ps.head, v, old, top)
      $decl ed   $if ($call eq_str (no, "")) {
          $decl a    $call J.array_of ()
          $decl us   $call J.items ($call J.get (v, "uses"))
          $decl w    $call edits_go (us, text, old, nw, a)
          $decl ret3 $match us (
            $case {$prop tag "cons"}
              // A key `J.free` leaves: kept for the message (`take`).
              $call ch.put ($if ($call eq_str (uri, ""))
                                ($call took ($call uri_of (ps.head))) uri,
                            $call a.build ()),
            $case us ())
        }.ret3 ()
      // A file read from disk is given back: the edits hold only positions in it.
      $decl f    $if ($call eq_str (uri, "")) ($call release (text)) ()
      $decl ret2 $if ($call eq_str (no, ""))
                     ($call rename_files (ps.tail, old, nw, site, top, ch,
                         $call Pa.pstrs.cons (ps.head, done)))
                     ($do ($call strs_free (done, 0)) no)
    }.ret2,
  $case ps $do ($call strs_free (done, 0)) ""
)

// The workspace's files that may name a top-level `old` of `path`.
$decl may_name $func ($decl fs Pa.pstrs.node, $decl old "", $decl key "", $decl acc Pa.pstrs.node)
  $match fs (
  $case {$prop tag "cons"} {
    $decl uri  $call doc_for (fs.head, 0)
    $decl text $if ($call eq_str (uri, "")) ($call read_text (fs.head))
                   ($call docs.get_or (uri, ""))
    $decl hit  $call Co.and ($call S.contains (text, old), $call S.contains (text, key))
    // A file read from disk is given back once it is searched.
    $decl f    $if ($call eq_str (uri, "")) ($call release (text)) ()
    $decl ret2 $call may_name (fs.tail, old, key, $if hit ($call Pa.pstrs.cons (fs.head, acc)) acc)
  }.ret2,
  $case fs ($call strs_rev_free (acc, Pa.pstrs.nil))
)

$decl prepare_rename $func ($decl id J.null, $decl ps J.null) {
  $decl r   $call rename_target (ps)
  $decl ret $if ($call eq_str (r.site, ""))
      ($call respond_err (id, -32803, $if ($call eq_str (r.name, "")) "there is no name here"
          ($call why ("cannot rename '", r.name, "': it is bound by the root block, or is a ",
              "field of a value"))))
      {
        $decl o    $call J.object ()
        $decl o1   $call o.put ("range", $call span_range (r.text, r.line, r.col, r.n))
        $decl o2   $call o.put ("placeholder", $call J.str (r.name))
        $decl ret2 $call respond (id, $call o.build ())
      }.ret2
}.ret

$decl rename $func ($decl id J.null, $decl ps J.null) {
  $decl nw   $call J.str_or ($call J.get (ps, "newName"), "")
  $decl r    $call rename_target (ps)
  $decl ret  $if ($call Co.not ($call valid_name (nw, 0)))
      ($call respond_err (id, -32602, $call why ("'", nw, "' is not a name", "")))
    ($if ($call eq_str (r.site, ""))
      ($call respond_err (id, -32803, $if ($call eq_str (r.name, "")) "there is no name here"
          ($call why ("cannot rename '", r.name, "': it is bound by the root block, or is a ",
              "field of a value"))))
    {
      $decl path $call field_at (r.site, 0, 0)
      $decl furi $call doc_for (path, 0)
      $decl ftxt $if ($call eq_str (furi, "")) ($call read_text (path))
                     ($call docs.get_or (furi, ""))
      $decl v    $call file_ans (path, ftxt, r.name, r.site)
      $decl top  $call J.bool_or ($call J.get (v, "top"), false)
      $decl no0  $call refusal (path, v, r.name, top)
      $decl same $call eq_str (nw, r.name)
      $decl no1  $if ($call Co.or ($call Co.not ($call eq_str (no0, "")), same)) no0
                     ($call clash (path, ftxt, v, r.site, r.name, nw))
      $decl ch   $call J.object ()
      $decl fs   $if top ($call ws_files ()) Pa.pstrs.nil
      $decl ik   $call import_key (path)
      $decl more $if top ($call may_name (fs, r.name, ik, Pa.pstrs.nil)) Pa.pstrs.nil
      $decl fl   $do ($call strs_free (fs, 0)) ($call release (ik))
      $decl up   $call uri_path (r.uri)
      $decl all  $call Pa.pstrs.cons (path, $call Pa.pstrs.cons (up, more))
      $decl no   $if ($call Co.or ($call Co.not ($call eq_str (no1, "")), same)) no1
                     ($call rename_files (all, r.name, nw, r.site, top, ch, Pa.pstrs.nil))
      $decl fa   $do ($call strs_free (all, 0)) ($call release_path (up, r.uri))
      $decl o    $call J.object ()
      $decl o1   $call o.put ("changes", $call ch.build ())
      $decl ov   $call o.build ()
      $decl ff   $if ($call eq_str (furi, "")) ($call release (ftxt)) ()
      // The edits made before a refusal are not sent, and are given back here.
      $decl ret2 $if ($call eq_str (no, "")) ($call respond (id, ov))
                     ($do ($call J.free (ov)) ($call respond_err (id, -32803, no)))
    }.ret2)
}.ret

// ------------------------------------------------------- workspace symbols
//
// LSP's workspace symbols: the names `--symbols` lists in every `.mpl` file under the workspace's
// root (`ws_files`) and every open document, those holding the query's characters in order, case
// aside, as `SymbolInformation`s. One `--wsym` child reads them all; an open document is written
// to a file of its own for it, since the editor's text is not the disk's.

// The open documents from `i`, as `<uri> <file>` pairs in front of `acc`, each written to `fs`'s
// next file; and those files, to be removed.
$decl ws_docs $func ($decl i 0, $decl acc Pa.pstrs.node, $decl fs Pa.pstrs.node)
  $if ($call lt (i, $call docs.length ())) {
    $decl n    $call $primitives.int_to_str (i)
    $decl ext  $call spliced (".ws", n, ".mpl")
    $decl f    $call tmp_name (ext)
    $decl fe   $do ($call release (n)) ($call release (ext))
    $decl w    $call write_file (f, $call docs.get_or ($call docs.key_at (i), ""))
    $decl ret2 $call ws_docs ($call add (i, 1),
                   $call Pa.pstrs.cons (f, $call Pa.pstrs.cons ($call docs.key_at (i), acc)),
                   $call Pa.pstrs.cons (f, fs))
  }.ret2 { $decl pairs acc  $decl files fs }
// The files on disk, as `<path> <path>` pairs in front of `acc`, but those open, which are
// their documents'.
$decl ws_disk $func ($decl xs Pa.pstrs.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call ws_disk (xs.tail, $if ($call eq_str ($call doc_for (xs.head, 0), ""))
                                ($call Pa.pstrs.cons (xs.head, $call Pa.pstrs.cons (xs.head, acc)))
                                acc),
  $case xs acc
)
// Each file removed and its name given back.
$decl drop_files $func ($decl xs Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $do ($call unlink (xs.head)) ($do ($call release (xs.head)) ($call drop_files (xs.tail))),
  $case xs ()
)
$decl ws_sym $func ($decl r "") {
  $decl l    $call int_at (r, 0)
  $decl lb   $call field_at (r, 6, 0)
  $decl cont $call field_at (r, 5, 0)
  $decl loc  $call J.object ()
  $decl l1   $call loc.put ("uri", $if ($call S.starts_with (lb, "/"))
                 ($call J.str_own ($call uri_of (lb))) ($call J.str (lb)))
  $decl l2   $call loc.put ("range", $call range ($call position (l, $call int_at (r, 1)),
                 $call position (l, $call int_at (r, 2))))
  $decl o    $call J.object ()
  $decl o1   $call o.put ("name", $call J.str ($call field_at (r, 4, 0)))
  $decl o2   $call o.put ("kind", $call J.num ($call int_at (r, 3)))
  $decl o3   $call o.put ("location", $call loc.build ())
  $decl o4   $if ($call eq_str (cont, "")) () ($call o.put ("containerName", $call J.str (cont)))
  $decl ret  $call o.build ()
}.ret
$decl ws_syms $func ($decl xs J.values.node, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call ws_sym ($call J.str_or (xs.head, "")))) ($call ws_syms (xs.tail, a)),
  $case xs ()
)
$decl workspace_symbols $func ($decl id J.null, $decl ps J.null) {
  $decl q    $call J.str_or ($call J.get (ps, "query"), "")
  $decl od   $call ws_docs (0, Pa.pstrs.nil, Pa.pstrs.nil)
  $decl fs   $call ws_files ()
  $decl prs  $call ws_disk (fs, od.pairs)
  $decl np   $call $primitives.int_to_str ($call div ($call Pa.pstrs.length (prs, 0), 2))
  // `child_json` gives back the cells, `prs`'s copy among them, and the strings here after.
  $decl got  $call child_json ("--wsym", "", "",
                 $call Pa.pstrs.cons (q, $call Pa.pstrs.cons (np,
                     $call Pa.pstrs.reverse (prs, Pa.pstrs.nil))))
  $decl rm   $call drop_files (od.files)
  $decl fr   $do ($call release (np))
                 ($do ($call strs_free (fs, 0))
                      ($do ($call strs_free (prs, 0)) ($call strs_free (od.files, 0))))
  $decl a    $call J.array_of ()
  $decl w    $call ws_syms ($call J.items (got), a)
  $decl ret  $call respond (id, $call a.build ())
}.ret

// LSP's code actions: for an "unknown name 'X'" diagnostic where `X.f` is written, a quick fix
// per module under the workspace with a top-level `f` (`--imports`), adding
// `$decl X $import "<name>"` after the document's last top-level `$import`. Only the first such
// diagnostic the request carries is answered, and only it runs a child: an editor asks for code
// actions wherever the cursor stops.
$decl unknown_pre "unknown name '"
// `X` from the diagnostic's message, or "".
$decl unknown_of $func ($decl m "")
  $if ($call S.starts_with (m, unknown_pre)) {
    $decl i    $call len (unknown_pre)
    $decl e    $call S.find (m, "'", i)
    $decl ret2 $match e ($case {$prop tag "some"} $call slice (m, i, e.v), $case e "")
  }.ret2 ""
// The identifier at byte `i` of `t`, ending where its characters do.
$decl ident_end $func ($decl t "", $decl i 0)
  $if ($call Co.and ($call lt (i, $call len (t)), $call Lx.is_ident_cont ($call byte (t, i))))
      ($call ident_end (t, $call add (i, 1))) i
// The field projected off `X` written at the diagnostic's start, or "".
$decl field_after $func ($decl text "", $decl d J.null, $decl x "") {
  $decl st   $call J.get ($call J.get (d, "range"), "start")
  $decl l    $call J.int_or ($call J.get (st, "line"), 0)
  $decl ls   $call line_start (text, $call add (l, 1), 0)
  $decl b    $call add ($call add (ls, $call sub ($call byte_col (text, l,
                 $call J.int_or ($call J.get (st, "character"), 0)), 1)), $call len (x))
  $decl dot  $call Co.and ($call lt ($call add (b, 1), $call len (text)),
                 $call eq ($call byte (text, b), 46))
  $decl ret  $if ($if dot ($call Lx.is_ident_start ($call byte (text, $call add (b, 1)))) false)
                 ($call slice (text, $call add (b, 1), $call ident_end (text, $call add (b, 1))))
                 ""
}.ret
// The first diagnostic of `ds` that is a fix's, or null.
$decl fixable $func ($decl ds J.values.node, $decl text "") $match ds (
  $case {$prop tag "cons"} {
    $decl x    $call unknown_of ($call J.str_or ($call J.get (ds.head, "message"), ""))
    $decl ret2 $if ($if ($call eq_str (x, "")) false
                        ($call Co.not ($call eq_str ($call field_after (text, ds.head, x), ""))))
                   ds.head ($call fixable (ds.tail, text))
  }.ret2,
  $case ds J.null
)
$decl fix_action $func ($decl uri "", $decl x "", $decl nm "", $decl l 0) {
  $decl t    $call S.text ()
  $decl w1   $call t.write ("$decl ")
  $decl w2   $call t.write (x)
  $decl w3   $call t.write (" $import \"")
  $decl w4   $call t.write (nm)
  $decl w5   $call t.write ("\"")
  $decl line $call S.copy_out ($call t.view ())
  $decl te   $call J.object ()
  $decl e1   $call te.put ("range", $call range ($call position (l, 0), $call position (l, 0)))
  $decl e2   $call te.put ("newText", $call J.str_own ($call spliced (line, "\n", "")))
  $decl es   $call J.array_of ()
  $decl e3   $call es.push ($call te.build ())
  $decl ch   $call J.object ()
  $decl c1   $call ch.put (uri, $call es.build ())
  $decl ed   $call J.object ()
  $decl d1   $call ed.put ("changes", $call ch.build ())
  $decl o    $call J.object ()
  $decl o1   $call o.put ("title", $call J.str_own ($call spliced ("Add ", line, "")))
  $decl o2   $call o.put ("kind", $call J.str ("quickfix"))
  // No `diagnostics`: a reply shares nothing with the request, which is freed apart.
  $decl o4   $call o.put ("edit", $call ed.build ())
  $decl fr   $call release (line)
  $decl ret  $call o.build ()
}.ret
$decl fix_actions $func ($decl xs J.values.node, $decl uri "", $decl d J.null, $decl x "",
                         $decl l 0, $decl a abuild) $match xs (
  $case {$prop tag "cons"}
    $do ($call a.push ($call fix_action (uri, x, $call J.str_or (xs.head, ""), l)))
        ($call fix_actions (xs.tail, uri, d, x, l, a)),
  $case xs ()
)
$decl code_action $func ($decl id J.null, $decl ps J.null) {
  $decl uri  $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl text $call docs.get_or (uri, "")
  $decl d    $if ($call docs.has (uri))
                 ($call fixable ($call J.items ($call J.get ($call J.get (ps, "context"),
                     "diagnostics")), text)) J.null
  $decl x    $call unknown_of ($call J.str_or ($call J.get (d, "message"), ""))
  $decl a    $call J.array_of ()
  $decl w    $if ($call eq_str (x, "")) () {
      $decl f    $call field_after (text, d, x)
      $decl fs   $call ws_files ()
      $decl np   $call $primitives.int_to_str ($call Pa.pstrs.length (fs, 0))
      // `child_json` gives back the list's cells, `fs`'s among them; the paths are `find`'s
      // output, kept for the message.
      $decl got  $call child_json ("--imports", uri, text,
                     $call Pa.pstrs.cons (f, $call Pa.pstrs.cons (np, fs)))
      $decl fr   $call release (np)
      $decl ret2 $call fix_actions ($call J.items ($call J.get (got, "names")), uri, d, x,
                     $call J.int_or ($call J.get (got, "line"), 0), a)
    }.ret2
  $decl ret  $call respond (id, $call a.build ())
}.ret

// --------------------------------------------------------------- the methods

$decl capabilities $func () {
  $decl sync $call J.object ()
  $decl s1   $call sync.put ("openClose", $call J.boolean (true))
  $decl s2   $call sync.put ("change", $call J.num (2))
  $decl sv   $call J.object ()
  $decl s3   $call sync.put ("save", $call sv.build ())
  $decl caps $call J.object ()
  $decl c1   $call caps.put ("textDocumentSync", $call sync.build ())
  $decl c2   $call caps.put ("hoverProvider", $call J.boolean (true))
  $decl c3   $call caps.put ("definitionProvider", $call J.boolean (true))
  $decl tc   $call J.array_of ()
  $decl tc1  $call tc.push ($call J.str ("."))
  $decl cp   $call J.object ()
  $decl cp1  $call cp.put ("triggerCharacters", $call tc.build ())
  $decl c4   $call caps.put ("completionProvider", $call cp.build ())
  $decl c5   $call caps.put ("referencesProvider", $call J.boolean (true))
  $decl c5h  $call caps.put ("documentHighlightProvider", $call J.boolean (true))
  $decl c5w  $call caps.put ("workspaceSymbolProvider", $call J.boolean (true))
  $decl c6   $call caps.put ("documentSymbolProvider", $call J.boolean (true))
  $decl c6f  $call caps.put ("foldingRangeProvider", $call J.boolean (true))
  $decl tkp  $call J.object ()
  $decl tk1  $call tkp.put ("legend", $call semtok_legend ())
  $decl tk2  $call tkp.put ("full", $call J.boolean (true))
  $decl c6s  $call caps.put ("semanticTokensProvider", $call tkp.build ())
  $decl c6a  $call caps.put ("codeActionProvider", $call J.boolean (true))
  $decl rp   $call J.object ()
  $decl rp1  $call rp.put ("prepareProvider", $call J.boolean (true))
  $decl c7   $call caps.put ("renameProvider", $call rp.build ())
  $decl sht  $call J.array_of ()
  $decl st1  $call sht.push ($call J.str ("("))
  $decl st2  $call sht.push ($call J.str (","))
  $decl sh   $call J.object ()
  $decl sh1  $call sh.put ("triggerCharacters", $call sht.build ())
  $decl c8   $call caps.put ("signatureHelpProvider", $call sh.build ())
  $decl info $call J.object ()
  $decl i1   $call info.put ("name", $call J.str ("morphl-lsp"))
  $decl i2   $call info.put ("version", $call J.str ("0.1"))
  $decl o    $call J.object ()
  $decl o1   $call o.put ("capabilities", $call caps.build ())
  $decl o2   $call o.put ("serverInfo", $call info.build ())
  $decl ret  $call o.build ()
}.ret

// `r` against `base`, unless it is absolute.
$decl under $func ($decl base "", $decl r "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write (base)
  $decl w2  $call t.write ("/")
  $decl w3  $call t.write (r)
  $decl ret $call S.copy_out ($call t.view ())
}.ret
$decl add_root $func ($decl base "", $decl r "", $decl acc Pa.pstrs.node)
  $if ($call eq_str (r, "")) acc
      ($call Pa.pstrs.cons ($if ($call S.starts_with (r, "/")) ($call own (r))
                                ($call under (base, r)), acc))
// The workspace's root folder, then the roots named relative to it.
$decl rel_roots $func ($decl base "", $decl xs J.values.node, $decl acc Pa.pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call rel_roots (base, xs.tail, $call add_root (base, $call J.str_or (xs.head, ""), acc)),
  $case xs ($call Pa.pstrs.reverse (acc, Pa.pstrs.nil))
)

$decl initialize $func ($decl id J.null, $decl ps J.null) {
  $decl ru   $call J.str_or ($call J.get (ps, "rootUri"), "")
  // Kept, so copied: the message's strings go with it.
  $decl base $call own ($if ($call eq_str (ru, ""))
                                ($call J.str_or ($call J.get (ps, "rootPath"), ""))
                                ($call uri_path (ru)))
  $decl opts $call J.items ($call J.get ($call J.get (ps, "initializationOptions"), "roots"))
  $decl rs   $call rel_roots (base, opts, $call add_root ("", base, Pa.pstrs.nil))
  $decl w    $set st.roots rs
  $decl wb   $set st.base base
  $decl ret  $call respond (id, $call capabilities ())
}.ret

// ------------------------------------------------------------ documents' text
//
// An open document's bytes are the server's own, from the root's raw memory, and `docs` holds
// a `Str` over them: a change (incremental, `change: 2`) writes the text it leaves into new
// memory and frees the old, and closing frees it. The compiled runtime frees no `Str`, so
// holding the text as one, and the editor sending the whole of it each time, kept about three
// times a document's size for every keystroke (lsp/README.md). Nothing else may hold a
// document's `Str` past the message being answered.

// `old` with bytes `a` to `b` replaced by `ins`, in memory of its own.
$decl spliced_doc $func ($decl old "", $decl a 0, $decl b 0, $decl ins "") {
  $decl lo  $call len (old)
  $decl li  $call len (ins)
  $decl n   $call add ($call add (a, li), $call sub (lo, b))
  $decl po  $call $primitives.str_ptr (old)
  $decl ret $if ($call eq (n, 0)) "" {
    $decl p    $call $primitives.raw_alloc (n)
    $decl ok   $if ($call eq (p, 0)) ($call panic ("morphl-lsp: out of memory")) 0
    $decl m1   $call S.copy (p, po, a)
    $decl m2   $call S.copy ($call add (p, a), $call $primitives.str_ptr (ins), li)
    $decl m3   $call S.copy ($call add (p, $call add (a, li)), $call add (po, b),
                   $call sub (lo, b))
    $decl ret2 $call $primitives.view (p, n)
  }.ret2
}.ret

// The byte offset of an LSP position in `text`: a line past the last is the end, and a
// character past its line's end that line's end.
$decl offset_of $func ($decl text "", $decl pos J.null) {
  $decl l   $call Co.max ($call J.int_or ($call J.get (pos, "line"), 0), 0)
  $decl ls  $call line_start (text, $call add (l, 1), 0)
  $decl ret $call byte_go (text, ls, $call line_end (text, ls),
                $call J.int_or ($call J.get (pos, "character"), 0))
}.ret
// The text one change leaves, `t` freed: its range replaced by its text, or with no range
// the whole document.
$decl apply_change $func ($decl t "", $decl c J.null) {
  $decl r   $call J.get (c, "range")
  $decl ins $call J.str_or ($call J.get (c, "text"), "")
  $decl all $call J.is_null (r)
  $decl a   $if all 0 ($call offset_of (t, $call J.get (r, "start")))
  $decl b   $if all ($call len (t)) ($call Co.max (a, $call offset_of (t, $call J.get (r, "end"))))
  $decl n   $call spliced_doc (t, a, b, ins)
  $decl f   $call release (t)
  $decl ret n
}.ret
// The changes applied in order, each to the text the one before it left.
$decl apply_all $func ($decl cs J.values.node, $decl t "") $match cs (
  $case {$prop tag "cons"} $call apply_all (cs.tail, $call apply_change (t, cs.head)),
  $case cs t
)

// `uri` as `docs` holds it: the key already there, or a copy of the server's own, which
// `closed` frees — `uri` is the message's.
$decl doc_key $func ($decl uri "") {
  $decl i   $call docs.slot (uri)
  $decl ret $if ($call docs.holds (i, uri)) ($call docs.key_at (i)) ($call own (uri))
}.ret

$decl opened $func ($decl ps J.null) {
  $decl td  $call J.get (ps, "textDocument")
  $decl uri $call doc_key ($call J.str_or ($call J.get (td, "uri"), ""))
  $decl old $call docs.get_or (uri, "")
  $decl t   $call J.str_or ($call J.get (td, "text"), "")
  $decl w   $call docs.put (uri, $call spliced_doc ("", 0, 0, t))
  $decl f   $call release (old)
  $decl ret $call to_check (uri)
}.ret
$decl changed $func ($decl ps J.null) {
  $decl uri $call doc_key ($call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"),
                ""))
  $decl cs  $call J.items ($call J.get (ps, "contentChanges"))
  $decl w   $call docs.put (uri, $call apply_all (cs, $call docs.get_or (uri, "")))
  $decl ret $call to_check (uri)
}.ret
// A save changes what every other open document imports from disk, so they are checked
// again too: the saved one first, the rest in the order `docs` keeps them.
$decl other $func ($decl uri "", $decl k "") $if ($call eq_str (k, uri)) () ($call to_check (k))
$decl others_go $func ($decl uri "", $decl i 0)
  $if ($call lt (i, $call docs.length ()))
      ($do ($call other (uri, $call docs.key_at (i))) ($call others_go (uri, $call add (i, 1)))) ()
$decl saved $func ($decl ps J.null) {
  $decl uri $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl w   $call to_check (uri)
  $decl ret $call others_go (uri, 0)
}.ret
$decl closed $func ($decl ps J.null) {
  $decl uri $call J.str_or ($call J.get ($call J.get (ps, "textDocument"), "uri"), "")
  $decl i   $call docs.slot (uri)
  $decl k   $if ($call docs.holds (i, uri)) ($call docs.key_at (i)) ""
  $decl f   $call release ($call docs.get_or (uri, ""))
  $decl d   $call dirty.remove (uri)
  $decl w   $call docs.remove (uri)
  $decl fk  $call release (k)
  $decl ret $call publish (uri, $call J.arr (J.values.nil))
}.ret

// LSP's `exit`: 0 after a `shutdown`, 1 without one, through BOOTSTRAP §2's `exit`.
$decl leave $func () {
  $decl f   $call I.stdout.flush ()
  $decl ret $call exit ($if ($call Co.bval (st.down)) 0 1)
}.ret

// `morphl/memory`, a request of this server's own: its resident size, in KiB, as Linux's
// `/proc/self/status` says (0 where there is none). `zig build test-lsp-memory` asks it before
// and after a few hundred messages, since what a message leaves behind is kept for good.
$decl digits_to $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call Co.and ($call lt (47, $call byte (s, i)), $call lt ($call byte (s, i), 58)))
           ($call digits_to (s, $call add (i, 1))) i)
      i
$decl spaces_to $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call S.is_space ($call byte (s, i))) ($call spaces_to (s, $call add (i, 1))) i) i
$decl rss_kb $func () {
  $decl t   $call read_text ("/proc/self/status")
  $decl f   $call S.find (t, "VmRSS:", 0)
  $decl k   $match f (
      $case {$prop tag "some"} {
        $decl a    $call spaces_to (t, $call add (f.v, 6))
        $decl n    $call slice (t, a, $call digits_to (t, a))
        $decl ret2 $call Co.or_else ($call str_to_int (n), 0)
      }.ret2,
      $case f 0)
  $decl r   $call release (t)
  $decl ret k
}.ret
$decl memory $func ($decl id J.null) {
  $decl o   $call J.object ()
  $decl o1  $call o.put ("rss", $call J.num ($call rss_kb ()))
  $decl ret $call respond (id, $call o.build ())
}.ret

$decl unknown $func ($decl id J.null, $decl m "") {
  $decl t   $call S.text ()
  $decl w1  $call t.write ("unknown method ")
  $decl w2  $call t.write (m)
  $decl ret $call respond_err (id, -32601, $call S.raw_str ($call t.view ()))
}.ret

$decl handle $func ($decl msg J.null) {
  $decl m   $call J.str_or ($call J.get (msg, "method"), "")
  $decl id  $call J.get (msg, "id")
  $decl ps  $call J.get (msg, "params")
  $decl req $call J.has (msg, "id")
  $decl ret $if ($call eq_str (m, "initialize")) ($call initialize (id, ps))
    ($if ($call eq_str (m, "shutdown")) ($do ($set st.down true) ($call respond (id, J.null)))
    ($if ($call eq_str (m, "exit")) ($call leave ())
    ($if ($call eq_str (m, "textDocument/didOpen")) ($call opened (ps))
    ($if ($call eq_str (m, "textDocument/didChange")) ($call changed (ps))
    ($if ($call eq_str (m, "textDocument/didSave")) ($call saved (ps))
    ($if ($call eq_str (m, "textDocument/didClose")) ($call closed (ps))
    ($if ($call eq_str (m, "textDocument/hover")) ($call hover (id, ps))
    ($if ($call eq_str (m, "textDocument/definition")) ($call definition (id, ps))
    ($if ($call eq_str (m, "textDocument/completion")) ($call completion (id, ps))
    ($if ($call eq_str (m, "textDocument/references")) ($call references (id, ps))
    ($if ($call eq_str (m, "textDocument/documentHighlight")) ($call highlight (id, ps))
    ($if ($call eq_str (m, "textDocument/documentSymbol")) ($call symbols (id, ps))
    ($if ($call eq_str (m, "textDocument/foldingRange")) ($call folding (id, ps))
    ($if ($call eq_str (m, "textDocument/semanticTokens/full")) ($call semantic_tokens (id, ps))
    ($if ($call eq_str (m, "textDocument/codeAction")) ($call code_action (id, ps))
    ($if ($call eq_str (m, "textDocument/prepareRename")) ($call prepare_rename (id, ps))
    ($if ($call eq_str (m, "textDocument/rename")) ($call rename (id, ps))
    ($if ($call eq_str (m, "textDocument/signatureHelp")) ($call signature_help (id, ps))
    ($if ($call eq_str (m, "workspace/symbol")) ($call workspace_symbols (id, ps))
    ($if ($call eq_str (m, "morphl/memory")) ($call memory (id))
    // A request the server does not know is answered; a notification is not (JSON-RPC 2.0).
    ($if req ($call unknown (id, m)) ())))))))))))))))))))))
}.ret

// A message answered, and its tree given back with the strings parsing copied, and what the
// children answered for it: nothing the server keeps past a message holds a part of it
// (`doc_key`, `initialize`).
$decl handle_text $func ($decl body "") {
  $decl r   $call J.parse (body)
  $decl ret $match r (
    $case {$prop tag "ok"}
      $do ($call handle (r.v)) ($do ($call give_back ()) ($call J.free_parsed (r.v, body))),
    $case r $call respond_err (J.null, -32700, "the message is not JSON"))
}.ret

// One message at a time until the input ends; a tail call, so a session is a loop (§7.7).
// The changed documents are checked whenever no message is waiting, so a burst of changes is
// checked once, at its last text, after any request that came with it is answered.
$decl serve $func ($decl m ($call read_message ())) $match m (
  $case {$prop tag "some"}
    $do ($call handle_text (m.v))
        ($do ($call release (m.v))
             ($do ($if ($call waiting ()) () ($call flush ()))
                  ($call serve ($call read_message ())))),
  $case m $call flush ()
)

// `main` answers "", so nothing is printed after it: an answer of unit would print `0`, and
// the checker's stdout is the server's, which is the protocol's stream.
$decl main $func () $do
  ($if ($call eq_str ($call arg_at (0), "--check")) ($call check_mode ())
  ($if ($call eq_str ($call arg_at (0), "--index")) ($call index_mode ())
  ($if ($call eq_str ($call arg_at (0), "--complete")) ($call complete_mode ())
  ($if ($call eq_str ($call arg_at (0), "--refs")) ($call refs_mode ())
  ($if ($call eq_str ($call arg_at (0), "--symbols")) ($call symbols_mode ())
  ($if ($call eq_str ($call arg_at (0), "--fold")) ($call fold_mode ())
  ($if ($call eq_str ($call arg_at (0), "--semtok")) ($call semtok_mode ())
  ($if ($call eq_str ($call arg_at (0), "--imports")) ($call imports_mode ())
  ($if ($call eq_str ($call arg_at (0), "--uses")) ($call uses_mode ())
  ($if ($call eq_str ($call arg_at (0), "--sig")) ($call sig_mode ())
  ($if ($call eq_str ($call arg_at (0), "--wsym")) ($call wsym_mode ())
       ($do ($call cache_export ()) ($call serve ($call read_message ()))))))))))))))
  ""
