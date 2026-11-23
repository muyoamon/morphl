// `mplc build` and `mplc test` (BUILD.md's B3 and B5), and what they share with `mplc`'s own
// compile: a pipeline from a file to C or an executable, its diagnostics on stderr.
//
// `mplc build [target…] [-Dname[=value]…] [-L dir…]` finds `build.mpl` in the working directory
// or the nearest one above it — the project's root, which every path the project names is
// relative to — and compiles it, against the root and each `-L` (where `std/build` is), to
// `.morphl/build-<hash>`. The hash is of its emitted C, so it covers everything it imports and
// the compiler that made it, and a hit skips only `cc`. That runs with `--out
// .morphl/project.json` and the `-D`s, and the project it writes (`std/build`'s JSON) says what
// to build: every `exe` target, or those named, each through the pipeline `mplc -o` takes with
// the target's resolver (B1) — the project's roots and map, then its own, then each `-L` —
// the project's warning levels (B6) and the target's `cc` flags, into `.morphl/bin/`, its
// objects cached in `.morphl/obj/` (B7, "objects" below). A
// `command` target runs its argv, from the working directory, only when it is named.
// A target naming passes (B8) is compiled by a driver generated for them ("passes" below).
//
// `mplc test [target…]` builds every `test` target, or those named, and runs each; exit
// status 0 is a pass, as `std/test` arranges. A failure is reported and the rest still run;
// any makes `mplc test` fail.
//
// The project is read by a reader for what `std/build` writes — objects, arrays and strings
// — rather than `std/json`, which would bring `std` into the compiler's own closure and a `-L`
// into every build of it.

$decl C  $import "compiler"
$decl I  $import "infer"
$decl IR $import "ir"
$decl L  $import "lexer"
$decl Pa $import "parser"
$decl P  $import "prelude"
$decl T  $import "types"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl from_code  $primitives.from_code
$decl read_file  $primitives.read_file
$decl list_dir   $primitives.list_dir
$decl array      $primitives.array

$decl strs Pa.pstrs

// ------------------------------------------------------------- diagnostics

// How every command fails: the message and a newline on stderr, and status 1 through
// BOOTSTRAP §2's `exit`. It was §8's `panic`, which §7.8 makes an abort: status 134, the
// code of a crash, for what is a user's mistake or a failing program.
$decl fail $func ($decl msg "")
  $do ($call eprint ($call concat (msg, "\n"))) ($call exit (1))

// The first diagnostic, formatted like stage 0's. `Pa.diag` carries the file that raised
// it, which need not be the file compiled (§10.7: a `$template`'s body is checked at the
// specialization site); `path` stands in when it has none.
$decl first_msg $func ($decl ds Pa.diags.node, $decl what "", $decl n 0, $decl path "")
  $match ds (
    $case {$prop tag "cons"}
      ($call concat (what, $call concat (": ", $call concat ($call int_to_str (n),
           $call concat (" error(s), first at ",
           $call concat ($if ($call eq_str (ds.head.file, "")) path ds.head.file,
           // `verify` and `link` have no source position to give (the typed tree
           // carries no spans), so a zero one is left out rather than printed.
           $call concat ($if ($call lt (0, ds.head.line))
               ($call concat (":", $call concat ($call int_to_str (ds.head.line),
                $call concat (":", $call int_to_str (ds.head.col))))) "",
           $call concat (": ", ds.head.msg)))))))),
    $case ds ($call concat (what, ": failed"))
  )

// One line per warning, on stderr, the file off the diagnostic as `first_msg`'s is.
$decl warn_all $func ($decl ds Pa.diags.node, $decl path "") $match ds (
  $case {$prop tag "cons"}
    $do ($call eprint ($call concat ($if ($call eq_str (ds.head.file, "")) path ds.head.file,
          $call concat ($if ($call lt (0, ds.head.line))
                            ($call concat (":", $call concat ($call int_to_str (ds.head.line),
                             $call concat (":", $call int_to_str (ds.head.col)))))
                            "",
          $call concat (": warning: ", $call concat (ds.head.msg, "\n"))))))
        ($call warn_all ($call Pa.diags.val (ds.tail), path)),
  $case ds ()
)

// ------------------------------------------------------------- linking

// The emitted-text cache (INCREMENTAL.md step 3c): where its entries are, the resolver, this
// compiler's checksum, and whether to use it at all — not for a target with passes, which
// rewrite the program, and not when the checksum cannot be had.
$decl ecx   $func ($decl d "", $decl rs strs.node, $decl s 0, $decl on $union (false, true))
  { $decl dir d  $decl roots rs  $decl sum s  $decl use on }
$decl no_ec $call ecx ("", strs.nil, 0, false)
// What a module's cached outputs and records are keyed under: a build with `#line` in its C
// (`-g`) keeps its own, since its text differs and its records were written with notes.
$decl ec_kind $func () $if ($call C.lines_on ()) "emit-g" "emit"
$decl ec_res $func ($decl o C.proto_emitted, $decl es strs.node) { $decl out o  $decl ents es }

// §9.1's `link` into `exe`, `cc` its extra arguments: "" or the first error.
$decl link_to $func ($decl out C.proto_emitted, $decl exe "", $decl cc $call array (0, ""),
                    $decl path "") {
  $decl lk  $call C.link (out, exe, cc)
  $decl ld  $call Pa.diags.val (lk.diagnostics)
  $decl nl  $call Pa.diags.length (ld, 0)
  $decl ret $if ($call lt (0, nl)) ($call first_msg (ld, "link", nl, path)) ""
}.ret
// ------------------------------------------------------------- the project's JSON

// What `std/build` writes: objects, arrays, strings and `true`. Any other value is `other`.
$decl jv $union (
  { $prop tag "str"  $decl v "" },
  { $prop tag "arr"  $decl items $alloc ($specialize P.list jv).node },
  { $prop tag "obj"  $decl keys $alloc strs.node  $decl vals $alloc ($specialize P.list jv).node },
  { $prop tag "true" },
  { $prop tag "other" }
)
$decl jvs   $specialize P.list jv
$decl jv_of $func ($decl x jv) x
$decl other $call jv_of ({ $prop tag "other" })

$decl jres       $func ($decl x jv, $decl j 0) { $decl v x  $decl i j }
$decl proto_jres $call jres (other, 0)
$decl jr         $func ($decl r proto_jres) r

$decl bad_json $func ($decl i 0)
  $call fail ($call concat ("mplc build: .morphl/project.json is malformed at byte ",
      $call int_to_str (i)))

$decl at_b $func ($decl s "", $decl i 0) $if ($call lt (i, $call len (s))) ($call byte (s, i)) -1
$decl is_ws $func ($decl c 0)
  $if ($call eq (c, 32)) true ($if ($call eq (c, 10)) true
      ($if ($call eq (c, 13)) true ($call eq (c, 9))))
// Every loop here is a tail call, so §7.7 makes it one: a block around the call would cost a
// frame per byte.
$decl skip_ws $func ($decl s "", $decl i 0)
  $if ($call is_ws ($call at_b (s, i))) ($call skip_ws (s, $call add (i, 1))) i

$decl hex_digit $func ($decl c 0)
  $if ($if ($call lt (47, c)) ($call lt (c, 58)) false) ($call sub (c, 48))
  ($if ($if ($call lt (96, c)) ($call lt (c, 103)) false) ($call sub (c, 87))
  ($if ($if ($call lt (64, c)) ($call lt (c, 71)) false) ($call sub (c, 55)) -1))
$decl hex4 $func ($decl s "", $decl i 0, $decl k 0, $decl acc 0)
  $if ($call eq (k, 4)) acc {
    $decl d   $call hex_digit ($call at_b (s, i))
    $decl ret $if ($call lt (d, 0)) ($call bad_json (i))
                  ($call hex4 (s, $call add (i, 1), $call add (k, 1),
                               $call add ($call mul (acc, 16), d)))
  }.ret
$decl code_str $func ($decl cp 0, $decl i 0) {
  $decl r   $call from_code (cp)
  $decl ret $match r ($case {$prop tag "some"} r.v, $case r ($call bad_json (i)))
}.ret

// A string's text from `i`, just after its opening quote: chunks newest first, joined once.
$decl jstr_res $func ($decl t "", $decl j 0) { $decl text t  $decl i j }

// The escape at `i` (a `\`): what it stands for, and the byte after it.
$decl esc_res $func ($decl p "", $decl j 0) { $decl piece p  $decl next j }
$decl esc_at $func ($decl s "", $decl i 0) {
  $decl e    $call at_b (s, $call add (i, 1))
  $decl u    $call eq (e, 117)
  $decl hi   $if u ($call hex4 (s, $call add (i, 2), 0, 0)) 0
  // A surrogate pair is one code point, written as two escapes.
  $decl pair $if ($if u ($if ($call lt (55295, hi)) ($call lt (hi, 56320)) false) false)
                 ($call eq ($call at_b (s, $call add (i, 6)), 92)) false
  $decl lo   $if pair ($call hex4 (s, $call add (i, 8), 0, 0)) 0
  $decl cp   $if pair ($call add (65536, $call add ($call mul ($call sub (hi, 55296), 1024),
                                                    $call sub (lo, 56320)))) hi
  $decl ret  $if u ($call esc_res ($call code_str (cp, i), $call add (i, $if pair 12 6)))
      ($call esc_res (
          $if ($call eq (e, 110)) "\n" ($if ($call eq (e, 116)) "\t"
          ($if ($call eq (e, 114)) ($call code_str (13, i))
          ($if ($call eq (e, 98)) ($call code_str (8, i))
          ($if ($call eq (e, 102)) ($call code_str (12, i))
          ($if ($call eq (e, 34)) "\"" ($if ($call eq (e, 92)) "\\"
          ($if ($call eq (e, 47)) "/" ($call bad_json (i))))))))),
          $call add (i, 2)))
}.ret
$decl proto_esc $call esc_res ("", 0)

$fwd jstr_esc
$decl jstr_c $func ($decl s "", $decl i 0, $decl from 0, $decl cs strs.node, $decl c 0)
  $if ($call lt (c, 0)) ($call bad_json (i))
  ($if ($call eq (c, 34))
       ($call jstr_res ($call P.join_chunks ($call strs.cons ($call slice (s, from, i), cs)),
                        $call add (i, 1)))
  ($if ($call eq (c, 92)) ($call jstr_esc (s, i, from, cs, $call esc_at (s, i)))
       ($call jstr_c (s, $call add (i, 1), from, cs, $call at_b (s, $call add (i, 1))))))
$decl jstr_esc $func ($decl s "", $decl i 0, $decl from 0, $decl cs strs.node, $decl e proto_esc)
  $call jstr_c (s, e.next, e.next,
      $call strs.cons (e.piece, $call strs.cons ($call slice (s, from, i), cs)),
      $call at_b (s, e.next))
$decl jstr_go $func ($decl s "", $decl i 0) $call jstr_c (s, i, i, strs.nil, $call at_b (s, i))

$fwd jvalue

$decl jitems $func ($decl s "", $decl i 0, $decl acc jvs.node) {
  $decl r    $call jr ($call jvalue (s, i))
  $decl j    $call skip_ws (s, r.i)
  $decl c    $call at_b (s, j)
  $decl xs   $call jvs.cons (r.v, acc)
  $decl ret  $if ($call eq (c, 44)) ($call jitems (s, $call skip_ws (s, $call add (j, 1)), xs))
      ($if ($call eq (c, 93))
           ($call jres ($call jv_of ({ $prop tag "arr"  $decl items $alloc ($call jvs.reverse (xs,
                jvs.nil)) }), $call add (j, 1)))
           ($call bad_json (j)))
}.ret
$decl jmembers $func ($decl s "", $decl i 0, $decl ks strs.node, $decl vs jvs.node) {
  $decl k    $if ($call eq ($call at_b (s, i), 34)) ($call jstr_go (s, $call add (i, 1)))
                 ($call bad_json (i))
  $decl j    $call skip_ws (s, k.i)
  $decl col  $if ($call eq ($call at_b (s, j), 58)) 0 ($call bad_json (j))
  $decl r    $call jr ($call jvalue (s, $call skip_ws (s, $call add (j, 1))))
  $decl n    $call skip_ws (s, r.i)
  $decl c    $call at_b (s, n)
  $decl ks2  $call strs.cons (k.text, ks)
  $decl vs2  $call jvs.cons (r.v, vs)
  $decl ret  $if ($call eq (c, 44))
                 ($call jmembers (s, $call skip_ws (s, $call add (n, 1)), ks2, vs2))
      ($if ($call eq (c, 125))
           ($call jres ($call jv_of ({ $prop tag "obj"
                $decl keys $alloc ($call strs.reverse (ks2, strs.nil))
                $decl vals $alloc ($call jvs.reverse (vs2, jvs.nil)) }), $call add (n, 1)))
           ($call bad_json (n)))
}.ret
// Anything else runs to the next `,`, `]`, `}` or space, and is `other` unless it is `true`.
$decl is_end $func ($decl c 0)
  $if ($call lt (c, 0)) true ($if ($call eq (c, 44)) true ($if ($call eq (c, 93)) true
      ($if ($call eq (c, 125)) true ($call lt (c, 33)))))
$decl jscalar $func ($decl s "", $decl i 0, $decl from 0)
  $if ($call is_end ($call at_b (s, i)))
      ($call jres ($if ($call eq_str ($call slice (s, from, i), "true"))
                       ($call jv_of ({ $prop tag "true" })) other, i))
      ($call jscalar (s, $call add (i, 1), from))
$decl jvalue $func ($decl s "", $decl i0 0) {
  $decl i   $call skip_ws (s, i0)
  $decl c   $call at_b (s, i)
  $decl ret $if ($call eq (c, 34)) {
      $decl t    $call jstr_go (s, $call add (i, 1))
      $decl ret2 $call jres ($call jv_of ({ $prop tag "str"  $decl v t.text }), t.i)
    }.ret2
    ($if ($call eq (c, 91)) {
       $decl j    $call skip_ws (s, $call add (i, 1))
       $decl ret2 $if ($call eq ($call at_b (s, j), 93))
           ($call jres ($call jv_of ({ $prop tag "arr"  $decl items $alloc jvs.node }),
                        $call add (j, 1)))
           ($call jitems (s, j, jvs.nil))
     }.ret2
    ($if ($call eq (c, 123)) {
       $decl j    $call skip_ws (s, $call add (i, 1))
       $decl ret2 $if ($call eq ($call at_b (s, j), 125))
           ($call jres ($call jv_of ({ $prop tag "obj"  $decl keys $alloc strs.node
                $decl vals $alloc jvs.node }), $call add (j, 1)))
           ($call jmembers (s, j, strs.nil, jvs.nil))
     }.ret2
    ($if ($call lt (c, 0)) ($call bad_json (i)) ($call jscalar (s, i, i)))))
}.ret

$decl get_in $func ($decl ks strs.node, $decl vs jvs.node, $decl k "") $match ks (
  $case {$prop tag "cons"} $match vs (
      $case {$prop tag "cons"}
        $if ($call eq_str (ks.head, k)) vs.head
            ($call get_in ($call strs.val (ks.tail), $call jvs.val (vs.tail), k)),
      $case vs other),
  $case ks other
)
// Member `k` of an object, or `other`.
$decl get $func ($decl v jv, $decl k "") $match v (
  $case {$prop tag "obj"} $call get_in ($call strs.val (v.keys), $call jvs.val (v.vals), k),
  $case v other
)
$decl str_of $func ($decl v jv) $match v ($case {$prop tag "str"} v.v, $case v "")
$decl is_true $func ($decl v jv) $match v ($case {$prop tag "true"} true, $case v false)
$decl strs_go $func ($decl xs jvs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call strs_go ($call jvs.val (xs.tail), $call strs.cons ($call str_of (xs.head), acc)),
  $case xs ($call strs.reverse (acc, strs.nil))
)
// An array of strings, in order; empty for anything else.
$decl strs_of $func ($decl v jv) $match v (
  $case {$prop tag "arr"} $call strs_go ($call jvs.val (v.items), strs.nil),
  $case v strs.nil
)
$decl items_of $func ($decl v jv) $match v (
  $case {$prop tag "arr"} $call jvs.val (v.items),
  $case v jvs.nil
)
// ------------------------------------------------------------- paths

// `p` from the project's root `r`: as it stands when `r` is the working directory or `p` is
// absolute. `rooted ("", p)` is `p`.
$decl rooted $func ($decl r "", $decl p "")
  $if ($call eq_str (r, "")) p
      ($if ($if ($call lt (0, $call len (p))) ($call eq ($call byte (p, 0), 47)) false) p
           ($call Pa.norm_path ($call concat (r, $call concat ("/", p)))))
// An object of strings as `<key><sep><value>` entries, in order.
$decl pairs_go $func ($decl ks strs.node, $decl vs jvs.node, $decl sep "", $decl f "",
                      $decl acc strs.node) $match ks (
  $case {$prop tag "cons"} $match vs (
      $case {$prop tag "cons"}
        $call pairs_go ($call strs.val (ks.tail), $call jvs.val (vs.tail), sep, f,
            $call strs.cons ($call concat (ks.head, $call concat (sep,
                $call rooted (f, $call str_of (vs.head)))), acc)),
      $case vs ($call strs.reverse (acc, strs.nil))),
  $case ks ($call strs.reverse (acc, strs.nil))
)
$decl pairs $func ($decl v jv, $decl sep "", $decl r "") $match v (
  $case {$prop tag "obj"}
    $call pairs_go ($call strs.val (v.keys), $call jvs.val (v.vals), sep, r, strs.nil),
  $case v strs.nil
)
$decl all_rooted $func ($decl r "", $decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call all_rooted (r, $call strs.val (xs.tail),
                      $call strs.cons ($call rooted (r, xs.head), acc)),
  $case xs ($call strs.reverse (acc, strs.nil))
)
$decl append $func ($decl xs strs.node, $decl ys strs.node)
  $call strs.reverse ($call strs.reverse (xs, strs.nil), ys)

$decl is_file $func ($decl p "") {
  $decl r   $call read_file (p)
  $decl ret $match r ($case {$prop tag "some"} true, $case r false)
}.ret
// The project's root: the working directory or the nearest above it holding `build.mpl`,
// as a path from here — "", "..", "../..". Sixteen levels up, then none.
$decl find_root $func ($decl r "", $decl n 0)
  $if ($call eq (n, 16)) ($call fail ("mplc build: no build.mpl here or in a directory above"))
      ($if ($call is_file ($call rooted (r, "build.mpl"))) r
           ($call find_root ($if ($call eq_str (r, "")) ".." ($call concat (r, "/..")),
                             $call add (n, 1))))

// Whether directory `d` has an entry named `nm` (`list_dir`'s names each end in a NUL).
$decl has_go $func ($decl s "", $decl nm "", $decl i 0, $decl from 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 0))
           ($if ($call eq_str ($call slice (s, from, i), nm)) true
                ($call has_go (s, nm, $call add (i, 1), $call add (i, 1))))
           ($call has_go (s, nm, $call add (i, 1), from)))
      false
$decl has_entry $func ($decl d "", $decl nm "") {
  $decl l   $call list_dir (d)
  $decl ret $match l ($case {$prop tag "some"} $call has_go (l.v, nm, 0, 0), $case l false)
}.ret

// A target's name as a file name: a `/` becomes `-`.
$decl file_go $func ($decl s "", $decl i 0, $decl from 0, $decl cs strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 47))
           ($call file_go (s, $call add (i, 1), $call add (i, 1),
                $call strs.cons ("-", $call strs.cons ($call slice (s, from, i), cs))))
           ($call file_go (s, $call add (i, 1), from, cs)))
      ($call P.join_chunks ($call strs.cons ($call slice (s, from, i), cs)))
$decl file_name $func ($decl s "") $call file_go (s, 0, 0, strs.nil)

// A list as an array, for `run` and `link`'s extra arguments.
$decl fill $func ($decl a $call array (0, ""), $decl xs strs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do {
      $decl c   $call at (a, i)
      $decl w   $set c xs.head
      $decl ret ()
    }.ret ($call fill (a, $call strs.val (xs.tail), $call add (i, 1))),
  $case xs ()
)
$decl to_array $func ($decl xs strs.node) {
  $decl a   $call array ($call strs.length (xs, 0), "")
  $decl f   $call fill (a, xs, 0)
  $decl ret a
}.ret

// `argv` run; its exit status, or -1 when it could not be started.
$decl status_of $func ($decl xs strs.node) {
  $decl r   $call run ($call to_array (xs))
  $decl ret $match r ($case {$prop tag "some"} r.v, $case r -1)
}.ret

// A hash of `s` continuing from `h`, for naming what `.morphl/` caches: FNV-1a over its bytes,
// in §8's wrapping arithmetic, made non-negative so a name is digits (`prune` keeps to
// those). `T.hash_str` scrambles every byte without overflowing, which a type's hash needs
// and a cache key does not — a hit compares the text it names (`same_text`) — and it was
// 6.5% of a warm `mplc build`, over every unit's C.
$decl fnv_go $func ($decl s "", $decl i 0, $decl n 0, $decl h 0)
  $if ($call lt (i, n))
      ($call fnv_go (s, $call add (i, 1), n,
           $call mul_wrap ($call bxor (h, $call byte (s, i)), 1099511628211)))
      ($call band (h, 9223372036854775807))
$decl text_hash $func ($decl s "", $decl h 0)
  $call fnv_go (s, 0, $call len (s), $call bxor (h, -3750763034362895579))

// ------------------------------------------------------------- the command

$decl starts_with $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))

// The arguments after `build` or `test`: names, `-D` options and `-L` roots.
$decl cmd $func ($decl n strs.node, $decl d strs.node, $decl l strs.node)
  { $decl names n  $decl defs d  $decl libs l }
$decl proto_cmd $call cmd (strs.nil, strs.nil, strs.nil)
$decl cmd_of $func ($decl xs strs.node, $decl c proto_cmd) $match xs (
  $case {$prop tag "cons"} {
    $decl rest $call strs.val (xs.tail)
    $decl ret  $if ($call eq_str (xs.head, "-L")) ($match rest (
        $case {$prop tag "cons"}
          $call cmd_of ($call strs.val (rest.tail), $call cmd (c.names, c.defs,
              $call strs.cons (rest.head, c.libs))),
        $case rest ($call fail ("mplc build: -L takes a directory"))))
      ($if ($call starts_with (xs.head, "-D"))
           ($call cmd_of (rest, $call cmd (c.names, $call strs.cons (xs.head, c.defs), c.libs)))
           ($call cmd_of (rest, $call cmd ($call strs.cons (xs.head, c.names), c.defs, c.libs))))
  }.ret,
  $case xs $call cmd ($call strs.reverse (c.names, strs.nil), $call strs.reverse (c.defs, strs.nil),
                      $call strs.reverse (c.libs, strs.nil))
)

$decl mem $func ($decl xs strs.node, $decl x "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head, x)) true ($call mem ($call strs.val (xs.tail), x)),
  $case xs false
)

// Where §9's interface cache is kept for this compiler: `.morphl/iface/<n>`, `n` from a
// checksum of the running compiler's binary (`C.cache_for`, which removes every other
// compiler's), or "" when there is none and the cache is off.
// Once a command: a process works under one root, and each sum is a `cksum` of the binary.
$decl sum_memo $mut $alloc -2
$decl self_sum $func ($decl r "")
  $if ($call eq ($call P.ival (sum_memo), -2))
      ($set sum_memo ($call C.self_sum ($call rooted (r, ".morphl/iface"))))
      ($call P.ival (sum_memo))
$decl iface_dir $func ($decl r "") $call C.cache_for ($call rooted (r, ".morphl/iface"))

// ------------------------------------------------------------- pruning
//
// What `.morphl/` keeps is what the latest commands used, so it does not grow by every
// edit: the build program now compiled, the passes drivers this compiler made, and the
// objects some executable there was last linked from (`record_use`). Done after a command
// succeeds, through `I.remove_in`. A build running beside it in the same project may lose
// an object it has compiled and not yet linked, and fail at the link: run them one at a time.

// `s` from `from` up to the first `nl` at or after `i`, and the lines after it, newest first.
$decl lines_go $func ($decl s "", $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 10))
           ($call lines_go (s, $call add (i, 1), $call add (i, 1),
               $if ($call eq (i, from)) acc ($call strs.cons ($call slice (s, from, i), acc))))
           ($call lines_go (s, $call add (i, 1), from, acc)))
      ($if ($call eq (i, from)) acc ($call strs.cons ($call slice (s, from, i), acc)))
$decl ends_with $func ($decl s "", $decl x "")
  $if ($call lt ($call len (s), $call len (x))) false
      ($call eq_str ($call slice (s, $call sub ($call len (s), $call len (x)), $call len (s)), x))
$decl listing $func ($decl d "") {
  $decl l   $call list_dir (d)
  $decl ret $match l ($case {$prop tag "some"} $call I.dir_names (l.v, 0, 0, strs.nil),
                      $case l strs.nil)
}.ret
// `build-<digits>` or its `.c`, and not `keep`'s.
$decl stale_build $func ($decl n "", $decl keep "") {
  $decl stem $if ($call ends_with (n, ".c")) ($call slice (n, 0, $call sub ($call len (n), 2))) n
  $decl ret  $if ($call eq_str (stem, keep)) false
      ($if ($call starts_with (stem, "build-"))
           ($call I.all_digits ($call slice (stem, 6, $call len (stem)), 0)) false)
}.ret
$decl stale_builds $func ($decl xs strs.node, $decl keep "", $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call stale_builds ($call strs.val (xs.tail), keep,
        $if ($call stale_build (xs.head, keep)) ($call strs.cons (xs.head, acc)) acc),
  $case xs acc
)
$decl prune_builds $func ($decl dot "", $decl keep "")
  $call I.remove_in (dot, $call stale_builds ($call listing (dot), keep, strs.nil))
// A passes driver's name before its hash: `passes-<sum>-`, `sum` the compiler's (`self_sum`).
$decl pass_prefix $func ($decl sum 0)
  $call concat ("passes-", $call concat ($call int_to_str (sum), "-"))

// A passes driver, its source or its executable, that is not this compiler's: each is
// compiled by the compiler that was running, so only that compiler ever finds it again.
$decl stale_passes $func ($decl xs strs.node, $decl pre "", $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call stale_passes ($call strs.val (xs.tail), pre,
        $if ($call starts_with (xs.head, "passes-"))
            ($if ($call starts_with (xs.head, pre)) acc ($call strs.cons (xs.head, acc))) acc),
  $case xs acc
)

// What the records in `obj` keep: `keep` the objects named by a record whose executable is
// still in `dots` (`.morphl/`'s names) or `bins` (`.morphl/bin/`'s), `gone` the others.
$decl kept_r $func ($decl k strs.node, $decl g strs.node) { $decl keep k  $decl gone g }
$decl proto_kept $call kept_r (strs.nil, strs.nil)
$decl owner_there $func ($decl own "", $decl dots strs.node, $decl bins strs.node)
  $if ($call starts_with (own, "bin/"))
      ($call mem (bins, $call slice (own, 4, $call len (own)))) ($call mem (dots, own))
$decl kept_of $func ($decl obj "", $decl xs strs.node, $decl dots strs.node, $decl bins strs.node,
                    $decl k proto_kept) $match xs (
  $case {$prop tag "cons"} {
    $decl n    xs.head
    $decl rest $call strs.val (xs.tail)
    $decl ret  $if ($call ends_with (n, ".used")) {
        $decl rf   $call read_file ($call rooted (obj, n))
        $decl ls   $match rf ($case {$prop tag "some"}
                                 $call strs.reverse ($call lines_go (rf.v, 0, 0, strs.nil),
                                                     strs.nil),
                              $case rf strs.nil)
        $decl ret2 $match ls (
            $case {$prop tag "cons"}
              $if ($call owner_there (ls.head, dots, bins))
                  ($call kept_of (obj, rest, dots, bins,
                       $call kept_r ($call append ($call strs.val (ls.tail), k.keep), k.gone)))
                  ($call kept_of (obj, rest, dots, bins,
                       $call kept_r (k.keep, $call strs.cons (n, k.gone)))),
            $case ls ($call kept_of (obj, rest, dots, bins,
                          $call kept_r (k.keep, $call strs.cons (n, k.gone)))))
      }.ret2 ($call kept_of (obj, rest, dots, bins, k))
  }.ret,
  $case xs k
)
// An object or its unit, `<digits>.o` or `.c`, that no kept record names, and an emitted-text
// cache entry, `<digits>.e`, or a lowering record, `<digits>.l`, likewise.
$decl unkept $func ($decl xs strs.node, $decl keep strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl n    xs.head
    $decl stem $call I.less_suffix (n, ".o")
    $decl st2  $if ($call eq_str (stem, "")) ($call I.less_suffix (n, ".c")) stem
    $decl ste0 $call I.less_suffix (n, ".e")
    $decl ste  $if ($call eq_str (ste0, "")) ($call I.less_suffix (n, ".l")) ste0
    $decl gone $if ($call I.all_digits (st2, 0))
                   ($call P.not ($call mem (keep, $call concat (st2, ".o"))))
                   ($if ($call I.all_digits (ste, 0)) ($call P.not ($call mem (keep, n))) false)
    $decl ret  $call unkept ($call strs.val (xs.tail), keep,
                   $if gone ($call strs.cons (n, acc)) acc)
  }.ret,
  $case xs acc
)
$decl prune $func ($decl r "") {
  $decl dot  $call rooted (r, ".morphl")
  $decl obj  $call rooted (dot, "obj")
  $decl sum  $call self_sum (r)
  $decl pp   $if ($call lt (sum, 0)) 0
                 ($call I.remove_in (dot, $call stale_passes ($call listing (dot),
                     $call pass_prefix (sum), strs.nil)))
  $decl dots $call listing (dot)
  $decl bins $call listing ($call rooted (dot, "bin"))
  $decl os   $call listing (obj)
  $decl k    $call kept_of (obj, os, dots, bins, proto_kept)
  $decl ret  $call I.remove_in (obj, $call unkept (os, k.keep, k.gone))
}.ret

// ------------------------------------------------------------- up to date
//
// A target is built again only when something it is made from has changed: the files its
// entry imports, transitively, this compiler's binary, and the target's resolver, levels,
// `cc` arguments and verify flag (`target_key`). The key is kept in the target's record of
// what it used (`record_use`), and a build whose key is the one there, with the executable
// still in `.morphl/bin/`, does nothing at all — a warm `mplc build morphl-lsp` with no edit
// otherwise parsed, typed, lowered and emitted the whole closure to find every object cached.

// Every file the names `ns` resolve to from `from` (`Pa.resolve_from`, as `parse` does),
// onto `acc`.
$decl resolve_all $func ($decl from "", $decl base "", $decl rs strs.node, $decl ns strs.node,
                         $decl acc strs.node) $match ns (
  $case {$prop tag "cons"}
    $call resolve_all (from, base, rs, $call strs.val (ns.tail),
        $call strs.cons ($call Pa.resolve_from (from, base, rs, ns.head), acc)),
  $case ns acc
)
// Every name `text` imports, at any depth: each `$import` keyword's string. Read off the
// tokens, not the parse, since an `$import` may stand anywhere an expression may and
// `I.imports_of` reads only the top level; one in a comment is no token, and one that is
// not followed by a string imports nothing.
$decl import_after $func ($decl ts L.toks.node, $decl acc strs.node) $match ts (
  $case {$prop tag "cons"}
    $if ($call eq_str (ts.head.kind, "str")) ($call strs.cons (ts.head.text, acc)) acc,
  $case ts acc
)
$decl tok_imports $func ($decl ts L.toks.node, $decl acc strs.node) $match ts (
  $case {$prop tag "cons"}
    $call tok_imports ($call L.toks.val (ts.tail),
        $if ($if ($call eq_str (ts.head.kind, "keyword")) ($call eq_str (ts.head.text, "import"))
                 false)
            ($call import_after ($call L.toks.val (ts.tail), acc)) acc),
  $case ts acc
)
// The same off the bytes, which is most of an up-to-date build's time saved: `$import`,
// blanks, and a string with no backslash in it, the name as written. Any other shape after
// an `$import` (a comment, an escape, a name going on) answers `ok` false, and the file is
// lexed instead. One in a comment or a string is taken too, which only hashes one more file.
$decl scan_r $func ($decl n strs.node, $decl k P.boolean) { $decl names n  $decl ok k }
$decl is_word $func ($decl s "", $decl i 0, $decl w "", $decl k 0)
  $if ($call eq (k, $call len (w))) true
      ($if ($call eq ($call at_b (s, $call add (i, k)), $call byte (w, k)))
           ($call is_word (s, i, w, $call add (k, 1))) false)
// The index of the quote closing a string whose text starts at `i`, or -1 when a backslash,
// a newline or the end comes first.
$decl quote_end $func ($decl s "", $decl i 0) {
  $decl c   $call at_b (s, i)
  $decl ret $if ($call eq (c, 34)) i
      ($if ($if ($call eq (c, 92)) true ($if ($call eq (c, 10)) true ($call lt (c, 0)))) -1
           ($call quote_end (s, $call add (i, 1))))
}.ret
$decl raw_imports $func ($decl s "", $decl i 0, $decl acc strs.node)
  $if ($call P.not ($call lt (i, $call len (s)))) ($call scan_r (acc, true))
      ($if ($if ($call eq ($call byte (s, i), 36)) ($call is_word (s, i, "$import", 0)) false) {
          $decl j   $call skip_ws (s, $call add (i, 7))
          $decl e   $if ($call eq ($call at_b (s, j), 34)) ($call quote_end (s, $call add (j, 1)))
                        -1
          $decl ret $if ($call lt (e, 0)) ($call scan_r (acc, false))
              ($call raw_imports (s, $call add (e, 1),
                   $call strs.cons ($call slice (s, $call add (j, 1), e), acc)))
        }.ret ($call raw_imports (s, $call add (i, 1), acc)))
$decl text_imports $func ($decl text "") {
  $decl r   $call raw_imports (text, 0, strs.nil)
  $decl ret $if r.ok r.names ($call tok_imports ($call L.tokenize (text), strs.nil))
}.ret
// `h` with `s` and a NUL after it, so `("ab", "c")` and `("a", "bc")` differ: FNV-1a
// (`text_hash`), since `T.hash_str`'s scrambling per byte, which a type's name needs, was
// most of an up-to-date build's time over the closure's 1.5 MB.
$decl piece_hash $func ($decl s "", $decl h 0) $call text_hash ("\u{0}", $call text_hash (s, h))
// `h` with the path and text of each file in `todo`, and of everything they import, folded
// in once each.
$decl closure_hash $func ($decl todo strs.node, $decl seen strs.node, $decl base "",
                          $decl rs strs.node, $decl h 0) $match todo (
  $case {$prop tag "cons"} {
    $decl p    todo.head
    $decl rest $call strs.val (todo.tail)
    $decl ret  $if ($call mem (seen, p)) ($call closure_hash (rest, seen, base, rs, h)) {
        $decl rf   $call read_file (p)
        $decl t    $match rf ($case {$prop tag "some"} rf.v, $case rf "")
        $decl more $call resolve_all ($call P.dirname (p), base, rs, $call text_imports (t), rest)
        $decl ret2 $call closure_hash (more, $call strs.cons (p, seen), base, rs,
                       $call piece_hash (t, $call piece_hash (p, h)))
      }.ret2
  }.ret,
  $case todo h
)
// `h` with each string of `xs` (`piece_hash`).
$decl strs_hash $func ($decl xs strs.node, $decl h 0) $match xs (
  $case {$prop tag "cons"}
    $call strs_hash ($call strs.val (xs.tail), $call piece_hash (xs.head, h)),
  $case xs h
)
// `h` with what each of `cc`'s arguments that is not a flag names: a host `.c`, an object or
// a library given as a file, read from where `cc` will read it. One that cannot be read
// counts as empty, which a later build finding it differs from.
$decl files_hash $func ($decl xs strs.node, $decl h 0) $match xs (
  $case {$prop tag "cons"}
    $call files_hash ($call strs.val (xs.tail),
        $if ($call starts_with (xs.head, "-")) h {
          $decl rf  $call read_file (xs.head)
          $decl ret $call piece_hash ($match rf ($case {$prop tag "some"} rf.v, $case rf ""),
                        $call piece_hash (xs.head, h))
        }.ret),
  $case xs h
)
// The key a build of `entry` has to match to be skipped: "" when this compiler's checksum
// cannot be had, which no record holds, so the target is built.
$decl target_key $func ($decl r "", $decl entry "", $decl roots strs.node, $decl lv strs.node,
                        $decl cc strs.node, $decl v P.boolean) {
  $decl sum $call self_sum (r)
  $decl ret $if ($call lt (sum, 0)) "" {
      $decl h0   $call strs_hash (lv, $call strs_hash (roots, $call strs_hash (cc,
                     $call add (sum, $if v 1 0))))
      $decl h    $call files_hash (cc, $call closure_hash ($call strs.cons (entry, strs.nil),
                     strs.nil, $call P.dirname (entry), roots, h0))
      $decl ret2 $call concat ("#", $call int_to_str (h))
    }.ret2
}.ret
// ------------------------------------------------------------- the emitted-text cache
//
// INCREMENTAL.md step 3c's first piece. A module's outputs are a function of its closure
// (steps 1 and 2, `test-stable`), so an unchanged one's are taken from `obj/<key>.e` and the
// module is not emitted again (`C.emit_with`); lowering still runs. `key` hashes the module's
// path and text and its imports' keys, under this compiler's checksum, the entry's directory
// and the resolver, which name modules (`Pa.mod_name`). Entries are kept as objects are: the
// target's record names the ones it used, and `prune` removes the rest.
// `deps` the paths the module imports.
$decl mk_ent   $func ($decl p "", $decl n "", $decl k 0, $decl d strs.node)
  { $decl path p  $decl name n  $decl key k  $decl deps $alloc d }
$decl proto_mk $call mk_ent ("", "", 0, strs.nil)
$decl mk_ents  $specialize P.list proto_mk
$decl mk_find  $func ($decl xs mk_ents.node, $decl p "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.path, p)) xs ($call mk_find (xs.tail, p)),
  $case xs xs
)
$fwd mk_go
// `h` with each of `ps`'s keys, in order, the modules keyed into `memo` first.
$decl mk_deps $func ($decl ps strs.node, $decl base "", $decl rs strs.node, $decl h0 0,
                     $decl vis strs.node, $decl memo mk_ents.node) $match ps (
  $case {$prop tag "cons"}
    $call mk_deps ($call strs.val (ps.tail), base, rs, h0, vis,
        $call mk_go (ps.head, base, rs, h0, vis, memo)),
  $case ps memo
)
$decl mk_fold $func ($decl ps strs.node, $decl memo mk_ents.node, $decl h 0) $match ps (
  $case {$prop tag "cons"} {
    $decl e   $call mk_find (memo, ps.head)
    $decl k   $match e ($case {$prop tag "cons"} e.head.key, $case e 0)
    $decl ret $call mk_fold ($call strs.val (ps.tail), memo, $call piece_hash ($call int_to_str (k),
                  h))
  }.ret,
  $case ps h
)
// `p` and everything it imports keyed onto `memo`; `vis` the files being keyed, so a cycle,
// which `check` refuses anyway, ends.
$decl mk_go $func ($decl p "", $decl base "", $decl rs strs.node, $decl h0 0, $decl vis strs.node,
                   $decl memo mk_ents.node)
  $if ($call P.or ($call P.not ($call mk_ents.is_nil ($call mk_find (memo, p))),
                   $call mem (vis, p)))
      memo {
    $decl rf   $call read_file (p)
    $decl t    $match rf ($case {$prop tag "some"} rf.v, $case rf "")
    $decl ds   $call resolve_all ($call P.dirname (p), base, rs, $call text_imports (t), strs.nil)
    $decl m1   $call mk_deps (ds, base, rs, h0, $call strs.cons (p, vis), memo)
    $decl k    $call mk_fold (ds, m1, $call piece_hash (t, $call piece_hash (p, h0)))
    $decl ret2 $call mk_ents.cons ($call mk_ent (p, $call Pa.mod_name (p, base, rs), k, ds), m1)
  }.ret2

// Outputs as one text: each one's path, its length and its text, a line each before the text.
$decl ec_ser $func ($decl fs IR.ofiles.node, $decl acc strs.node) $match fs (
  $case {$prop tag "cons"}
    $call ec_ser ($call IR.ofiles.val (fs.tail), $call strs.cons (fs.head.text,
        $call strs.cons ("\n", $call strs.cons ($call int_to_str ($call len (fs.head.text)),
        $call strs.cons ("\n", $call strs.cons (fs.head.path, acc)))))),
  $case fs ($call P.join_chunks (acc))
)
$decl nl_at $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 10)) i ($call nl_at (s, $call add (i, 1)))) -1
// The outputs back, or nil if the text is not one `ec_ser` wrote.
$decl ec_de $func ($decl s "", $decl i 0, $decl acc IR.ofiles.node)
  $if ($call eq_int (i, $call len (s))) ($call IR.ofiles.reverse (acc, IR.ofiles.nil)) {
    $decl a    $call nl_at (s, i)
    $decl b    $if ($call lt (a, 0)) -1 ($call nl_at (s, $call add (a, 1)))
    $decl ret2 $if ($call lt (b, 0)) IR.ofiles.nil {
      $decl k    $call str_to_int ($call slice (s, $call add (a, 1), b))
      $decl e    $match k ($case {$prop tag "some"} ($call add ($call add (b, 1), k.v)),
                           $case k -1)
      $decl ret3 $if ($call P.or ($call lt (e, 0), $call lt ($call len (s), e))) IR.ofiles.nil
          ($call ec_de (s, e, $call IR.ofiles.cons ($call IR.ofile ($call slice (s, i, a),
              $call slice (s, $call add (b, 1), e)), acc)))
    }.ret3
  }.ret2
$decl ec_name $func ($decl k 0) $call concat ($call int_to_str (k), ".e")
$decl ec_file $func ($decl ec no_ec, $decl k 0) $call rooted (ec.dir, $call ec_name (k))
// The cached outputs of each module in `ks`, and the entries they came from onto `ns`.
$decl hits_r $func ($decl h C.ehits.node, $decl n strs.node) { $decl hits h  $decl names n }
$decl proto_hr $call hits_r (C.ehits.nil, strs.nil)
$decl ec_hits $func ($decl ec no_ec, $decl ks mk_ents.node, $decl acc proto_hr) $match ks (
  $case {$prop tag "cons"} {
    $decl rf  $call read_file ($call ec_file (ec, ks.head.key))
    $decl fs  $match rf ($case {$prop tag "some"} ($call ec_de (rf.v, 0, IR.ofiles.nil)),
                         $case rf IR.ofiles.nil)
    $decl ret $call ec_hits (ec, $call mk_ents.val (ks.tail),
                  $if ($call IR.ofiles.is_nil (fs)) acc
                      ($call hits_r ($call C.ehits.cons ($call C.ehit (ks.head.name, fs),
                           $call C.ehits.val (acc.hits)), $call strs.cons ($call ec_name (
                           ks.head.key), acc.names))))
  }.ret,
  $case ks acc
)
// Module `m`'s outputs among `fs`: `m.c` and its parts `m.<k>.c`.
$decl of_mod $func ($decl p "", $decl m "") {
  $decl pre $call concat (m, ".")
  $decl ret $if ($call eq_str (p, $call concat (m, ".c"))) true
      ($if ($call P.and ($call starts_with (p, pre), $call ends_with (p, ".c")))
           ($call I.all_digits ($call slice (p, $call len (pre), $call sub ($call len (p), 2)), 0))
           false)
}.ret
$decl mod_outs $func ($decl fs IR.ofiles.node, $decl m "", $decl acc IR.ofiles.node) $match fs (
  $case {$prop tag "cons"}
    $call mod_outs ($call IR.ofiles.val (fs.tail), m,
        $if ($call of_mod (fs.head.path, m)) ($call IR.ofiles.cons (fs.head, acc)) acc),
  $case fs ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
)
$decl hit_of $func ($decl xs C.ehits.node, $decl m "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.mod, m)) true ($call hit_of (xs.tail, m)),
  $case xs false
)
// Each module of `ks` that missed, emitted clean and has outputs, written; their entries onto
// `acc`.
$decl ec_store $func ($decl ec no_ec, $decl ks mk_ents.node, $decl hs C.ehits.node,
                      $decl dirty strs.node, $decl fs IR.ofiles.node, $decl acc strs.node)
    $match ks (
  $case {$prop tag "cons"} {
    $decl m   ks.head.name
    $decl os  $if ($call P.or ($call hit_of (hs, m), $call mem (dirty, m))) IR.ofiles.nil
                  ($call mod_outs (fs, m, IR.ofiles.nil))
    $decl w   $if ($call IR.ofiles.is_nil (os)) false {
      $decl wr   $call write_file ($call ec_file (ec, ks.head.key),
                     $call ec_ser (os, strs.nil))
      $decl ret2 $match wr ($case {$prop tag "err"} false, $case wr true)
    }.ret2
    $decl ret $call ec_store (ec, $call mk_ents.val (ks.tail), hs, dirty, fs,
                  $if w ($call strs.cons ($call ec_name (ks.head.key), acc)) acc)
  }.ret,
  $case ks acc
)
// ------------------------------------------------------------- the lowering cache
//
// INCREMENTAL.md 3c: an unchanged module is not lowered either. A load's record (`L.lc_leave`,
// with emit's facts, `C.emit_rec`) is kept beside its emitted text as `obj/<key>.l`, and a module
// whose record and outputs are both cached, and every module it imports likewise, is read from
// its record (`L.lc_replay`). The rest are lowered, and their records written. The closure rule
// is what keeps the records closed: a record names functions of the modules it imports by key,
// and only another record's stubs are registered under one.
//
// A record file holds one load: `M\t<path>` its text, `Q` its requests, `F` its facts, then
// `S\t<path>` each module it made, as `ec_ser` writes outputs.
$decl lr_name $func ($decl k 0) $call concat ($call int_to_str (k), ".l")
$decl lr_file $func ($decl ec no_ec, $decl k 0) $call rooted (ec.dir, $call lr_name (k))
$decl lr_ser $func ($decl r C.proto_lcrec, $decl subs C.lcrecs.node, $decl acc IR.ofiles.node)
    $match subs (
  $case {$prop tag "cons"}
    $call lr_ser (r, $call C.lcrecs.val (subs.tail),
        $if ($if subs.head.sub ($call eq_int (subs.head.ord, r.ord)) false)
            ($call IR.ofiles.cons ($call IR.ofile ($call concat ("S\t", subs.head.key),
                 subs.head.text), acc)) acc),
  $case subs ($call IR.ofiles.reverse (acc, IR.ofiles.nil))
)
$decl lr_text $func ($decl r C.proto_lcrec, $decl all C.lcrecs.node)
  $call ec_ser ($call lr_ser (r, all,
      $call IR.ofiles.cons ($call IR.ofile ("F", r.facts),
      $call IR.ofiles.cons ($call IR.ofile ("Q", r.reqs),
      $call IR.ofiles.cons ($call IR.ofile ($call concat ("M\t", r.key), r.text),
          IR.ofiles.nil)))), strs.nil)
$decl after_tab $func ($decl s "") $call slice (s, 2, $call len (s))
// A record file's load as records, oldest first onto `acc` (newest first), all of `ord`.
$decl lr_de $func ($decl fs IR.ofiles.node, $decl ord 0, $decl cur C.proto_lcrec,
                   $decl acc C.lcrecs.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f   fs.head
    $decl p   f.path
    $decl tl  $call IR.ofiles.val (fs.tail)
    $decl ret $if ($call starts_with (p, "M\t"))
        ($call lr_de (tl, ord, $call C.lcrec ($call after_tab (p), f.text, "", ord, IR.ints.nil,
             IR.ints.nil, 0, false, "", ""), acc))
      ($if ($call eq_str (p, "Q"))
        ($call lr_de (tl, ord, $call C.lcrec (cur.key, cur.text, "", ord, IR.ints.nil,
             IR.ints.nil, 0, false, f.text, ""), acc))
      ($if ($call eq_str (p, "F"))
        ($call lr_de (tl, ord, cur, $call C.lcrecs.cons ($call C.lcrec (cur.key, cur.text, "",
             ord, IR.ints.nil, IR.ints.nil, 0, false, cur.reqs, f.text), acc)))
        ($call lr_de (tl, ord, cur, $call C.lcrecs.cons ($call C.lcrec ($call after_tab (p),
             f.text, "", ord, IR.ints.nil, IR.ints.nil, 0, true, "", ""), acc)))))
  }.ret,
  $case fs acc
)
// What the lowering cache read: the records, newest first, the modules read from them by
// path, and their entries' names.
$decl lr_got $func ($decl rs C.lcrecs.node, $decl ps strs.node, $decl ns strs.node)
  { $decl recs rs  $decl paths ps  $decl names ns }
$decl proto_lg $call lr_got (C.lcrecs.nil, strs.nil, strs.nil)
// Every one of `xs` but `me` among `ys`. A module's imports are found in its text
// (`text_imports`), which takes an `$import` in a comment too, so one can name the module itself.
$decl all_in $func ($decl xs strs.node, $decl ys strs.node, $decl me "") $match xs (
  $case {$prop tag "cons"}
    $if ($call P.or ($call eq_str (xs.head, me), $call mem (ys, xs.head)))
        ($call all_in ($call strs.val (xs.tail), ys, me)) false,
  $case xs true
)
$decl lr_find $func ($decl rs C.lcrecs.node, $decl p "") $match rs (
  $case {$prop tag "cons"}
    $if ($if rs.head.sub false ($call eq_str (rs.head.key, p))) rs
        ($call lr_find ($call C.lcrecs.val (rs.tail), p)),
  $case rs rs
)
// Each module of `ks`, oldest first so a module's imports are decided before it, read from its
// record when its outputs are among `hs` and all its imports were.
$decl lr_hits $func ($decl ec no_ec, $decl ks mk_ents.node, $decl hs C.ehits.node, $decl n 0,
                     $decl acc proto_lg) $match ks (
  $case {$prop tag "cons"} {
    $decl e   ks.head
    $decl can $if ($call hit_of (hs, e.name))
                  ($call all_in ($call strs.val (e.deps), acc.paths, e.path)) false
    $decl fs  $if can {
        $decl rf   $call read_file ($call lr_file (ec, e.key))
        $decl ret2 $match rf ($case {$prop tag "some"} ($call ec_de (rf.v, 0, IR.ofiles.nil)),
                              $case rf IR.ofiles.nil)
      }.ret2 IR.ofiles.nil
    $decl rs  $call lr_de (fs, n, C.proto_lcrec, C.lcrecs.nil)
    $decl ok  $call P.not ($call C.lcrecs.is_nil ($call lr_find (rs, e.path)))
    $decl ret $call lr_hits (ec, $call mk_ents.val (ks.tail), hs, $call add (n, 1),
                  $if ok ($call lr_got ($call C.lcrecs.reverse (rs, $call C.lcrecs.val (acc.recs)),
                      $call strs.cons (e.path, acc.paths), $call strs.cons ($call lr_name (e.key),
                      acc.names))) acc)
  }.ret,
  $case ks acc
)
// The record of each module of `ks` that was lowered and whose outputs are cached (`outs`, the
// `.e` entries this build read or wrote), written; their entries onto `acc`.
$decl lr_store $func ($decl ec no_ec, $decl ks mk_ents.node, $decl got strs.node,
                      $decl outs strs.node, $decl rs C.lcrecs.node, $decl acc strs.node)
    $match ks (
  $case {$prop tag "cons"} {
    $decl e   ks.head
    $decl r   $if ($call P.or ($call mem (got, e.path),
                               $call P.not ($call mem (outs, $call ec_name (e.key)))))
                  C.lcrecs.nil ($call lr_find (rs, e.path))
    $decl w   $match r (
        $case {$prop tag "cons"}
          $if ($call eq_str (r.head.text, "")) false {
            $decl wr   $call write_file ($call lr_file (ec, e.key), $call lr_text (r.head, rs))
            $decl ret2 $match wr ($case {$prop tag "err"} false, $case wr true)
          }.ret2,
        $case r false)
    $decl ret $call lr_store (ec, $call mk_ents.val (ks.tail), got, outs, rs,
                  $if w ($call strs.cons ($call lr_name (e.key), acc)) acc)
  }.ret,
  $case ks acc
)
// What a build lowers through: the modules keyed, the cached outputs, and the records read.
$decl lrx $func ($decl u $union (false, true), $decl k mk_ents.node, $decl h proto_hr,
                 $decl g proto_lg, $decl l C.proto_lowered)
  { $decl use u  $decl ks k  $decl hr h  $decl got g  $decl low l }
$decl no_lr $call lrx (false, mk_ents.nil, proto_hr, proto_lg, C.proto_lowered)
// `p` checked through the lowering cache: every module keyed, the cached outputs found, and
// the records of the modules that can be read from them.
$decl lr_check $func ($decl p C.proto_parsed, $decl ec no_ec) {
  $decl base $call P.dirname (p.path)
  $decl h0   $call strs_hash (ec.roots, $call piece_hash (base, $call piece_hash ($call ec_kind (),
                 ec.sum)))
  $decl ks   $call mk_go (p.path, base, ec.roots, h0, strs.nil, mk_ents.nil)
  $decl md   $call make_dir (ec.dir)
  $decl hr   $call ec_hits (ec, ks, proto_hr)
  $decl g    $call lr_hits (ec, $call mk_ents.reverse (ks, mk_ents.nil),
                 $call C.ehits.val (hr.hits), 0, proto_lg)
  $decl lw   $call C.check_rec (p, $call C.lcrecs.reverse ($call C.lcrecs.val (g.recs),
                 C.lcrecs.nil))
  $decl ret  $call lrx (true, ks, hr, g, lw)
}.ret

$decl ec_emit $func ($decl path "", $decl pr IR.proto_program, $decl ec no_ec, $decl lr no_lr) {
  $decl base $call P.dirname (path)
  $decl h0   $call strs_hash (ec.roots, $call piece_hash (base, $call piece_hash ($call ec_kind (),
                 ec.sum)))
  $decl ks   $if lr.use lr.ks ($call mk_go (path, base, ec.roots, h0, strs.nil, mk_ents.nil))
  $decl md   $call make_dir (ec.dir)
  $decl hr   $if lr.use lr.hr ($call ec_hits (ec, ks, proto_hr))
  $decl hs   $call C.ehits.val (hr.hits)
  $decl er   $if lr.use ($call C.emit_rec (lr.low, hs))
                 ($call C.emitted_rec ($call C.emit_with (pr, hs), C.lcrecs.nil))
  $decl o    er.emitted
  $decl ok   $call Pa.diags.is_nil ($call Pa.diags.val (o.diagnostics))
  $decl st   $if ok ($call ec_store (ec, ks, hs, o.dirty, $call IR.ofiles.val (o.files),
                 strs.nil)) strs.nil
  $decl es   $call append (hr.names, st)
  $decl ls   $if ($if ok lr.use false)
                 ($call lr_store (ec, ks, lr.got.paths, es,
                     $call C.lcrecs.reverse ($call C.lcrecs.val (er.recs), C.lcrecs.nil), strs.nil))
                 strs.nil
  $decl ret  $call ec_res (o, $call append (es, $call append (lr.got.names, ls)))
}.ret

// ------------------------------------------------------------- the pipeline

// What emitting a file came to: the outputs, or the first error as `first_msg` puts it, and
// the emitted-text cache's entries it read or wrote (`ec_emit`), for the record of what it used.
$decl emitted_r $func ($decl m "", $decl o C.proto_emitted, $decl es strs.node)
  { $decl msg m  $decl out o  $decl ents es }


// §9.2's passes (BUILD.md's B8): the program as the passes so far left it, or what stopped
// them; whether `verify` runs after each, and whether it has run on the program as it is.
$decl staged $func ($decl p IR.proto_program, $decl m "", $decl v P.boolean, $decl c P.boolean,
                    $decl f "")
  { $decl program p  $decl msg m  $decl verify v  $decl checked c  $decl path f }
$decl proto_staged $call staged (IR.proto_program, "", false, true, "")
// A pipeline of passes, from what `check` gave to what `emit` takes; none at all.
$decl no_passes  $func ($decl s proto_staged) s
// A pass: a module's `run`, from program to program.
$decl proto_pass $func ($decl p IR.proto_program) p
// Pass `f`, named `name`, applied to `s` — unless something before it failed — and verified
// after when the target asks.
$decl step $func ($decl s proto_staged, $decl name "", $decl f proto_pass)
  $if ($call P.not ($call eq_str (s.msg, ""))) s {
    $decl q   $call f (s.program)
    $decl bad $if s.verify ($call C.verify (q)) Pa.diags.nil
    $decl nv  $call Pa.diags.length (bad, 0)
    $decl ret $call staged (q, $if ($call lt (0, nv))
                  ($call first_msg (bad, $call concat ("verify after ", name), nv, s.path)) "",
                  s.verify, s.verify, s.path)
  }.ret

$decl emit_go $func ($decl path "", $decl pr IR.proto_program, $decl levels strs.node,
                     $decl ec no_ec, $decl lr no_lr) {
  $decl er  $if ec.use ($call ec_emit (path, pr, ec, lr))
                ($call ec_res ($call C.emit (pr), strs.nil))
  $decl out er.out
  $decl lv  $call C.levelled ($call Pa.diags.val (out.notes), levels)
  $decl w   $call warn_all (lv.warnings, path)
  $decl ed  $call Pa.diags.reverse ($call Pa.diags.val (out.diagnostics), lv.errors)
  $decl ne  $call Pa.diags.length (ed, 0)
  $decl ret $call emitted_r ($if ($call lt (0, ne)) ($call first_msg (ed, "emit", ne, path)) "",
                             out, er.ents)
}.ret
// What the passes left, emitted: `verify` runs once more unless it already has on this tree,
// since emit must not be handed one a pass broke.
$decl passed_go $func ($decl path "", $decl s proto_staged, $decl levels strs.node,
                       $decl ec no_ec, $decl lr no_lr) {
  $decl bad $if ($if s.checked true ($call P.not ($call eq_str (s.msg, "")))) Pa.diags.nil
                ($call C.verify (s.program))
  $decl nv  $call Pa.diags.length (bad, 0)
  $decl ret $if ($call P.not ($call eq_str (s.msg, ""))) ($call emitted_r (s.msg, C.proto_emitted))
      ($if ($call lt (0, nv))
           ($call emitted_r ($call first_msg (bad, "verify after the passes", nv, path),
                             C.proto_emitted))
           ($call emit_go (path, s.program, levels, ec, lr)))
}.ret
$decl verify_go $func ($decl path "", $decl ckd C.proto_checked, $decl levels strs.node,
                       $decl pipe no_passes, $decl v P.boolean, $decl ec no_ec,
                       $decl lr no_lr) {
  $decl bad $call C.verify (ckd.program)
  $decl nv  $call Pa.diags.length (bad, 0)
  $decl ret $if ($call lt (0, nv))
                ($call emitted_r ($call first_msg (bad, "verify", nv, path), C.proto_emitted))
                ($call passed_go (path, $call pipe ($call staged (ckd.program, "", v, true, path)),
                                  levels, ec, lr))
}.ret
// `src`, the text of `path`, checked, verified, put through the passes `pipe` (`v`: verified
// after each) and emitted, its `-L`/`-I` resolver `roots` and its warning levels `levels`
// (`code=level`, B6); `cache` is §9's interface cache, a directory or "" for none (`C.cached`).
$decl emit_src $func ($decl src "", $decl path "", $decl roots strs.node, $decl levels strs.node,
                      $decl cache "", $decl pipe no_passes, $decl v P.boolean, $decl ec no_ec) {
  $decl pd  $call C.cached ($call C.parse (src, path, roots), cache)
  $decl lr  $if ec.use ($call lr_check (pd, ec)) no_lr
  $decl ckd $if ec.use lr.low.checked ($call C.check (pd))
  $decl cd  $call Pa.diags.val (ckd.diagnostics)
  $decl nc  $call Pa.diags.length (cd, 0)
  $decl ret $if ($call lt (0, nc))
                ($call emitted_r ($call first_msg (cd, "check", nc, path), C.proto_emitted))
                ($call verify_go (path, ckd, levels, pipe, v, ec, lr))
}.ret
$decl emit_file $func ($decl path "", $decl roots strs.node, $decl levels strs.node,
                       $decl cache "", $decl pipe no_passes, $decl v P.boolean, $decl ec no_ec) {
  $decl lb  $call C.bad_levels (levels)
  $decl rf  $call read_file (path)
  $decl ret $if ($call P.not ($call eq_str (lb, ""))) ($call emitted_r (lb, C.proto_emitted))
      ($match rf (
         $case {$prop tag "some"} $call emit_src (rf.v, path, roots, levels, cache, pipe, v, ec),
         $case rf ($call emitted_r ($call concat ("cannot read ", path), C.proto_emitted))))
}.ret

// A record's key: its second line, after the executable's path.
$decl used_key $func ($decl dir "", $decl own "") {
  $decl rf  $call read_file ($call rooted (dir, $call concat ($call file_name (own), ".used")))
  $decl ls  $match rf ($case {$prop tag "some"}
                         $call strs.reverse ($call lines_go (rf.v, 0, 0, strs.nil), strs.nil),
                       $case rf strs.nil)
  $decl ret $match ls (
      $case {$prop tag "cons"} {
        $decl tl   $call strs.val (ls.tail)
        $decl ret2 $match tl ($case {$prop tag "cons"} tl.head, $case tl "")
      }.ret2,
      $case ls "")
}.ret

// The build program compiled, unless its C is what made the binary already, and run.
$decl run_program $func ($decl r "", $decl c proto_cmd) {
  $decl path $call rooted (r, "build.mpl")
  $decl dot  $call rooted (r, ".morphl")
  $decl md   $call make_dir (dot)
  $decl rs   $call strs.cons ($if ($call eq_str (r, "")) "." r, c.libs)
  // `build.key` holds the key the program now built was emitted under, a tab, and its name:
  // an unchanged closure finds its program without emitting it.
  $decl kf   $call rooted (dot, "build.key")
  $decl key  $call target_key (r, path, rs, strs.nil, strs.nil, false)
  $decl kr   $call read_file (kf)
  $decl kt   $match kr ($case {$prop tag "some"} kr.v, $case kr "")
  $decl kn   $call concat (key, "\t")
  $decl old  $if ($call eq_str (key, "")) ""
                 ($if ($call starts_with (kt, kn))
                      ($call slice (kt, $call len (kn), $call len (kt))) "")
  $decl hit  $if ($call eq_str (old, "")) false ($call has_entry (dot, old))
  $decl nm   $if hit old {
      $decl e    $call emit_file (path, rs, strs.nil, $call iface_dir (r), no_passes, false)
      $decl g1   $if ($call eq_str (e.msg, "")) ()
                     ($call fail ($call concat ("mplc build: ", e.msg)))
      $decl n2   $call concat ("build-", $call int_to_str ($call text_hash (
                     $call C.sole_text (e.out), 0)))
      $decl made $if ($call has_entry (dot, n2)) ""
          ($do ($call eprint ($call concat ("mplc build: compiling ", $call concat (path, "\n"))))
               ($call link_to (e.out, $call rooted (dot, n2), $call array (0, ""), path)))
      $decl g2   $if ($call eq_str (made, "")) ()
                     ($call fail ($call concat ("mplc build: ", made)))
      $decl w    $if ($call eq_str (key, "")) ()
                     ($do ($call write_file (kf, $call concat (kn, n2))) ())
      $decl ret2 n2
    }.ret2
  $decl exe  $call rooted (dot, nm)
  // A path with a `/` in it, so `run` does not look for it on the PATH.
  $decl runp $if ($call eq_str (r, "")) ($call concat ("./", exe)) exe
  // Every other build program goes: its C was another `build.mpl`'s, or another compiler's.
  $decl pr   $call prune_builds (dot, nm)
  $decl out  $call rooted (dot, "project.json")
  $decl st   $call status_of ($call strs.cons (runp, $call strs.cons ("--out",
                 $call strs.cons (out, c.defs))))
  $decl g3   $if ($call eq (st, 0)) ()
      ($call fail ($call concat ("mplc build: ", $call concat (path,
          $call concat (" exited with status ", $call int_to_str (st))))))
  $decl rf   $call read_file (out)
  $decl ret  $match rf (
      $case {$prop tag "some"} {
        $decl got  $call jr ($call jvalue (rf.v, 0))
        $decl ret2 got.v
      }.ret2,
      $case rf ($call fail ($call concat ("mplc build: the build program wrote no ", out))))
}.ret

// ------------------------------------------------------------- objects (B7)
//
// A target is compiled one output at a time (§9.1 answers one per module), each with the
// header `mpl.h` in front of it as `test-split` does with `-include`, and the objects are
// linked. An object is kept in `.morphl/obj/` under the hash of its translation unit — a line
// naming the flags, the header, the output — and its `.c` beside it, which a later build
// compares with the text it has: so a hash collision costs a compile, never a wrong object.
// A module's C depends on its own source (`zig build test-stable`) and carries only the
// declarations it names (emit's `with_decls`; `mpl.h` is the runtime alone), so an edit
// recompiles the modules whose C it changed. The units not found are compiled together once
// every output is through, in parallel (`compile_all`). What no executable was last linked
// from is removed after the command (`prune`).

// `cc`'s arguments for compiling a unit: its flags, not the files to link or how to link
// them (`-l`, `-L`, `-Wl,`), which only the link takes. A flag with a separate argument
// (`-I dir`) is written joined (`-Idir`), or the argument is taken for a file.
$decl is_cflag $func ($decl a "")
  $if ($call starts_with (a, "-"))
      ($if ($call starts_with (a, "-l")) false
           ($if ($call starts_with (a, "-L")) false ($call P.not ($call starts_with (a, "-Wl,")))))
      false
$decl cflags $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call cflags ($call strs.val (xs.tail),
        $if ($call is_cflag (xs.head)) ($call strs.cons (xs.head, acc)) acc),
  $case xs ($call strs.reverse (acc, strs.nil))
)
// The flags as the unit's first line names them, each after a space.
$decl flag_text $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call flag_text ($call strs.val (xs.tail),
        $call strs.cons (xs.head, $call strs.cons (" ", acc))),
  $case xs ($call P.join_chunks (acc))
)

// A unit written and not yet compiled: its `.c`, its `.o`, and its size in bytes.
$decl job_r $func ($decl s "", $decl o "", $decl n 0) { $decl src s  $decl obj o  $decl size n }
$decl proto_job $call job_r ("", "", 0)
$decl jobs $specialize P.list proto_job

// The objects so far, newest first; how many were compiled rather than found, of how many;
// "" or what stopped it; and the units still to compile, largest first (`job_in`).
$decl objs_r $func ($decl o strs.node, $decl b 0, $decl n 0, $decl m "", $decl j jobs.node)
  { $decl objs o  $decl built b  $decl total n  $decl msg m  $decl todo j }
$decl proto_objs $call objs_r (strs.nil, 0, 0, "", jobs.nil)

$decl job_in $func ($decl j proto_job, $decl xs jobs.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head.size, j.size)) ($call jobs.cons (j, xs))
        ($call jobs.cons (xs.head, $call job_in (j, $call jobs.val (xs.tail)))),
  $case xs ($call jobs.cons (j, jobs.nil))
)

$decl same_text $func ($decl p "", $decl t "") {
  $decl r   $call read_file (p)
  $decl ret $match r ($case {$prop tag "some"} $call eq_str (r.v, t), $case r false)
}.ret

// What the units share, and the directory's listing as `list_dir` gave it.
$decl unit_ctx $func ($decl d "", $decl l "", $decl h "", $decl hh 0, $decl f strs.node,
                      $decl ln "")
  { $decl dir d  $decl listing l  $decl hdr h  $decl hhash hh  $decl flags f  $decl line ln }
$decl proto_unit $call unit_ctx ("", "", "", 0, strs.nil, "")

// Unit `tu` written to `src`, to be compiled to `obj` once every output is through
// (`compile_all`).
$decl obj_build $func ($decl u proto_unit, $decl src "", $decl obj "", $decl tu "",
                       $decl k proto_objs) {
  $decl w   $call write_file (src, tu)
  $decl ret $match w (
      $case {$prop tag "err"} ($call objs_r (k.objs, k.built, k.total,
                                   $call concat ("cannot write ", src), k.todo)),
      $case w ($call objs_r ($call strs.cons (obj, k.objs), $call add (k.built, 1),
                             $call add (k.total, 1), "",
                             $call job_in ($call job_r (src, obj, $call len (tu)), k.todo))))
}.ret

// `s` as one word to `sh`: in single quotes, each `'` in it written `'\''`.
$decl quote_go $func ($decl s "", $decl i 0, $decl from 0, $decl cs strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 39))
           ($call quote_go (s, $call add (i, 1), $call add (i, 1),
                $call strs.cons ("'\\''", $call strs.cons ($call slice (s, from, i), cs))))
           ($call quote_go (s, $call add (i, 1), from, cs)))
      ($call P.join_chunks ($call strs.cons ("'", $call strs.cons ($call slice (s, from, i),
                                                                    cs))))
$decl sh_quote $func ($decl s "") $call quote_go (s, 0, 0, $call strs.cons ("'", strs.nil))
$decl sh_words $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call sh_words ($call strs.val (xs.tail),
        $call strs.cons ($call sh_quote (xs.head), $call strs.cons (" ", acc))),
  $case xs acc
)
$decl cc_argv $func ($decl u proto_unit, $decl j proto_job)
  $call strs.cons ("cc", $call strs.cons ("-O2", $call strs.cons ("-c", $call strs.cons ("-o",
      $call strs.cons (j.obj, $call strs.cons (j.src, u.flags))))))

// The script compiling the units `js` in parallel: unit `i` is a function `j<i>`, and
// `$MORPHL_JOBS` (else `nproc`) subshells each take every n-th from its own, so the
// largest units start first. It fails when any `cc` does, after every subshell is done.
$decl job_defs $func ($decl u proto_unit, $decl js jobs.node, $decl i 1, $decl acc strs.node)
  $match js (
    $case {$prop tag "cons"}
      $call job_defs (u, $call jobs.val (js.tail), $call add (i, 1),
          $call strs.cons (" ; }\n", $call sh_words ($call cc_argv (u, js.head),
              $call strs.cons ("() { ", $call strs.cons ($call int_to_str (i),
              $call strs.cons ("j", acc)))))),
    $case js acc
  )
$decl jobs_script $func ($decl u proto_unit, $decl js jobs.node) {
  $decl n   $call jobs.length (js, 0)
  $decl ret $call P.join_strs ($call strs.cons ($call P.join_chunks (
      $call job_defs (u, js, 1, strs.nil)), $call strs.cons ($call P.join_strs ($call strs.cons (
      "k=", $call strs.cons ($call int_to_str (n), $call strs.cons ("\n",
      $call strs.cons ("n=${MORPHL_JOBS:-$(nproc 2>/dev/null || echo 4)}\n",
      $call strs.cons ("case $n in ''|*[!0-9]*|0) n=1 ;; esac\n",
      $call strs.cons ("g=0; p=\n",
      $call strs.cons ("while [ $g -lt $n ] && [ $g -lt $k ]; do\n",
      $call strs.cons ("  ( i=$((g + 1)); while [ $i -le $k ]; do j$i || exit 1; ",
      $call strs.cons ("i=$((i + n)); done ) &\n",
      $call strs.cons ("  p=\"$p $!\"; g=$((g + 1))\ndone\n",
      $call strs.cons ("s=0; for x in $p; do wait $x || s=1; done; exit $s\n",
                       strs.nil)))))))))))), strs.nil)))
}.ret

// Every unit `k` holds to compile: one by `cc` itself, several by `jobs_script`.
$decl compile_all $func ($decl u proto_unit, $decl k proto_objs) {
  $decl js  k.todo
  $decl ret $match js (
      $case {$prop tag "cons"} {
        $decl one  $call jobs.is_nil ($call jobs.val (js.tail))
        $decl st   $if one ($call status_of ($call cc_argv (u, js.head)))
                       ($call status_of ($call strs.cons ("sh", $call strs.cons ("-c",
                           $call strs.cons ($call jobs_script (u, js), strs.nil)))))
        $decl ret2 $if ($call eq (st, 0)) ($call objs_r (k.objs, k.built, k.total, "", jobs.nil))
            ($call objs_r (k.objs, k.built, k.total, $call concat ("cc exited with status ",
                $call concat ($call int_to_str (st), $if one ($call concat (" on ", js.head.src))
                    ($call concat (" compiling ", $call concat ($call int_to_str (k.built),
                        " units")))))))
      }.ret2,
      $case js k)
}.ret

// Output `f` as an object in `u.dir`: the one there already, or compiled.
$decl obj_one $func ($decl u proto_unit, $decl f IR.proto_ofile, $decl k proto_objs) {
  $decl h   $call text_hash (f.text, $call text_hash (u.line, u.hhash))
  $decl nm  $call int_to_str (h)
  $decl src $call rooted (u.dir, $call concat (nm, ".c"))
  $decl obj $call rooted (u.dir, $call concat (nm, ".o"))
  $decl tu  $call P.join_strs ($call strs.cons (u.line, $call strs.cons (u.hdr,
                $call strs.cons (f.text, strs.nil))))
  $decl hit $if ($call has_go (u.listing, $call concat (nm, ".o"), 0, 0))
                ($call same_text (src, tu)) false
  $decl ret $if hit
      ($call objs_r ($call strs.cons (obj, k.objs), k.built, $call add (k.total, 1), "",
                     k.todo))
      ($call obj_build (u, src, obj, tu, k))
}.ret

// Every output but the header, in order, until one fails.
$decl objs_go $func ($decl u proto_unit, $decl fs IR.ofiles.node, $decl k proto_objs) $match fs (
  $case {$prop tag "cons"}
    $call objs_go (u, $call IR.ofiles.val (fs.tail),
        $if ($call P.not ($call eq_str (k.msg, ""))) k
            ($if ($call eq_str (fs.head.path, "mpl.h")) k ($call obj_one (u, fs.head, k)))),
  $case fs k
)
$decl header_of $func ($decl fs IR.ofiles.node) $match fs (
  $case {$prop tag "cons"}
    $if ($call eq_str (fs.head.path, "mpl.h")) fs.head.text
        ($call header_of ($call IR.ofiles.val (fs.tail))),
  $case fs ""
)

// What a link used, kept in `dir` as `<own>.used` (a `/` made `-`): `own`, the executable's
// path under `.morphl/`, then each object's name, a line each. An object no record names is
// removed after the command (`prune`), and a record whose executable has gone with it.
$decl base_of $func ($decl p "") {
  $decl sl  $call P.last_slash (p, 0, -1)
  $decl ret $call slice (p, $call add (sl, 1), $call len (p))
}.ret
$decl used_lines $func ($decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call used_lines ($call strs.val (xs.tail),
        $call strs.cons ("\n", $call strs.cons ($call base_of (xs.head), acc))),
  $case xs acc
)
$decl record_use $func ($decl dir "", $decl own "", $decl objs strs.node, $decl key "",
                        $decl ens strs.node) {
  $decl t   $call P.join_chunks ($call used_lines ($call append (ens, objs), $call strs.cons ("\n",
                $call strs.cons (key, $call strs.cons ("\n", $call strs.cons (own, strs.nil))))))
  $decl w   $call write_file ($call rooted (dir, $call concat ($call file_name (own), ".used")),
                t)
  $decl ret $match w ($case {$prop tag "err"} 0, $case w 0)
}.ret

// The outputs `out` as objects in `dir`, linked into `exe` with `cc` — the target's flags and
// files — after them; `own` names `exe` under `.morphl/`, for the record of what it used.
$decl objects $func ($decl out C.proto_emitted, $decl exe "", $decl dir "",
                     $decl cc strs.node, $decl own "", $decl key "", $decl ens strs.node) {
  $decl md  $call make_dir (dir)
  $decl l   $call list_dir (dir)
  $decl ls  $match l ($case {$prop tag "some"} l.v, $case l "")
  $decl fs  $call IR.ofiles.val (out.files)
  $decl hdr $call header_of (fs)
  $decl fl  $call cflags (cc, strs.nil)
  $decl ln  $call concat ("/* cc -O2 -c", $call concat ($call flag_text (fl, strs.nil), " */\n"))
  $decl u   $call unit_ctx (dir, ls, hdr, $call text_hash (hdr, 0), fl, ln)
  $decl k0  $call objs_go (u, fs, proto_objs)
  $decl k   $if ($call eq_str (k0.msg, "")) ($call compile_all (u, k0)) k0
  $decl ret $if ($call eq_str (k.msg, "")) {
      $decl st   $call status_of ($call strs.cons ("cc", $call strs.cons ("-O2",
                     $call strs.cons ("-o", $call strs.cons (exe,
                     $call strs.reverse (k.objs, cc))))))
      $decl ret2 $if ($call eq (st, 0)) ($do ($call record_use (dir, own, k.objs, key, ens)) k)
          ($call objs_r (k.objs, k.built, k.total, $call concat ("cc exited with status ",
              $call concat ($call int_to_str (st), $call concat (" linking ", exe))), jobs.nil))
    }.ret2 k
}.ret

// `path` compiled to `exe` through objects in `dir`, put through the passes `pipe`.
$decl compile_objs $func ($decl path "", $decl roots strs.node, $decl levels strs.node,
                          $decl exe "", $decl dir "", $decl cc strs.node, $decl cache "",
                          $decl pipe no_passes, $decl v P.boolean, $decl own "", $decl key "",
                          $decl ec no_ec) {
  // `-g` for `cc` is `#line` in the C too (`C.set_lines`), so a debugger names `.mpl` lines.
  $decl dg  $call C.set_lines ($call mem (cc, "-g"))
  $decl e   $call emit_file (path, roots, levels, cache, pipe, v, ec)
  $decl ret $if ($call eq_str (e.msg, "")) ($call objects (e.out, exe, dir, cc, own, key,
                                                           e.ents))
                ($call objs_r (strs.nil, 0, 0, e.msg))
}.ret

// Target `nm`, its entry `entry`, compiled into `.morphl/bin/` under the project's root `r`
// with its resolver, levels and `cc` arguments and the passes `pipe`: its path there.
// `ec` uses the emitted-text cache, which a target with passes must not: they rewrite the
// program its keys know nothing of.
$decl compile_target $func ($decl r "", $decl nm "", $decl entry "", $decl roots strs.node,
                            $decl lv strs.node, $decl cc strs.node, $decl pipe no_passes,
                            $decl v P.boolean, $decl ec $union (false, true)) {
  $decl bin   $call rooted (r, ".morphl/bin")
  $decl md    $call make_dir (bin)
  $decl exe   $call rooted (bin, $call file_name (nm))
  $decl obj   $call rooted (r, ".morphl/obj")
  $decl own   $call concat ("bin/", $call file_name (nm))
  $decl key   $call target_key (r, entry, roots, lv, cc, v)
  $decl fresh $if ($call eq_str (key, "")) false
                  ($if ($call has_entry (bin, $call file_name (nm)))
                       ($call eq_str ($call used_key (obj, own), key)) false)
  $decl done  $if fresh
      ($call eprint ($call concat ("mplc build: ", $call concat (nm,
          $call concat (" -> ", $call concat (exe, " (up to date)\n")))))) {
        $decl sum  $call self_sum (r)
        $decl k    $call compile_objs (entry, roots, lv, exe, obj, cc, $call iface_dir (r), pipe,
                       v, own, key, $call ecx (obj, roots, sum,
                           $call P.and (ec, $call P.not ($call lt (sum, 0)))))
        $decl g    $if ($call eq_str (k.msg, "")) ()
            ($call fail ($call concat ("mplc build: ", $call concat (nm,
                $call concat (": ", k.msg)))))
        $decl ret2 $call eprint ($call concat ("mplc build: ", $call concat (nm,
                       $call concat (" -> ", $call concat (exe, $call concat (" (",
                       $call concat ($call int_to_str (k.built), $call concat (" of ",
                       $call concat ($call int_to_str (k.total),
                           " objects compiled)\n")))))))))
      }.ret2
  $decl ret   exe
}.ret

// ------------------------------------------------------------- passes (B8)
//
// A target naming passes is compiled by a driver generated for them: a program importing
// `drive` and each pass module, whose `main` is `pass_main` with the passes composed in the
// order named. It is written to `.morphl/passes-<h>.mpl` and compiled once, through the
// target's own resolver — which must reach `drive` and the compiler, as a pass's `$import
// "ir"` must — into `.morphl/passes-<h>` through the cached objects; `h` hashes the driver's
// text, every file it imports transitively, and this compiler's binary, so a hit costs a
// parse of the closure and no emit. The driver then compiles the target as `mplc build`
// would, the passes between `check` and `emit`, and says so on stderr.

// A pass's name in the driver's text, or a refusal: it is written in a string literal.
$decl pass_name $func ($decl nm "", $decl i 0)
  $if ($call eq (i, $call len (nm))) nm
      ($if ($if ($call eq ($call byte (nm, i), 34)) true ($call eq ($call byte (nm, i), 92)))
           ($call fail ($call concat ("mplc build: a pass's name may not hold a quote or a",
               $call concat (" backslash: ", nm))))
           ($call pass_name (nm, $call add (i, 1))))
// The driver's imports, one per pass from `k` on, newest first onto `cs`.
$decl pass_imports $func ($decl ps strs.node, $decl k 0, $decl cs strs.node) $match ps (
  $case {$prop tag "cons"}
    $call pass_imports ($call strs.val (ps.tail), $call add (k, 1),
        $call strs.cons ($call concat ("$decl X", $call concat ($call int_to_str (k),
            $call concat (" $import \"", $call concat ($call pass_name (ps.head, 0), "\"\n")))),
            cs)),
  $case ps cs
)
// The passes applied to `inner`, the first innermost.
$decl pass_calls $func ($decl ps strs.node, $decl k 0, $decl inner "") $match ps (
  $case {$prop tag "cons"}
    $call pass_calls ($call strs.val (ps.tail), $call add (k, 1),
        $call concat ("$call D.step (", $call concat (inner, $call concat (", \"",
            $call concat (ps.head, $call concat ("\", X", $call concat ($call int_to_str (k),
            ".run)"))))))),
  $case ps inner
)
$decl pass_text $func ($decl ps strs.node) $call P.join_chunks ($call strs.cons (
    "$decl main $func () $call D.pass_main (pipe)\n", $call strs.cons ($call concat (
        "$decl pipe $func ($decl s D.proto_staged)\n  ", $call concat (
            $call pass_calls (ps, 0, "s"), "\n")), $call pass_imports (ps, 0, $call strs.cons (
    "$decl D $import \"drive\"\n", $call strs.cons (
    "// Generated by `mplc build` for a target's passes (BUILD.md's B8); do not edit.\n",
    strs.nil))))))

// A list's entries each after `flag`, onto `acc`.
$decl flagged $func ($decl flag "", $decl xs strs.node, $decl acc strs.node) $match xs (
  $case {$prop tag "cons"}
    $call flagged (flag, $call strs.val (xs.tail), $call strs.cons (xs.head,
                                                       $call strs.cons (flag, acc))),
  $case xs acc
)

// Target `nm` through the driver for its passes `ps`, compiled first unless it is there.
$decl run_passes $func ($decl r "", $decl nm "", $decl entry "", $decl roots strs.node,
                        $decl lv strs.node, $decl cc strs.node, $decl ps strs.node,
                        $decl v P.boolean) {
  $decl dot  $call rooted (r, ".morphl")
  $decl md   $call make_dir (dot)
  $decl text $call pass_text (ps)
  $decl sum  $call self_sum (r)
  $decl h    $call closure_hash ($call resolve_all (dot, dot, roots, $call text_imports (text),
                 strs.nil), strs.nil, dot, roots, $call T.hash_str (text, 0, sum))
  // Named for this compiler too, so `prune` can tell another compiler's driver.
  $decl base $call concat ($call pass_prefix (sum), $call int_to_str (h))
  $decl src  $call rooted (dot, $call concat (base, ".mpl"))
  $decl exe  $call rooted (dot, base)
  $decl runp $if ($call eq_str (r, "")) ($call concat ("./", exe)) exe
  $decl made $if ($call has_entry (dot, base)) "" {
      $decl say  $call eprint ($call concat ("mplc build: compiling the passes for ",
                     $call concat (nm, "\n")))
      $decl w    $call write_file (src, text)
      $decl e    $match w (
          $case {$prop tag "ok"} $call emit_file (src, roots, strs.nil, $call iface_dir (r),
                                                 no_passes, false),
          $case w ($call emitted_r ($call concat ("cannot write ", src), C.proto_emitted)))
      $decl k    $if ($call eq_str (e.msg, ""))
                     ($call objects (e.out, exe, $call rooted (r, ".morphl/obj"), strs.nil, base))
                     ($call objs_r (strs.nil, 0, 0, e.msg))
      $decl ret2 k.msg
    }.ret2
  $decl g1   $if ($call eq_str (made, "")) ()
      ($call fail ($call concat ("mplc build: ", $call concat (nm, $call concat (": ", made)))))
  $decl av   $call flagged ("-c", $call strs.reverse (cc, strs.nil),
                 $call flagged ("-W", $call strs.reverse (lv, strs.nil),
                 $call flagged ("-L", $call strs.reverse (roots, strs.nil), strs.nil)))
  $decl st   $call status_of ($call strs.cons (runp, $call strs.cons (r, $call strs.cons (nm,
                 $call strs.cons (entry, $call strs.cons ($if v "1" "0",
                 $call strs.reverse (av, strs.nil)))))))
  $decl g2   $if ($call eq (st, 0)) ()
      ($call fail ($call concat ("mplc build: ", $call concat (nm,
          $call concat (": its passes' driver exited with status ", $call int_to_str (st))))))
  $decl ret  $call rooted ($call rooted (r, ".morphl/bin"), $call file_name (nm))
}.ret

// The driver's side: `<root> <name> <entry> <1|0> (-L root | -W level | -c cc)…`, from
// `run_passes`, and the passes composed as `pipe`.
$decl pass_args $func ($decl av $const ($call array (0, "")), $decl i 0, $decl c proto_cmd,
                       $decl cs strs.node)
  $if ($call lt ($call add (i, 1), $call alen (av))) {
    $decl f   $call P.sval ($call at (av, i))
    $decl x   $call P.sval ($call at (av, $call add (i, 1)))
    $decl ret $call pass_args (av, $call add (i, 2),
        $if ($call eq_str (f, "-L")) ($call cmd ($call strs.cons (x, c.names), c.defs, c.libs))
        ($if ($call eq_str (f, "-W")) ($call cmd (c.names, $call strs.cons (x, c.defs), c.libs)) c),
        $if ($call eq_str (f, "-c")) ($call strs.cons (x, cs)) cs)
  }.ret {
    // Roots in `names`, levels in `defs`, the `cc` arguments in `libs`.
    $decl ret $call cmd ($call strs.reverse (c.names, strs.nil),
                         $call strs.reverse (c.defs, strs.nil), $call strs.reverse (cs, strs.nil))
  }.ret
$decl pass_main $func ($decl pipe no_passes) {
  $decl av  $call args ()
  $decl g   $if ($call lt ($call alen (av), 4))
                ($call fail ("usage: <root> <name> <entry> <1|0> [-L r | -W l | -c f]...")) ()
  $decl arg $func ($decl i 0) $call P.sval ($call at (av, i))
  $decl c   $call pass_args (av, 4, proto_cmd, strs.nil)
  $decl exe $call compile_target ($call arg (0), $call arg (1), $call arg (2), c.names, c.defs,
                c.libs, pipe, $call eq_str ($call arg (3), "1"))
  $decl ret ""
}.ret

// One target compiled into `.morphl/bin/`: its path there.
$decl build_one $func ($decl r "", $decl c proto_cmd, $decl proj jv, $decl t jv) {
  $decl nm    $call str_of ($call get (t, "name"))
  $decl entry $call rooted (r, $call str_of ($call get (t, "entry")))
  $decl prs   $call all_rooted (r, $call strs_of ($call get (proj, "roots")), strs.nil)
  $decl trs   $call all_rooted (r, $call strs_of ($call get (t, "roots")), strs.nil)
  $decl roots $call append ($call pairs ($call get (proj, "map"), "\t", r),
                $call append ($call pairs ($call get (t, "map"), "\t", r),
                $call append (prs, $call append (trs, c.libs))))
  $decl lv    $call pairs ($call get (proj, "warnings"), "=", "")
  $decl cc    $call append ($call strs_of ($call get (proj, "cc")),
                            $call strs_of ($call get (t, "cc")))
  $decl ps    $call strs_of ($call get (t, "passes"))
  $decl v     $call is_true ($call get (t, "verify"))
  $decl ret   $if ($call strs.is_nil (ps))
                  ($call compile_target (r, nm, entry, roots, lv, cc, no_passes, false, true))
                  ($call run_passes (r, nm, entry, roots, lv, cc, ps, v))
}.ret

// Whether target `t` is one this command takes: by kind when none is named, by name
// otherwise.
$decl wanted $func ($decl c proto_cmd, $decl t jv, $decl testing P.boolean) {
  $decl kind $call str_of ($call get (t, "kind"))
  $decl ret  $if ($call strs.is_nil (c.names))
      ($if testing ($call eq_str (kind, "test")) ($call eq_str (kind, "exe")))
      ($if ($call mem (c.names, $call str_of ($call get (t, "name"))))
           ($if testing ($call eq_str (kind, "test")) ($call P.not ($call eq_str (kind, "test"))))
           false)
}.ret

// Each target in turn; what `mplc test` counted.
$decl tally $func ($decl p 0, $decl f 0) { $decl passed p  $decl failed f }
$decl proto_tally $call tally (0, 0)
$decl each $func ($decl r "", $decl c proto_cmd, $decl proj jv, $decl ts jvs.node,
                  $decl testing P.boolean, $decl k proto_tally) $match ts (
  $case {$prop tag "cons"} {
    $decl t    ts.head
    $decl want $call wanted (c, t, testing)
    $decl kind $call str_of ($call get (t, "kind"))
    $decl nm   $call str_of ($call get (t, "name"))
    $decl k2   $if ($call P.not (want)) k
      ($if ($call eq_str (kind, "command")) {
         $decl st   $call status_of ($call strs_of ($call get (t, "argv")))
         $decl g    $if ($call eq (st, 0)) ()
             ($call fail ($call concat ("mplc build: ", $call concat (nm,
                 $call concat (" exited with status ", $call int_to_str (st))))))
         $decl ret2 k
       }.ret2 {
         $decl exe  $call build_one (r, c, proj, t)
         $decl ret2 $if testing {
             $decl st   $call status_of ($call strs.cons ($if ($call starts_with (exe, "/")) exe
                            ($if ($call starts_with (exe, ".")) exe ($call concat ("./", exe))),
                            strs.nil))
             $decl ok   $call eq (st, 0)
             $decl say  $call eprint ($call concat ($if ok "mplc test: PASS " "mplc test: FAIL ",
                            $call concat (nm, $if ok "\n" ($call concat (" (exit ",
                                $call concat ($call int_to_str (st), ")\n"))))))
             $decl ret3 $if ok ($call tally ($call add (k.passed, 1), k.failed))
                            ($call tally (k.passed, $call add (k.failed, 1)))
           }.ret3 k
       }.ret2)
    $decl ret  $call each (r, c, proj, $call jvs.val (ts.tail), testing, k2)
  }.ret,
  $case ts k
)

$decl any_named $func ($decl ts jvs.node, $decl nm "") $match ts (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call str_of ($call get (ts.head, "name")), nm)) true
        ($call any_named ($call jvs.val (ts.tail), nm)),
  $case ts false
)

// Every name asked for that no target has.
$decl named_go $func ($decl xs strs.node, $decl ts jvs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl hit $call any_named (ts, xs.head)
    $decl ret $if hit ($call named_go ($call strs.val (xs.tail), ts))
                  ($call fail ($call concat ("mplc build: no target named ", xs.head)))
  }.ret,
  $case xs ()
)
// `mplc build …` or, `testing`, `mplc test …`: `args` are what followed the subcommand.
// Not `main`: this module emitted alone would make that the program's, called with nothing.
$decl subcommand $func ($decl args strs.node, $decl testing P.boolean) {
  $decl c    $call cmd_of (args, proto_cmd)
  $decl r    $call find_root ("", 0)
  $decl proj $call run_program (r, c)
  $decl ts   $call items_of ($call get (proj, "targets"))
  $decl chk  $call named_go (c.names, ts)
  $decl k    $call each (r, c, proj, ts, testing, proto_tally)
  $decl pr   $call prune (r)
  $decl ret  $if testing {
      $decl say  $call eprint ($call concat ("mplc test: ",
                     $call concat ($call int_to_str (k.passed), $call concat (" passed, ",
                     $call concat ($call int_to_str (k.failed), " failed\n")))))
      $decl ret2 $if ($call eq (k.failed, 0)) "" ($call fail ("mplc test: failed"))
    }.ret2 ""
}.ret
