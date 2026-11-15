// std/build: what a build program describes, for the toolchain to build (BUILD.md's B4).
//
//   $decl B $import "std/build"
//   $decl main $func () {
//     $decl p   $call B.project ()
//     $decl rel $call p.flag ("release")                              // mplc build -Drelease
//     $decl r   $call p.roots ($array ("std"))                        // every target's
//     $decl s   $if ($call p.flag ("asan")) ($call p.cc ($array "-fsanitize=address")) ()
//     $decl lsp $call p.exe ("morphl-lsp", "lsp/morphl_lsp.mpl")
//     $decl l1  $call lsp.roots ($array ("stage1"))                    // this target's
//     $decl l2  $call lsp.cc ($array ($if rel "-O2" "-O1"))
//     $decl t   $call p.tests ("std", "_test.mpl")                     // each std/*_test.mpl
//     $decl w   $call p.warning ("group-first-item", B.off)
//     $decl ret $call p.done ()
//   }.ret
//
// A build program describes and does not compile (B3): `done` writes the project as JSON to
// the path the toolchain passed as `--out`, and with none answers the text, which `main`
// then prints. A target is a plain record — `{kind, name, entry, argv, roots, map, cc}` — in
// the project's list; `exe`, `test` and `command` add one and answer a handle whose members
// amend it: `roots`, `import (name, path)` for an entry of §4.14's map, `cc`, and `passes`
// and `verify (b)` for §9.2's passes (BUILD.md's B8), which a target's JSON lists only when
// it has some, as `"passes":[…],"verify":b` after its `cc`. The project's
// own `roots`, `import`, `cc` and `warning`s are every target's, before its own.
//
// `-Dname=value` among the arguments is an option, `option (name, default)`, and `-Dname`
// alone is `"true"`; `flag (name)` is whether it is set to anything but `false`.

$decl C $import "std/core"
$decl L $import "std/list"
$decl J $import "std/json"
$decl concat   $primitives.concat
$decl array    $primitives.array
$decl list_dir $primitives.list_dir

$decl strs $specialize L.list ""
$decl cl   strs.cell

// The levels a warning code is set to (BUILD.md's B6), as `mplc -W code=level` takes them.
$decl off   "off"
$decl warn  "warn"
$decl error "error"

// --------------------------------------------------------------- lists

// An array's elements, in order, as a list. `$const`, so an array written in place
// (`$array`) and `args ()`'s read-only one are both taken.
$decl of_array_go $func ($decl a $const ($call array (0, "")), $decl i 0, $decl acc strs.node)
  $if ($call lt (i, 0)) acc
      ($call of_array_go (a, $call sub (i, 1), $call cl.cons ($call C.sval ($call at (a, i)), acc)))
$decl of_array $func ($decl a $const ($call array (0, "")))
  $call of_array_go (a, $call sub ($call alen (a), 1), strs.nil)

// Storage holding a list newest first, which each of these adds to.
$decl push $func ($decl c $mut $alloc strs.node, $decl x "")
  $do ($set c ($call cl.cons (x, $call cl.val (c)))) ()
$decl push_list $func ($decl c $mut $alloc strs.node, $decl xs strs.node) $match xs (
  $case {$prop tag "cons"} $do ($call push (c, xs.head)) ($call push_list (c, $call cl.val (xs.tail))),
  $case xs ()
)
$decl push_all $func ($decl c $mut $alloc strs.node, $decl a $const ($call array (0, "")))
  $call push_list (c, $call of_array (a))

// --------------------------------------------------------------- directories

// `list_dir`'s listing split: each entry's name, a directory's ending `/`, sorted. Empty
// when `dir` cannot be read as a directory.
$decl split_go $func ($decl s "", $decl i 0, $decl from 0, $decl acc strs.node)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 0))
           ($call split_go (s, $call add (i, 1), $call add (i, 1),
               $call cl.cons ($call slice (s, from, i), acc)))
           ($call split_go (s, $call add (i, 1), from, acc)))
      ($call cl.reverse (acc, strs.nil))
$decl entries $func ($decl dir "") {
  $decl l   $call list_dir (dir)
  $decl ret $match l ($case {$prop tag "some"} $call split_go (l.v, 0, 0, strs.nil),
                      $case l strs.nil)
}.ret

$decl ends_with $func ($decl s "", $decl p "") {
  $decl n   $call len (s)
  $decl k   $call len (p)
  $decl ret $if ($call lt (n, k)) false ($call eq_str ($call slice (s, $call sub (n, k), n), p))
}.ret
$decl files_go $func ($decl dir "", $decl xs strs.node, $decl suffix "", $decl acc strs.node)
  $match xs (
    $case {$prop tag "cons"}
      $call files_go (dir, $call cl.val (xs.tail), suffix,
          $if ($call C.and ($call ends_with (xs.head, suffix),
                            $call C.not ($call ends_with (xs.head, "/"))))
              ($call cl.cons ($call concat (dir, $call concat ("/", xs.head)), acc)) acc),
    $case xs ($call cl.reverse (acc, strs.nil))
  )
// The files directly in `dir` whose names end with `suffix`, each as `dir/name`, sorted.
$decl files $func ($decl dir "", $decl suffix "")
  $call files_go (dir, $call entries (dir), suffix, strs.nil)

// --------------------------------------------------------------- targets

// A target: plain data, its lists newest first, `argv` too. A map entry is a name and a
// path, in two lists side by side.
$decl record $func ($decl k "", $decl n "", $decl e "", $decl av strs.node) {
  $decl kind  k
  $decl name  n
  $decl entry e
  $decl argv  av
  $decl roots $mut $alloc strs.node
  $decl names $mut $alloc strs.node
  $decl paths $mut $alloc strs.node
  $decl cc    $mut $alloc strs.node
  // §9.2's passes (B8), module names, and whether `verify` runs after each one.
  $decl passes $mut $alloc strs.node
  $decl verify $mut $alloc C.bool
}
$decl proto_record $call record ("", "", "", strs.nil)
$decl records      $specialize L.list proto_record
$decl rl           records.cell

// What `exe`, `test` and `command` answer: the record, and members that amend it.
$decl handle $func ($decl r proto_record) {
  $decl h {
    $decl rec    r
    $prop roots  $func ($decl xs $const ($call array (0, ""))) $call push_all (h.rec.roots, xs)
    $prop import $func ($decl nm "", $decl path "")
      $do ($call push (h.rec.names, nm)) ($call push (h.rec.paths, path))
    $prop cc     $func ($decl xs $const ($call array (0, ""))) $call push_all (h.rec.cc, xs)
    // Each a module exporting `run`, from program to program, applied in the order given.
    $prop passes $func ($decl xs $const ($call array (0, ""))) $call push_all (h.rec.passes, xs)
    $prop verify $func ($decl b C.bool) $do ($set h.rec.verify b) ()
  }
  $decl ret h
}.ret

$decl add_target $func ($decl ts $mut $alloc records.node, $decl r proto_record)
  $do ($set ts ($call rl.cons (r, $call rl.val (ts)))) ($call handle (r))

$decl add_tests $func ($decl ts $mut $alloc records.node, $decl xs strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl n   $call len (xs.head)
    $decl nm  $if ($call ends_with (xs.head, ".mpl")) ($call slice (xs.head, 0, $call sub (n, 4)))
                  xs.head
    $decl a   $call add_target (ts, $call record ("test", nm, xs.head, strs.nil))
    $decl ret $call add_tests (ts, $call cl.val (xs.tail))
  }.ret,
  $case xs ()
)

// --------------------------------------------------------------- options

$decl starts_with $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))
$decl option_in $func ($decl xs strs.node, $decl nm "", $decl got "") $match xs (
  $case {$prop tag "cons"} {
    $decl d   $call concat ("-D", nm)
    $decl x   xs.head
    $decl v   $if ($call eq_str (x, d)) "true"
              ($if ($call starts_with (x, $call concat (d, "=")))
                   ($call slice (x, $call add ($call len (d), 1), $call len (x))) got)
    $decl ret $call option_in ($call cl.val (xs.tail), nm, v)
  }.ret,
  $case xs got
)
// The argument after `--out`, or "".
$decl out_in $func ($decl xs strs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl rest $call cl.val (xs.tail)
    $decl ret  $if ($call eq_str (xs.head, "--out"))
                   ($match rest ($case {$prop tag "cons"} rest.head, $case rest ""))
                   ($call out_in (rest))
  }.ret,
  $case xs ""
)

// --------------------------------------------------------------- JSON

// A list kept newest first, as a JSON array in the order it was added.
$decl jstrs_go $func ($decl xs strs.node, $decl acc J.values.node) $match xs (
  $case {$prop tag "cons"}
    $call jstrs_go ($call cl.val (xs.tail), $call J.vl.cons ($call J.str (xs.head), acc)),
  $case xs acc
)
$decl jstrs $func ($decl xs strs.node) $call J.arr ($call jstrs_go (xs, J.values.nil))

// Two lists side by side, newest first, as an object in the order added.
$decl jpairs $func ($decl ks strs.node, $decl vs strs.node)
  $call J.obj ($call cl.reverse (ks, strs.nil), $call jstrs_go (vs, J.values.nil))

$decl jrecord $func ($decl r proto_record) {
  $decl o   $call J.object ()
  $decl a   $call o.put ("kind", $call J.str (r.kind))
  $decl b   $call o.put ("name", $call J.str (r.name))
  $decl c   $call o.put ("entry", $call J.str (r.entry))
  $decl d   $call o.put ("argv", $call jstrs (r.argv))
  $decl e   $call o.put ("roots", $call jstrs ($call cl.val (r.roots)))
  $decl f   $call o.put ("map", $call jpairs ($call cl.val (r.names), $call cl.val (r.paths)))
  $decl g   $call o.put ("cc", $call jstrs ($call cl.val (r.cc)))
  // Only for a target with passes, so every other target's text is as it was.
  $decl ps  $call cl.val (r.passes)
  $decl h   $if ($call cl.is_nil (ps)) ()
                ($do ($call o.put ("passes", $call jstrs (ps)))
                     ($call o.put ("verify", $call J.boolean ($call C.bval (r.verify)))))
  $decl ret $call o.build ()
}.ret
// The records, kept newest first, in the order added.
$decl jrecords $func ($decl ts records.node, $decl acc J.values.node) $match ts (
  $case {$prop tag "cons"}
    $call jrecords ($call rl.val (ts.tail), $call J.vl.cons ($call jrecord (ts.head), acc)),
  $case ts acc
)

// --------------------------------------------------------------- the project

// A project read from `argv`: `-D` options and `--out` (`project` reads `args ()`).
$decl project_of $func ($decl argv $const ($call array (0, ""))) {
  $decl p {
    $decl av     $call of_array (argv)
    $decl ts     $mut $alloc records.node
    $decl rs     $mut $alloc strs.node
    $decl names  $mut $alloc strs.node
    $decl paths  $mut $alloc strs.node
    $decl codes  $mut $alloc strs.node
    $decl levels $mut $alloc strs.node
    $decl ccs    $mut $alloc strs.node
    $prop option  $func ($decl nm "", $decl d "") $call option_in (p.av, nm, d)
    $prop flag    $func ($decl nm "")
      $call C.not ($call eq_str ($call option_in (p.av, nm, "false"), "false"))
    $prop roots   $func ($decl xs $const ($call array (0, ""))) $call push_all (p.rs, xs)
    $prop import  $func ($decl nm "", $decl path "")
      $do ($call push (p.names, nm)) ($call push (p.paths, path))
    $prop warning $func ($decl code "", $decl level "")
      $do ($call push (p.codes, code)) ($call push (p.levels, level))
    $prop cc      $func ($decl xs $const ($call array (0, ""))) $call push_all (p.ccs, xs)
    $prop exe     $func ($decl nm "", $decl entry "")
      $call add_target (p.ts, $call record ("exe", nm, entry, strs.nil))
    // A program whose exit status is the verdict, as `std/test` arranges.
    $prop test    $func ($decl nm "", $decl entry "")
      $call add_target (p.ts, $call record ("test", nm, entry, strs.nil))
    // A test of each file directly in `dir` whose name ends with `suffix`, named by its path
    // without `.mpl`.
    $prop tests   $func ($decl dir "", $decl suffix "")
      $call add_tests (p.ts, $call files (dir, suffix))
    // A program the toolchain runs as it stands, for anything it does not know: `argv`'s
    // first element names it, as `run` takes one.
    $prop command $func ($decl nm "", $decl argv $const ($call array (0, "")))
      $call add_target (p.ts, $call record ("command", nm, "", $call cl.reverse (
          $call of_array (argv), strs.nil)))
    // The project as JSON: its roots, map, warning levels and `cc` arguments, then the
    // targets in order.
    $prop json    $func () {
      $decl o   $call J.object ()
      $decl a   $call o.put ("roots", $call jstrs ($call cl.val (p.rs)))
      $decl b   $call o.put ("map", $call jpairs ($call cl.val (p.names), $call cl.val (p.paths)))
      $decl c   $call o.put ("warnings", $call jpairs ($call cl.val (p.codes),
                    $call cl.val (p.levels)))
      $decl e   $call o.put ("cc", $call jstrs ($call cl.val (p.ccs)))
      $decl d   $call o.put ("targets", $call J.arr ($call jrecords ($call rl.val (p.ts),
                    J.values.nil)))
      $decl ret $call o.build ()
    }.ret
    // Hands the project over: written to `--out`'s path, answering "", or answered as text
    // when there is none. A project that cannot be written is the build's failure.
    $prop done    $func () {
      $decl text $call J.text ($call p.json ())
      $decl out  $call out_in (p.av)
      $decl ret  $if ($call eq_str (out, "")) text
          ($match ($call write_file (out, text)) (
             $case {$prop tag "ok"} "",
             $case () ($call panic ($call concat ("std/build: cannot write ", out)))))
    }.ret
  }
  $decl ret p
}.ret

$decl project $func () $call project_of ($call args ())
