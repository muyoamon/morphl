// std/fs's tests: `mplc std/fs_test.mpl -L . -o …` from the repository root, run with no
// arguments. They build a tree under `$TMPDIR` (or /tmp), named by the process id, and remove
// it. A failure is reported on stderr and aborts; `main` answers how many passed.

$decl C $import "std/core"
$decl F $import "std/fs"
$decl L $import "std/list"
$decl O $import "std/os"
$decl T $import "std/test"
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str

$decl c_symlink $extern "int symlink(const char *, const char *)" $func ($decl a 0, $decl b 0) 0
$decl link $func ($decl to "", $decl at "") {
  $decl ca  $call $primitives.str_ptr ($call concat (to, "\u{0}"))
  $decl cb  $call $primitives.str_ptr ($call concat (at, "\u{0}"))
  $decl ret $call c_symlink (ca, cb)
}.ret

$decl is_ok  $func ($decl x O.done) $match x ($case C.ok true, $case x false)
$decl err_is $func ($decl x O.done, $decl code 0)
  $match x ($case {$prop tag "err"} $call eq (x.e, code), $case x false)
$decl size_is $func ($decl o $call F.size (""), $decl n 0)
  $match o ($case {$prop tag "some"} $call eq (o.v, n), $case o false)
$decl put $func ($decl p "", $decl s "") $call write_file (p, s)

// Names joined by `,`, a directory's ending `/`.
$decl shown_go $func ($decl xs ($call F.entries.empty ()), $decl acc "")
  $if ($call xs.is_empty ()) acc {
    $decl e    $call xs.head ()
    $decl nm   $if e.dir ($call concat (e.name, "/")) e.name
    $decl ret2 $call shown_go ($call xs.rest (),
                   $if ($call eq ($call len (acc), 0)) nm
                       ($call concat (acc, $call concat (",", nm))))
  }.ret2
$decl shown $func ($decl p "") {
  $decl l   $call F.list (p)
  $decl ret $match l ($case {$prop tag "some"} $call shown_go (l.v, ""), $case l "none")
}.ret
// Paths joined by `,`, each with the root's prefix `n` bytes long taken off.
$decl paths_go $func ($decl xs ($call F.strs.empty ()), $decl n 0, $decl acc "")
  $if ($call xs.is_empty ()) acc {
    $decl p    $call xs.head ()
    $decl s    $call slice (p, n, $call len (p))
    $decl ret2 $call paths_go ($call xs.rest (), n,
                   $if ($call eq ($call len (acc), 0)) s ($call concat (acc, $call concat (",", s))))
  }.ret2

$decl main $func () {
  $decl r   $call T.results ()

  // Paths.
  $decl c1  $call T.expect (r, "join puts a / between, and keeps an absolute second part",
                $call C.and ($call eq ($call F.join ("a", "b"), "a/b"),
                    $call C.and ($call eq ($call F.join ("a/", "b"), "a/b"),
                        $call C.and ($call eq ($call F.join ("a", "/b"), "/b"),
                                     $call eq ($call F.join ("", "b"), "b")))))
  $decl c2  $call T.expect (r, "base_name and dir_name",
                $call C.and ($call eq ($call F.base_name ("a/b/c.mpl"), "c.mpl"),
                    $call C.and ($call eq ($call F.base_name ("a/b/"), "b"),
                        $call C.and ($call eq ($call F.dir_name ("a/b/c"), "a/b"),
                            $call C.and ($call eq ($call F.dir_name ("c"), "."),
                                         $call eq ($call F.dir_name ("/c"), "/"))))))
  $decl c3  $call T.expect (r, "ext, and none for a name that only starts with a dot",
                $call C.and ($call eq ($call F.ext ("a/b.c.mpl"), ".mpl"),
                    $call C.and ($call eq ($call F.ext (".profile"), ""),
                                 $call eq ($call F.ext ("a.d/b"), ""))))

  // A tree to work in.
  $decl tmp $call O.get_or ("TMPDIR", "/tmp")
  $decl top $call F.join (tmp, $call concat ("morphl_fs_test_", $call int_to_str ($call O.pid ())))
  $decl out $call concat (top, "_out")
  $decl c4  $call T.expect (r, "make_dirs makes every missing directory",
                $call C.and ($call is_ok ($call F.make_dirs ($call F.join (top, "sub/deep"))),
                             $call F.is_dir ($call F.join (top, "sub/deep"))))
  $decl c5  $call T.expect (r, "make_dir of one there already is ok, under a missing one ENOENT",
                $call C.and ($call is_ok ($call F.make_dir (top)),
                             $call err_is ($call F.make_dir ($call F.join (top, "x/y")), 2)))
  $decl w1  $call put ($call F.join (top, "a.mpl"), "a")
  $decl w2  $call put ($call F.join (top, "b.txt"), "hello")
  $decl w3  $call put ($call F.join (top, "sub/c.mpl"), "c")
  $decl w4  $call put ($call F.join (top, "sub/deep/d.mpl"), "d")
  $decl w5  $call F.make_dir ($call F.join (top, ".hidden"))
  $decl w6  $call put ($call F.join (top, ".hidden/e.mpl"), "e")
  $decl w7  $call put ($call F.join (top, ".h.mpl"), "h")
  $decl w8  $call F.make_dir (out)
  $decl w9  $call put ($call F.join (out, "keep"), "k")
  $decl w10 $call link (out, $call F.join (top, "link"))

  $decl c6  $call T.expect (r, "exists, is_file and is_dir",
                $call C.and ($call F.exists ($call F.join (top, "b.txt")),
                    $call C.and ($call F.is_file ($call F.join (top, "b.txt")),
                        $call C.and ($call C.not ($call F.is_dir ($call F.join (top, "b.txt"))),
                            $call C.and ($call C.not ($call F.is_file (top)),
                                         $call C.not ($call F.exists ($call F.join (top, "no"))))))))
  $decl c7  $call T.expect (r, "size of a file, and none for a directory or nothing",
                $call C.and ($call size_is ($call F.size ($call F.join (top, "b.txt")), 5),
                    $call C.and ($call C.is_none ($call F.size (top)),
                                 $call C.is_none ($call F.size ($call F.join (top, "no"))))))
  $decl c8  $call T.expect (r, "is_link: a link, whatever it names, and nothing else",
                $call C.and ($call F.is_link ($call F.join (top, "link")),
                    $call C.and ($call F.is_dir ($call F.join (top, "link")),
                                 $call C.not ($call F.is_link ($call F.join (top, "sub"))))))
  $decl c9  $call T.expect (r, "list: sorted, directories marked, a link's through it",
                $call eq ($call shown (top), ".h.mpl,.hidden/,a.mpl,b.txt,link/,sub/"))
  $decl c10 $call T.expect (r, "...and none for what is not a directory",
                $call eq ($call shown ($call F.join (top, "b.txt")), "none"))
  $decl n   $call add ($call len (top), 1)
  $decl c11 $call T.expect (r, "walk: every file, in listing order, hidden ones and links' insides not",
                $call eq ($call paths_go ($call F.walk (top, false), n, ""),
                          "a.mpl,b.txt,link,sub/c.mpl,sub/deep/d.mpl"))
  $decl c12 $call T.expect (r, "...and with them, hidden ones too",
                $call eq ($call paths_go ($call F.walk (top, true), n, ""),
                          ".h.mpl,.hidden/e.mpl,a.mpl,b.txt,link,sub/c.mpl,sub/deep/d.mpl"))
  $decl ws  $call F.walk_with (top, false, ".mpl")
  $decl c18 $call T.expect (r, "walk_with keeps the names with the suffix, a link's too",
                $call eq ($call paths_go (ws, n, ""), "a.mpl,sub/c.mpl,sub/deep/d.mpl"))
  $decl fw  $call F.free_paths (ws)

  $decl c13 $call T.expect (r, "rename",
                $call C.and ($call is_ok ($call F.rename ($call F.join (top, "b.txt"),
                                                          $call F.join (top, "b2.txt"))),
                    $call C.and ($call F.exists ($call F.join (top, "b2.txt")),
                                 $call C.not ($call F.exists ($call F.join (top, "b.txt"))))))
  $decl c14 $call T.expect (r, "remove a file, and ENOENT for one not there",
                $call C.and ($call is_ok ($call F.remove ($call F.join (top, "b2.txt"))),
                             $call err_is ($call F.remove ($call F.join (top, "b2.txt")), 2)))
  $decl c15 $call T.expect (r, "remove_dir of one holding something is ENOTEMPTY",
                $call err_is ($call F.remove_dir ($call F.join (top, "sub")), 39))
  $decl c16 $call T.expect (r, "remove_all takes the tree, and a link but not what it names",
                $call C.and ($call is_ok ($call F.remove_all (top)),
                    $call C.and ($call C.not ($call F.exists (top)),
                                 $call F.exists ($call F.join (out, "keep")))))
  $decl c17 $call T.expect (r, "...and ENOENT for nothing",
                $call err_is ($call F.remove_all (top), 2))
  $decl cl  $call F.remove_all (out)
  $decl ret $call T.finish (r)
}.ret
