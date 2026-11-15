// std/build's tests, as inline checks run by `std/test`: `mplc std/build_test.mpl -L . -o …`
// from the repository root. A failure is reported on stderr and aborts; `main` answers how
// many passed, which `zig build test-std` compares.

$decl B $import "std/build"
$decl C $import "std/core"
$decl T $import "std/test"
$decl concat    $primitives.concat
$decl read_file $primitives.read_file

// JSON's quotes written as `'`, so an expected text reads as it prints.
$decl q_go $func ($decl s "", $decl i 0, $decl from 0, $decl acc "")
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 39))
           ($call q_go (s, $call add (i, 1), $call add (i, 1),
               $call concat (acc, $call concat ($call slice (s, from, i), "\""))))
           ($call q_go (s, $call add (i, 1), from, acc)))
      ($call concat (acc, $call slice (s, from, i)))
$decl q $func ($decl s "") $call q_go (s, 0, 0, "")

$decl names_go $func ($decl xs B.strs.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call names_go ($call B.cl.val (xs.tail), $call concat (acc, $call concat (xs.head, ";"))),
  $case xs acc
)
$decl names $func ($decl xs B.strs.node) $call names_go (xs, "")

$decl empty $func () $call eq_str ($call ($call B.project_of ($array "--x")).done (),
    $call q ("{'roots':[],'map':{},'warnings':{},'cc':[],'targets':[]}"))

$decl options $func () {
  $decl p   $call B.project_of ($array ("-Drelease", "-Dmode=fast", "-Doff=false", "-Dmode=slow"))
  $decl ret $call C.and ($call p.flag ("release"),
            $call C.and ($call C.not ($call p.flag ("off")),
            $call C.and ($call C.not ($call p.flag ("absent")),
            $call C.and ($call eq_str ($call p.option ("mode", "x"), "slow"),
            $call C.and ($call eq_str ($call p.option ("release", "x"), "true"),
                         $call eq_str ($call p.option ("absent", "x"), "x"))))))
}.ret

$decl whole $func () {
  $decl p   $call B.project_of ($array "-Dopt")
  $decl a   $call p.roots ($array "std")
  $decl b   $call p.import ("json", "std/json")
  $decl c   $call p.warning ("no-main", B.off)
  $decl d   $call p.cc ($array "-g")
  $decl e   $call p.exe ("lsp", "lsp/main.mpl")
  $decl e1  $call e.roots ($array ("stage1", "lib"))
  $decl e2  $call e.cc ($array "-O2")
  $decl e3  $call e.import ("x", "y/x")
  $decl f   $call p.command ("fmt", $array ("zig", "fmt", "."))
  $decl ret $call eq_str ($call p.done (), $call q ($call concat (
      "{'roots':['std'],'map':{'json':'std/json'},'warnings':{'no-main':'off'},'cc':['-g'],'targets':[",
      $call concat (
      "{'kind':'exe','name':'lsp','entry':'lsp/main.mpl','argv':[],'roots':['stage1','lib'],",
      $call concat ("'map':{'x':'y/x'},'cc':['-O2']},",
      "{'kind':'command','name':'fmt','entry':'','argv':['zig','fmt','.'],'roots':[],'map':{},'cc':[]}]}")))))
}.ret

// A target's passes (BUILD.md's B8), only on a target that has some.
$decl passes $func () {
  $decl p   $call B.project_of ($array "-Dx")
  $decl e   $call p.exe ("a", "a.mpl")
  $decl e1  $call e.passes ($array ("fold", "passes/inline"))
  $decl e2  $call e.verify (true)
  $decl f   $call p.exe ("b", "b.mpl")
  $decl f1  $call f.passes ($array "fold")
  $decl g   $call p.exe ("c", "c.mpl")
  $decl ret $call eq_str ($call p.done (), $call q ($call concat (
      "{'roots':[],'map':{},'warnings':{},'cc':[],'targets':[",
      $call concat ("{'kind':'exe','name':'a','entry':'a.mpl','argv':[],'roots':[],'map':{},",
      $call concat ("'cc':[],'passes':['fold','passes/inline'],'verify':true},",
      $call concat ("{'kind':'exe','name':'b','entry':'b.mpl','argv':[],'roots':[],'map':{},",
      $call concat ("'cc':[],'passes':['fold'],'verify':false},",
      "{'kind':'exe','name':'c','entry':'c.mpl','argv':[],'roots':[],'map':{},'cc':[]}]}")))))))
}.ret

// A tree under /tmp: the test binary's working directory is not the project's.
$decl dir "/tmp/mpl_build_test"
$decl made $func () {
  $decl a   $call make_dir (dir)
  $decl b   $call make_dir ($call concat (dir, "/sub_test.mpl"))
  $decl c   $call write_file ($call concat (dir, "/c_test.mpl"), "")
  $decl d   $call write_file ($call concat (dir, "/b.mpl"), "")
  $decl e   $call write_file ($call concat (dir, "/a_test.mpl"), "")
  $decl ret ()
}.ret

$decl listed $func () {
  $decl m   $call made ()
  $decl ret $call C.and ($call eq_str ($call names ($call B.entries (dir)),
                             "a_test.mpl;b.mpl;c_test.mpl;sub_test.mpl/;"),
            $call C.and ($call eq_str ($call names ($call B.files (dir, "_test.mpl")),
                             $call concat (dir, $call concat ("/a_test.mpl;", $call concat (dir,
                                 "/c_test.mpl;")))),
                         $call eq_str ($call names ($call B.entries ("/tmp/mpl_build_none")), "")))
}.ret

$decl tests $func () {
  $decl m   $call made ()
  $decl p   $call B.project_of ($array "-Dx")
  $decl t   $call p.tests (dir, "_test.mpl")
  $decl ret $call eq_str ($call p.done (), $call q ($call concat (
      "{'roots':[],'map':{},'warnings':{},'cc':[],'targets':[",
      $call concat ("{'kind':'test','name':'/tmp/mpl_build_test/a_test',",
      $call concat ("'entry':'/tmp/mpl_build_test/a_test.mpl','argv':[],'roots':[],'map':{},'cc':[]},",
      $call concat ("{'kind':'test','name':'/tmp/mpl_build_test/c_test',",
      "'entry':'/tmp/mpl_build_test/c_test.mpl','argv':[],'roots':[],'map':{},'cc':[]}]}"))))))
}.ret

// `--out`: written there, and `done` answers nothing to print.
$decl written $func () {
  // Not in `dir`, whose entries `listed` counts.
  $decl out "/tmp/mpl_build_test_project.json"
  $decl p   $call B.project_of ($array ("--out", out))
  $decl a   $call p.roots ($array "std")
  $decl d   $call p.done ()
  $decl r   $call read_file (out)
  $decl ret $call C.and ($call eq_str (d, ""),
      $match r ($case {$prop tag "some"} $call eq_str (r.v,
                    $call q ("{'roots':['std'],'map':{},'warnings':{},'cc':[],'targets':[]}")),
                $case r false))
}.ret

$decl main $func () {
  $decl r   $call T.results ()
  $decl c1  $call T.expect (r, "an empty project", $call empty ())
  $decl c2  $call T.expect (r, "-D options, the last for a name winning", $call options ())
  $decl c3  $call T.expect (r, "a project, its targets amended through their handles",
                $call whole ())
  $decl c4  $call T.expect (r, "a directory's entries and its files by suffix", $call listed ())
  $decl c5  $call T.expect (r, "a test per file", $call tests ())
  $decl c6  $call T.expect (r, "--out", $call written ())
  $decl c7  $call T.expect (r, "a target's passes, and whether verify runs after each",
                $call passes ())
  $decl ret $call T.finish (r)
}.ret
