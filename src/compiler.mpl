// §9's `compiler`: the pipeline as values.
//
// "The compiler is a library: the root-block value `compiler` exposes `parse`,
// `check`, `verify`, `emit`, `link`, the typed tree it passes between them
// (§9.1), and props describing host and targets." This is that value. Until
// the build program is a morphl program too (§9's `build` file), it is an
// ordinary module the drivers import.
//
// Each step takes and returns a block, so a pipeline is ordinary composition
// and a pass is an ordinary function (§9.2):
//
//   $decl src $call C.parse (text, "src/main.mpl")
//   $decl ckd $call C.check (src)
//   $decl opt $call my.fold (ckd.program)
//   $decl bad $call C.verify (opt)            // while developing the pass
//   $decl app $call C.emit (opt)
//
// There is no registry and no hook: pass order is the order the calls are
// written, and a conditional pass is an `$if`.
//
// Two places where this differs from §9.1's table, both for the same reason —
// a step that can fail has to say so in its result rather than out of band:
//
//   * `parse` takes the path beside the source. §9's resolution lives in the
//     build program, but a diagnostic names its file and `$import` resolves
//     relative to the entry (§4.14), so the path travels with the text rather
//     than being remembered by the caller.
//   * `emit` returns text *and* diagnostics. §6a's indirect case and the
//     constructs the C backend does not cover yet are reported there; the
//     alternative is a backend that panics, and §4.15 keeps expected failures
//     values.
//
// `verify` is the one that does not fail: it *is* the diagnostics (§9.2).

$decl P  $import "prelude"
$decl Pa $import "parser"
$decl T  $import "types"
$decl I  $import "infer"
$decl IR $import "ir"
$decl L  $import "lower"
$decl E  $import "emit"
$decl V  $import "verify"
$decl Y  $import "tyio"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl array      $primitives.array
$decl read_file  $primitives.read_file
$decl list_dir   $primitives.list_dir

// ------------------------------------------------------- what travels between
//
// §5.1 makes field order the interface, so each of these grows only at the end
// (§10.9) — and §9.3 binds that to every pass in every project, not just to
// the compiler's own modules.

// `roots` are the library roots `$import` falls back to after `base` (§4.14's search
// roots, `Pa.resolve_import`): appended last, as §10.9 asks of an interface.
// `cache` is §9's interface cache for inference (`cached`): a directory, or "" for none.
// Last, so a reader of the fields before it is unchanged (§5.1).
$decl parsed_c $func ($decl a Pa.nodes.node, $decl p "", $decl b "", $decl d Pa.diags.node,
                      $decl rs I.strs.node, $decl c "")
  { $decl ast a  $decl path p  $decl base b  $decl diagnostics d  $decl roots rs  $decl cache c }
$decl parsed $func ($decl a Pa.nodes.node, $decl p "", $decl b "", $decl d Pa.diags.node,
                    $decl rs I.strs.node)
  $call parsed_c (a, p, b, d, rs, "")

$decl proto_parsed $call parsed (Pa.nodes.nil, "", "", Pa.diags.nil, I.strs.nil)

// `p` with inference reading and writing module interfaces in `dir` (§9): a module whose
// stored interface matches its source and its imports' is read rather than typed, and
// only a module that typed with no diagnostic is stored. For `infer`, the language
// server's, and `check`: what typing a module hands lowering (`ualloc`'s keys) is stored
// beside its interface and replayed on a hit (`infer.mpl`'s `load_go`).
$decl cached $func ($decl p proto_parsed, $decl dir "")
  $call parsed_c (p.ast, p.path, p.base, p.diagnostics, p.roots, dir)

// Where a binary keeps §9's interface cache under `top`, a directory its caller owns —
// `mplc build`'s `.morphl/iface`, the language server's `morphl-lsp-cache`: `top/<n>`, `n`
// from a checksum of the running binary, so a rebuilt compiler, whose inference may type or
// record a module differently, never reads what another stored. Linux's `/proc` names the
// binary, through the parent of the `sh` that sums it; the sum goes to `top/self` by way of
// a file of the shell's own, so a reader never sees half of one.
// The checksum's hash, or -1 when there is none.
$decl self_sum $func ($decl top "") {
  $decl md  $call make_dir (top)
  $decl a   $call array (5, "")
  $decl a0  $call at (a, 0)
  $decl w0  $set a0 "sh"
  $decl a1  $call at (a, 1)
  $decl w1  $set a1 "-c"
  $decl a2  $call at (a, 2)
  $decl w2  $set a2 "cksum < /proc/$PPID/exe > \"$1/self.$$\" && mv -f \"$1/self.$$\" \"$1/self\""
  $decl a3  $call at (a, 3)
  $decl w3  $set a3 "sh"
  $decl a4  $call at (a, 4)
  $decl w4  $set a4 top
  $decl r   $call run (a)
  $decl ok  $match r ($case {$prop tag "some"} $call eq (r.v, 0), $case r false)
  $decl rf  $call read_file ($if ok ($call concat (top, "/self")) "")
  $decl ret $match rf ($case {$prop tag "some"} $call T.hash_str (rf.v, 0, 0), $case rf -1)
}.ret
$decl is_sum_file $func ($decl n "")
  $if ($call eq_str (n, "self")) true
      ($if ($call Pa.starts_with (n, "self."))
           ($call I.all_digits ($call slice (n, 5, $call len (n)), 0)) false)
// What in `top` is not this binary's: every entry but its own directory and the checksum's
// files, `self` and `self.<pid>`, which another process may be writing.
$decl not_ours $func ($decl own "", $decl xs I.strs.node, $decl acc I.strs.node) $match xs (
  $case {$prop tag "cons"}
    $call not_ours (own, $call I.strs.val (xs.tail),
        $if ($or $call eq_str (xs.head, own) $call is_sum_file (xs.head))
            acc
            ($call I.strs.cons (xs.head, acc))),
  $case xs acc
)
// The cache directory itself, made, or "" with no checksum (the cache is off). Whatever
// else `top` holds goes, a binary's directory with all it stored: only that binary could
// read it, and one is left behind by every rebuild of the compiler.
$decl cache_for $func ($decl top "") {
  $decl n   $call self_sum (top)
  $decl ret $if ($call lt (n, 0)) "" {
      $decl own  $call int_to_str (n)
      $decl l    $call list_dir (top)
      $decl pr   $match l (
          $case {$prop tag "some"} $call I.remove_in (top,
                                       $call not_ours (own, $call I.dir_names (l.v, 0, 0,
                                           I.strs.nil), I.strs.nil)),
          $case l 0)
      $decl d    $call concat (top, $call concat ("/", own))
      $decl m2   $call make_dir (d)
      $decl ret2 d
    }.ret2
}.ret

$decl checked $func ($decl pr IR.proto_program, $decl d Pa.diags.node)
  { $decl program pr  $decl diagnostics d }

$decl proto_checked $call checked (IR.proto_program, Pa.diags.nil)

// §9.1: `emit` answers **a list** of outputs, because §4.14 makes a file a unit the
// compiler can keep — a target may want one output per source module so an unchanged
// module need not be translated again, and a target that wants a single artifact gets
// a list of one. Each entry carries the path it should be written to, for the same
// reason `parse` takes one: the caller is not asked to invent names for the
// compiler's own outputs.
// `diagnostics` are errors: the C is wrong or incomplete, and a driver must not build it.
// `notes` are not — a library has no `main` — and come after, so a reader of the first two
// fields is unchanged (§5.1).
$decl emitted $func ($decl fs IR.ofiles.node, $decl d Pa.diags.node, $decl n Pa.diags.node)
  { $decl files fs  $decl diagnostics d  $decl notes n }

$decl proto_emitted $call emitted (IR.ofiles.nil, Pa.diags.nil)

// ------------------------------------------------------------- warning levels
//
// BUILD.md's B6. A note carries a code (`Pa.diag`'s last field), and what a build or
// `mplc -W` sets each code to is a list of `code=level` entries in the order given, so the
// last for a code wins; a code with none is a warning. `off` drops the note and `error`
// makes it fatal, as an emit error is. Each one kept says how to change it: `[-W code]`
// after a warning, `[-W code=error]` after one made an error.
$decl note_codes E.note_codes
$decl levels $func ($decl w Pa.diags.node, $decl e Pa.diags.node)
  { $decl warnings w  $decl errors e }

$decl eq_pos $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq ($call byte (s, i), 61)) i ($call eq_pos (s, $call add (i, 1)))) -1
$decl lv_code $func ($decl x "") {
  $decl k   $call eq_pos (x, 0)
  $decl ret $if ($call lt (k, 0)) x ($call slice (x, 0, k))
}.ret
$decl lv_level $func ($decl x "") {
  $decl k   $call eq_pos (x, 0)
  $decl ret $if ($call lt (k, 0)) "" ($call slice (x, $call add (k, 1), $call len (x)))
}.ret
$decl level_of $func ($decl ls Pa.pstrs.node, $decl k "", $decl got "") $match ls (
  $case {$prop tag "cons"}
    $call level_of (ls.tail, k,
        $if ($call eq_str ($call lv_code (ls.head), k)) ($call lv_level (ls.head)) got),
  $case ls got
)

$decl levelled_go $func ($decl ns Pa.diags.node, $decl ls Pa.pstrs.node, $decl w Pa.diags.node,
                         $decl e Pa.diags.node) $match ns (
  $case {$prop tag "cons"} {
    $decl d    ns.head
    $decl lv   $if ($call eq_str (d.code, "")) "warn" ($call level_of (ls, d.code, "warn"))
    $decl bad  $call eq_str (lv, "error")
    $decl tag  $if ($call eq_str (d.code, "")) ""
                   ($call concat (" [-W ", $call concat (d.code, $if bad "=error]" "]")))
    $decl d2   $call Pa.diag ($call concat (d.msg, tag), d.line, d.col, d.file, d.code)
    $decl rest $call Pa.diags.val (ns.tail)
    $decl ret  $if ($call eq_str (lv, "off")) ($call levelled_go (rest, ls, w, e))
                   ($if bad ($call levelled_go (rest, ls, w, $call Pa.diags.cons (d2, e)))
                        ($call levelled_go (rest, ls, $call Pa.diags.cons (d2, w), e)))
  }.ret,
  $case ns $call levels ($call Pa.diags.reverse (w, Pa.diags.nil),
                         $call Pa.diags.reverse (e, Pa.diags.nil))
)
// The notes, in their order, split by what `ls` sets their codes to.
$decl levelled $func ($decl ns Pa.diags.node, $decl ls Pa.pstrs.node)
  $call levelled_go (ns, ls, Pa.diags.nil, Pa.diags.nil)

$decl join_codes $func ($decl xs Pa.pstrs.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call join_codes (xs.tail, $if ($call eq_str (acc, "")) xs.head
                                   ($call concat (acc, $call concat (", ", xs.head)))),
  $case xs acc
)
// What is wrong with a list of levels, or "" — a code emit does not raise or a level that
// is not one of the three is refused before anything is compiled, so a misspelt setting is
// not silently a no-op.
$decl bad_levels $func ($decl ls Pa.pstrs.node) $match ls (
  $case {$prop tag "cons"} {
    $decl x    ls.head
    $decl k    $call lv_code (x)
    $decl v    $call lv_level (x)
    $decl ret  $if ($call lt ($call eq_pos (x, 0), 1))
        ($call concat ("-W takes <code>=<level>, not '", $call concat (x, "'")))
        ($if ($call P.not ($call Pa.mem_pstr (note_codes, k)))
             ($call concat ("unknown warning code '", $call concat (k,
                 $call concat ("'; the codes are ", $call join_codes (note_codes, "")))))
        ($if ($call P.not ($or $call eq_str (v, "off")
                 $or $call eq_str (v, "warn") $call eq_str (v, "error")))
             ($call concat ("unknown warning level '", $call concat (v,
                 $call concat ("' for '", $call concat (k, "'; the levels are off, warn, error")))))
             ($call bad_levels (ls.tail))))
  }.ret,
  $case ls ""
)

// Every output joined, in order — what a target that wants a single artifact gets, and
// what a driver writing to stdout prints. Every such driver goes through this rather
// than reaching into the list, so a driver written before §9.1 answered a list keeps
// working after it: the outputs are emitted in an order that is valid to concatenate,
// declarations before the code that uses them.
// Each output starts with the declarations it names, each guarded (`E.with_decls`), so the
// outputs joined are one valid unit already; but every module repeats what it shares with
// the others, so a repeat is dropped here: a `#ifndef MPLH_<key>` line, its block through
// `#endif /* MPLH */`, when that key was seen before. The guards stay on what is kept.
$decl guard_open "#ifndef MPLH_"
$decl guard_end  "#endif /* MPLH */\n"
$decl at_line $func ($decl s "", $decl i 0)
  $if ($call eq_int (i, 0)) true ($call eq_int ($call byte (s, $call sub (i, 1)), 10))
$decl has_at $func ($decl s "", $decl i 0, $decl w "")
  $if ($call lt ($call len (s), $call add (i, $call len (w)))) false
      ($call eq_str ($call slice (s, i, $call add (i, $call len (w))), w))
// Where the line from `i` ends: at its newline, or the text's end.
$decl line_end $func ($decl s "", $decl n 0, $decl i 0)
  $if ($call lt (i, n))
      ($if ($call eq_int ($call byte (s, i), 10)) i ($call line_end (s, n, $call add (i, 1))))
      n
// Past the `#endif /* MPLH */` line ending the block that starts before `i`.
$decl block_end $func ($decl s "", $decl n 0, $decl i 0)
  $if ($call lt (i, n))
      ($if ($and $and $call eq_int ($call byte (s, i), 35) $call at_line (s, i)
                 $call has_at (s, i, guard_end)) ($call add (i, $call len (guard_end)))
           ($call block_end (s, n, $call add (i, 1))))
      n
// The block keys seen so far: a set written in place, `seen_nb` buckets of the keys, which
// are slices of the outputs and so copy nothing. It was a `dtrie` built by path copies, 7.5 MB
// of a self-emit at the moment of its peak (PERF.md, 2026-12-01).
$decl seen_nb 16381
$decl seen_proto $call array (0, E.strs.node)
$decl seen_new $func () $call array (seen_nb, E.strs.node)
$decl seen_in $func ($decl xs E.strs.node, $decl k "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, k)) true ($call seen_in (xs.tail, k)),
  $case xs false
)
// Whether `k` was seen already; it is from now on.
// A copy (`cp`) when the output the key is a slice of is given back before the end.
$decl seen_add $func ($decl a seen_proto, $decl k "", $decl cp P.boolean) {
  $decl b   $call mod ($call T.key_hash (k), seen_nb)
  $decl ret $call seen_in ($call at (a, b), k)
  $decl s   $if ret () ($do ($set ($call at (a, b)) ($call E.strs.cons ($if cp ($call concat (k,
                "")) k, $call at (a, b)))) ())
}.ret
$decl seen_free $func ($decl a seen_proto, $decl i 0, $decl cp P.boolean)
  $if ($call lt (i, seen_nb))
      ($do ($if cp ($call E.strs_free_all ($call at (a, i), $call at (a, i)))
                   ($call E.strs.free ($call at (a, i))))
           ($call seen_free (a, $call add (i, 1), cp)))
      ($do ($call P.raw_free ($call P.array_ptr (a))) ())
// A piece of the text, printed now (`pr`) or kept, newest first.
$decl put_piece $func ($decl pr P.boolean, $decl p "", $decl acc E.strs.node)
  $if pr ($do ($call print (p)) acc) ($call E.strs.cons (p, acc))
// Text `s` from `i` on, the pieces kept newest first onto `acc`, a piece starting at `from`.
// Every recursive call is a tail call: one inside a `$decl` block held a frame per guarded
// block, and the compiler's own output has ~24,000 of them, at the edge of an 8 MB stack.
// `dedup_at` and `dedup_blk` take what a block would have bound as parameters instead.
$fwd dedup_go
// At a guard opening at `i`, its line ending at `le`.
// Each output in turn, `more` the ones after it, with what was seen carried across: the
// outputs joined first were a copy of the program's whole text, made only to be read here.
// Every output ends a line and every block, so reading them one by one reads the same.
$decl dedup_blk $func ($decl s "", $decl n 0, $decl i 0, $decl from 0, $decl seen seen_proto,
                       $decl acc E.strs.node, $decl key "", $decl be 0, $decl more IR.ofiles.node,
                       $decl pr P.boolean)
  $if ($call seen_add (seen, key, pr))
      ($call dedup_go (s, n, be, be, seen, $call put_piece (pr, $call slice (s, from, i), acc),
           more, pr))
      ($call dedup_go (s, n, be, from, seen, acc, more, pr))
$decl dedup_at $func ($decl s "", $decl n 0, $decl i 0, $decl from 0, $decl seen seen_proto,
                      $decl acc E.strs.node, $decl le 0, $decl more IR.ofiles.node,
                      $decl pr P.boolean)
  $call dedup_blk (s, n, i, from, seen, acc,
      $call slice (s, $call add (i, $call len (guard_open)), le), $call block_end (s, n, le), more,
      pr)
$decl dedup_next $func ($decl more IR.ofiles.node, $decl seen seen_proto, $decl acc E.strs.node,
                        $decl pr P.boolean) $match more (
  $case {$prop tag "cons"}
    $call dedup_go (more.head.text, $call len (more.head.text), 0, 0, seen, acc,
        $call IR.ofiles.val (more.tail), pr),
  $case more acc
)
$decl dedup_go $func ($decl s "", $decl n 0, $decl i 0, $decl from 0, $decl seen seen_proto,
                      $decl acc E.strs.node, $decl more IR.ofiles.node, $decl pr P.boolean)
  $if ($call lt (i, n))
      ($if ($and $and $call eq_int ($call byte (s, i), 35) $call at_line (s, i)
                 $call has_at (s, i, guard_open))
           ($call dedup_at (s, n, i, from, seen, acc, $call line_end (s, n, i), more, pr))
           ($call dedup_go (s, n, $call add (i, 1), from, seen, acc, more, pr)))
      ($call dedup_next (more, seen, $call put_piece (pr, $call slice (s, from, n), acc), pr))
$decl sole_text $func ($decl e proto_emitted) {
  $decl sn  $call seen_new ()
  $decl ps  $call dedup_next ($call IR.ofiles.val (e.files), sn, E.strs.nil, false)
  $decl ret $call P.join_chunks (ps)
  $decl fr  $call E.strs.free (ps)
  $decl fs  $call seen_free (sn, 0, false)
}.ret
// `sole_text` printed as it is read, piece by piece (`pr`): joining it first made one more
// copy of the program's C at the moment the compiler holds the most (a self-emit's peak is
// its end), and so did keeping the pieces to print after. The outputs are `emit_lazy`'s,
// each given its declarations as it is reached and given back once printed, so a key `seen`
// keeps is a copy.
$decl print_one $func ($decl f IR.proto_ofile, $decl sn seen_proto) {
  $decl g   $call E.finish_one (f)
  $decl ps  $call dedup_go (g.text, $call len (g.text), 0, 0, sn, E.strs.nil, IR.ofiles.nil, true)
  $decl ret $if g.own ($call E.str_free (g.text)) ()
}.ret
$decl print_files $func ($decl fs IR.ofiles.node, $decl sn seen_proto) $match fs (
  $case {$prop tag "cons"}
    $do ($call print_one (fs.head, sn)) ($call print_files ($call IR.ofiles.val (fs.tail), sn)),
  $case fs ()
)
$decl print_text $func ($decl e proto_emitted) {
  $decl sn  $call seen_new ()
  $decl ps  $call print_files ($call IR.ofiles.val (e.files), sn)
  $decl ret $call seen_free (sn, 0, true)
}.ret

$decl artifact $func ($decl p "", $decl d Pa.diags.node)
  { $decl path p  $decl diagnostics d }

// A program with nothing in it: what a step that could not do its job returns,
// so that the *next* step still has a `program` to be handed and the
// diagnostics carry the reason (§4.15: expected failures are values).
$decl empty_program $call IR.program (T.tys.nil, IR.fns.nil, IR.groups.nil, 0, IR.effects.nil, 0)

// ------------------------------------------------------------------- parse

$decl parse $func ($decl src "", $decl path "", $decl roots I.strs.node) {
  $decl p $call Pa.parse (src)
  // The parser is handed a string and does not know where it came from; the
  // reader stamps the file in (parser.mpl says so above `diag`).
  $decl ret $call parsed ($call Pa.nodes.val (p.exprs), path, $call P.dirname (path),
                 $call I.stamp_file (p.errs, path, Pa.diags.nil), roots)
}.ret

// ------------------------------------------------------------------- check
//
// §9.1's `check` is inference *and* lowering: what it returns is the typed
// tree, and neither half of that is a `program` on its own. Each half stops if
// the one before it failed — a tree lowered from a file inference rejected is
// not a program, and handing one to a pass would be handing it nonsense.

// The first half on its own. §9.1 does not name it, because a build wants the
// program and not the type — but a file's type *is* the answer to "does this
// check?" (§3.3 makes a file a block), and a tool that only reports diagnostics
// has no use for the tree. `check` is this followed by lowering.
// `ualloc` is inference's record of the `$alloc` sites drawing from an allocator other
// than the root's (§7.6), which lowering follows.
// `srcs` is every module inference loaded, as parsed, so lowering need not parse it again.
$decl typed $func ($decl t T.proto_ty, $decl d Pa.diags.node, $decl ua I.strs.node,
                   $decl ms Pa.srcs.node)
  { $decl ty t  $decl diagnostics d  $decl ualloc ua  $decl srcs $alloc ms }

$decl infer_ok $func ($decl items Pa.nodes.node, $decl base "", $decl path "",
                      $decl roots I.strs.node, $decl dir "") {
  $decl r   $call I.infer_file_c (items, I.root_env, base, path, roots, dir)
  $decl ret $call typed (r.ty, $call Pa.diags.val (r.errs), $call I.strs.val (r.ualloc),
                $call Pa.srcs.val (r.srcs))
}.ret

// The language server's half of `infer` (lsp/README.md): the diagnostics, and every name
// read or bound on line `line` of the file (every line for 0) with its type and where it is
// defined, as `I.infer_file_index` records them. Inference only, as `infer` is.
$decl indexed $func ($decl d Pa.diags.node, $decl us I.strs.node)
  { $decl diagnostics d  $decl uses us }
$decl infer_index $func ($decl p proto_parsed, $decl line 0)
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics))) {
    $decl r    $call I.infer_file_index ($call Pa.nodes.val (p.ast), I.root_env, p.base, p.path,
                   $call I.strs.val (p.roots), line, p.cache)
    $decl ret2 $call indexed ($call Pa.diags.val (r.errs), $call I.strs.val (r.uses))
  }.ret2 ($call indexed ($call Pa.diags.val (p.diagnostics), I.strs.nil))

// Completion's (lsp/README.md): with the name `sent` written where the cursor is, what could
// stand there, starting with `pre` — or nothing, for a file that does not parse.
$decl infer_complete $func ($decl p proto_parsed, $decl sent "", $decl pre "")
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics)))
      ($call I.infer_file_complete ($call Pa.nodes.val (p.ast), I.root_env, p.base, p.path,
          $call I.strs.val (p.roots), sent, pre, p.cache))
      I.strs.nil

// Every name read or bound in the file, with its definition and no type, and the
// diagnostics: find-references' and rename's (an `indexed`, as `infer_index` answers).
$decl infer_uses $func ($decl p proto_parsed)
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics))) {
    $decl r    $call I.infer_file_uses ($call Pa.nodes.val (p.ast), I.root_env, p.base, p.path,
                   $call I.strs.val (p.roots), p.cache)
    $decl ret2 $call indexed ($call Pa.diags.val (r.errs), $call I.strs.val (r.uses))
  }.ret2 ($call indexed ($call Pa.diags.val (p.diagnostics), I.strs.nil))

$decl infer $func ($decl p proto_parsed)
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics)))
      ($call infer_ok ($call Pa.nodes.val (p.ast), p.base, p.path, $call I.strs.val (p.roots),
          p.cache))
      ($call typed (T.t_bot, $call Pa.diags.val (p.diagnostics)))


$decl lower_ok $func ($decl items Pa.nodes.node, $decl fty T.proto_ty, $decl base "",
    $decl path "", $decl ua I.strs.node, $decl roots I.strs.node, $decl ms Pa.srcs.node) {
  // Lowering's own storage is the scratch arena's (`lower.mpl`'s `allocator`), and none of it
  // outlives the program it makes: released here, once the diagnostics are read out.
  $decl sm    $call P.scratch.mark ()
  $decl tm    $call L.tab_mark ()
  $decl st    $call L.lstate ()
  $decl ims   $set st.imods ($call T.fields.val (I.mod_types))
  $decl uas   $set st.ualloc ua
  $decl srs   $set st.srcs ms
  $decl rts   $set st.roots roots
  // The entry file's name, so lowering identifies the entry file's function-valued
  // props exactly as inference does (`opaque_at`) — inference has the path, and a
  // parameter's type is inference's.
  $decl named $set st.entry ($call Pa.mod_name (path, base, roots))
  $decl ep    $set st.epath path
  // §2's root block, straight from inference: a `binding` is `{name, ty}`,
  // which is a `T.field`, so one converter reads both (§5.1).
  $decl prims $call L.prims_from (I.root_list, L.benv.nil)
  $decl prog  $call L.lower_file (st, items, fty, prims, base)
  $decl ret   $call checked (prog, $call Pa.diags.val (st.errs))
  $decl lf    $do ($call L.lf_free (st)) ($call L.tab_release (tm))
  $decl sr    $call P.scratch.release (sm)
}.ret

// The modules' syntax inference parsed is read by lowering last, and nothing it hands on holds
// any, so it is given back here (RECLAIM.md step 2); the entry file's is its caller's.
$decl check_ok $func ($decl items Pa.nodes.node, $decl base "", $decl path "",
                      $decl roots I.strs.node, $decl dir "") {
  $decl r   $call infer_ok (items, base, path, roots, dir)
  $decl ms  $call Pa.srcs.val (r.srcs)
  $decl ret $if ($call Pa.diags.is_nil ($call Pa.diags.val (r.diagnostics)))
      ($call lower_ok (items, r.ty, base, path, $call I.strs.val (r.ualloc), roots, ms))
      ($call checked (empty_program, $call Pa.diags.val (r.diagnostics)))
  $decl fr  $call Pa.free_srcs (ms)
}.ret

$decl check $func ($decl p proto_parsed)
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics)))
      ($call check_ok ($call Pa.nodes.val (p.ast), p.base, p.path, $call I.strs.val (p.roots),
          p.cache))
      ($call checked (empty_program, $call Pa.diags.val (p.diagnostics)))

// `check` reading a load from its record where `recs` holds one (INCREMENTAL.md 3c,
// `L.lc_replay`) and writing a record of every other load (`lstate.lcheck`): what `mplc build`
// lowers through. `recs` are whole loads, each its own record and those of the modules it made
// (`sub`), the records of one load sharing an `ord` no other load's has. The lowering state is
// kept for the records it wrote, which want emit's facts before they are stored (`emit_rec`).
$decl lcrec  L.lcrec
$decl lcrecs L.lcrec_list
$decl proto_lcrec L.proto_lcrec
$decl lowered_r $func ($decl c proto_checked, $decl s L.proto_lst) { $decl checked c  $decl st s }
$decl proto_lowered $call lowered_r (proto_checked, $call L.lstate ())
$decl lower_rec $func ($decl items Pa.nodes.node, $decl fty T.proto_ty, $decl base "",
    $decl path "", $decl ua I.strs.node, $decl roots I.strs.node, $decl ms Pa.srcs.node,
    $decl recs L.lcrec_list.node) {
  $decl st    $call L.lstate ()
  $decl uas   $set st.ualloc ua
  $decl srs   $set st.srcs ms
  $decl rts   $set st.roots roots
  $decl named $set st.entry ($call Pa.mod_name (path, base, roots))
  $decl ep    $set st.epath path
  $decl on    $set st.lcheck true
  $decl rp    $do ($set L.lc_rep true) ($do ($set L.lc_rrecs recs) ($set L.lc_x ($call L.lcx ())))
  $decl prims $call L.prims_from (I.root_list, L.benv.nil)
  $decl prog  $call L.lower_file (st, items, fty, prims, base)
  $decl off   $do ($set L.lc_rep false) ($set L.lc_rrecs L.lcrec_list.nil)
  // A reference a record names that no record holds: the records are not closed, and the
  // program lowered from them is not one.
  $decl ms2   $call I.strs.val (($call L.lcx_val (L.lc_x)).miss)
  $decl es    $match ms2 (
      $case {$prop tag "cons"}
        $call Pa.diags.cons ($call Pa.diag ($call concat ("lowering record: nothing holds ",
            ms2.head), 0, 0, path), $call Pa.diags.val (st.errs)),
      $case ms2 ($call Pa.diags.val (st.errs)))
  $decl ret   $call lowered_r ($call checked (prog, es), st)
}.ret
$decl check_rec $func ($decl p proto_parsed, $decl recs L.lcrec_list.node)
  $if ($call Pa.diags.is_nil ($call Pa.diags.val (p.diagnostics))) {
    $decl items $call Pa.nodes.val (p.ast)
    $decl r     $call infer_ok (items, p.base, p.path, $call I.strs.val (p.roots), p.cache)
    $decl ret2  $if ($call Pa.diags.is_nil ($call Pa.diags.val (r.diagnostics)))
        ($call lower_rec (items, r.ty, p.base, p.path, $call I.strs.val (r.ualloc),
            $call I.strs.val (p.roots), $call Pa.srcs.val (r.srcs), recs))
        ($call lowered_r ($call checked (empty_program, $call Pa.diags.val (r.diagnostics)),
            $call L.lstate ()))
  }.ret2
  ($call lowered_r ($call checked (empty_program, $call Pa.diags.val (p.diagnostics)),
       $call L.lstate ()))

// `mplc -g`: whether lowering notes source lines for emit's `#line` (`L.lines_on`). The drivers
// set it before `check`; it is the process's, as the records' switches are.
$decl set_lines $func ($decl b P.boolean) $do ($set L.lines_on b) ()
$decl lines_on  $func () $call P.bval (L.lines_on)

// ------------------------------------------------------------------ verify
//
// §9.2: a pass is ordinary code, so it can be wrong, and this is how a
// pipeline finds out. Re-exported rather than wrapped — it already has the
// shape §9.1 gives it, `program -> diagnostics`.

$decl verify V.verify

// ------------------------------------------------------------------- emit

$decl emit $func ($decl pr IR.proto_program) {
  $decl st  $call E.estate ()
  $decl c   $call E.emit_program (st, pr)
  $decl ret $call emitted (c, $call E.emit_errs (st), $call E.emit_notes (st))
}.ret

// `emit` for a driver that prints the C as it goes (`mplc`'s stdout, `print_text`): each output
// is its body alone, given its declarations when it is printed (`E.finish_one`).
$decl emit_lazy $func ($decl pr IR.proto_program) {
  $decl lz  $call E.lazy_on (true)
  $decl ret $call emit (pr)
  $decl lf  $call E.lazy_on (false)
}.ret

// `emit` handed the outputs of modules whose closure is unchanged since they were emitted
// (`E.ehit`, INCREMENTAL.md step 3c), which it does not emit again. `dirty` names the modules
// whose emission raised a diagnostic or a note: their outputs are not to be kept, since a
// later hit would lose what they said.
$decl ehit  E.ehit
$decl ehits E.ehits
$decl emitted_h $func ($decl fs IR.ofiles.node, $decl d Pa.diags.node, $decl n Pa.diags.node,
                       $decl dy E.strs.node)
  { $decl files fs  $decl diagnostics d  $decl notes n  $decl dirty dy }
$decl proto_emitted_h $call emitted_h (IR.ofiles.nil, Pa.diags.nil, Pa.diags.nil, E.strs.nil)
$decl emit_with $func ($decl pr IR.proto_program, $decl hs E.ehits.node) {
  $decl st  $call E.estate ()
  $decl h   $set st.hits hs
  $decl c   $call E.emit_program (st, pr)
  $decl ret $call emitted_h (c, $call E.emit_errs (st), $call E.emit_notes (st),
                $call E.strs.val (st.dirty))
}.ret

// What emit found of a load's functions (`L.lc_facts`): each one of its file's outputs that
// reports a pending call and can be named from outside it (`Y`, by key), and the callee types
// of their indirect tail calls (`G`).
$decl fact_sigs $func ($decl st L.proto_lst, $decl a L.proto_lcacc, $decl sg IR.ints.node)
    $match sg (
  $case {$prop tag "cons"}
    $call fact_sigs (st, $call L.lc_line ($call L.lc_ty (a, $call L.ty_at (st, sg.head)),
        $call L.tj ("G", $call int_to_str (a.n))), $call IR.ints.val (sg.tail)),
  $case sg a
)
$decl fact_walk $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                       $decl fs IR.fns.node, $decl i 0, $decl fl "", $decl a L.proto_lcacc,
                       $decl sg IR.ints.node) $match fs (
  $case {$prop tag "cons"} {
    $decl f    fs.head
    $decl mine $call eq_str ($call P.sval (f.mod), fl)
    $decl a2   $if ($and $and mine f.pub $call E.mem_int ($call IR.ints.val (est.reps), i))
                   ($call L.lc_line (a, $call L.tj ("Y", $call L.lc_key (st, top, true, i)))) a
    $decl sg2  $if mine ($call E.tail_sigs (est, $call IR.eval (f.body), sg)) sg
    $decl ret  $call fact_walk (st, est, top, $call IR.fns.val (fs.tail), $call add (i, 1), fl, a2,
                   sg2)
  }.ret,
  $case fs ($call fact_sigs (st, a, sg))
)
$decl facts_of $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                      $decl fl "") {
  $decl a   $call fact_walk (st, est, top, top, 0, fl, L.proto_lcacc, IR.ints.nil)
  $decl cs  $call Y.cst ()
  $decl w   $call L.lc_put_tys (cs, $call T.tys.reverse ($call T.tys.val (a.tys), T.tys.nil))
  $decl ret $call concat ($call P.join_strs ($call I.strs.reverse ($call I.strs.val (a.lines),
                I.strs.nil)), $call concat ("T\t", $call concat ($call int_to_str (a.n),
                $call concat (";", $call Y.out_of ($call Y.strs.val (cs.out))))))
}.ret
// Each load's record of `xs` with its facts, but a load's that was read from its record and
// holds no text; oldest first, as `xs` is.
$decl with_facts $func ($decl st L.proto_lst, $decl est E.proto_est, $decl top IR.fns.node,
                        $decl xs L.lcrec_list.node, $decl acc L.lcrec_list.node) $match xs (
  $case {$prop tag "cons"} {
    $decl r   xs.head
    $decl r2  $if ($or r.sub $call eq_str (r.text, "")) r
                  ($call L.lcrec (r.key, r.text, r.delta, r.ord, $call IR.ints.val (r.blens),
                      $call IR.ints.val (r.alens), r.mid, r.sub, r.reqs,
                      $call facts_of (st, est, top, ($call L.lc_mem (st, r.mid)).file)))
    $decl ret $call with_facts (st, est, top, $call L.lcrec_list.val (xs.tail),
                  $call L.lcrec_list.cons (r2, acc))
  }.ret,
  $case xs ($call L.lcrec_list.reverse (acc, L.lcrec_list.nil))
)
// `emit_with` over a program `lower_rec` made, and the records it wrote with their facts,
// oldest first.
$decl emitted_rec $func ($decl e proto_emitted_h, $decl rs L.lcrec_list.node)
  { $decl emitted e  $decl recs rs }
$decl emit_rec $func ($decl lw proto_lowered, $decl hs E.ehits.node) {
  $decl pr  lw.checked.program
  $decl st  $call E.estate ()
  $decl h   $set st.hits hs
  $decl c   $call E.emit_program (st, pr)
  $decl e   $call emitted_h (c, $call E.emit_errs (st), $call E.emit_notes (st),
                $call E.strs.val (st.dirty))
  $decl rs  $call with_facts (lw.st, st, $call IR.fns.val (pr.funcs),
                $call L.lcrec_list.reverse ($call L.lcrec_list.val (lw.st.lcrecs),
                    L.lcrec_list.nil), L.lcrec_list.nil)
  $decl ret $call emitted_rec (e, rs)
}.ret

// -------------------------------------------------------------------- link
//
// §9.1's last step. The outputs are written as one translation unit, `<path>.c` —
// the concatenated form `sole_text` keeps valid — and the platform's C compiler is
// run on it through BOOTSTRAP §2's `run`, which takes an argv and no shell, so no
// path needs quoting. `extra` is passed to it after the source: C files the program's
// `$extern`s are defined in, `-l` libraries, flags. The C file is left beside the
// executable, which is what a failing `cc` would want looked at. Separate compilation
// per module is what `test-split` does; one unit is the simplest artifact that is the
// whole program.
$decl link_err $func ($decl msg "")
  $call artifact ("", $call Pa.diags.cons ($call Pa.diag ($call concat ("link: ", msg), 0, 0, ""),
      Pa.diags.nil))

// One element of an argv, set through §8's `at`.
$decl put_arg $func ($decl av $call array (0, ""), $decl k 0, $decl v "") {
  $decl c   $call at (av, k)
  $decl w   $set c v
  $decl ret ()
}.ret

// `extra`'s elements into `av` from position `base` on.
$decl copy_args $func ($decl av $call array (0, ""), $decl extra $call array (0, ""),
                       $decl base 0, $decl i 0)
  $if ($call lt (i, $call alen (extra)))
      ($do ($call put_arg (av, $call add (base, i), $call P.sval ($call at (extra, i))))
           ($call copy_args (av, extra, base, $call add (i, 1))))
      ()

// `cc -O2 -o <path> <path>.c`, then `extra` — the build's own C files, `-l`
// libraries and flags, after the source so a library resolves what it uses.
$decl cc_argv $func ($decl path "", $decl src "", $decl extra $call array (0, "")) {
  $decl av  $call array ($call add (5, $call alen (extra)), "cc")
  $decl a1  $call at (av, 1)
  $decl w1  $set a1 "-O2"
  $decl a2  $call at (av, 2)
  $decl w2  $set a2 "-o"
  $decl a3  $call at (av, 3)
  $decl w3  $set a3 path
  $decl a4  $call at (av, 4)
  $decl w4  $set a4 src
  $decl w5  $call copy_args (av, extra, 5, 0)
  $decl ret av
}.ret

$decl link $func ($decl e proto_emitted, $decl path "", $decl extra $call array (0, "")) {
  $decl src $call concat (path, ".c")
  $decl w   $call write_file (src, $call sole_text (e))
  $decl ret $match w (
      $case {$prop tag "err"} ($call link_err ($call concat ("cannot write ", src))),
      $case w {
        $decl r    $call run ($call cc_argv (path, src, extra))
        $decl ret2 $match r (
            $case {$prop tag "some"}
              $if ($call eq_int (r.v, 0)) ($call artifact (path, Pa.diags.nil))
                  ($call link_err ($call concat ("cc exited with status ",
                       $call concat ($call int_to_str (r.v), $call concat (" on ", src))))),
            $case r ($call link_err ("cannot run cc"))
          )
      }.ret2
    )
}.ret

// --------------------------------------------------------- the whole of it
//
// §9.1's project-level form is "a convenience over these, not a separate
// mechanism". This is that convenience, and it is exactly the three calls.

$decl compile $func ($decl src "", $decl path "") {
  $decl ckd $call check ($call parse (src, path))
  $decl ret $if ($call Pa.diags.is_nil ($call Pa.diags.val (ckd.diagnostics)))
      ($call emit (ckd.program))
      ($call emitted (IR.ofiles.nil, $call Pa.diags.val (ckd.diagnostics)))
}.ret

// ------------------------------------------------------------ host and target
//
// A target is a prop-only block, so its name is part of its type (§4.3) and a
// build program selects on it with `$match` rather than with a string compare.
// C is the only one this build emits, so `targets` is `host`.

$decl target_c { $prop name "c"  $prop dialect "c99" }

$decl host    target_c
$decl targets target_c

// ------------------------------------------------------------- the tree itself
//
// §9.1: "`compiler.program` is an example value of it — types are still never
// written, only exemplified (§5.7)." These are what a pass writes its parameter
// defaults against.

$decl program IR.proto_program
$decl fn      IR.proto_fn
$decl node    IR.proto_expr

// The constructors, so a pass can build nodes as well as read them —
// `ir.fresh_id` in particular, since §9.3 makes a node's index distinct in a
// program and a pass that duplicates a subtree has to re-index the copy.
//
// §9.3 says the exposed tree should be "deliberately smaller than whatever the
// compiler uses internally". It is not yet: this is the compiler's own module,
// and narrowing it is the work §9.3 describes rather than something already
// done.
$decl ir    IR
$decl types T
