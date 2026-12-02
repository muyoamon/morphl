// Stage 1's parser, written in morphl — BOOTSTRAP.md stage 1, step 2.
//
// Table-driven off the fixed-arity table of SPEC.md §2.2, which now lives here
// rather than in the lexer: the lexer emits `keyword` tokens carrying their
// text, and this file decides what a keyword means. One table, one owner.
//
// **AST nodes are prop-tagged blocks.** §4.10 makes a prop's value part of its
// block's type identity, so `{$prop tag "form" …}` and `{$prop tag "name" …}`
// are different types and `$match` dispatches on them structurally. Unlike the
// token record, where every case has the same fields, node payloads genuinely
// differ — a `form` has a keyword and operands, a `proj_index` has a target and
// an index — and exhaustiveness over them is worth real money in a compiler.
// The node type is the union of those shapes, tied by §5.5's knot.

$decl L $import "lexer"
$decl P $import "prelude"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl read_file  $primitives.read_file
$decl box_ptr    $primitives.box_ptr
$decl raw_free   $primitives.raw_free
$decl str_ptr    $primitives.str_ptr
$decl array_ptr  $primitives.array_ptr
$decl concat_all $primitives.concat_all

$decl not  P.not
$decl and  P.and
$decl ival P.ival

// ---------------------------------------------------------------- diagnostics
//
// §6 of BOOTSTRAP.md: every type in a morphl diagnostic is one the compiler
// inferred, so a diagnostic must point at an expression. Spans live on nodes
// and tokens from the start for that reason.

// `file` last, so the record stays a prefix extension of what it was (§5.1)
// and every existing reader keeps working. The parser leaves it empty — it is
// handed a source string and does not know where it came from; whoever did the
// reading fills it in.
//
// `code` after it, for the same reason: `""` is an error, which nothing silences; a
// warning has a name (`"no-main"`), which a build or `mplc -W` sets to `off`, `warn` or
// `error` (BUILD.md's B6, `compiler.levelled`).
$decl diag $func ($decl m "", $decl l 0, $decl c 0, $decl f "", $decl k "")
  { $decl msg m  $decl line l  $decl col c  $decl file f  $decl code k }

$decl proto_diag $call diag ("", 0, 0, "")
$decl diags      $specialize P.list proto_diag

// ------------------------------------------------------------------ AST nodes
//
// Leaf shapes first: the union below needs one of them evaluated.
//
// Every node starts with `line` and `col`. §5.1 matches blocks by ordered
// prefix, so that shared prefix is what makes `{line:Int, col:Int}` a supertype
// of every node type *and* of the token type — one span accessor, no per-kind
// dispatch, and the upcast is free (§7.4).

$decl n_int   $func ($decl v 0,     $decl l 0, $decl c 0) {
  $prop tag "int"   $decl line l  $decl col c  $decl value v
}
$decl n_float $func ($decl t "",    $decl l 0, $decl c 0) {
  $prop tag "float" $decl line l  $decl col c  $decl text t
}
$decl n_str   $func ($decl t "",    $decl l 0, $decl c 0) {
  $prop tag "str"   $decl line l  $decl col c  $decl text t
}
$decl n_bool  $func ($decl v P.boolean, $decl l 0, $decl c 0) {
  $prop tag "bool"  $decl line l  $decl col c  $decl value v
}
$decl n_name  $func ($decl t "",    $decl l 0, $decl c 0) {
  $prop tag "name"  $decl line l  $decl col c  $decl text t
}
$decl n_unit  $func ($decl l 0,
    $decl c 0)            { $prop tag "unit"  $decl line l  $decl col c }
$decl n_err   $func ($decl m "",    $decl l 0, $decl c 0) {
  $prop tag "error" $decl line l  $decl col c  $decl msg m
}

// The node type.
//
// Only the first member is evaluated (§4.8a); the rest are **type-only
// positions** (§5.7), which is what lets them name `n_group`, `n_form` and
// `nodes` — all declared *below* this point. That is §5.5's knot doing exactly
// the job it exists for: a recursive type, named before its parts exist, with
// no forward declaration and no hoisting.
// The aggregate shapes are written out rather than named through their
// constructors. §5.7 lets a type-only position reference a declaration that is
// *in progress* — which `proto_node` is, inside its own `$union` — but not one
// that has not started, and the constructors below have not. Naming them here
// would be the forward reference §4.11 forbids; it only appeared to work
// because a type-only position is never evaluated.
$decl proto_node $union (
  $call n_int   (0, 0, 0),
  $call n_float ("", 0, 0),
  $call n_str   ("", 0, 0),
  $call n_bool  (true, 0, 0),
  $call n_name  ("", 0, 0),
  $call n_unit  (0, 0),
  $call n_err   ("", 0, 0),
 {  // §5.5: every field that reaches a node again goes through storage. Boxing
   // the *list* is enough for a list of nodes — a cons cell holds its element
   // inline, so its size needs the node's, and putting the list behind a pointer
   // is what breaks that circle. The elements themselves stay values.
   $prop tag "group"      $decl line 0  $decl col 0
   $decl items $alloc ($specialize P.list proto_node).node
 },
  {
    $prop tag "block"      $decl line 0  $decl col 0
    $decl items $alloc ($specialize P.list proto_node).node
  },
  { $prop tag "proj_name"  $decl line 0  $decl col 0  $decl target $alloc proto_node  $decl field "" },
  { $prop tag "proj_index" $decl line 0  $decl col 0  $decl target $alloc proto_node  $decl index 0 },
  {
    $prop tag "form"       $decl line 0  $decl col 0  $decl keyword ""
    $decl operands $alloc ($specialize P.list proto_node).node
  }
)

$decl nodes $specialize P.list proto_node

// Aggregate shapes, now that there is a list of nodes to hold.
$decl n_group $func ($decl xs nodes.node, $decl l 0, $decl c 0)
  { $prop tag "group" $decl line l  $decl col c  $decl items $alloc xs }

$decl n_block $func ($decl xs nodes.node, $decl l 0, $decl c 0)
  { $prop tag "block" $decl line l  $decl col c  $decl items $alloc xs }

$decl n_projn $func ($decl tgt proto_node, $decl f "", $decl l 0, $decl c 0)
  { $prop tag "proj_name" $decl line l  $decl col c  $decl target $alloc tgt  $decl field f }

$decl n_proji $func ($decl tgt proto_node, $decl i 0, $decl l 0, $decl c 0)
  { $prop tag "proj_index" $decl line l  $decl col c  $decl target $alloc tgt  $decl index i }

$decl n_form $func ($decl kw "", $decl ops nodes.node, $decl l 0, $decl c 0)
  { $prop tag "form" $decl line l  $decl col c  $decl keyword kw  $decl operands $alloc ops }

// A tree is what `free_items` can give back: every box reached once (RECLAIM.md step 2). So
// syntax that places one node in several spots — `$derive`'s arms over a union's members —
// places a copy (`copy_node`) at each. A node's strings are slices of the source, not its.
$fwd copy_node
$decl copy_list $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call copy_list (xs.tail, $call nodes.cons ($call copy_node (xs.head), acc)),
  $case xs ($call nodes.rev_free (acc, nodes.nil))
)
$decl copy_node $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $call n_form (n.keyword, $call copy_list ($call nodes.val (n.operands), nodes.nil),
        n.line, n.col),
  $case {$prop tag "group"}
    $call n_group ($call copy_list ($call nodes.val (n.items), nodes.nil), n.line, n.col),
  $case {$prop tag "block"}
    $call n_block ($call copy_list ($call nodes.val (n.items), nodes.nil), n.line, n.col),
  $case {$prop tag "proj_name"}  $call n_projn ($call copy_node (n.target), n.field, n.line, n.col),
  $case {$prop tag "proj_index"} $call n_proji ($call copy_node (n.target), n.index, n.line, n.col),
  $case n n
)
$fwd free_node
$fwd free_items
$decl free_cell $func ($decl h proto_node, $decl rest nodes.node, $decl a 0)
  $do ($call free_node (h)) ($do ($call raw_free (a)) ($call free_items (rest)))
$decl free_items $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call free_cell (xs.head, $call nodes.val (xs.tail), $call box_ptr (xs.tail)),
  $case xs ()
)
$decl free_boxed $func ($decl xs nodes.node, $decl a 0)
  $do ($call raw_free (a)) ($call free_items (xs))
$decl free_node $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $call free_boxed ($call nodes.val (n.operands), $call box_ptr (n.operands)),
  $case {$prop tag "group"} $call free_boxed ($call nodes.val (n.items), $call box_ptr (n.items)),
  $case {$prop tag "block"} $call free_boxed ($call nodes.val (n.items), $call box_ptr (n.items)),
  $case {$prop tag "proj_name"}
    $do ($call free_node (n.target)) ($call raw_free ($call box_ptr (n.target))),
  $case {$prop tag "proj_index"}
    $do ($call free_node (n.target)) ($call raw_free ($call box_ptr (n.target))),
  $case n ()
)

// ------------------------------------------------------- the §2.2 arity table
//
// Operand kinds beyond "expr" exist because §2.2 names some operands "name" or
// "string literal": enforcing that here turns what would otherwise be a
// confusing downstream type error into a precise syntax error.

$decl kw_entry $func ($decl n "", $decl a 0, $decl k1 "", $decl k2 "", $decl k3 "")
  { $decl name n  $decl arity a  $decl o1 k1  $decl o2 k2  $decl o3 k3 }

$decl proto_kw $call kw_entry ("", 0, "", "", "")
$decl kws      $specialize P.list proto_kw
$decl no_kw    $call kw_entry ("", -1, "", "", "")

// `kws.node` rather than `kws.nil`: `$new` takes the type of its operand
// (§4.2), so initialising from `nil` would give storage that only a `nil`
// fits into. §4.8a is exactly the way to name the union without branching.
$decl kw_table $mut $alloc kws.node

$decl add_kw $func ($decl n "", $decl a 0, $decl k1 "", $decl k2 "", $decl k3 "")
  $set kw_table ($call kws.cons ($call kw_entry (n, a, k1, k2, k3), kw_table))

// Bare expressions in a block run for effect and are discarded (§3.3), so the
// table reads as a table instead of a chain of nested `cons`.
$call add_kw ("decl",       2, "name",  "expr", "")
$call add_kw ("prop",       2, "name",  "expr", "")
$call add_kw ("fwd",        1, "name",  "",     "")
$call add_kw ("new",        1, "expr",  "",     "")
$call add_kw ("alloc",      1, "expr",  "",     "")
$call add_kw ("mut",        1, "expr",  "",     "")
$call add_kw ("const",      1, "expr",  "",     "")
$call add_kw ("set",        2, "expr",  "expr", "")
$call add_kw ("func",       2, "expr",  "expr", "")
$call add_kw ("call",       2, "expr",  "expr", "")
$call add_kw ("match",      2, "expr",  "expr", "")
$call add_kw ("case",       2, "expr",  "expr", "")
$call add_kw ("if",         3, "expr",  "expr", "expr")
$call add_kw ("do",         2, "expr",  "expr", "")
$call add_kw ("overload",   1, "expr",  "",     "")
$call add_kw ("union",      1, "expr",  "",     "")
$call add_kw ("template",   2, "names", "expr", "")
$call add_kw ("specialize", 2, "expr",  "expr", "")
$call add_kw ("impl",       3, "expr",  "expr", "expr")
$call add_kw ("traitsof",   1, "expr",  "",     "")
$call add_kw ("import",     1, "str",   "",     "")
$call add_kw ("try",        2, "expr",  "expr", "")
$call add_kw ("extern",     2, "str",   "expr", "")
$call add_kw ("defer",      1, "expr",  "",     "")
$call add_kw ("free",       1, "expr",  "",     "")
$call add_kw ("override",   2, "expr",  "expr", "")
$call add_kw ("primitives", 0, "",      "",     "")
$call add_kw ("array",      1, "expr",  "",     "")
$call add_kw ("derive",     1, "names", "",     "")
$call add_kw ("and",        2, "expr",  "expr", "")
$call add_kw ("or",         2, "expr",  "expr", "")

$decl find_kw $func ($decl xs kws.node, $decl n "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str (xs.head.name, n)) xs.head ($call find_kw (xs.tail, n)),
  $case xs no_kw
)

$decl lookup_kw $func ($decl n "") $call find_kw (kw_table, n)

// -------------------------------------------------------------- parser state

$decl parser $func ($decl ts L.toks.node) {
  $decl rest $mut $alloc ts
  $decl errs $mut $alloc diags.node
}

$decl proto_parser $call parser (L.toks.nil)
$decl eof_token    $call L.token ("eof", "", 0, 0, 0)

// The list is read out of storage first so that it can be `$match`ed: only
// `$match` narrows (§4.7), and a bare `$if` would leave the union un-narrowed
// with nothing to project. Binding it also gives the catch-all a name.
$decl peek $func ($decl ps proto_parser) {
  $decl rest $call L.toks.val (ps.rest)
  $decl ret $match rest (
      $case {$prop tag "cons"} rest.head,
      $case rest eof_token
    )
}.ret

$decl at_kind $func ($decl ps proto_parser, $decl k "")
  $call eq_str (($call peek (ps)).kind, k)

// Never advances past `eof`, so `peek` is always answerable.
$decl bump $func ($decl ps proto_parser) {
  $decl t    $call peek (ps)
  $decl rest $call L.toks.val (ps.rest)
  $decl moved $match rest (
      $case {$prop tag "cons"} $if ($call eq_str (t.kind, "eof")) () ($set ps.rest rest.tail),
      $case rest ()
    )
  $decl ret t
}.ret

$decl note_at $func ($decl ps proto_parser, $decl m "", $decl l 0, $decl c 0)
  $set ps.errs ($call diags.cons ($call diag (m, l, c, ""), ps.errs))

// Accepts any node *or* token, because both begin with `line`/`col` and §5.1
// makes `{line:Int, col:Int}` a prefix supertype of each.
$decl note_at_span $func ($decl ps proto_parser, $decl m "", $decl x P.proto_span)
  $call note_at (ps, m, x.line, x.col)

$decl note $func ($decl ps proto_parser, $decl m "") {
  $decl t   $call peek (ps)
  $decl ret $call note_at (ps, m, t.line, t.col)
}.ret

$decl fail_at $func ($decl ps proto_parser, $decl m "", $decl l 0, $decl c 0) {
  $decl noted $call note_at (ps, m, l, c)
  $decl ret   $call n_err (m, l, c)
}.ret

$decl describe $func ($decl k "")
  $if ($call eq_str (k, "int"))     "integer literal"
  ($if ($call eq_str (k, "float"))   "float literal"
  ($if ($call eq_str (k, "str"))     "string literal"
  ($if ($call eq_str (k, "name"))    "identifier"
  ($if ($call eq_str (k, "keyword")) "keyword"
  ($if ($call eq_str (k, "lparen"))  "("
  ($if ($call eq_str (k, "rparen"))  ")"
  ($if ($call eq_str (k, "lbrace"))  "{"
  ($if ($call eq_str (k, "rbrace"))  "}"
  ($if ($call eq_str (k, "comma"))   ","
  ($if ($call eq_str (k, "eof"))     "end of file" k))))))))))

// ------------------------------------------------------------------- parsing
//
// `parse_expr` and everything it reaches are mutually recursive, so the knot is
// tied with `$fwd` (§4.11): there is no hoisting, and a `$func` body may name a
// `$fwd` slot before its completing `$decl`.

$fwd parse_expr

// `( e, e, … )` — §2.3. Comma separated, unlike a block.
$decl group_items $func ($decl ps proto_parser, $decl acc nodes.node, $decl open L.proto_token) {
  $decl e    $call parse_expr (ps)
  $decl acc2 $call nodes.cons (e, acc)
  $decl ret $if ($call at_kind (ps, "comma"))
      ($do ($call bump (ps))
           ($if ($call at_kind (ps, "rparen"))
                ($do ($call note (ps, "trailing ',' in group"))
                     ($do ($call bump (ps)) acc2))
                ($call group_items (ps, acc2, open))))
      ($if ($call at_kind (ps, "rparen"))
           ($do ($call bump (ps)) acc2)
      ($if ($call at_kind (ps, "eof"))
           ($do ($call note_at (ps, "unclosed '(' — group is missing its ')'", open.line, open.col)) acc2)
           // Consuming here is what guarantees progress, so one bad token
           // cannot hang the parse.
           ($do ($call note (ps, $call concat ("expected ',' or ')' in group, found ",
                                               $call describe (($call peek (ps)).kind))))
                ($do ($call bump (ps)) ($call group_items (ps, acc2, open))))))
}.ret

$decl parse_group $func ($decl ps proto_parser) {
  $decl open $call bump (ps)
  $decl ret $if ($call at_kind (ps, "rparen"))
      // §2.3: `()` is unit, the top type. `{}` is the empty block, a different type.
      ($do ($call bump (ps)) ($call n_unit (open.line, open.col))) {
        // The items newest first, turned round with their cells given back (`rev_free`).
        $decl rev   $call group_items (ps, nodes.nil, open)
        $decl items $call nodes.rev_free (rev, nodes.nil)
        $decl n     $call nodes.length (items, 0)
        // §2.3: "A one-element group is the element." There is no one-tuple,
        // so a folded group never reaches the tree, nor does its one cell.
        $decl ret2 $if ($call eq_int (n, 1)) ($call nodes.nth (items, 0))
               ($if ($call eq_int (n, 0)) ($call n_unit (open.line, open.col))
                    ($call n_group (items, open.line, open.col)))
        $decl fr   $if ($call eq_int (n, 1)) ($call nodes.free (items)) ()
      }.ret2
}.ret

// `{ e e … }` — §2.3, no separator required. The recursive call is in tail
// position, which matters: a block can hold a whole file.
$decl block_items $func ($decl ps proto_parser, $decl acc nodes.node, $decl open L.proto_token)
  $if ($call at_kind (ps, "rbrace")) ($do ($call bump (ps)) acc)
  ($if ($call at_kind (ps, "eof"))
       ($do ($call note_at (ps, "unclosed '{' — block is missing its '}'", open.line, open.col)) acc)
       ($call block_items (ps, $call nodes.cons ($call parse_expr (ps), acc), open)))

$decl parse_block $func ($decl ps proto_parser) {
  $decl open $call bump (ps)
  $decl rev $call block_items (ps, nodes.nil, open)
  $decl ret $call n_block ($call nodes.rev_free (rev, nodes.nil), open.line, open.col)
}.ret

$decl parse_name_operand $func ($decl ps proto_parser, $decl kwt L.proto_token, $decl idx 0)
  $if ($call at_kind (ps, "name")) {
    $decl t   $call bump (ps)
    $decl ret $call n_name (t.text, t.line, t.col)
  }.ret {
    $decl t $call peek (ps)
    $decl ret $call fail_at (ps,
        $call concat ("$", $call concat (kwt.text,
        $call concat (" operand ", $call concat ($call int_to_str (idx),
        $call concat (" must be a name, found ", $call describe (t.kind)))))),
        t.line, t.col)
  }.ret

$decl parse_str_operand $func ($decl ps proto_parser, $decl kwt L.proto_token, $decl idx 0)
  $if ($call at_kind (ps, "str")) {
    $decl t   $call bump (ps)
    $decl ret $call n_str (t.text, t.line, t.col)
  }.ret {
    $decl t $call peek (ps)
    $decl ret $call fail_at (ps,
        $call concat ("$", $call concat (kwt.text,
        $call concat (" operand ", $call concat ($call int_to_str (idx),
        $call concat (" must be a string literal, found ", $call describe (t.kind)))))),
        t.line, t.col)
  }.ret

// Every element of a `$template`'s generic group must be a plain name (§4.9).
// This is where prop tags pay for themselves: the check is a `$match` on the
// node's tag, not a field probe.
// The catch-all arm has to *name* something of the scrutinee's type (§4.7's
// idiom is `$match x ($case x …)`), so an expression scrutinee gets bound
// first. Note that `$decl h xs.head` is safe only because `xs.head` is a value:
// binding a reference would keep it a reference (§5.4) and the pattern would
// then be testing the wrong shape.
// §4.9: a generic is a bare name, unbounded, or `$decl name bound` — written as a `$func`
// parameter is, the bound standing where a default stands (TRAITS.md, design point 6).
$decl is_name_n $func ($decl h proto_node) $match h ($case {$prop tag "name"} true, $case h false)
$decl is_generic $func ($decl h proto_node) $match h (
  $case {$prop tag "name"} true,
  $case {$prop tag "form"}
    $if ($call eq_str (h.keyword, "decl")) ($call is_name_n ($call nodes.nth (h.operands, 0))) false,
  $case h false
)

// A generic's name, and its bound — unit when it has none. Shared, so both passes read a
// `$template`'s generics the same way.
$decl gname_of $func ($decl h proto_node) $match h ($case {$prop tag "name"} h.text, $case h "")
$decl generic_name $func ($decl h proto_node) $match h (
  $case {$prop tag "name"} h.text,
  $case {$prop tag "form"} ($call gname_of ($call nodes.nth (h.operands, 0))),
  $case h ""
)
$decl generic_bound $func ($decl h proto_node) $match h (
  $case {$prop tag "form"} ($call nodes.nth (h.operands, 1)),
  $case h ($call n_unit (0, 0))
)
$decl generic_bounds_list $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call generic_bounds_list ($call nodes.val (xs.tail),
        $call nodes.cons ($call generic_bound (xs.head), acc)),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
// One bound per generic, in order, for a `$template`'s generics operand.
$decl generic_bounds $func ($decl n proto_node) $match n (
  $case {$prop tag "group"} ($call generic_bounds_list ($call nodes.val (n.items), nodes.nil)),
  $case n ($call nodes.cons ($call generic_bound (n), nodes.nil))
)

$decl all_names $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call is_generic (xs.head)) ($call all_names (xs.tail)) false,
  $case xs true
)

$decl parse_names_operand $func ($decl ps proto_parser, $decl kwt L.proto_token, $decl idx 0)
  $if ($call at_kind (ps, "lparen")) {
    $decl g $call parse_group (ps)
    $decl ret $match g (
        // `(T)` folded to `T` — §2.3 again — and `($decl K b)` to the `$decl`.
        $case {$prop tag "name"} g,
        $case {$prop tag "form"} $if ($call is_generic (g)) g
            ($call fail_at (ps,
                $call concat ("$", $call concat (kwt.text, " expects a name or a group of names")),
                g.line, g.col)),
        $case {$prop tag "group"} $if ($call all_names (g.items)) g
            ($call fail_at (ps,
                $call concat ("$", $call concat (kwt.text,
                    " generic parameters must be names or $decl name bound")),
                g.line, g.col)),
        $case g ($call fail_at (ps,
            $call concat ("$", $call concat (kwt.text, " expects a name or a group of names")),
            g.line, g.col))
      )
  }.ret
      ($call parse_name_operand (ps, kwt, idx))

$decl parse_operand $func ($decl ps proto_parser, $decl kwt L.proto_token, $decl kind "",
    $decl idx 0)
  $if ($call eq_str (kind, "name"))  ($call parse_name_operand (ps, kwt, idx))
  ($if ($call eq_str (kind, "str"))   ($call parse_str_operand (ps, kwt, idx))
  ($if ($call eq_str (kind, "names")) ($call parse_names_operand (ps, kwt, idx))
       ($call parse_expr (ps))))

// ------------------------------------------------------------------ $derive
//
// DERIVE.md: `$derive (eq, lt, show)` in a block a `$decl` or `$prop` names is expanded here,
// into the `$prop`s it stands for, so nothing after the parser sees it — inference, lowering,
// a module loaded, the language server and the caches all read ordinary members. The
// expansion knows the fields' names and nothing else: `std/core`'s `equal` and `less` and
// `std/fmt`'s `value` choose by each field's type at compile time, reached through
// `$import`s written in place, which nothing the file binds can capture. A `$derive` left
// anywhere else is `validate`'s to report.

$decl ops_of $func ($decl n proto_node)
  $match n ($case {$prop tag "form"} $call nodes.val (n.operands), $case n nodes.nil)
$decl is_kw_n $func ($decl n proto_node, $decl k "")
  $match n ($case {$prop tag "form"} $call eq_str (n.keyword, k), $case n false)
$decl derive_n $func ($decl n proto_node) $call is_kw_n (n, "derive")
$decl name_of_n $func ($decl n proto_node) $match n ($case {$prop tag "name"} n.text, $case n "")
// The name a `$decl`, `$prop` or `$fwd` item binds, or "".
$decl binder_name $func ($decl n proto_node)
  $if ($or $call is_kw_n (n, "decl") $or $call is_kw_n (n, "prop")
                                          $call is_kw_n (n, "fwd"))
      ($call name_of_n ($call nodes.nth ($call ops_of (n), 0))) ""
$decl any_derive $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call derive_n (xs.head)) true ($call any_derive (xs.tail)),
  $case xs false
)
$decl first_derive $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call derive_n (xs.head)) xs.head ($call first_derive (xs.tail)),
  $case xs ($call n_unit (0, 0))
)
$decl mem_s $func ($decl xs P.strs.node, $decl x "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, x)) true ($call mem_s (xs.tail, x)),
  $case xs false
)

// The names asked for, by every `$derive` among the items; one that is not `eq`, `lt` or
// `show` is noted where it stands.
$decl derivable $func ($decl s "")
  $or $call eq_str (s, "eq") $or $call eq_str (s, "lt")
      $or $call eq_str (s, "show") $call eq_str (s, "hash")
$decl derive_one $func ($decl ps proto_parser, $decl n proto_node, $decl acc P.strs.node)
    $match n (
  $case {$prop tag "name"}
    $if ($call derivable (n.text)) ($call P.strs.cons (n.text, acc))
        ($do ($call note_at_span (ps, $call concat ("$derive makes eq, lt, show and hash, not '",
                                      $call concat (n.text, "'")), n)) acc),
  $case n ($do ($call note_at_span (ps, "$derive takes names: eq, lt, show, hash", n)) acc)
)
$decl derive_ops $func ($decl ps proto_parser, $decl xs nodes.node, $decl acc P.strs.node)
    $match xs (
  $case {$prop tag "cons"} $call derive_ops (ps, xs.tail, $call derive_one (ps, xs.head, acc)),
  $case xs acc
)
$decl derive_arg $func ($decl ps proto_parser, $decl o proto_node, $decl acc P.strs.node)
  $match o (
    $case {$prop tag "group"} $call derive_ops (ps, $call nodes.val (o.items), acc),
    $case o $call derive_one (ps, o, acc)
  )
$decl derive_asked $func ($decl ps proto_parser, $decl xs nodes.node, $decl acc P.strs.node)
    $match xs (
  $case {$prop tag "cons"}
    $call derive_asked (ps, xs.tail,
        $if ($call derive_n (xs.head))
            ($call derive_arg (ps, $call nodes.nth ($call ops_of (xs.head), 0), acc)) acc),
  $case xs acc
)

// Whether a name `s` is written anywhere in `n` — read, not projected.
$fwd mentions
$decl mentions_list $func ($decl xs nodes.node, $decl s "") $match xs (
  $case {$prop tag "cons"} $if ($call mentions (xs.head, s)) true ($call mentions_list (xs.tail, s)),
  $case xs false
)
$decl mentions $func ($decl n proto_node, $decl s "") $match n (
  $case {$prop tag "name"}       $call eq_str (n.text, s),
  $case {$prop tag "form"}       $call mentions_list ($call nodes.val (n.operands), s),
  $case {$prop tag "group"}      $call mentions_list ($call nodes.val (n.items), s),
  $case {$prop tag "block"}      $call mentions_list ($call nodes.val (n.items), s),
  $case {$prop tag "proj_name"}  $call mentions (n.target, s),
  $case {$prop tag "proj_index"} $call mentions (n.target, s),
  $case n false
)
$decl binds_any $func ($decl xs nodes.node, $decl s "") $match xs (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call binder_name (xs.head), s)) true ($call binds_any (xs.tail, s)),
  $case xs false
)

// The nodes the expansion writes, each at the span `x` of what it stands for. Positions are
// identities (§4.8's choice of a candidate is kept by call site, a `$func` literal's lifted
// function and a prop's identity by span), so no two generated sites may share one: a member
// sits columns into the `$derive` keyword (eq 0, lt 1, show 3 and its braces' writes 4 and 5),
// a field's calls into the field's `$decl` (eq 0, lt 1 and 2, show 3 and 4): `g_at`.
$decl g_at $func ($decl x P.proto_span, $decl k 0) {
  $decl line x.line
  $decl col  $call add (x.col, k)
}
$decl g_name $func ($decl s "", $decl x P.proto_span) $call n_name (s, x.line, x.col)
$decl g_form $func ($decl k "", $decl ops nodes.node, $decl x P.proto_span)
  $call n_form (k, ops, x.line, x.col)
$decl g_one  $func ($decl a proto_node) $call nodes.cons (a, nodes.nil)
$decl g_two  $func ($decl a proto_node, $decl b proto_node)
  $call nodes.cons (a, $call nodes.cons (b, nodes.nil))
$decl g_proj $func ($decl t proto_node, $decl f "", $decl x P.proto_span)
  $call n_projn (t, f, x.line, x.col)
$decl g_lib  $func ($decl path "", $decl f "", $decl x P.proto_span)
  $call g_proj ($call g_form ("import", $call g_one ($call n_str (path, x.line, x.col)), x), f, x)
$decl g_call $func ($decl f proto_node, $decl args nodes.node, $decl x P.proto_span)
  $call g_form ("call", $call g_two (f, $match args (
    $case {$prop tag "cons"}
      $if ($call nodes.is_nil ($call nodes.val (args.tail))) args.head
          ($call n_group (args, x.line, x.col)),
    $case args $call n_unit (x.line, x.col))), x)
$decl g_if   $func ($decl c proto_node, $decl a proto_node, $decl b proto_node,
                    $decl x P.proto_span)
  $call g_form ("if", $call nodes.cons (c, $call g_two (a, b)), x)
$decl g_do   $func ($decl a proto_node, $decl b proto_node, $decl x P.proto_span)
  $call g_form ("do", $call g_two (a, b), x)
// A member: `$prop name $func ($decl par default) body`.
$decl g_member $func ($decl name "", $decl par "", $decl dflt proto_node, $decl body proto_node,
                      $decl x P.proto_span)
  $call g_form ("prop", $call g_two ($call g_name (name, x),
      $call g_form ("func", $call g_two ($call g_form ("decl", $call g_two ($call g_name (par, x),
          dflt), x), body), x)), x)
// `lib.f (r.field, o.field)` at the field's `$decl`, `k` columns in.
$decl g_cmp $func ($decl f "", $decl r "", $decl o "", $decl fd proto_node, $decl swap P.boolean,
                   $decl k 0) {
  $decl x   $call P.span_of ($call g_at ($call P.span_of (fd), k))
  $decl a   $call g_proj ($call g_name (r, x), $call binder_name (fd), x)
  $decl b   $call g_proj ($call g_name (o, x), $call binder_name (fd), x)
  $decl ret $call g_call ($call g_lib ("std/core", f, x), $if swap ($call g_two (b, a))
                                                              ($call g_two (a, b)), x)
}.ret

// `eq`: each field `equal`, the first difference stopping it; `true` for no fields.
$decl eq_body $func ($decl fs nodes.node, $decl r "", $decl o "", $decl x P.proto_span)
    $match fs (
  $case {$prop tag "cons"}
    $if ($call nodes.is_nil ($call nodes.val (fs.tail)))
        ($call g_cmp ("equal", r, o, fs.head, false, 0))
        ($call g_if ($call g_cmp ("equal", r, o, fs.head, false, 0),
                     $call eq_body ($call nodes.val (fs.tail), r, o, x),
                     $call n_bool (false, x.line, x.col), x)),
  $case fs $call n_bool (true, x.line, x.col)
)
// `lt`: lexicographic in field order; `false` for no fields.
$decl lt_body $func ($decl fs nodes.node, $decl r "", $decl o "", $decl x P.proto_span)
    $match fs (
  $case {$prop tag "cons"}
    $if ($call nodes.is_nil ($call nodes.val (fs.tail)))
        ($call g_cmp ("less", r, o, fs.head, false, 1))
        ($call g_if ($call g_cmp ("less", r, o, fs.head, false, 1),
                     $call n_bool (true, x.line, x.col),
             $call g_if ($call g_cmp ("less", r, o, fs.head, true, 2),
                 $call n_bool (false, x.line, x.col),
                 $call lt_body ($call nodes.val (fs.tail), r, o, x), x), x)),
  $case fs $call n_bool (false, x.line, x.col)
)
// `show`: `{x = 1, y = 2}`, each field through `value`.
$decl g_write $func ($decl b "", $decl s "", $decl x P.proto_span)
  $call g_call ($call g_proj ($call g_name (b, x), "write", x), $call g_one ($call n_str (s, x.line,
      x.col)), x)
$decl show_body $func ($decl fs nodes.node, $decl r "", $decl b "", $decl sep "",
                       $decl x P.proto_span) $match fs (
  $case {$prop tag "cons"} {
    $decl fx   $call P.span_of ($call g_at ($call P.span_of (fs.head), 3))
    $decl wx   $call P.span_of ($call g_at ($call P.span_of (fs.head), 4))
    $decl nm   $call binder_name (fs.head)
    $decl val  $call g_call ($call g_lib ("std/fmt", "value", fx),
                   $call g_two ($call g_name (b, fx),
                                $call g_proj ($call g_name (r, fx), nm, fx)), fx)
    $decl ret2 $call g_do ($call g_write (b, $call concat (sep, $call concat (nm, " = ")), wx),
                   $call g_do (val, $call show_body ($call nodes.val (fs.tail), r, b, ", ", x),
                               fx), fx)
  }.ret2,
  $case fs $call g_write (b, "}", $call P.span_of ($call g_at (x, 2)))
)

// `hash`: the fields' hashes mixed in order through `std/hashmap`'s `hash` and `hash_mix`, from
// `acc`, the seed — each field's call five and six columns into its `$decl`.
$decl hash_body $func ($decl fs nodes.node, $decl r "", $decl acc proto_node) $match fs (
  $case {$prop tag "cons"} {
    $decl x    $call P.span_of ($call g_at ($call P.span_of (fs.head), 5))
    $decl mx   $call P.span_of ($call g_at ($call P.span_of (fs.head), 6))
    $decl h    $call g_call ($call g_lib ("std/hashmap", "hash", x),
                   $call g_one ($call g_proj ($call g_name (r, x), $call binder_name (fs.head), x)),
                   x)
    $decl ret2 $call hash_body ($call nodes.val (fs.tail), r,
                   $call g_call ($call g_lib ("std/hashmap", "hash_mix", mx), $call g_two (acc, h),
                       mx))
  }.ret2,
  $case fs acc
)
// A member taking nothing: `$prop name $func () body`.
$decl g_member0 $func ($decl name "", $decl body proto_node, $decl x P.proto_span)
  $call g_form ("prop", $call g_two ($call g_name (name, x),
      $call g_form ("func", $call g_two ($call n_unit (x.line, x.col), body), x)), x)

// The fields: the `$decl` items, in order.
$decl derive_fields $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call derive_fields (xs.tail, $if ($call is_kw_n (xs.head, "decl"))
                                      ($call nodes.cons (xs.head, acc)) acc),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
$decl drop_derives $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call drop_derives (xs.tail,
        $if ($call derive_n (xs.head)) acc ($call nodes.cons (xs.head, acc))),
  $case xs acc
)
// A parameter's name, not the block's own (which the members read their receiver by).
$decl par_name $func ($decl want "", $decl r "")
  $if ($call eq_str (want, r)) ($call concat (want, "_")) want

// Whether `s`, asked for, may be made: its own member not written already, and — for `eq`
// and `lt`, which would shadow §8's intrinsic for the whole block (std/core says so) — the
// name not read anywhere in the block, where the derived member would silently answer.
$decl cat3 $func ($decl a "", $decl b "", $decl c "") $call concat (a, $call concat (b, c))
$decl derive_ok $func ($decl ps proto_parser, $decl s "", $decl xs nodes.node, $decl x P.proto_span)
  $if ($call binds_any (xs, s))
      ($do ($call note_at (ps, $call cat3 ("$derive (", s,
                $call cat3 (") in a block that has its own '", s, "'")), x.line, x.col)) false)
  ($if ($if ($or $call eq_str (s, "show") $call eq_str (s, "hash")) false
           ($call mentions_list (xs, s)))
       ($do ($call note_at (ps, $call cat3 ("$derive (", s, $call cat3 (") would shadow §8's '", s,
                $call cat3 ("' in a block that reads it: alias it outside the block ($decl i", s,
                    $call cat3 (" ", s, ") and read that")))), x.line, x.col)) false)
       true)

// A member's column in the `$derive`: eq 0, lt 1, show 3 (its braces' writes 4 and 5), hash 6.
$decl member_col $func ($decl s "")
  $if ($call eq_str (s, "eq")) 0 ($if ($call eq_str (s, "lt")) 1 ($if ($call eq_str (s, "show")) 3 6))
$decl derive_member $func ($decl s "", $decl fs nodes.node, $decl r "", $decl x0 P.proto_span) {
  $decl x   $call P.span_of ($call g_at (x0, $call member_col (s)))
  $decl ret $if ($call eq_str (s, "eq"))
      ($call g_member ("eq", $call par_name ("other", r), $call g_name (r, x),
          $call eq_body (fs, r, $call par_name ("other", r), x), x))
  ($if ($call eq_str (s, "lt"))
      ($call g_member ("lt", $call par_name ("other", r), $call g_name (r, x),
          $call lt_body (fs, r, $call par_name ("other", r), x), x))
  ($if ($call eq_str (s, "show"))
      ($call g_member ("show", $call par_name ("out", r), $call g_lib ("std/fmt", "text", x),
          $call g_do ($call g_write ($call par_name ("out", r), "{",
                                    $call P.span_of ($call g_at (x, 1))),
              $call show_body (fs, r, $call par_name ("out", r), "", x), x), x))
      ($call g_member0 ("hash", $call hash_body (fs, r, $call n_int (0, x.line, x.col)), x))))
}.ret

// The members, in `eq`, `lt`, `show` order, in front of `acc` (newest first).
$decl derive_add $func ($decl ps proto_parser, $decl names P.strs.node, $decl order P.strs.node,
                        $decl items nodes.node, $decl fs nodes.node, $decl r "",
                        $decl x P.proto_span, $decl acc nodes.node) $match order (
  $case {$prop tag "cons"}
    $call derive_add (ps, names, order.tail, items, fs, r, x,
        $if ($and $call mem_s (names, order.head) $call derive_ok (ps, order.head, items, x))
            ($call nodes.cons ($call derive_member (order.head, fs, r, x), acc)) acc),
  $case order acc
)
$decl derive_order $call P.strs.cons ("eq", $call P.strs.cons ("lt", $call P.strs.cons ("show",
    $call P.strs.cons ("hash", P.strs.nil))))

// `lt` and `hash`, when asked for, need `eq` beside them: `ord_proto` has both, and values
// `eq` calls equal must hash alike.
$decl with_eq $func ($decl ps proto_parser, $decl asked P.strs.node, $decl s "", $decl why "",
                     $decl x P.proto_span)
  $if ($call mem_s (asked, s))
      ($if ($call mem_s (asked, "eq")) true
           ($do ($call note_at (ps, $call cat3 ("$derive (", s, $call cat3 (") needs eq beside it: ",
                    why, "")), x.line, x.col)) false)) true
// Strict `and`, not `$and`: when both are missing, both are reported.
$decl eq_beside $func ($decl ps proto_parser, $decl asked P.strs.node, $decl x P.proto_span)
  $call and ($call with_eq (ps, asked, "lt", "ord_proto has both", x),
             $call with_eq (ps, asked, "hash", "values it calls equal must hash alike", x))

// The block `b`, which the `$decl` or `$prop` binding `nm` initialises, with its `$derive`s
// made into members; any other initializer as it is.
$decl expand_derive $func ($decl ps proto_parser, $decl nm proto_node, $decl b proto_node)
    $match b (
  $case {$prop tag "block"}
    $if ($call any_derive ($call nodes.val (b.items))) {
      $decl xs   $call nodes.val (b.items)
      $decl x    $call P.span_of ($call first_derive (xs))
      $decl asked $call derive_asked (ps, xs, P.strs.nil)
      $decl lt_ok $call eq_beside (ps, asked, x)
      $decl kept $call drop_derives (xs, nodes.nil)
      $decl fs   $call derive_fields ($call nodes.reverse (kept, nodes.nil), nodes.nil)
      // Asked of the other items: the `$derive` forms themselves name `eq` and `lt`.
      $decl gen  $if lt_ok ($call derive_add (ps, asked, derive_order, kept, fs,
                                              $call name_of_n (nm), x, kept)) kept
      $decl ret2 $call n_block ($call nodes.reverse (gen, nodes.nil), b.line, b.col)
    }.ret2 b,
  $case b b
)

// ------------------------------------------------------- $derive over a union
//
// DERIVE.md's addendum: `$derive` in the override of an `$impl` a `$decl` or `$prop` names,
// whose base the file's syntax follows to a `$union`. A union's members are a fact about
// types, and the base is a value — a parameter, usually — so this is a pass over the finished
// tree, which carries what is in scope by syntax (`sc`, the binder items, innermost first): a
// name to its binder, a binder to its parameter default or initializer, until something is
// not a name. It runs only for a file with a `$derive` left after parsing (`derive_left`).

$decl is_unit_n $func ($decl n proto_node) $match n ($case {$prop tag "unit"} true, $case n false)
$decl str_of_n  $func ($decl n proto_node) $match n ($case {$prop tag "str"} n.text, $case n "")
$decl sc_find $func ($decl sc nodes.node, $decl s "") $match sc (
  $case {$prop tag "cons"}
    $if ($call eq_str ($call binder_name (sc.head), s)) sc.head ($call sc_find (sc.tail, s)),
  $case sc ($call n_unit (0, 0))
)
// `n` followed through the names `sc` binds to what is not one: at most 16 steps, since
// nothing stops `$decl a b  $decl b a`. A name nothing follows (unbound, a `$fwd`) is itself.
$decl sc_follow $func ($decl sc nodes.node, $decl n proto_node, $decl k 0) $match n (
  $case {$prop tag "name"} {
    $decl b    $call sc_find (sc, n.text)
    $decl ok   $if ($call lt (k, 16)) ($or $call is_kw_n (b, "decl") $call is_kw_n (b, "prop"))
                   false
    $decl ret2 $if ok
                   ($call sc_follow (sc, $call nodes.nth ($call ops_of (b), 1), $call add (k, 1))) n
  }.ret2,
  $case n n
)

// A member of the union: its pattern, its fields, its `tag` ("" without a `Str` one), whether
// its fields can be seen (`vis`), and where it is written.
$decl umem $func ($decl p proto_node, $decl f nodes.node, $decl t "", $decl v P.boolean,
                  $decl l 0, $decl c 0) {
  $decl pat p  $decl fs f  $decl tag t  $decl vis v  $decl line l  $decl col c
}
$decl proto_umem $call umem ($call n_unit (0, 0), nodes.nil, "", true, 0, 0)
$decl umems $specialize P.list proto_umem

$decl props_only $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call props_only (xs.tail, $if ($call is_kw_n (xs.head, "prop")) ($call nodes.cons (xs.head, acc))
                                   acc),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
$decl tag_of $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_kw_n (xs.head, "prop") $call eq_str ($call binder_name (xs.head), "tag"))
        ($call str_of_n ($call nodes.nth ($call ops_of (xs.head), 1)))
        ($call tag_of (xs.tail)),
  $case xs ""
)
// A block literal, its props the pattern; a name the file follows to one, the name the
// pattern; the root's props-only `none` or `err` where nothing in scope binds the name; and
// anything else, whose fields cannot be seen (U2).
$decl umem_of $func ($decl sc nodes.node, $decl m proto_node) {
  $decl b   $call sc_follow (sc, m, 0)
  $decl x   $call P.span_of (m)
  $decl ret $match b (
    $case {$prop tag "block"} {
      $decl xs   $call nodes.val (b.items)
      $decl pat  $match m (
                     $case {$prop tag "name"} m,
                     $case m ($call n_block ($call props_only (xs, nodes.nil), b.line, b.col)))
      $decl ret2 $call umem (pat, $call derive_fields (xs, nodes.nil), $call tag_of (xs), true,
                     x.line, x.col)
    }.ret2,
    $case {$prop tag "name"}
      $if ($and $or $call eq_str (b.text, "none") $call eq_str (b.text, "err")
                $call is_unit_n ($call sc_find (sc, b.text)))
          ($call umem (b, nodes.nil, b.text, true, x.line, x.col))
          ($call umem (b, nodes.nil, "", false, x.line, x.col)),
    $case b $call umem (b, nodes.nil, "", false, x.line, x.col))
}.ret
$decl umems_of $func ($decl sc nodes.node, $decl xs nodes.node, $decl acc umems.node) $match xs (
  $case {$prop tag "cons"}
    $call umems_of (sc, xs.tail, $call umems.cons ($call umem_of (sc, xs.head), acc)),
  $case xs ($call umems.reverse (acc, umems.nil))
)
// Each member whose fields cannot be seen, noted where it is written; whether there was one.
$decl umems_hidden $func ($decl ps proto_parser, $decl ms umems.node, $decl any P.boolean)
    $match ms (
  $case {$prop tag "cons"}
    $call umems_hidden (ps, ms.tail, $if ms.head.vis any
        ($do ($call note_at (ps,
                 "$derive cannot see this member's fields: write it as a block literal, or a name this file binds to one (DERIVE.md)",
                 ms.head.line, ms.head.col)) true)),
  $case ms any
)
$decl umems_untagged $func ($decl ms umems.node) $match ms (
  $case {$prop tag "cons"}
    $if ($call eq_str (ms.head.tag, "")) true ($call umems_untagged (ms.tail)),
  $case ms false
)

// The nodes of a `$match`: one arm alone is the arm, as `(e)` is `e` (§2.3).
$decl g_arms $func ($decl xs nodes.node, $decl x P.proto_span) $match xs (
  $case {$prop tag "cons"}
    $if ($call nodes.is_nil ($call nodes.val (xs.tail))) xs.head
        ($call n_group (xs, x.line, x.col)),
  $case xs $call n_unit (x.line, x.col)
)
// The pattern is a copy: one member's is placed in several arms (`free_node`).
$decl g_case  $func ($decl p proto_node, $decl b proto_node, $decl x P.proto_span)
  $call g_form ("case", $call g_two ($call copy_node (p), b), x)
$decl g_match $func ($decl s "", $decl arms nodes.node, $decl x P.proto_span)
  $call g_form ("match", $call g_two ($call g_name (s, x), $call g_arms (arms, x)), x)
$decl g_bool  $func ($decl v P.boolean, $decl x P.proto_span) $call n_bool (v, x.line, x.col)

// `eq`: the receiver's member, then the other's; the same member by its fields.
$decl ueq_arm $func ($decl m proto_umem, $decl n 0, $decl r "", $decl o "", $decl x P.proto_span) {
  $decl same $call g_case (m.pat, $call eq_body (m.fs, r, o, x), x)
  $decl rest $if ($call lt (1, n))
                 ($call g_one ($call g_case ($call g_name (o, x), $call g_bool (false, x), x)))
                 nodes.nil
  $decl ret  $call g_case (m.pat, $call g_match (o, $call nodes.cons (same, rest), x), x)
}.ret
$decl ueq_arms $func ($decl ms umems.node, $decl n 0, $decl r "", $decl o "", $decl x P.proto_span,
                      $decl acc nodes.node) $match ms (
  $case {$prop tag "cons"}
    $call ueq_arms (ms.tail, n, r, o, x,
        $call nodes.cons ($call ueq_arm (ms.head, n, r, o, x), acc)),
  $case ms ($call nodes.reverse (acc, nodes.nil))
)
// `lt`: by written order, then fields — a member before the receiver's is `false`, its own
// compares fields, one after it is `true`.
$decl ult_before $func ($decl ms umems.node, $decl k 0, $decl x P.proto_span, $decl acc nodes.node)
  $if ($call lt (0, k)) ($match ms (
      $case {$prop tag "cons"}
        $call ult_before (ms.tail, $call sub (k, 1), x,
            $call nodes.cons ($call g_case (ms.head.pat, $call g_bool (false, x), x), acc)),
      $case ms acc)) acc
$decl ult_arm $func ($decl all umems.node, $decl m proto_umem, $decl i 0, $decl n 0, $decl r "",
                    $decl o "", $decl x P.proto_span) {
  $decl own  $call g_case (m.pat, $call lt_body (m.fs, r, o, x), x)
  $decl tail $if ($call lt (i, $call sub (n, 1)))
                 ($call nodes.cons (own, $call g_one ($call g_case ($call g_name (o, x),
                      $call g_bool (true, x), x))))
                 ($call g_one (own))
  $decl arms $call nodes.reverse ($call ult_before (all, i, x, nodes.nil), tail)
  $decl ret  $call g_case (m.pat, $call g_match (o, arms, x), x)
}.ret
$decl ult_arms $func ($decl all umems.node, $decl ms umems.node, $decl i 0, $decl n 0, $decl r "",
                      $decl o "", $decl x P.proto_span, $decl acc nodes.node) $match ms (
  $case {$prop tag "cons"}
    $call ult_arms (all, ms.tail, $call add (i, 1), n, r, o, x,
        $call nodes.cons ($call ult_arm (all, ms.head, i, n, r, o, x), acc)),
  $case ms ($call nodes.reverse (acc, nodes.nil))
)
// `show`: the tag, and the fields as a block's `show` writes them.
$decl ushow_arm $func ($decl m proto_umem, $decl r "", $decl b "", $decl x P.proto_span)
  $call g_case (m.pat, $if ($call nodes.is_nil (m.fs)) ($call g_write (b, m.tag, x))
      ($call g_do ($call g_write (b, $call concat (m.tag, " {"), x),
                   $call show_body (m.fs, r, b, "", x), x)), x)
$decl ushow_arms $func ($decl ms umems.node, $decl r "", $decl b "", $decl x P.proto_span,
                        $decl acc nodes.node) $match ms (
  $case {$prop tag "cons"}
    $call ushow_arms (ms.tail, r, b, x, $call nodes.cons ($call ushow_arm (ms.head, r, b, x), acc)),
  $case ms ($call nodes.reverse (acc, nodes.nil))
)

// `hash`: a member's fields from its index in the union, so members that hold equal fields
// differ.
$decl uhash_arms $func ($decl ms umems.node, $decl i 0, $decl r "", $decl x P.proto_span,
                        $decl acc nodes.node) $match ms (
  $case {$prop tag "cons"}
    $call uhash_arms (ms.tail, $call add (i, 1), r, x,
        $call nodes.cons ($call g_case (ms.head.pat,
            $call hash_body (ms.head.fs, r, $call n_int (i, x.line, x.col)), x), acc)),
  $case ms ($call nodes.reverse (acc, nodes.nil))
)
// A member `s` (in `derive_member`'s columns of the `$derive`), its parameter defaulted to the
// receiver's name `r`: in a default the `$impl`'s whole type, the union with these members, so
// the other value answers them too (U3). The trait may name it (SPEC §4.12).
$decl umember $func ($decl s "", $decl ms umems.node, $decl r "", $decl x0 P.proto_span) {
  $decl x   $call P.span_of ($call g_at (x0, $call member_col (s)))
  $decl o   $call par_name ("other", r)
  $decl out $call par_name ("out", r)
  $decl n   $call umems.length (ms, 0)
  $decl ret $if ($call eq_str (s, "eq"))
      ($call g_member ("eq", o, $call g_name (r, x),
          $call g_match (r, $call ueq_arms (ms, n, r, o, x, nodes.nil), x), x))
  ($if ($call eq_str (s, "lt"))
      ($call g_member ("lt", o, $call g_name (r, x),
          $call g_match (r, $call ult_arms (ms, ms, 0, n, r, o, x, nodes.nil), x), x))
  ($if ($call eq_str (s, "show"))
      ($call g_member ("show", out, $call g_lib ("std/fmt", "text", x),
          $call g_match (r, $call ushow_arms (ms, r, out, x, nodes.nil), x), x))
      ($call g_member0 ("hash", $call g_match (r, $call uhash_arms (ms, 0, r, x, nodes.nil), x), x))))
}.ret
// Its prototype in the trait (U6), seven columns further in, since a prop's value is an
// identity by where it is written.
$decl uproto $func ($decl s "", $decl r "", $decl x0 P.proto_span) {
  $decl x   $call P.span_of ($call g_at (x0, $if ($call eq_str (s, "eq")) 7
                                            ($if ($call eq_str (s, "lt")) 8
                                                 ($if ($call eq_str (s, "show")) 9 10))))
  $decl ret $if ($call eq_str (s, "hash"))
      ($call g_member0 ("hash", $call n_int (0, x.line, x.col), x))
  ($if ($call eq_str (s, "show"))
      ($call g_member ("show", $call par_name ("out", r), $call g_lib ("std/fmt", "text", x),
          $call n_unit (x.line, x.col), x))
      ($call g_member (s, $call par_name ("other", r), $call g_name (r, x),
          $call g_form ("union", $call g_one ($call n_group ($call g_two ($call g_bool (true, x),
              $call g_bool (false, x)), x.line, x.col)), x), x)))
}.ret

// The names made: asked for, in `eq`, `lt`, `show` order, and allowed (`derive_ok`).
$decl derive_made $func ($decl ps proto_parser, $decl names P.strs.node, $decl order P.strs.node,
                         $decl items nodes.node, $decl x P.proto_span, $decl acc P.strs.node)
    $match order (
  $case {$prop tag "cons"}
    $call derive_made (ps, names, order.tail, items, x,
        $if ($and $call mem_s (names, order.head) $call derive_ok (ps, order.head, items, x))
            ($call P.strs.cons (order.head, acc)) acc),
  $case order ($call P.strs.reverse (acc, P.strs.nil))
)
$decl umembers $func ($decl made P.strs.node, $decl ms umems.node, $decl r "",
                      $decl x P.proto_span, $decl acc nodes.node) $match made (
  $case {$prop tag "cons"}
    $call umembers (made.tail, ms, r, x,
        $call nodes.cons ($call umember (made.head, ms, r, x), acc)),
  $case made acc
)
$decl uprotos $func ($decl made P.strs.node, $decl r "", $decl x P.proto_span,
                     $decl acc nodes.node) $match made (
  $case {$prop tag "cons"}
    $call uprotos (made.tail, r, x, $call nodes.cons ($call uproto (made.head, r, x), acc)),
  $case made acc
)
// `$traitsof {…}` with the prototypes added; any other trait as it is written.
$decl ufill_block $func ($decl t proto_node, $decl b proto_node, $decl protos nodes.node)
    $match b (
  $case {$prop tag "block"} {
    $decl x    $call P.span_of (t)
    $decl ret2 $call n_form ("traitsof", $call g_one ($call n_block ($call nodes.reverse (
                   $call nodes.reverse ($call nodes.val (b.items), nodes.nil),
                   $call nodes.reverse (protos, nodes.nil)), b.line, b.col)), x.line, x.col)
  }.ret2,
  $case b t
)
$decl ufill_trait $func ($decl t proto_node, $decl protos nodes.node)
  $if ($call is_kw_n (t, "traitsof")) ($call ufill_block (t, $call nodes.nth ($call ops_of (t), 0),
      protos)) t

// `$decl nm $impl base trait { … $derive … }` with the members made, or with the `$derive`s
// dropped and the reason noted.
$decl ops_items $func ($decl n proto_node)
  $match n ($case {$prop tag "block"} $call nodes.val (n.items), $case n nodes.nil)
$decl union_members $func ($decl u proto_node) {
  $decl m   $call nodes.nth ($call ops_of (u), 0)
  $decl ret $match m ($case {$prop tag "group"} $call nodes.val (m.items), $case m $call g_one (m))
}.ret
$decl uexpand $func ($decl ps proto_parser, $decl sc nodes.node, $decl kw "", $decl nmn proto_node,
                     $decl dx P.proto_span, $decl imp proto_node) {
  $decl ops   $call ops_of (imp)
  $decl base  $call nodes.nth (ops, 0)
  $decl trait $call nodes.nth (ops, 1)
  $decl blk   $call nodes.nth (ops, 2)
  $decl bx    $call P.span_of (blk)
  $decl xs    $call ops_items (blk)
  $decl x     $call P.span_of ($call first_derive (xs))
  $decl r     $call name_of_n (nmn)
  $decl bn    $call name_of_n (base)
  $decl kept  $call drop_derives (xs, nodes.nil)
  $decl u     $call sc_follow (sc, base, 0)
  $decl isu   $if ($call eq_str (bn, "")) false ($call is_kw_n (u, "union"))
  $decl ms    $if isu ($call umems_of (sc, $call union_members (u), umems.nil)) umems.nil
  $decl asked $call derive_asked (ps, xs, P.strs.nil)
  $decl ok1   $if isu true
                  ($do ($call note_at_span (ps,
                           "$derive in an $impl needs its base to be a name this file follows to a $union (DERIVE.md)",
                           base)) false)
  $decl ok2   $if ok1 ($call not ($call umems_hidden (ps, ms, false))) false
  $decl ok3   $if ($and ok2 $call mem_s (asked, "show"))
                  ($if ($call umems_untagged (ms))
                       ($do ($call note_at (ps, "$derive (show) needs each member of the union to have a Str tag",
                                x.line, x.col)) false) true) ok2
  $decl ok4   $if ok3 ($call eq_beside (ps, asked, x)) false
  $decl made  $if ok4 ($call derive_made (ps, asked, derive_order, kept, x, P.strs.nil)) P.strs.nil
  $decl items $call umembers (made, ms, r, x, kept)
  $decl t2    $call ufill_trait (trait, $call uprotos (made, r, x, nodes.nil))
  $decl imp2  $call n_form ("impl", $call nodes.cons (base, $call g_two (t2,
                  $call n_block ($call nodes.reverse (items, nodes.nil), bx.line, bx.col))),
                  ($call P.span_of (imp)).line, ($call P.span_of (imp)).col)
  $decl ret   $call n_form (kw, $call g_two (nmn, imp2), dx.line, dx.col)
}.ret

// The pass: every node rebuilt, each block's items seeing the binders before them and a
// function's body its parameters, and a binder whose initializer is such an `$impl` expanded.
$fwd ud_node
$decl ud_list $func ($decl ps proto_parser, $decl sc nodes.node, $decl xs nodes.node,
                     $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call ud_list (ps, sc, xs.tail, $call nodes.cons ($call ud_node (ps, sc, xs.head), acc)),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
// Kept out of `ud_items`'s block so the walk over a file's items is a tail call (CLAUDE.md).
$fwd ud_items
$decl ud_next $func ($decl ps proto_parser, $decl sc nodes.node, $decl xs nodes.node,
                     $decl acc nodes.node, $decl y proto_node)
  $call ud_items (ps, $if ($call eq_str ($call binder_name (y), "")) sc ($call nodes.cons (y, sc)),
                  xs, $call nodes.cons (y, acc))
$decl ud_items $func ($decl ps proto_parser, $decl sc nodes.node, $decl xs nodes.node,
                      $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"} $call ud_next (ps, sc, xs.tail, acc, $call ud_node (ps, sc, xs.head)),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
$decl sc_params $func ($decl p proto_node, $decl sc nodes.node) $match p (
  $case {$prop tag "group"} $call nodes.reverse ($call nodes.val (p.items), sc),
  $case p $if ($call is_kw_n (p, "decl")) ($call nodes.cons (p, sc)) sc
)
$decl ud_func $func ($decl ps proto_parser, $decl sc nodes.node, $decl n proto_node) {
  $decl ops $call ops_of (n)
  $decl p   $call ud_node (ps, sc, $call nodes.nth (ops, 0))
  $decl b   $call ud_node (ps, $call sc_params (p, sc), $call nodes.nth (ops, 1))
  $decl x   $call P.span_of (n)
  $decl ret $call n_form ("func", $call g_two (p, b), x.line, x.col)
}.ret
$decl ud_binder $func ($decl ps proto_parser, $decl sc nodes.node, $decl kw "",
                       $decl n proto_node) {
  $decl ops  $call ops_of (n)
  $decl nmn  $call nodes.nth (ops, 0)
  $decl init $call ud_node (ps, sc, $call nodes.nth (ops, 1))
  $decl x    $call P.span_of (n)
  // Asked only of an `$impl`, which has its three operands: `nth` past the end panics.
  $decl ret  $if ($and $call is_kw_n (init, "impl")
                       $call any_derive ($call ops_items ($call nodes.nth ($call ops_of (init),
                           2))))
                 ($call uexpand (ps, sc, kw, nmn, x, init))
                 ($call n_form (kw, $call g_two (nmn, init), x.line, x.col))
}.ret
$decl ud_node $func ($decl ps proto_parser, $decl sc nodes.node, $decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "decl") $call eq_str (n.keyword, "prop"))
        ($call ud_binder (ps, sc, n.keyword, n))
        ($if ($call eq_str (n.keyword, "func")) ($call ud_func (ps, sc, n))
             ($call n_form (n.keyword,
                  $call ud_list (ps, sc, $call nodes.val (n.operands), nodes.nil), n.line, n.col))),
  $case {$prop tag "group"} $call n_group ($call ud_list (ps, sc, $call nodes.val (n.items), nodes.nil),
                                           n.line, n.col),
  $case {$prop tag "block"} $call n_block ($call ud_items (ps, sc, $call nodes.val (n.items), nodes.nil),
                                           n.line, n.col),
  $case {$prop tag "proj_name"}  $call n_projn ($call ud_node (ps, sc, n.target), n.field, n.line, n.col),
  $case {$prop tag "proj_index"} $call n_proji ($call ud_node (ps, sc, n.target), n.index, n.line, n.col),
  $case n n
)
// Whether the file has a `$derive` the parser has not expanded (a block's is gone by now).
$decl derive_left $func ($decl ts L.toks.node) $match ts (
  $case {$prop tag "cons"}
    $if ($and $call eq_str (ts.head.kind, "keyword") $call eq_str (ts.head.text, "derive"))
        true ($call derive_left (ts.tail)),
  $case ts false
)

// `$and a b` and `$or a b` (§2.2) are written as the `$if`s they mean, so nothing after the
// parser knows them: `$if a ($if b true false) false` and `$if a true ($if b true false)`. `b`
// is a condition of its own, which makes both operands `Bool` and the result `Bool`. Stage 0's
// `shortCircuit` writes the same tree.
$decl short_circuit $func ($decl kw "", $decl a proto_node, $decl b proto_node, $decl line 0,
                           $decl col 0) {
  $decl x    $call P.span_of (b)
  $decl tb   $call n_form ("if", $call nodes.cons (b, $call nodes.cons ($call n_bool (true, x.line,
                 x.col), $call nodes.cons ($call n_bool (false, x.line, x.col), nodes.nil))),
                 x.line, x.col)
  $decl orf  $call eq_str (kw, "or")
  $decl sh   $call n_bool (orf, line, col)
  $decl ret  $call n_form ("if", $call nodes.cons (a, $if orf
                 ($call nodes.cons (sh, $call nodes.cons (tb, nodes.nil)))
                 ($call nodes.cons (tb, $call nodes.cons (sh, nodes.nil)))), line, col)
}.ret

// A keyword form reads exactly its own operands — no precedence, no
// associativity, no separators (§2.2).
$decl parse_form $func ($decl ps proto_parser) {
  $decl t $call bump (ps)
  $decl s $call lookup_kw (t.text)
  $decl ret $if ($call eq_int (s.arity, -1))
      ($call fail_at (ps, $call concat ("unknown keyword '$", $call concat (t.text, "'")), t.line, t.col)) {
        // Operands are evaluated in source order (§7.1), so these three
        // `$decl`s consume tokens left to right.
        $decl o1 $if ($call lt (0, s.arity)) ($call parse_operand (ps, t, s.o1,
            1)) ($call n_unit (t.line, t.col))
        $decl o2r $if ($call lt (1, s.arity)) ($call parse_operand (ps, t, s.o2,
            2)) ($call n_unit (t.line, t.col))
        $decl o2 $if ($or $call eq_str (t.text, "decl") $call eq_str (t.text, "prop"))
                     ($call expand_derive (ps, o1, o2r)) o2r
        $decl o3 $if ($call lt (2, s.arity)) ($call parse_operand (ps, t, s.o3,
            3)) ($call n_unit (t.line, t.col))
        $decl ops $if ($call eq_int (s.arity, 0)) nodes.nil
            ($if ($call eq_int (s.arity, 1))
            ($call nodes.cons (o1, nodes.nil))
            ($if ($call eq_int (s.arity, 2))
                ($call nodes.cons (o1, $call nodes.cons (o2, nodes.nil)))
                ($call nodes.cons (o1, $call nodes.cons (o2, $call nodes.cons (o3, nodes.nil))))))
        $decl ret2 $if ($or $call eq_str (t.text, "and") $call eq_str (t.text, "or"))
                       ($call short_circuit (t.text, o1, o2, t.line, t.col))
                       ($call n_form (t.text, ops, t.line, t.col))
      }.ret2
}.ret

$decl parse_primary $func ($decl ps proto_parser) {
  $decl t $call peek (ps)
  $decl k t.kind
  $decl ret $if ($call eq_str (k, "int"))     ($do ($call bump (ps)) ($call n_int (t.num, t.line,
      t.col)))
           ($if ($call eq_str (k, "float"))   ($do ($call bump (ps)) ($call n_float (t.text, t.line,
               t.col)))
           ($if ($call eq_str (k, "str"))     ($do ($call bump (ps)) ($call n_str (t.text, t.line,
               t.col)))
           ($if ($call eq_str (k, "true"))    ($do ($call bump (ps)) ($call n_bool (true, t.line,
               t.col)))
           ($if ($call eq_str (k, "false"))   ($do ($call bump (ps)) ($call n_bool (false, t.line,
               t.col)))
           ($if ($call eq_str (k, "name"))    ($do ($call bump (ps)) ($call n_name (t.text, t.line,
               t.col)))
           ($if ($call eq_str (k, "lparen"))  ($call parse_group (ps))
           ($if ($call eq_str (k, "lbrace"))  ($call parse_block (ps))
           ($if ($call eq_str (k, "keyword")) ($call parse_form (ps))
           // The lexer already described what went wrong; carry its message
           // rather than inventing a worse one.
           ($if ($call eq_str (k, "invalid")) ($do ($call bump (ps)) ($call fail_at (ps, t.text,
               t.line, t.col)))
           ($if ($call eq_str (k, "eof"))
                ($call fail_at (ps, "unexpected end of file, expected an expression", t.line, t.col))
           ($if ($or $call eq_str (k, "proj_name") $call eq_str (k, "proj_index"))
                ($do ($call bump (ps)) ($call fail_at (ps, "projection has nothing to its left", t.line, t.col)))
                ($do ($call bump (ps))
                     ($call fail_at (ps, $call concat ("expected an expression, found ", $call describe (k)),
                                     t.line, t.col))))))))))))))
}.ret

// Postfix projection binds tighter than everything else. Since there are no
// infix operators, a `.x` token can only be a projection.
$decl parse_postfix $func ($decl ps proto_parser, $decl n proto_node)
  $if ($call at_kind (ps, "proj_name")) {
    $decl t   $call bump (ps)
    $decl ret $call parse_postfix (ps, $call n_projn (n, t.text, n.line, n.col))
  }.ret
  ($if ($call at_kind (ps, "proj_index")) {
    $decl t   $call bump (ps)
    $decl ret $call parse_postfix (ps, $call n_proji (n, t.num, n.line, n.col))
  }.ret
      n)

$decl parse_expr $func ($decl ps proto_parser)
  $call parse_postfix (ps, $call parse_primary (ps))

// ---------------------------------------------------------------- validation
//
// One rule the arity table cannot express: §2.2 says `$case` is "only inside
// `$match`". Checked after parsing, because the arms sit inside a group and
// threading a "we are in arms" flag through group parsing would be both fiddly
// and easy to get subtly wrong.

$fwd validate

$decl validate_list $func ($decl xs nodes.node, $decl ps proto_parser) $match xs (
  $case {$prop tag "cons"} $do ($call validate (xs.head, ps)) ($call validate_list (xs.tail, ps)),
  $case xs ()
)

$decl validate_arm $func ($decl a proto_node, $decl ps proto_parser) $match a (
  $case {$prop tag "form"} $if ($call eq_str (a.keyword, "case"))
      // The pattern is a type-only position (§5.7) and is never evaluated, but
      // it is still an expression and can still hide a stray `$case`.
      ($call validate_list (a.operands, ps))
      ($do ($call note_at_span (ps, "$match arms must be $case forms", a))
           ($call validate (a, ps))),
  $case a ($call note_at_span (ps, "$match arms must be $case forms", a))
)

$decl validate_arm_items $func ($decl xs nodes.node, $decl ps proto_parser) $match xs (
  $case {$prop tag "cons"} $do ($call validate_arm (xs.head,
      ps)) ($call validate_arm_items (xs.tail, ps)),
  $case xs ()
)

// Because `(e)` folds to `e` (§2.3), a single-arm match has the `$case` form
// here directly rather than a group.
$decl validate_arms $func ($decl arms proto_node, $decl ps proto_parser) $match arms (
  $case {$prop tag "form"} $call validate_arm (arms, ps),
  $case {$prop tag "group"} $call validate_arm_items (arms.items, ps),
  $case arms ($call note_at_span (ps, "$match arms must be a group of $case forms", arms))
)

$decl validate $func ($decl n proto_node, $decl ps proto_parser) $match n (
  $case {$prop tag "form"}
    $if ($call eq_str (n.keyword, "match"))
        ($do ($call validate ($call nodes.nth (n.operands, 0), ps))
             ($call validate_arms ($call nodes.nth (n.operands, 1), ps)))
        ($if ($call eq_str (n.keyword, "case"))
             ($do ($call note_at_span (ps, "$case is only valid as an arm of $match", n))
                  ($call validate_list (n.operands, ps)))
        // One the parser expanded is gone; what is left stands where nothing names a block.
        ($if ($call eq_str (n.keyword, "derive"))
             ($call note_at_span (ps,
                 "$derive belongs in a block a $decl or $prop names, which its members take as their type, or in such an $impl over a union (DERIVE.md)",
                 n))
             ($call validate_list (n.operands, ps)))),
  $case {$prop tag "group"}      $call validate_list (n.items, ps),
  $case {$prop tag "block"}      $call validate_list (n.items, ps),
  $case {$prop tag "proj_name"}  $call validate (n.target, ps),
  $case {$prop tag "proj_index"} $call validate (n.target, ps),
  $case n ()
)

// --------------------------------------------------------------------- output
//
// The same compact S-expression stage 0's parser prints, so the two can be
// diffed against each other on real files.

$fwd dump

$decl dump_items $func ($decl xs nodes.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call dump_items (xs.tail, $call concat (acc, $call concat (" ", $call dump (xs.head)))),
  $case xs acc
)

$decl dump_list $func ($decl head "", $decl xs nodes.node)
  $call concat (head, $call concat ($call dump_items (xs, ""), ")"))

$decl dump $func ($decl n proto_node) $match n (
  $case {$prop tag "int"}   $call int_to_str (n.value),
  $case {$prop tag "float"} n.text,
  $case {$prop tag "str"}   $call concat ("\"", $call concat (n.text, "\"")),
  $case {$prop tag "bool"}  $if n.value "true" "false",
  $case {$prop tag "name"}  n.text,
  $case {$prop tag "unit"}  "()",
  $case {$prop tag "group"} $call dump_list ("(group", n.items),
  $case {$prop tag "block"} $call dump_list ("(block", n.items),
  $case {$prop tag "proj_name"}
    $call concat ("(. ", $call concat ($call dump (n.target), $call concat (" ",
        $call concat (n.field, ")")))),
  $case {$prop tag "proj_index"}
    $call concat ("(. ", $call concat ($call dump (n.target),
                  $call concat (" ", $call concat ($call int_to_str (n.index), ")")))),
  $case {$prop tag "form"} $call dump_list ($call concat ("($", n.keyword), n.operands),
  $case n "<error>"
)

// ---------------------------------------------------------------------- entry

$decl file_items $func ($decl ps proto_parser, $decl acc nodes.node)
  $if ($call at_kind (ps, "eof")) acc
      // `parse_expr` always consumes at least one token except at `eof`, which
      // is checked first, so this terminates.
      ($call file_items (ps, $call nodes.cons ($call parse_expr (ps), acc)))

// §3.3: "A source file is a block." Returns the expressions plus any
// diagnostics; a tree comes back either way, with the unparsable parts marked.
$decl parse_tokens $func ($decl ts L.toks.node) {
  $decl ps  $call parser (ts)
  $decl rev $call file_items (ps, nodes.nil)
  // Not `$decl exprs`: the field below would then read the slot it is
  // itself initializing, which §4.1 forbids — a name is readable from
  // inside its own initializer only from within a `$func` body.
  $decl es0     $call nodes.rev_free (rev, nodes.nil)
  // DERIVE.md's unions: a pass over the finished tree, only when a `$derive` is left.
  $decl es      $if ($call derive_left (ts)) ($call ud_items (ps, nodes.nil, es0, nodes.nil)) es0
  $decl checked $call validate_list (es, ps)
  $decl ret  {
    $decl exprs es
    $decl errs  $call diags.reverse (ps.errs, diags.nil)
  }
}.ret

// The tokens are read by nothing the parse answers (a node copies what it keeps), so their
// cells are given back once it is done: every token of every module, otherwise.
$decl parse $func ($decl src "") {
  $decl ts  $call L.tokenize (src)
  $decl ret $call parse_tokens (ts)
  $decl fr  $call L.toks.free (ts)
}.ret

// A module's items as `parse` gave them, by its resolved path: inference parses every module
// it loads, and hands them on so lowering does not read and parse each file again (`parsed_at`).
$decl src_ent $func ($decl p "", $decl xs nodes.node) { $decl path p  $decl exprs $alloc xs }
$decl proto_src $call src_ent ("", nodes.nil)
$decl srcs $specialize P.list proto_src
// Every module's items given back, with the list (RECLAIM.md step 2): what `check` does once
// lowering, the last reader, is done.
$fwd free_srcs
$decl free_src $func ($decl e proto_src, $decl rest srcs.node, $decl a 0)
  $do ($call free_boxed ($call nodes.val (e.exprs), $call box_ptr (e.exprs)))
      ($do ($call raw_free (a)) ($call free_srcs (rest)))
$decl free_srcs $func ($decl xs srcs.node) $match xs (
  $case {$prop tag "cons"}
    $call free_src (xs.head, $call srcs.val (xs.tail), $call box_ptr (xs.tail)),
  $case xs ()
)
$decl parsed_at $func ($decl xs srcs.node, $decl p "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.path, p)) xs ($call parsed_at (xs.tail, p)),
  $case xs srcs.nil
)

$decl dump_file $func ($decl xs nodes.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call dump_file (xs.tail, $call concat (acc, $call concat ($call dump (xs.head), "\n"))),
  $case xs acc
)

// ------------------------------------------------------- names, for §5.3a
//
// Two walks over the AST, here because the AST is here: lowering needs the
// free names of a `$func` literal to build its capture list (§7.3), and
// inference needs them to decide whether a literal captured frame storage
// (§5.3a). One definition, two readers.

$decl pstrs $specialize P.list ""

$decl mem_pstr $func ($decl xs pstrs.node, $decl x "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head, x)) true ($call mem_pstr (xs.tail, x)),
  $case xs false
)

$decl name_text $func ($decl n proto_node) $match n (
  $case {$prop tag "name"} n.text,
  $case n ""
)

$decl operand $func ($decl n proto_node, $decl i 0) $match n (
  $case {$prop tag "form"} ($call nodes.nth (n.operands, i)),
  $case n ($call n_err ("no operand", 0, 0))
)

$decl is_kw $func ($decl n proto_node, $decl k "") $match n (
  $case {$prop tag "form"} ($call eq_str (n.keyword, k)),
  $case n false
)

$fwd free_names

$decl free_names_list $func ($decl xs nodes.node, $decl acc pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call free_names_list (xs.tail, $call free_names (xs.head, acc)),
  $case xs acc
)

// Every name *mentioned*. Naive on purpose: lowering wants exactly this, since
// over-capturing costs a word and no correctness, and inference subtracts the
// bound names below.
$decl free_names $func ($decl n proto_node, $decl acc pstrs.node) $match n (
  $case {$prop tag "name"}
    $if ($call mem_pstr (acc, n.text)) acc ($call pstrs.cons (n.text, acc)),
  // §7.6: `$alloc` draws from the `allocator` in lexical scope, so it reads that name
  // although it never spells it — and a closure that allocates captures it.
  $case {$prop tag "form"}
    $call free_names_list (n.operands,
        $if ($call eq_str (n.keyword, "alloc"))
            ($if ($call mem_pstr (acc, "allocator")) acc ($call pstrs.cons ("allocator", acc)))
            acc),
  $case {$prop tag "group"} ($call free_names_list (n.items, acc)),
  $case {$prop tag "block"} ($call free_names_list (n.items, acc)),
  $case {$prop tag "proj_name"}  ($call free_names (n.target, acc)),
  $case {$prop tag "proj_index"} ($call free_names (n.target, acc)),
  $case n acc
)

// DEFER.md: whether `n` holds a `$new` block literal with a `$defer` whose deferrals outlive
// where `n` stands — one not inside a `$func`, which is another activation, nor inside a
// block projected on the spot, which runs them at its own end. At a file's top level those
// are the program's, so lowering takes such an item through a block item's owner walk.
$fwd storage_defers
$decl storage_defers_list $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"}
    $if ($call storage_defers (xs.head)) true ($call storage_defers_list (xs.tail)),
  $case xs false
)
$decl defer_item $func ($decl xs nodes.node) $match xs (
  $case {$prop tag "cons"} $if ($call is_kw (xs.head, "defer")) true ($call defer_item (xs.tail)),
  $case xs false
)
$decl lit_defers $func ($decl n proto_node) $match n (
  $case {$prop tag "block"} ($call defer_item (n.items)),
  $case n false
)
$decl is_block_lit $func ($decl n proto_node) $match n ($case {$prop tag "block"} true, $case n false)
// A `$func`'s body and a `$template`'s are not evaluated where they are written (§4.9), so
// storage in either is not this item's: a top-level `$template` whose body is
// `$new { … $defer … }` was lowered as top-level storage and lost the template.
$decl storage_defers $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($or $call eq_str (n.keyword, "func") $call eq_str (n.keyword, "template")) false
   ($if ($and $call eq_str (n.keyword, "new") $call lit_defers ($call operand (n, 0))) true
        ($call storage_defers_list (n.operands))),
  $case {$prop tag "block"}      ($call storage_defers_list (n.items)),
  $case {$prop tag "group"}      ($call storage_defers_list (n.items)),
  $case {$prop tag "proj_name"}
    $if ($call is_block_lit (n.target)) false ($call storage_defers (n.target)),
  $case {$prop tag "proj_index"} ($call storage_defers (n.target)),
  $case n false
)

$decl bound_group_list $func ($decl xs nodes.node, $decl acc pstrs.node) $match xs (
  $case {$prop tag "cons"} {
    $decl nm $call name_text (xs.head)
    $decl a2 $if ($or $call eq_str (nm, "") $call mem_pstr (acc, nm))
                 acc
                 ($call pstrs.cons (nm, acc))
    $decl ret  $call bound_group_list (xs.tail, a2)
  }.ret,
  $case xs acc
)

// A group of names, for `$template (A, B)` — and nothing for anything else.
$decl bound_group $func ($decl n proto_node, $decl acc pstrs.node) $match n (
  $case {$prop tag "group"} ($call bound_group_list (n.items, acc)),
  $case n acc
)

$fwd bound_names

$decl bound_names_list $func ($decl xs nodes.node, $decl acc pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call bound_names_list (xs.tail, $call bound_names (xs.head, acc)),
  $case xs acc
)

// Every name *bound* by a binder anywhere inside. Collected without regard to
// scope nesting, which is the one imprecision: a name both captured and
// shadowed deeper in is dropped from the capture set. That direction is a
// missed capture rather than a wrongly rejected program, which is the right
// way round for a check that would otherwise reject valid code.
$decl bound_names $func ($decl n proto_node, $decl acc pstrs.node) $match n (
  $case {$prop tag "form"} {
    $decl k n.keyword
    // §4.1/§4.10: these name their first operand. §4.7's `$case` binds its
    // pattern when the pattern is a bare name, and §4.9's `$template` binds
    // its generics.
    $decl binds $if ($or $call eq_str (k, "decl")
                     $or $call eq_str (k, "prop")
                     $or $call eq_str (k, "fwd") $call eq_str (k, "case")) true
                    ($call eq_str (k, "template"))
    $decl here $if binds {
      $decl nm $call name_text ($call operand (n, 0))
      $decl gs $if ($call eq_str (nm, ""))
          // A `$template`'s generics may be a group, and a `$case`
          // pattern may be anything — a non-name binds nothing.
          ($call bound_group ($call operand (n, 0), acc))
          ($if ($call mem_pstr (acc, nm)) acc ($call pstrs.cons (nm, acc)))
      $decl ret2 gs
    }.ret2
        acc
    $decl ret $call bound_names_list (n.operands, here)
  }.ret,
  $case {$prop tag "group"} ($call bound_names_list (n.items, acc)),
  $case {$prop tag "block"} ($call bound_names_list (n.items, acc)),
  $case n acc
)

// ------------------------------------------------- §4.9's compile-time generics
//
// "A generic whose value reaches a prop after specialization is a *compile-time
// generic*." Whether one does is a question about the template's source, so it is
// answered here, where the AST is, for both readers: inference and lowering each
// supply `rs`, the one thing they answer differently — given a `$specialize`'s
// target, which of that template's generics are compile-time, by position. An
// entry's `prop` is the prop the generic reaches, for the diagnostic at a site that
// passes it something that is not a constant; "" means not compile-time.

$decl ctg_ent   $func ($decl g "", $decl p "") { $decl gen g  $decl prop p }
$decl proto_ctg $call ctg_ent ("", "")
$decl ctgs      $specialize P.list proto_ctg

$decl ctg_prop $func ($decl xs ctgs.node, $decl g "") $match xs (
  $case {$prop tag "cons"} $if ($call eq_str (xs.head.gen,
      g)) xs.head.prop ($call ctg_prop (xs.tail, g)),
  $case xs ""
)

// Position by position: the prop each generic reaches, or "".
$decl ctg_mask $func ($decl gs pstrs.node, $decl xs ctgs.node, $decl acc pstrs.node) $match gs (
  $case {$prop tag "cons"} $call ctg_mask (gs.tail, xs, $call pstrs.cons ($call ctg_prop (xs,
      gs.head), acc)),
  $case gs ($call pstrs.reverse (acc, pstrs.nil))
)

$decl pstrs_without $func ($decl xs pstrs.node, $decl drop pstrs.node,
    $decl acc pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call pstrs_without (xs.tail, drop,
        $if ($call mem_pstr (drop, xs.head)) acc ($call pstrs.cons (xs.head, acc))),
  $case xs ($call pstrs.reverse (acc, pstrs.nil))
)

// What a block binds directly — the scope a generic of the same name stops at.
$decl block_binders $func ($decl xs nodes.node, $decl acc pstrs.node) $match xs (
  $case {$prop tag "cons"}
    $call block_binders (xs.tail,
        $if ($or $call is_kw (xs.head, "decl") $or $call is_kw (xs.head, "prop")
                                                    $call is_kw (xs.head, "fwd"))
            ($call pstrs.cons ($call name_text ($call operand (xs.head, 0)), acc)) acc),
  $case xs acc
)

// A `$func`'s parameters: one `$decl`, or a group of them (§3.4).
$decl param_binders $func ($decl n proto_node) $match n (
  $case {$prop tag "group"} ($call block_binders (n.items, pstrs.nil)),
  $case {$prop tag "form"}  ($call block_binders ($call nodes.cons (n, nodes.nil), pstrs.nil)),
  $case n pstrs.nil
)

$decl generic_binders $func ($decl n proto_node) $match n (
  $case {$prop tag "name"} ($call pstrs.cons (n.text, pstrs.nil)),
  $case n ($call bound_group (n, pstrs.nil))
)

$decl group_list $func ($decl n proto_node) $match n (
  $case {$prop tag "group"} ($call nodes.val (n.items)),
  $case n ($call nodes.cons (n, nodes.nil))
)

$decl proto_resolver $func ($decl x proto_node) pstrs.node

$fwd ct_reads

$decl ct_reads_list $func ($decl xs nodes.node, $decl gs pstrs.node, $decl pn "",
                           $decl rs proto_resolver, $decl acc ctgs.node) $match xs (
  $case {$prop tag "cons"}
    $call ct_reads_list (xs.tail, gs, pn, rs, $call ct_reads (xs.head, gs, pn, rs, acc)),
  $case xs acc
)

// A `$specialize`'s arguments, against the callee's mask: an argument for a
// compile-time generic of the callee is read for its value; any other is read for
// its type alone, which is static, so it reaches nothing.
$decl ct_spec_args $func ($decl xs nodes.node, $decl mask pstrs.node, $decl gs pstrs.node,
                          $decl pn "", $decl rs proto_resolver, $decl acc ctgs.node) $match xs (
  $case {$prop tag "cons"} $match mask (
    $case {$prop tag "cons"}
      $call ct_spec_args (xs.tail, mask.tail, gs, pn, rs,
          $if ($call eq_str (mask.head, "")) acc ($call ct_reads (xs.head, gs, pn, rs, acc))),
    $case mask acc),
  $case xs acc
)

// The generics a prop initializer reads in an *evaluated* position (§4.10's
// constant expressions). Type-only positions (§5.7) and a `$func`'s body read
// nothing here; a nested prop is found by `ct_walk`, not by this.
$decl ct_reads $func ($decl n proto_node, $decl gs pstrs.node, $decl pn "",
                      $decl rs proto_resolver, $decl acc ctgs.node) $match n (
  $case {$prop tag "name"}
    $if ($and $call mem_pstr (gs, n.text)
              $call eq_str ($call ctg_prop (acc, n.text),
            "")) ($call ctgs.cons ($call ctg_ent (n.text, pn), acc)) acc,
  $case {$prop tag "proj_name"}  ($call ct_reads (n.target, gs, pn, rs, acc)),
  $case {$prop tag "proj_index"} ($call ct_reads (n.target, gs, pn, rs, acc)),
  $case {$prop tag "group"} ($call ct_reads_list (n.items, gs, pn, rs, acc)),
  $case {$prop tag "form"} {
    $decl k n.keyword
    $decl ret $if ($call eq_str (k, "union"))
        // §4.8a: the first member is the value; the rest are type-only.
        ($call ct_reads ($call nodes.nth ($call group_list ($call operand (n, 0)), 0), gs, pn, rs,
            acc))
      ($if ($call eq_str (k, "overload"))
        ($call ct_reads_list ($call group_list ($call operand (n, 0)), gs, pn, rs, acc))
      ($if ($call eq_str (k, "specialize")) {
        $decl mask $call rs ($call operand (n, 0))
        $decl args $if ($call eq_int ($call pstrs.length (mask, 0), 1))
            ($call nodes.cons ($call operand (n, 1), nodes.nil))
            ($call group_list ($call operand (n, 1)))
        $decl ret2 $call ct_spec_args (args, mask, gs, pn, rs, acc)
      }.ret2
      ($if ($or $or $call eq_str (k, "impl") $call eq_str (k, "override")
                $call eq_str (k, "traitsof"))
        ($call ct_reads_list (n.operands, gs, pn, rs, acc))
        acc)))
  }.ret,
  $case n acc
)

$fwd ct_walk

$decl ct_walk_list $func ($decl xs nodes.node, $decl gs pstrs.node, $decl rs proto_resolver,
                          $decl acc ctgs.node) $match xs (
  $case {$prop tag "cons"} $call ct_walk_list (xs.tail, gs, rs, $call ct_walk (xs.head, gs, rs, acc)),
  $case xs acc
)

// Every `$prop` in the body, at any depth — a block literal inside a `$decl` or a
// `$func` has a type that depends on its props too. A binder of the same name ends
// a generic's scope; without that the scan would demand a constant for a generic a
// prop never reads, which rejects a valid program.
$decl ct_walk $func ($decl n proto_node, $decl gs pstrs.node, $decl rs proto_resolver,
                     $decl acc ctgs.node) $match n (
  $case {$prop tag "form"} {
    $decl k n.keyword
    $decl ret $if ($call eq_str (k, "prop")) {
      $decl init $call operand (n, 1)
      $decl a1   $call ct_reads (init, gs, $call name_text ($call operand (n, 0)), rs, acc)
      $decl ret2 $call ct_walk (init, gs, rs, a1)
    }.ret2
      ($if ($call eq_str (k, "func"))
        ($call ct_walk_list (n.operands,
             $call pstrs_without (gs, $call param_binders ($call operand (n, 0)),
                 pstrs.nil), rs, acc))
      ($if ($call eq_str (k, "template"))
        ($call ct_walk ($call operand (n, 1),
             $call pstrs_without (gs, $call generic_binders ($call operand (n, 0)),
                 pstrs.nil), rs, acc))
        ($call ct_walk_list (n.operands, gs, rs, acc))))
  }.ret,
  $case {$prop tag "block"}
    $call ct_walk_list (n.items,
        $call pstrs_without (gs, $call block_binders (n.items, pstrs.nil), pstrs.nil), rs, acc),
  $case {$prop tag "group"} ($call ct_walk_list (n.items, gs, rs, acc)),
  $case {$prop tag "proj_name"}  ($call ct_walk (n.target, gs, rs, acc)),
  $case {$prop tag "proj_index"} ($call ct_walk (n.target, gs, rs, acc)),
  $case n acc
)

$decl ct_generics $func ($decl body proto_node, $decl gs pstrs.node, $decl rs proto_resolver)
  $call ct_walk (body, gs, rs, ctgs.nil)

// A literal's part of §4.9's memo key, "" for anything that is not a literal. The
// value of a compile-time generic joins the key, and the two passes must spell it
// the same way, because the key is what every identity in the body is minted from.
$decl lit_key $func ($decl n proto_node) $match n (
  $case {$prop tag "int"}  ($call concat ("i", $call int_to_str (n.value))),
  $case {$prop tag "str"}  ($call concat ("s", n.text)),
  $case {$prop tag "bool"} ($if n.value "true" "false"),
  $case {$prop tag "unit"} "()",
  $case n ""
)

// §4.14: "Names are logical. The build program supplies the resolver (search roots and
// an explicit name→file map)." A name resolves against `base` — the entry file's
// directory, as it always has — and then against each library root in order, and the
// first that names a file is the module. When none does, the answer is `base`'s path, so
// a missing module is reported exactly where and as it was. Shared, because a module's
// resolved path is its identity in both passes (§4.14: "all imports of the same resolved
// file yield the same module"), and with no roots it reads nothing.
//
// The joined path is normalised as text — a `.` segment dropped, `dir/..` folded — because
// it is that identity: `./inner` and `inner` name one file, and keyed as written they were
// two modules, each initialised, and two outputs defining one module's functions.
$decl seg_push $func ($decl st pstrs.node, $decl s "")
  $if ($or $call eq_str (s, "") $call eq_str (s, ".")) st
 ($if ($call eq_str (s, "..")) $match st (
       $case {$prop tag "cons"}
         $if ($call eq_str (st.head, "..")) ($call pstrs.cons (s, st)) ($call pstrs.val (st.tail)),
       $case st ($call pstrs.cons (s, st)))
      ($call pstrs.cons (s, st)))
$decl segs_of $func ($decl p "", $decl i 0, $decl from 0, $decl st pstrs.node)
  $if ($call eq_int (i, $call len (p))) ($call seg_push (st, $call slice (p, from, i)))
      ($if ($call eq_int ($call byte (p, i), 47))
           ($call segs_of (p, $call add (i, 1), $call add (i, 1),
                $call seg_push (st, $call slice (p, from, i))))
           ($call segs_of (p, $call add (i, 1), from, st)))
// Newest first in, oldest first out (`up`), then `/` between them newest first again, which
// `P.join_chunks` joins once. Folding pairs through `concat` copied the path per segment.
$decl segs_sep $func ($decl up pstrs.node, $decl acc pstrs.node, $decl first P.boolean)
    $match up (
  $case {$prop tag "cons"}
    $call segs_sep ($call pstrs.val (up.tail),
        $call pstrs.cons (up.head, $if first acc ($call pstrs.cons ("/", acc))), false),
  $case up acc
)
$decl norm_path $func ($decl p "") {
  $decl abs $if ($call lt (0, $call len (p))) ($call eq_int ($call byte (p, 0), 47)) false
  $decl up  $call pstrs.rev_free ($call segs_of (p, 0, 0, pstrs.nil), pstrs.nil)
  $decl ps  $call segs_sep (up, $if abs ($call pstrs.cons ("/", pstrs.nil)) pstrs.nil, true)
  $decl ret $call P.join_chunks ($call pstrs.val (ps))
  $decl fu  $call pstrs.free (up)
  $decl fp  $call pstrs.free (ps)
}.ret
$decl join_path $func ($decl dir "", $decl nm "")
  $call norm_path ($if ($call eq_str (dir, "")) ($call concat (nm, ".mpl"))
      ($call concat (dir, $call concat ("/", $call concat (nm, ".mpl")))))

$decl is_file $func ($decl path "") {
  $decl r   $call read_file (path)
  $decl ret $match r ($case {$prop tag "some"} true, $case r false)
}.ret

$decl resolve_in $func ($decl roots pstrs.node, $decl nm "", $decl dflt "") $match roots (
  $case {$prop tag "cons"} {
    $decl p   $call join_path (roots.head, nm)
    $decl ret $if ($call is_file (p)) p ($call resolve_in ($call pstrs.val (roots.tail), nm, dflt))
  }.ret,
  $case roots dflt
)

$decl resolve_import $func ($decl base "", $decl roots pstrs.node, $decl nm "") {
  $decl here $call join_path (base, nm)
  $decl ret  $if ($or $call pstrs.is_nil (roots) $call is_file (here))
                 here
                 ($call resolve_in (roots, nm, here))
}.ret

// §4.14 and BUILD.md's B1, the one resolver both passes call, so they cannot resolve a name
// two ways. `from` is the importing file's directory, `base` the entry's, and `rs` the
// resolver: search roots, and map entries written `name\tpath` (a tab, which no directory
// worth naming holds). A name beginning `./` or `../` is a path from `from`, which no map
// overrides: it names a file, not a role. Any other is logical — the map's entry for it,
// then `base`, then each root in order. A map's path is from the working directory and,
// like a name, without `.mpl`.
$decl starts_with $func ($decl s "", $decl p "")
  $if ($call lt ($call len (s), $call len (p))) false
      ($call eq_str ($call slice (s, 0, $call len (p)), p))
$decl is_relative $func ($decl nm "")
  $if ($call starts_with (nm, "./")) true ($call starts_with (nm, "../"))
$decl tab_in $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call eq_int ($call byte (s, i), 9)) i ($call tab_in (s, $call add (i, 1)))) -1
$decl map_path $func ($decl rs pstrs.node, $decl nm "") $match rs (
  $case {$prop tag "cons"} {
    $decl t   $call tab_in (rs.head, 0)
    $decl hit $if ($call lt (t, 0)) false ($call eq_str ($call slice (rs.head, 0, t), nm))
    $decl ret $if hit ($call slice (rs.head, $call add (t, 1), $call len (rs.head)))
                  ($call map_path ($call pstrs.val (rs.tail), nm))
  }.ret,
  $case rs ""
)
$decl roots_of $func ($decl rs pstrs.node, $decl acc pstrs.node) $match rs (
  $case {$prop tag "cons"}
    $call roots_of ($call pstrs.val (rs.tail),
        $if ($call lt ($call tab_in (rs.head, 0), 0)) ($call pstrs.cons (rs.head, acc)) acc),
  $case rs ($call pstrs.reverse (acc, pstrs.nil))
)
$decl resolve_from $func ($decl from "", $decl base "", $decl rs pstrs.node, $decl nm "")
  $if ($call is_relative (nm)) ($call join_path (from, nm)) {
    $decl m    $call map_path (rs, nm)
    $decl ret2 $if ($call eq_str (m, "")) ($call resolve_import (base, $call roots_of (rs,
                   pstrs.nil), nm))
                   ($call join_path ("", m))
  }.ret2

// §4.9's application inference: where each generic of a `$func`-bodied template is read
// from. "Inference matches the shape of each parameter default one level deep" — a
// default that is exactly `T` makes `T` that argument's type (`kind` 0); a default that
// is a `$func` literal whose parameter defaults or body are exactly `T` makes it the
// corresponding parameter type (`kind` 1, `pos` its index) or result type (`kind` 2)
// of the argument's function type. The first in parameter order wins, and the call is
// checked against the rest. `arg` is -1 when nothing names the generic. Shared, so the
// two passes infer the same generics and so build the same memo key.
//
// `kind` 3 reaches into a union: a default that is a `$union` of block literals, one with a
// field `$decl f T` — `{ $prop tag "ok" $decl v T }` — makes `T` the type of field `f` in
// the argument's members (`fld` is `f`). One level into the union, as the rest is one level
// into a `$func`; several members carrying `f` at different types is ambiguous, and the
// passes report it rather than choose.
$decl app_src $func ($decl a -1, $decl k 0, $decl j 0, $decl f "")
  { $decl arg a  $decl kind k  $decl pos j  $decl fld f }
$decl proto_app_src $call app_src (-1, 0, 0, "")
$decl app_srcs      $specialize P.list proto_app_src

$decl app_items $func ($decl n proto_node) $match n (
  $case {$prop tag "group"} ($call nodes.val (n.items)),
  $case {$prop tag "unit"}  nodes.nil,
  $case n ($call nodes.cons (n, nodes.nil))
)

$decl is_named $func ($decl n proto_node, $decl g "") $match n (
  $case {$prop tag "name"} ($call eq_str (n.text, g)),
  $case n false
)

// The default of a `$decl` parameter, or unit for anything else.
$decl param_default $func ($decl d proto_node)
  $if ($call is_kw (d, "decl")) ($call operand (d, 1)) ($call n_unit (0, 0))

// Which parameter of a `$func` literal is defaulted to exactly `g`, or -1.
$decl app_in_params $func ($decl ps nodes.node, $decl g "", $decl j 0) $match ps (
  $case {$prop tag "cons"}
    $if ($call is_named ($call param_default (ps.head), g)) j
        ($call app_in_params ($call nodes.val (ps.tail), g, $call add (j, 1))),
  $case ps -1
)

// The field of a block literal that is declared exactly `g`, or "".
$decl field_named $func ($decl xs nodes.node, $decl g "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_kw (xs.head, "decl") $call is_named ($call operand (xs.head, 1), g))
        ($call name_text ($call operand (xs.head, 0)))
        ($call field_named ($call nodes.val (xs.tail), g)),
  $case xs ""
)
$decl member_field $func ($decl ms nodes.node, $decl g "") $match ms (
  $case {$prop tag "cons"} {
    $decl m    ms.head
    $decl f    $match m ($case {$prop tag "block"} ($call field_named ($call nodes.val (m.items), g)),
                         $case m "")
    $decl ret2 $if ($call eq_str (f, "")) ($call member_field ($call nodes.val (ms.tail), g)) f
  }.ret2,
  $case ms ""
)
// A `$union` default's member field declared exactly `g`, or "".
$decl union_field $func ($decl df proto_node, $decl g "")
  $if ($call is_kw (df, "union")) ($call member_field ($call app_items ($call operand (df, 0)), g))
      ""

$decl app_find $func ($decl ps nodes.node, $decl g "", $decl i 0) $match ps (
  $case {$prop tag "cons"} {
    $decl df  $call param_default (ps.head)
    $decl uf  $call union_field (df, g)
    $decl fj  $if ($call is_kw (df, "func"))
                  ($call app_in_params ($call app_items ($call operand (df, 0)), g, 0)) -1
    $decl fr  $if ($call is_kw (df, "func")) ($call is_named ($call operand (df, 1), g)) false
    $decl ret $if ($call is_named (df, g)) ($call app_src (i, 0, 0))
                  ($if ($call lt (-1, fj)) ($call app_src (i, 1, fj))
                  ($if fr ($call app_src (i, 2, 0))
                  ($if ($call not ($call eq_str (uf, ""))) ($call app_src (i, 3, 0, uf))
                       ($call app_find ($call nodes.val (ps.tail), g, $call add (i, 1))))))
  }.ret,
  $case ps ($call app_src (-1, 0, 0))
)

// One source per generic, in the generics' order. `fnb` is the template's `$func` body.
$decl app_sources $func ($decl fnb proto_node, $decl gs pstrs.node, $decl acc app_srcs.node)
  $match gs (
    $case {$prop tag "cons"}
      $call app_sources (fnb, $call pstrs.val (gs.tail), $call app_srcs.cons (
          $call app_find ($call app_items ($call operand (fnb, 0)), gs.head, 0), acc)),
    $case gs ($call app_srcs.reverse (acc, app_srcs.nil))
  )

// A compile-time generic bound to a literal is replaced by the literal, everywhere
// its scope reaches. That is the substitution §4.9 says it is not — "by reference,
// never textual" — made safe by what a literal is: evaluating one has no effect, so
// once or at every mention is the same program. It is what puts the *value* in the
// type: `$prop tag N` becomes `$prop tag "circle"`, a scalar prop, which both
// passes then read the same way.
$fwd subst_lit

$decl subst_lits $func ($decl xs nodes.node, $decl nm "", $decl lit proto_node,
    $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call subst_lits (xs.tail, nm, lit, $call nodes.cons ($call subst_lit (xs.head, nm, lit), acc)),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)

$decl subst_lit $func ($decl n proto_node, $decl nm "", $decl lit proto_node) $match n (
  $case {$prop tag "name"} $if ($call eq_str (n.text, nm)) lit n,
  $case {$prop tag "proj_name"}
    $call n_projn ($call subst_lit (n.target, nm, lit), n.field, n.line, n.col),
  $case {$prop tag "proj_index"}
    $call n_proji ($call subst_lit (n.target, nm, lit), n.index, n.line, n.col),
  $case {$prop tag "group"} ($call n_group ($call subst_lits (n.items, nm, lit, nodes.nil), n.line,
      n.col)),
  $case {$prop tag "block"}
    $if ($call mem_pstr ($call block_binders (n.items, pstrs.nil), nm)) n
        ($call n_block ($call subst_lits (n.items, nm, lit, nodes.nil), n.line, n.col)),
  $case {$prop tag "form"}
    $if ($or $and $call eq_str (n.keyword, "func")
                  $call mem_pstr ($call param_binders ($call operand (n, 0)), nm)
             $and $call eq_str (n.keyword, "template")
                  $call mem_pstr ($call generic_binders ($call operand (n, 0)), nm))
        n
        ($call n_form (n.keyword, $call subst_lits (n.operands, nm, lit, nodes.nil), n.line,
            n.col)),
  $case n n
)

// ------------------------------------------------ §4.12a's `$override` of a template
//
// The template case splices: the override's props take the places of the body's props of
// the same names, and the body is then typed and lowered as one block in which the replaced
// members never appear — so a member the override replaces is never typed at an argument it
// was not written for, and the body's other members reach the replacement. Both passes ask
// for the same rewrite, so it is here.
//
// The override's names resolve where it is written, though, and the body's where the
// template is. So every name the override mentions that is not one of the body's own members
// is renamed to `$o:<name>`, which no identifier can be (§2.1: none starts with `$`), and
// each pass binds the renamed names to what they meant at the `$override`. The walk keeps
// scope: a name the override binds itself — a parameter, a `$decl`, a generic — is left
// alone wherever that binding reaches, and a binder is never renamed.
//
// An `$override` of a template that is itself one renames at the next level: `$o:` once per
// override, so `$o:x` and `$o:$o:x` are the names two levels of overrides gave `x`, and the
// two never meet.
$decl ov_hidden_at $func ($decl nm "", $decl d 1)
  $if ($call lt (d, 1)) nm ($call concat ("$o:", $call ov_hidden_at (nm, $call sub (d, 1))))
$decl ov_hidden $func ($decl nm "") $call ov_hidden_at (nm, 1)
// The name a renamed one stands for, at any level, or the name itself.
$decl ov_plain $func ($decl nm "")
  $if ($call lt ($call len (nm), 3)) nm
      ($if ($call eq_str ($call slice (nm, 0, 3), "$o:"))
           ($call ov_plain ($call slice (nm, 3, $call len (nm)))) nm)

// A `$template`'s generics, bare or as `$decl`s carrying a bound (§4.9).
$decl ov_generics $func ($decl n proto_node) $match n (
  $case {$prop tag "group"} ($call block_binders (n.items, $call bound_group (n, pstrs.nil))),
  $case {$prop tag "form"}  ($call block_binders ($call nodes.cons (n, nodes.nil), pstrs.nil)),
  $case n ($call generic_binders (n))
)

$fwd ov_rename
$decl ov_renames $func ($decl xs nodes.node, $decl ns pstrs.node, $decl acc nodes.node,
                        $decl d 1) $match xs (
  $case {$prop tag "cons"}
    $call ov_renames (xs.tail, ns, $call nodes.cons ($call ov_rename (xs.head, ns, d), acc), d),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
// A form's operands after the first, which a binder names.
$decl ov_rest $func ($decl xs nodes.node, $decl ns pstrs.node, $decl d 1) $match xs (
  $case {$prop tag "cons"}
    ($call nodes.cons (xs.head, $call ov_renames (xs.tail, ns, nodes.nil, d))),
  $case xs xs
)
$decl ov_rename $func ($decl n proto_node, $decl ns pstrs.node, $decl d 1) $match n (
  $case {$prop tag "name"}
    $if ($call mem_pstr (ns, n.text)) ($call n_name ($call ov_hidden_at (n.text, d), n.line, n.col))
        n,
  $case {$prop tag "proj_name"}
    $call n_projn ($call ov_rename (n.target, ns, d), n.field, n.line, n.col),
  $case {$prop tag "proj_index"}
    $call n_proji ($call ov_rename (n.target, ns, d), n.index, n.line, n.col),
  $case {$prop tag "group"} ($call n_group ($call ov_renames (n.items, ns, nodes.nil, d), n.line,
      n.col)),
  $case {$prop tag "block"}
    $call n_block ($call ov_renames (n.items,
        $call pstrs_without (ns, $call block_binders (n.items, pstrs.nil), pstrs.nil), nodes.nil,
        d),
        n.line, n.col),
  $case {$prop tag "form"} {
    $decl k    n.keyword
    $decl ops  $call nodes.val (n.operands)
    $decl inner $if ($call eq_str (k, "func"))
                    ($call pstrs_without (ns, $call param_binders ($call operand (n, 0)),
                        pstrs.nil))
                    ($if ($call eq_str (k, "template"))
                         ($call pstrs_without (ns, $call ov_generics ($call operand (n, 0)),
                             pstrs.nil))
                         ns)
    $decl binds $if ($or $call eq_str (k, "decl") $call eq_str (k, "prop"))
                    true
                    ($call eq_str (k, "fwd"))
    $decl ret  $if binds ($call n_form (k, $call ov_rest (ops, ns, d), n.line, n.col))
        ($if ($or $call eq_str (k, "func") $call eq_str (k, "template"))
             ($call n_form (k, $call nodes.cons ($call ov_rename ($call operand (n, 0), ns, d),
                 $call nodes.cons ($call ov_rename ($call operand (n, 1), inner, d), nodes.nil)),
                 n.line, n.col))
             ($call n_form (k, $call ov_renames (ops, ns, nodes.nil, d), n.line, n.col)))
  }.ret,
  $case n n
)

// The names `ov_rename` renames: every one the override mentions, less the body's members.
$decl ov_names $func ($decl body nodes.node, $decl ov nodes.node)
  $call pstrs_without ($call free_names_list (ov, pstrs.nil),
      $call block_binders (body, pstrs.nil), pstrs.nil)

// The `$prop` named `nm` among `xs`, or the unit node.
$decl prop_item $func ($decl xs nodes.node, $decl nm "") $match xs (
  $case {$prop tag "cons"}
    $if ($and $call is_kw (xs.head, "prop")
              $call eq_str ($call name_text ($call operand (xs.head, 0)), nm))
        xs.head ($call prop_item (xs.tail, nm)),
  $case xs ($call n_unit (0, 0))
)
$decl is_unit_node $func ($decl n proto_node) $match n ($case {$prop tag "unit"} true, $case n false)

// The body's items with each prop the override names replaced in place.
$decl ov_splice $func ($decl body nodes.node, $decl ov nodes.node, $decl acc nodes.node)
  $match body (
    $case {$prop tag "cons"} {
      $decl it  body.head
      $decl rp  $if ($call is_kw (it, "prop"))
                    ($call prop_item (ov, $call name_text ($call operand (it, 0))))
                    ($call n_unit (0, 0))
      $decl ret $call ov_splice (body.tail, ov,
                    $call nodes.cons ($if ($call is_unit_node (rp)) it rp, acc))
    }.ret,
    $case body ($call nodes.reverse (acc, nodes.nil))
  )

// Both passes key what they record about a node by the file it is typed in and its span —
// §4.9's identities, `$alloc`'s allocator, an overload's choice — and a spliced body is
// typed in one file, the override's, although its items were written in two. So the base's
// items are moved `ov_shift` lines down, past any line a file has, where nothing of the
// override's can share a key with them; a diagnostic there is the base's file's, at the
// line less the shift (`ov_far`, `ov_line`).
//
// An `$override` of such a template shifts again, so a line's *depth* — how many shifts it
// took — says which file it was written in: 0 the overriding one, 1 the template it
// overrode, and so on. A spliced template keeps those files, nearest first, as one string
// (`ov_chain`), since it travels as one wherever a template's file does.
$decl ov_shift 1000000
$decl ov_depth $func ($decl line 0) $call div (line, ov_shift)
$decl ov_far   $func ($decl line 0) $call lt ($call sub (ov_shift, 1), line)
$decl ov_line  $func ($decl line 0) $call sub (line, $call mul ($call ov_depth (line), ov_shift))
$decl ov_sep   "\u{1}"
$decl ov_sep_b $call byte (ov_sep, 0)
// The chain of a template made by overriding one at `file` whose own chain is `chain`.
$decl ov_chain $func ($decl file "", $decl chain "")
  $if ($call eq_str (chain, "")) file ($call concat (file, $call concat (ov_sep, chain)))
// How many files a chain holds, which is how many overrides made the template.
$decl ov_count_at $func ($decl s "", $decl i 0, $decl acc 0)
  $if ($call lt (i, $call len (s)))
      ($call ov_count_at (s, $call add (i, 1),
          $if ($call eq_int ($call byte (s, i), ov_sep_b)) ($call add (acc, 1)) acc))
      acc
$decl ov_levels $func ($decl chain "")
  $if ($call eq_str (chain, "")) 0 ($call add (1, $call ov_count_at (chain, 0, 0)))
// The `k`th file of a chain from `i` on, counting from 1.
$decl ov_nth_at $func ($decl s "", $decl k 1, $decl i 0, $decl start 0)
  $if ($call not ($call lt (i, $call len (s)))) ($call slice (s, start, i))
      ($if ($call eq_int ($call byte (s, i), ov_sep_b))
           ($if ($call eq_int (k, 1)) ($call slice (s, start, i))
                ($call ov_nth_at (s, $call sub (k, 1), $call add (i, 1), $call add (i, 1))))
           ($call ov_nth_at (s, k, $call add (i, 1), start)))
// The file a line at `line` was written in: `own` at depth 0, the chain's otherwise.
$decl ov_file $func ($decl chain "", $decl own "", $decl line 0)
  $if ($call ov_far (line)) ($call ov_nth_at (chain, $call ov_depth (line), 0, 0)) own

$fwd shift_node
$decl shift_nodes $func ($decl xs nodes.node, $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"}
    $call shift_nodes (xs.tail, $call nodes.cons ($call shift_node (xs.head), acc)),
  $case xs ($call nodes.reverse (acc, nodes.nil))
)
$decl shift_node $func ($decl n proto_node) {
  $decl l   $call add (n.line, ov_shift)
  $decl ret $match n (
      $case {$prop tag "int"}        ($call n_int (n.value, l, n.col)),
      $case {$prop tag "float"}      ($call n_float (n.text, l, n.col)),
      $case {$prop tag "str"}        ($call n_str (n.text, l, n.col)),
      $case {$prop tag "bool"}       ($call n_bool (n.value, l, n.col)),
      $case {$prop tag "name"}       ($call n_name (n.text, l, n.col)),
      $case {$prop tag "unit"}       ($call n_unit (l, n.col)),
      $case {$prop tag "error"}      ($call n_err (n.msg, l, n.col)),
      $case {$prop tag "group"}      ($call n_group ($call shift_nodes (n.items, nodes.nil), l, n.col)),
      $case {$prop tag "block"}      ($call n_block ($call shift_nodes (n.items, nodes.nil), l, n.col)),
      $case {$prop tag "proj_name"}  ($call n_projn ($call shift_node (n.target), n.field, l, n.col)),
      $case {$prop tag "proj_index"} ($call n_proji ($call shift_node (n.target), n.index, l, n.col)),
      $case {$prop tag "form"}
        ($call n_form (n.keyword, $call shift_nodes (n.operands, nodes.nil), l, n.col))
    )
}.ret

// The spliced body: the base's items shifted, with the renamed override's in place of the
// props they name, under the base body's own span shifted with them.
$decl ov_body $func ($decl body proto_node, $decl ov nodes.node, $decl ns pstrs.node,
                     $decl d 1) $match body (
  $case {$prop tag "block"}
    $call n_block ($call ov_splice ($call shift_nodes (body.items, nodes.nil),
        $call ov_renames (ov, ns, nodes.nil, d), nodes.nil), $call add (body.line, ov_shift),
        body.col),
  $case body body
)

// ------------------------------------------------------------ §4.10's receiver
//
// The block a `$decl`'s initializer is, directly or through `$new`, `$alloc`, `$mut`,
// `$const`, `$impl` or `$override` — for those two the override, whose props are the ones
// the declaring name is the receiver of (§4.12, §4.12a) — or, for a constructor (§5.3a), the
// block its body makes. Anything else answers itself. Inference and lowering both ask, so
// the answer is here.
// A constructor's body: a `$new`, through `$mut` or `$const`. Only that body is a receiver's
// block — a body that computes in a block and answers it is a value, and has none.
$decl is_new_body $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($call eq_str (n.keyword, "new")) true
        ($if ($or $call eq_str (n.keyword, "mut") $call eq_str (n.keyword, "const"))
             ($call is_new_body ($call operand (n, 0))) false),
  $case n false
)
// The body of `n` when `n` is a constructor's `$func`, and `n` otherwise.
$decl ctor_of $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($and $call eq_str (n.keyword, "func") $call is_new_body ($call operand (n, 1)))
        ($call operand (n, 1))
        n,
  $case n n
)
$decl recv_target $func ($decl n0 proto_node) {
  $decl n   $call ctor_of (n0)
  $decl ret $match n (
    $case {$prop tag "form"}
      $if ($or $or $call eq_str (n.keyword, "new") $call eq_str (n.keyword, "alloc")
               $or $call eq_str (n.keyword, "mut") $call eq_str (n.keyword, "const"))
          ($call recv_target ($call operand (n, 0)))
          ($if ($call eq_str (n.keyword, "impl")) ($call recv_target ($call operand (n, 2)))
               ($if ($call eq_str (n.keyword, "override")) ($call recv_target ($call operand (n, 1)))
                    n)),
    $case n n
  )
}.ret

// The receiver's qualifier: mutable when the declaration reaches its block through
// `$mut`, read-only otherwise.
$decl recv_qual_go $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($call eq_str (n.keyword, "mut")) "mut"
        ($if ($or $or $call eq_str (n.keyword, "new") $call eq_str (n.keyword, "alloc")
                  $call eq_str (n.keyword, "const"))
             ($call recv_qual_go ($call operand (n, 0)))
             "const"),
  $case n "const"
)
$decl recv_qual $func ($decl n proto_node) $call recv_qual_go ($call ctor_of (n))

// Whether the block sits in storage, and which kind (§3.5): "alloc" through `$alloc`,
// "frame" through `$new`, "" for a value. A constructor's is "frame": its caller provides
// the storage, and frame storage is what every caller's can be used as (§5.3).
$decl recv_kind_go $func ($decl n proto_node) $match n (
  $case {$prop tag "form"}
    $if ($call eq_str (n.keyword, "alloc")) "alloc"
        ($if ($call eq_str (n.keyword, "new")) "frame"
             ($if ($or $call eq_str (n.keyword, "mut") $call eq_str (n.keyword, "const"))
                  ($call recv_kind_go ($call operand (n, 0))) "")),
  $case n ""
)
$decl recv_kind $func ($decl n proto_node) $call recv_kind_go ($call ctor_of (n))

$decl is_block $func ($decl n proto_node) $match n ($case {$prop tag "block"} true, $case n false)

// Does a member's body name the receiver? Its free names, less the ones the member itself
// binds — a parameter of the same name is not the receiver.
$decl names_recv $func ($decl init proto_node, $decl rn "")
  $if ($call eq_str (rn, "")) false
      ($if ($call mem_pstr ($call free_names (init, pstrs.nil), rn))
           ($call not ($call mem_pstr ($call bound_names (init, pstrs.nil), rn))) false)

// A module's name, which names its C functions, its output and every compile-time identity
// either pass mints in it (BUILD.md's B1): its path relative to the deepest of the entry's
// directory and the search roots that holds it, without `.mpl`, and with every byte a C
// identifier cannot hold made `_` — `rel_dir/rel_a.mpl` beside the entry is `rel_dir_rel_a`.
// A module under none of them is named by its basename. It is a function of the path and
// the resolver, never of who imported it, so a module's text is the same in every program
// built with that resolver; lowering refuses two files that come out with one name.
$decl name_under $func ($decl path "", $decl d "") {
  $decl nd  $call norm_path (d)
  $decl pre $if ($call eq_str (nd, "")) "" ($call concat (nd, "/"))
  $decl ret $if ($call eq_str (pre, ""))
      ($if ($or $call starts_with (path, "/") $call starts_with (path, "../")) -1 0)
      ($if ($call starts_with (path, pre)) ($call len (pre)) -1)
}.ret
$decl deepest_under $func ($decl path "", $decl ds pstrs.node, $decl best -1) $match ds (
  $case {$prop tag "cons"} {
    $decl k   $if ($call lt ($call tab_in (ds.head, 0), 0)) ($call name_under (path, ds.head)) -1
    $decl ret $call deepest_under (path, $call pstrs.val (ds.tail), $if ($call lt (best, k)) k best)
  }.ret,
  $case ds best
)
$decl ident_byte $func ($decl b 0)
  $if ($or $and $call lt (47, b) $call lt (b, 58)
       $or $and $call lt (64, b) $call lt (b, 91) $and $call lt (96, b) $call lt (b, 123))
      true
      ($call eq_int (b, 95))
$decl ident_ok $func ($decl s "", $decl i 0)
  $if ($call lt (i, $call len (s)))
      ($if ($call ident_byte ($call byte (s, i))) ($call ident_ok (s, $call add (i, 1))) false)
      true
$decl ident_of $func ($decl s "", $decl i 0, $decl acc "")
  $if ($call lt (i, $call len (s)))
      ($call ident_of (s, $call add (i, 1), $call concat (acc,
          $if ($call ident_byte ($call byte (s, i))) ($call slice (s, i, $call add (i, 1))) "_")))
      acc
$decl mod_name_of $func ($decl path "", $decl base "", $decl rs pstrs.node) {
  $decl np   $call norm_path (path)
  $decl n    $call len (np)
  $decl stem $if ($and $call lt (4, n)
                       $call eq_str ($call slice (np, $call sub (n, 4), n),
".mpl")) ($call slice (np, 0, $call sub (n, 4))) np
  $decl k    $call deepest_under (stem, $call pstrs.cons (base, rs), -1)
  $decl sl   $call P.last_slash (stem, 0, -1)
  $decl rel  $if ($call lt (k, 0)) ($call slice (stem, $call add (sl, 1), $call len (stem)))
                 ($call slice (stem, k, $call len (stem)))
  $decl ret  $if ($call ident_ok (rel, 0)) rel ($call ident_of (rel, 0, ""))
}.ret

// `mod_name` asked again for one file under one resolver answers what it answered: `ct_id`
// names every identity it mints by it, and working it out again — the path normalised, each
// root normalised and joined to it — was ~6 MB of a self-emit's garbage (PERF.md). Kept as
// pairs, newest first: a key `path\tbase\troot\t…\t`, then the name; no path holds a tab
// (`resolve_from`). A lookup allocates nothing: it compares slices of the key.
$decl mn_memo $mut $alloc pstrs.node
// Where `s` and its tab end in `k` from `i`, or -1 if they are not there.
$decl mn_part $func ($decl k "", $decl i 0, $decl s "") {
  $decl j   $call add (i, $call len (s))
  $decl ret $if ($and $call lt (j, $call len (k))
                $and $call eq_str ($call slice (k, i, j), s) $call eq_int ($call byte (k, j), 9))
                ($call add (j, 1)) -1
}.ret
$decl mn_roots $func ($decl k "", $decl i 0, $decl rs pstrs.node) $match rs (
  $case {$prop tag "cons"} {
    $decl j   $call mn_part (k, i, rs.head)
    $decl ret $if ($call lt (j, 0)) false ($call mn_roots (k, j, $call pstrs.val (rs.tail)))
  }.ret,
  $case rs $call eq_int (i, $call len (k))
)
$decl mn_hit $func ($decl k "", $decl path "", $decl base "", $decl rs pstrs.node) {
  $decl j1  $call mn_part (k, 0, path)
  $decl j2  $if ($call lt (j1, 0)) -1 ($call mn_part (k, j1, base))
  $decl ret $if ($call lt (j2, 0)) false ($call mn_roots (k, j2, rs))
}.ret
// The memo from the name of the pair whose key matches, or nil.
$decl mn_find $func ($decl xs pstrs.node, $decl path "", $decl base "", $decl rs pstrs.node)
    $match xs (
  $case {$prop tag "cons"} {
    $decl nx  $call pstrs.val (xs.tail)
    $decl ret $if ($call mn_hit (xs.head, path, base, rs)) nx $match nx (
        $case {$prop tag "cons"} $call mn_find ($call pstrs.val (nx.tail), path, base, rs),
        $case nx nx)
  }.ret,
  $case xs xs
)
$decl mn_key_parts $func ($decl rs pstrs.node, $decl acc pstrs.node) $match rs (
  $case {$prop tag "cons"}
    $call mn_key_parts ($call pstrs.val (rs.tail), $call pstrs.cons ("\t",
        $call pstrs.cons (rs.head, acc))),
  $case rs acc
)
// Keys naming a source position, made and matched (RECLAIM.md): `site_key` is
// `<file>:<line>:<col>` and `pos_key` `<line>:<col>`, each one allocation, its parts given
// back; `site_is` and `pos_is` say whether a key is one without making it. Lookups built a
// key only to compare it, through nested `concat`s, and every string on the way was garbage.
$decl str_free $func ($decl s "") $call raw_free ($call str_ptr (s))
$decl pos_key $func ($decl line 0, $decl col 0) {
  $decl a   $call int_to_str (line)
  $decl b   $call int_to_str (col)
  $decl xs  $array (a, ":", b)
  $decl ret $call concat_all (xs)
  $decl fr  $do ($call raw_free ($call array_ptr (xs)))
                ($do ($call str_free (a)) ($call str_free (b)))
}.ret
$decl site_key $func ($decl f "", $decl line 0, $decl col 0) {
  $decl a   $call int_to_str (line)
  $decl b   $call int_to_str (col)
  $decl xs  $array (f, ":", a, ":", b)
  $decl ret $call concat_all (xs)
  $decl fr  $do ($call raw_free ($call array_ptr (xs)))
                ($do ($call str_free (a)) ($call str_free (b)))
}.ret
// The decimal integer at `k`'s byte `i` on, as `int_to_str` writes one: where it ends, and its
// value; `e` is `i` when no digit is there.
$decl num_got $func ($decl ee 0, $decl vv 0) { $decl e ee  $decl v vv }
$decl num_digits $func ($decl k "", $decl i 0, $decl v 0)
  $if ($and $call lt (i, $call len (k))
       $and $call lt (47, $call byte (k, i)) $call lt ($call byte (k, i), 58))
      ($call num_digits (k, $call add (i, 1),
           $call add ($call mul (v, 10), $call sub ($call byte (k, i), 48))))
      ($call num_got (i, v))
// Whether `k` from byte `i` to its end is exactly `<n>` (a sign, then digits).
$decl num_is $func ($decl k "", $decl i 0, $decl e 0, $decl n 0) {
  $decl neg $and $call lt (i, e) $call eq_int ($call byte (k, i), 45)
  $decl d0  $if neg ($call add (i, 1)) i
  $decl got $call num_digits ($call slice (k, 0, e), d0, 0)
  $decl ret $and $call eq_int (got.e, e) $and $call lt (d0, e)
                 $call eq_int ($if neg ($call sub (0, got.v)) got.v, n)
}.ret
// The first `:` in `k` from `i` on, or `len (k)`.
$decl colon_at $func ($decl k "", $decl i 0)
  $if ($call lt (i, $call len (k)))
      ($if ($call eq_int ($call byte (k, i), 58)) i ($call colon_at (k, $call add (i, 1))))
      ($call len (k))
$decl pos_at $func ($decl k "", $decl i 0, $decl line 0, $decl col 0) {
  $decl c   $call colon_at (k, i)
  $decl ret $and $call lt (c, $call len (k))
                 $and $call num_is (k, i, c, line)
                      $call num_is (k, $call add (c, 1), $call len (k), col)
}.ret
$decl pos_is $func ($decl k "", $decl line 0, $decl col 0) $call pos_at (k, 0, line, col)
$decl site_is $func ($decl k "", $decl f "", $decl line 0, $decl col 0) {
  $decl lf  $call len (f)
  $decl ret $and $call lt (lf, $call len (k))
                 $and $call eq_str ($call slice (k, 0, lf), f)
                 $and $call eq_int ($call byte (k, lf), 58)
                      $call pos_at (k, $call add (lf, 1), line, col)
}.ret

$decl mod_name $func ($decl path "", $decl base "", $decl rs pstrs.node) {
  $decl hit $call mn_find ($call pstrs.val (mn_memo), path, base, rs)
  $decl ret $match hit (
    $case {$prop tag "cons"} hit.head,
    $case hit {
      $decl nm   $call mod_name_of (path, base, rs)
      $decl ps   $call pstrs.reverse ($call mn_key_parts (rs, $call pstrs.cons ("\t",
                     $call pstrs.cons (base, $call pstrs.cons ("\t",
                         $call pstrs.cons (path, pstrs.nil))))), pstrs.nil)
      $decl k    $call P.join_strs (ps)
      $decl fp   $call pstrs.free (ps)
      $decl w    $set mn_memo ($call pstrs.cons (k, $call pstrs.cons (nm,
                     $call pstrs.val (mn_memo))))
      $decl ret2 nm
    }.ret2)
}.ret

// §8's `$array (e, …)` as what it means, which both passes type and lower rather than each
// carrying a form of its own: `array (n, first)` and then a store per later item, left to
// right (§7.1), so the first item decides the element type and a later one that is not a
// subtype is refused as its store is (§5.1). The names are ones no source can write (§2.1:
// no identifier starts with `$`) — `$p:array` and `$p:at` the root's own, as `$primitives`
// reaches them, and the block's two its own. Each store stands at its item's position, so a
// refusal names the item; the rest stand at the `$array`'s. An empty group is the caller's
// to refuse: it has no first item.
$decl array_items $func ($decl x proto_node) $match x (
  $case {$prop tag "group"} $call nodes.val (x.items),
  $case {$prop tag "unit"}  nodes.nil,
  $case x                   $call nodes.cons (x, nodes.nil)
)
$decl array_stores $func ($decl xs nodes.node, $decl i 0, $decl l 0, $decl c 0,
                          $decl acc nodes.node) $match xs (
  $case {$prop tag "cons"} {
    $decl it   xs.head
    $decl ix   $call nodes.cons ($call n_name ("$elems", l, c),
                   $call nodes.cons ($call n_int (i, l, c), nodes.nil))
    $decl at   $call n_form ("call", $call nodes.cons ($call n_name ("$p:at", l, c),
                   $call nodes.cons ($call n_group (ix, l, c), nodes.nil)), l, c)
    $decl st   $call n_form ("set", $call nodes.cons (at, $call nodes.cons (it, nodes.nil)),
                   it.line, it.col)
    $decl dc   $call n_form ("decl", $call nodes.cons ($call n_name ($call concat ("$elem",
                   $call int_to_str (i)), l, c), $call nodes.cons (st, nodes.nil)), l, c)
    $decl ret  $call array_stores ($call nodes.val (xs.tail), $call add (i, 1), l, c,
                   $call nodes.cons (dc, acc))
  }.ret,
  $case xs $call nodes.reverse (acc, nodes.nil)
)
$decl array_expand $func ($decl n proto_node) {
  $decl l    n.line
  $decl c    n.col
  $decl xs   $call array_items ($call nodes.nth ($match n ($case {$prop tag "form"} n.operands,
                 $case n nodes.nil), 0))
  $decl k    $call nodes.length (xs, 0)
  $decl as   $call nodes.cons ($call n_int (k, l, c),
                 $call nodes.cons ($call nodes.nth (xs, 0), nodes.nil))
  $decl mk   $call n_form ("call", $call nodes.cons ($call n_name ("$p:array", l, c),
                 $call nodes.cons ($call n_group (as, l, c), nodes.nil)), l, c)
  $decl d0   $call n_form ("decl", $call nodes.cons ($call n_name ("$elems", l, c),
                 $call nodes.cons (mk, nodes.nil)), l, c)
  $decl rest $match xs ($case {$prop tag "cons"} $call nodes.val (xs.tail), $case xs nodes.nil)
  $decl ret  $call n_projn ($call n_block ($call nodes.cons (d0,
                 $call array_stores (rest, 1, l, c, nodes.nil)), l, c), "$elems", l, c)
}.ret
