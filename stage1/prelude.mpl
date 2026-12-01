// Stage-1 prelude: what SPEC.md §8 calls library code, written inside the
// BOOTSTRAP.md §1 subset.
//
// This is morphl source compiled by stage 1 and *run* by stage 0, so every
// rule in BOOTSTRAP.md §4 applies: catch-all arms everywhere, specific arms
// first, values read out of storage explicitly, and tail position preserved
// wherever a function recurses.

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat_all $primitives.concat_all
$decl array      $primitives.array
// §8's raw memory, for giving a list's cells back (`list.rev_free`). The first freeing in the
// compiler's own source, so past BOOTSTRAP §1's subset (§0.3): stage 0 refuses to call
// `raw_free`, which only the compiled compiler does.
$decl box_ptr    $primitives.box_ptr
$decl raw_free   $primitives.raw_free
$decl array_ptr  $primitives.array_ptr

// An example of `Bool`, for parameters that accept either tag.
//
// §3.4 makes a default *fix* its parameter's type and §3.2 makes `true` its own
// nullary tag type, so `$func ($decl b true)` accepts `true` and nothing else.
// §4.8a: `$union` "is the way to give a name, parameter, or bound a union type
// without a runtime branch" — and it evaluates to its first member, so the
// default value is still `true`.
$decl boolean $union (true, false)

// §8's sanity check that the core suffices.
$decl not $func ($decl b boolean) $match b ($case true false, $case false true)

// **Strict, not short-circuiting.** Evaluation is left to right and arguments
// are always evaluated (§7.1), so `$call and (p, q)` evaluates `q` even when
// `p` is false. A guard whose second operand is only safe when the first holds
// is `$and p q` / `$or p q` (§2.2), which short-circuit.
$decl and $func ($decl a boolean, $decl b boolean) $if a b false
$decl or  $func ($decl a boolean, $decl b boolean) $if a true b

// Read a value *out of* storage.
//
// §5.4 makes a reference transparent only where a value is expected, and a
// `$decl` initializer is explicitly not such a place — `$decl y n` aliases
// (§12 says so). Passing through a parameter whose default is a value is the
// way to snapshot the contents of a cell into an immutable binding.
$decl ival $func ($decl x 0) x
$decl sval $func ($decl s "") s
// The same for a `Bool`. §3.2 makes `true` and `false` distinct types, so the
// parameter has to be defaulted to `boolean` and not to either tag, or it
// accepts only that one.
$decl bval $func ($decl b boolean) b

// A singly linked list.
//
// §12's version implements `map` by self-specializing (`$specialize list U`
// inside `list`), which BOOTSTRAP.md §1.1 excludes; this one stays within a
// single element type, and each caller specializes it once. `$specialize` is
// always explicit here — §1.1 also drops `$call`-time inference of `T`.
$decl list $template T {
  $prop nil  { $prop tag "nil" }

  // Recursive data the only way §5.5 offers: a `$union` whose later member
  // names the type being defined. That member is a type-only position (§5.7),
  // so it is never evaluated.
  // §5.5: the recursion goes through storage, so a cons cell is a fixed size —
  // an element, a tag and a pointer — and only the chain is unbounded.
  //
  // `$alloc`, not `$new`: §5.3a is explicit that "a list returned to a caller
  // is built with `$alloc`, while one built and consumed inside a single scope
  // may use `$new`". A list is the type a function hands back, so its tail has
  // to outlive the frame that consed it.
  //
  // `heap` says which allocator a cell is from: `slist`'s, below, are "scratch". §5.1 lets a
  // block with an extra prop pass for one without, so both sides carry it, with different
  // values, and the two lists are unrelated types: a scratch list cannot be stored where a
  // root one is expected. Props have no layout, so it costs nothing at run time.
  $prop node $union (nil, { $prop tag "cons"  $prop heap "root"  $decl head T
                            $decl tail $alloc node })

  // `$new t` copies one cell, not the list: everything below the tail is
  // already behind the pointer that cell holds (§4.2). One allocation per cons,
  // which is what a linked list costs anywhere.
  $prop cons $func ($decl h T, $decl t node) {
    $prop tag "cons"  $prop heap "root"  $decl head h  $decl tail $alloc t
  }

  // Reading a list out of storage, for the same reason `ival`/`sval` exist:
  // §5.4 makes a reference transparent only where a value is expected.
  $prop val $func ($decl xs node) xs

  $prop is_nil $func ($decl xs node) $match xs (
    $case {$prop tag "cons"} false,
    $case xs true
  )

  $prop length $func ($decl xs node, $decl acc 0) $match xs (
    $case {$prop tag "cons"} $call length (xs.tail, $call add (acc, 1)),
    $case xs acc
  )

  $prop reverse $func ($decl xs node, $decl acc node) $match xs (
    $case {$prop tag "cons"} $call reverse (xs.tail, $call cons (xs.head, acc)),
    $case xs acc
  )

  // `xs` reversed in front of `acc`, as `reverse`, its cells given back as they are read: how
  // a list built newest first is put in order without keeping the backwards copy (PERF.md:
  // `reverse` made 4.8M of a self-emit's 11.6M cells). Each tail is an `$alloc` written by
  // `cons`, so the root's, and it is released through §8's raw memory since `$free` takes only
  // a name bound from its own `$alloc` (§7.6) — `std/list`'s `rev_free`, which this is. The
  // elements are not freed, and **nothing may hold `xs` or any suffix of it**: a list consed
  // onto `xs` shares every cell. A list is a value, so its first cell is the caller's.
  $prop rev_free $func ($decl xs node, $decl acc node) $match xs (
    $case {$prop tag "cons"}
      $call rev_free_at ($call val (xs.tail), $call box_ptr (xs.tail), $call cons (xs.head, acc)),
    $case xs acc
  )
  // The next cell read out of the storage at `a` before it goes.
  $prop rev_free_at $func ($decl xs node, $decl a 0, $decl acc node)
    $do ($call raw_free (a)) ($call rev_free (xs, acc))
  // Every cell of `xs` given back, on the same terms.
  $prop free $func ($decl xs node) $match xs (
    $case {$prop tag "cons"} $call free_at ($call val (xs.tail), $call box_ptr (xs.tail)),
    $case xs ()
  )
  $prop free_at $func ($decl xs node, $decl a 0) $do ($call raw_free (a)) ($call free (xs))

  // Out of range is a bug, not an expected failure, so it panics (§4.15:
  // "Expected failures are values; bugs panic").
  $prop nth $func ($decl xs node, $decl i 0) $match xs (
    $case {$prop tag "cons"}
      $if ($call eq_int (i, 0)) xs.head ($call nth (xs.tail, $call sub (i, 1))),
    $case xs ($call panic ("nth: index out of range"))
  )
}

// Text from pieces, joined once by §8's `concat_all` (STRINGS.md): the pieces go into an
// array of their count and are copied into one allocation of their total length. A fold over
// `concat` copies the text once per step, and folding pairs, which this replaced in three
// modules, still copies it log₂ n times. `join_chunks` takes the pieces newest first, as an
// accumulator holds them, and fills the array from the far end, so nothing is reversed.
$decl strs $specialize list ""
$decl fill_back $func ($decl a $call array (0, ""), $decl xs strs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($set ($call at (a, i)) xs.head) ($call fill_back (a, xs.tail, $call sub (i, 1))),
  $case xs a
)
$decl fill_fwd $func ($decl a $call array (0, ""), $decl xs strs.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $do ($set ($call at (a, i)) xs.head) ($call fill_fwd (a, xs.tail, $call add (i, 1))),
  $case xs a
)
$decl join_back $func ($decl cs strs.node) {
  $decl n   $call strs.length (cs, 0)
  $decl a   $call fill_back ($call array (n, ""), cs, $call sub (n, 1))
  $decl ret $call concat_all (a)
  $decl fr  $call raw_free ($call array_ptr (a))
}.ret
$decl join_fwd $func ($decl xs strs.node) {
  $decl n   $call strs.length (xs, 0)
  $decl a   $call fill_fwd ($call array (n, ""), xs, 0)
  $decl ret $call concat_all (a)
  $decl fr  $call raw_free ($call array_ptr (a))
}.ret
// One piece is itself, uncopied — a slice of source text stays one.
$decl join_chunks $func ($decl cs strs.node) $match cs (
  $case {$prop tag "cons"} $if ($call strs.is_nil (cs.tail)) cs.head ($call join_back (cs)),
  $case cs ""
)
// The pieces in order.
$decl join_strs $func ($decl xs strs.node) $match xs (
  $case {$prop tag "cons"} $if ($call strs.is_nil (xs.tail)) xs.head ($call join_fwd (xs)),
  $case xs ""
)

// A span, and a reader for it.
//
// §5.1 matches blocks by ordered prefix, and every token and every AST node
// begins with `line` then `col`, so this one accessor is typed to accept all of
// them — no per-kind dispatch, and the upcast is free (§7.4). It is the clearest
// payoff of the prefix rule in this codebase.
$decl proto_span { $decl line 0  $decl col 0 }
$decl span_of    $func ($decl x proto_span) { $decl line x.line  $decl col x.col }

// Path helpers, for resolving `$import` (§4.14).
$decl c_slash $call byte ("/", 0)

$decl last_slash $func ($decl p "", $decl i 0, $decl best -1)
  $if ($call not ($call lt (i, $call len (p)))) best
      ($call last_slash (p, $call add (i, 1),
          $if ($call eq_int ($call byte (p, i), c_slash)) i best))

$decl dirname $func ($decl p "") {
  $decl i   $call last_slash (p, 0, -1)
  $decl ret $if ($call lt (i, 0)) "" ($call slice (p, 0, i))
}.ret

// The scratch arena and the lists drawn from it (RECLAIM.md, step 3). §7.6 resolves
// `allocator` where `$alloc` is *written*, so every `$alloc` below `$decl allocator scratch`
// is the arena's, whoever calls the function holding it: `slist`'s cells, whoever conses.
// Everything above it, `list` included, is the root's. Nothing may follow it here that
// should not be scratch.
//
// A bump arena in chunks of `sc_chunk` bytes from the root; `free` gives nothing back.
// `mark ()` answers where it stands and seals the chunk it is in, so what is allocated
// after it is in chunks of its own; `release (m)` frees those chunks and puts the arena
// back where `m` found it. Marks nest. Releasing is the author's word (§7.6): nothing may
// hold a scratch value made after `m` once `m` is released — the type of anything that
// outlives it says whether it can — and ASan reports a read of one, since the chunks are
// freed and not reused. Its state is top-level cells, made from the root above the
// `$decl`.
$decl raw_alloc  $primitives.raw_alloc
$decl sc_chunk   65536
$decl sc_ck      $func ($decl b 0, $decl e 0) { $decl base b  $decl lim e }
$decl sc_cks     $specialize list ($call sc_ck (0, 0))
$decl sc_chunks  $mut $alloc sc_cks.node
$decl sc_n       $mut $alloc 0
$decl sc_top     $mut $alloc 0
$decl sc_end     $mut $alloc 0
$decl sc_mark    $func ($decl n 0, $decl t 0, $decl e 0) { $decl n0 n  $decl top t  $decl lim e }
$decl proto_mark $call sc_mark (0, 0, 0)
// A chunk for `sz` bytes at least, made the current one, answering its base.
$decl sc_open $func ($decl sz 0) {
  $decl n   $if ($call lt (sc_chunk, sz)) sz sc_chunk
  $decl b   $call raw_alloc (n)
  $decl ok  $if ($call eq_int (b, 0)) ($call panic ("scratch: out of memory")) 0
  $decl c   $set sc_chunks ($call sc_cks.cons ($call sc_ck (b, $call add (b, n)),
                $call sc_cks.val (sc_chunks)))
  $decl k   $set sc_n ($call add ($call ival (sc_n), 1))
  $decl e   $set sc_end ($call add (b, n))
  $decl ret b
}.ret
// Chunks given back, newest first, until `n` are left: each chunk, and the list cell
// holding the next, read out of its storage before it goes (`list.rev_free_at`'s way).
$fwd sc_drop_at
$decl sc_drop $func ($decl xs sc_cks.node, $decl k 0, $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (n, k))
        ($do ($call raw_free (xs.head.base))
             ($call sc_drop_at ($call sc_cks.val (xs.tail), $call box_ptr (xs.tail), k, n)))
        xs,
  $case xs xs
)
$decl sc_drop_at $func ($decl xs sc_cks.node, $decl a 0, $decl k 0, $decl n 0)
  $do ($call raw_free (a)) ($call sc_drop (xs, $call sub (k, 1), n))
$decl scratch {
  $prop alloc $func ($decl size 0) {
    $decl sz  $call mul ($call div ($call add (size, 15), 16), 16)
    $decl p0  $call ival (sc_top)
    $decl p   $if ($call lt ($call ival (sc_end), $call add (p0, sz))) ($call sc_open (sz)) p0
    $decl w   $set sc_top ($call add (p, sz))
    $decl ret p
  }.ret
  $prop free    $func ($decl addr 0, $decl size 0) ()
  $prop mark    $func () {
    $decl ret $call sc_mark ($call ival (sc_n), $call ival (sc_top), $call ival (sc_end))
    $decl s   $set sc_end $call ival (sc_top)
  }.ret
  $prop release $func ($decl m proto_mark) {
    $decl k   $call ival (sc_n)
    $decl xs  $set sc_chunks ($call sc_drop ($call sc_cks.val (sc_chunks), k, m.n0))
    $decl w   $do ($set sc_n m.n0) ($do ($set sc_top m.top) ($set sc_end m.lim))
  }.w
}
$decl allocator scratch

// `list` drawn from the scratch arena: the same members, and `heap` "scratch". `rev_free` and
// `free` give nothing back, since `release` does; `keep` is the list copied to the root —
// the cells, not the elements — for a list that must outlive its mark.
$decl slist $template T {
  $prop nil  { $prop tag "nil" }
  $prop node $union (nil, { $prop tag "cons"  $prop heap "scratch"  $decl head T
                            $decl tail $alloc node })
  $prop cons $func ($decl h T, $decl t node) {
    $prop tag "cons"  $prop heap "scratch"  $decl head h  $decl tail $alloc t
  }
  $prop val $func ($decl xs node) xs
  $prop is_nil $func ($decl xs node) $match xs (
    $case {$prop tag "cons"} false,
    $case xs true
  )
  $prop length $func ($decl xs node, $decl acc 0) $match xs (
    $case {$prop tag "cons"} $call length (xs.tail, $call add (acc, 1)),
    $case xs acc
  )
  $prop reverse $func ($decl xs node, $decl acc node) $match xs (
    $case {$prop tag "cons"} $call reverse (xs.tail, $call cons (xs.head, acc)),
    $case xs acc
  )
  $prop rev_free $func ($decl xs node, $decl acc node) $call reverse (xs, acc)
  $prop free     $func ($decl xs node) ()
  $prop nth $func ($decl xs node, $decl i 0) $match xs (
    $case {$prop tag "cons"}
      $if ($call eq_int (i, 0)) xs.head ($call nth (xs.tail, $call sub (i, 1))),
    $case xs ($call panic ("nth: index out of range"))
  )
  $prop root $specialize list T
  $prop keep $func ($decl xs node) $call keep_to ($call reverse (xs, nil), root.nil)
  $prop keep_to $func ($decl xs node, $decl acc root.node) $match xs (
    $case {$prop tag "cons"} $call keep_to (xs.tail, $call root.cons (xs.head, acc)),
    $case xs acc
  )
}
