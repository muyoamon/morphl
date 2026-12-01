// Stage 1's typed tree — what `check` hands to `emit` (BOOTSTRAP.md stage 1).
//
// This is deliberately *not* "the AST plus a type on every node". The AST is
// what the source says; C needs several things the source does not say, and
// every one of them is knowledge inference already had and would otherwise
// throw away. Lowering into this shape is where that knowledge is written down.
//
// What the AST does not carry, and this does:
//
//   * **Names are resolved.** A name in the AST is a string; here it is a frame
//     slot, a capture index, or a global. §4.10's source-order scoping and
//     §4.11's `$fwd` slots are exactly a slot numbering, so resolving them once
//     is cheaper and less error-prone than making the backend walk scopes.
//   * **Projections are indices.** §4.6's `.name` and `.1` both become a
//     position, because §7.2 makes the `$decl` order the layout. `$prop` is
//     gone entirely: props occupy no space, and their values are already part
//     of the type.
//   * **Dereferences are explicit.** §5.4 makes a reference transparent
//     wherever a value is expected and there is no way to write a dereference.
//     The backend cannot reconstruct that without redoing the typing, so
//     lowering inserts `deref` where the rule fired.
//   * **Coercions are explicit.** §7.4's prefix upcast of a *value* is a copy;
//     of a `&const` it is free. `copy` marks the ones that cost something.
//   * **Templates are gone.** §4.9 memoises specialisation by argument type,
//     so by this point every `$specialize` has become an ordinary function and
//     the program is monomorphic. There is no `$template` node.
//   * **Tail position is marked.** §7.7 makes tail-call elimination mandatory
//     and §6a decides how: a self tail call becomes a loop, a `$fwd` group
//     becomes one function with a dispatch loop, anything else a trampoline.
//     Which calls are in tail position is a property of where they sit in the
//     tree, so it is recorded here rather than rediscovered.
//   * **Types are interned.** A type is an index into the program's table, so
//     each distinct block type gets exactly one C struct, and comparing two
//     types is comparing two integers. Interning is only sound because binders
//     are de Bruijn indices (§5.5): alpha-equivalent types are *identical*, so
//     `T.same` is the right key.
//
// What is deliberately still here: `$if` and `$match` stay separate from a
// plain jump, because §7.5 makes `$match` the one construct that reads runtime
// type information, and the discriminator test is the backend's business.

$decl P $import "prelude"
$decl T $import "types"

// §8's operations that allocate a string, reached through `$primitives` (TEXT.md).
$decl concat     $primitives.concat
$decl int_to_str $primitives.int_to_str
$decl array      $primitives.array

$decl not P.not

$decl ints $specialize P.list 0

// ------------------------------------------------------------------- types
//
// A `tyid` is an index into `program.types`. Zero is not special; the table is
// built by interning, so equal types share an index and every index names one C
// struct.

$decl tyid $func ($decl i 0) i

// ----------------------------------------------------------------- identity
//
// Every node carries an index of its own, distinct within a program. It is
// what a pass keys an annotation on: §7.4 makes a node extended with an extra
// field a *prefix copy* on the way into any function expecting the plain one,
// so analysis results live beside the tree rather than inside it (§9.3) — and
// a side table needs something to key on.
//
// Ids come from a counter, which is the one piece of mutable state here. They
// are therefore assigned in construction order, and construction order is
// deterministic — which the bootstrap's byte-identical gate depends on.
$decl next_id $mut $alloc 0

$decl fresh_id $func () {
  $decl i   $call P.ival (next_id)
  $decl n   $set next_id ($call add (i, 1))
  $decl ret i
}.ret

// `ty` then `id` are the first two slots of every node, so this block is a
// prefix supertype of all of them (§5.1) — which is how a pass reads either
// without knowing the shape.
$decl any_node { $decl ty 0  $decl id 0 }

$decl id_of $func ($decl n any_node) n.id
$decl ty_of $func ($decl n any_node) n.ty

// --------------------------------------------------------------- expressions
//
// Every node carries its type. The shapes are written out rather than named
// through the constructors below, for the reason `T.proto_ty` gives: §5.7 lets
// a type-only position name a declaration that is *in progress*, which
// `proto_expr` is inside its own `$union`, but not one that has not started.
//
// Recursive fields are `$new` (§5.5): a node holds its children through
// storage, so a node has a size. A list of children is boxed as a whole rather
// than element by element — a cons cell holds its element inline, so its size
// needs the element's, and one pointer in front of the list breaks that circle
// for every element at once.

$decl proto_expr $union (
  // Literals. §3.1: `Float` is carried as its source text, never parsed.
  { $prop tag "int"     $decl ty 0  $decl id 0  $decl v 0 },
  { $prop tag "float"   $decl ty 0  $decl id 0  $decl text "" },
  { $prop tag "str"     $decl ty 0  $decl id 0  $decl text "" },
  { $prop tag "bool"    $decl ty 0  $decl id 0  $decl v P.boolean },
  { $prop tag "unit"    $decl ty 0  $decl id 0 },

  // §7.8: `panic` aborts, so it is a terminator rather than a call — it has
  // type ⊥ and no continuation.
  { $prop tag "panic"   $decl ty 0  $decl id 0  $decl msg "" },

  // A frame slot: a parameter or a `$decl` of the enclosing function, numbered
  // in source order. §4.11's `$fwd` reserves its slot at its own position, so a
  // forward-completed name is an ordinary slot here and `$fwd` disappears.
  { $prop tag "local"   $decl ty 0  $decl id 0  $decl slot 0 },
  // A copied binding from the closure's environment (§7.3: capture by copy).
  { $prop tag "capture" $decl ty 0  $decl id 0  $decl slot 0 },
  // A top-level function, by index into `program.funcs`.
  { $prop tag "global"  $decl ty 0  $decl id 0  $decl fn 0 },
  // A root-block intrinsic (§8), by name: the backend maps these to C.
  { $prop tag "prim"    $decl ty 0  $decl id 0  $decl name "" },
  // §4.16's `$extern "symbol" sig`: a C function, by symbol. Its *type* is the
  // signature, which is all the backend needs to declare it and to call it —
  // §4.16's ABI mapping is a function of the type and nothing else. Like a
  // `prim` it is a leaf that may stand in callee position or in value position,
  // and unlike one it is opaque: rule 1 makes an extern call unsafe by
  // declaration, so the compiler reasons about nothing beyond the signature.
  { $prop tag "extern"  $decl ty 0  $decl id 0  $decl sym "" },

  // §4.6, as a layout position (§7.2).
  { $prop tag "field"   $decl ty 0  $decl id 0  $decl target $alloc proto_expr  $decl index 0 },

  // §4.2. `new` is the only allocation in the language, so it is the only node
  // the region pass (§7.6) has to look at when there is one.
  { $prop tag "new"     $decl ty 0  $decl id 0  $decl init $alloc proto_expr },
  // §5.4's implicit read, made explicit.
  { $prop tag "deref"   $decl ty 0  $decl id 0  $decl src $alloc proto_expr },
  {  // §4.4: writes *through* storage.
    $prop tag "set"     $decl ty 0  $decl id 0  $decl target $alloc proto_expr
    $decl value $alloc proto_expr
  },

  // §7.4: a value coerced to a prefix supertype. A prefix copy, no scatter.
  // A reference coercion costs nothing and produces no node.
  { $prop tag "copy"    $decl ty 0  $decl id 0  $decl src $alloc proto_expr },
  {
    // §4.5: a block's value is its `$decl` slots, in layout order. Non-`$decl`
    // expressions ran for effect during lowering and are `do` chains by now.
    //
    // Each entry is evaluated in order and assigned to its slot before the next
    // runs, because a later `$decl` may name an earlier one (§4.10, source
    // order); the block's value is the struct of those slots afterwards. The
    // slot number is carried rather than implied by position: a nested block
    // inside an initializer takes slots of its own, so a block's are not
    // contiguous.
    $prop tag "block"   $decl ty 0  $decl id 0
    $decl slots $alloc ($specialize P.list { $decl slot 0  $decl init proto_expr }).node
  },
  {
    $prop tag "group"   $decl ty 0  $decl id 0  $decl items $alloc ($specialize P.list proto_expr).node
  },
  {
    // §7.3: a function value is a code pointer and an environment, two words
    // whatever its signature — which is what lets a function type be a valid
    // recursion guard and a function-typed slot have a size.
    $prop tag "closure" $decl ty 0  $decl id 0  $decl fn 0
    $decl captures $alloc ($specialize P.list proto_expr).node
  },
  {
    // §7.7 decides `tail`, §6a decides what the backend does with it.
    $prop tag "call"    $decl ty 0  $decl id 0  $decl callee $alloc proto_expr
    $decl args $alloc ($specialize P.list proto_expr).node  $decl tail P.boolean
  },
  {
    $prop tag "if"      $decl ty 0  $decl id 0  $decl cond $alloc proto_expr
    $decl then $alloc proto_expr  $decl els $alloc proto_expr
  },
  {
    // §4.7 lowered: §7.5 gives a union value a discriminator, and §1.3 keeps
    // patterns to tag blocks and literals, so an arm is a discriminator test.
    // Exhaustiveness was checked (§5.6), so `default` is the catch-all every
    // `$match` must end in.
    $prop tag "switch"  $decl ty 0  $decl id 0  $decl scrut $alloc proto_expr
    $decl arms $alloc ($specialize P.list {
      $decl discs ($specialize P.list 0).node  $decl slot 0  $decl body proto_expr
    }).node
    $decl default $alloc proto_expr
  },
  {
    // §4.8b. The reason this form exists at all is that a call inside a block is
    // never in tail position, so it is the only way to sequence and keep §7.7.
    $prop tag "do"      $decl ty 0  $decl id 0  $decl first $alloc proto_expr
    $decl then $alloc proto_expr
  },

  // §4.15, the only non-local exit: if the value matches, return it from the
  // enclosing function. `disc` is the discriminator the pattern selects.
  // `pre` is §4.15a's deferrals pending where the `$try` stands, in the order they run.
  { $prop tag "try"     $decl ty 0  $decl id 0  $decl value $alloc proto_expr  $decl disc 0
    $decl pre $alloc ($specialize P.list proto_expr).node },

  // §6: a trait object made from a reference to its referent. `fns` are the
  // implementation's members in the trait's order (§6 sorts them by name), as lifted
  // functions; the backend reads how each takes its receiver off its environment, and
  // emits the table once per distinct list (§7.2: "the implementation is emitted
  // statically").
  {
    $prop tag "tobj"    $decl ty 0  $decl id 0  $decl ref $alloc proto_expr
    $decl fns $alloc ($specialize P.list 0).node
  },
  // §6: member `idx` of a trait object, as a function value whose environment is the
  // referent — the receiver passed at the call (§10 item 13).
  { $prop tag "tmem"    $decl ty 0  $decl id 0  $decl obj $alloc proto_expr  $decl idx 0 },
  // A reference to a named value's own storage — a frame slot, a capture, or a
  // global's static — which is what a trait object of a name refers to (§4.13).
  { $prop tag "addr"    $decl ty 0  $decl id 0  $decl src $alloc proto_expr }
)

// Reading a child out of storage: §5.4 makes a reference transparent only
// where a value is expected, and a `$decl` initializer is not such a place.
$decl eval $func ($decl e proto_expr) e

$decl exprs $specialize P.list proto_expr

$decl bslot       $func ($decl i 0, $decl e proto_expr) { $decl slot i  $decl init e }
$decl proto_bslot $call bslot (0, { $prop tag "unit" $decl ty 0  $decl id 0 })
$decl bslots      $specialize P.list proto_bslot

// One source arm, and the discriminators it covers: §4.7 is first fit, so an
// arm answers for every union member no earlier arm already claimed — which in
// C is several `case` labels on one body, not a body per member.
$decl arm $func ($decl d ints.node, $decl s 0, $decl b proto_expr)
  { $decl discs d  $decl slot s  $decl body b }
$decl proto_arm $call arm (ints.nil, 0, { $prop tag "unit" $decl ty 0  $decl id 0 })
$decl arms      $specialize P.list proto_arm

// ------------------------------------------------------------- constructors

$decl e_int   $func ($decl t 0, $decl n 0)    {
  $prop tag "int"   $decl ty t  $decl id ($call fresh_id ())  $decl v n
}
$decl e_float $func ($decl t 0, $decl s "")   {
  $prop tag "float" $decl ty t  $decl id ($call fresh_id ())  $decl text s
}
$decl e_str   $func ($decl t 0, $decl s "")   {
  $prop tag "str"   $decl ty t  $decl id ($call fresh_id ())  $decl text s
}
$decl e_bool  $func ($decl t 0, $decl b P.boolean) {
  $prop tag "bool" $decl ty t  $decl id ($call fresh_id ())  $decl v b
}
$decl e_unit  $func ($decl t 0)               {
  $prop tag "unit"  $decl ty t  $decl id ($call fresh_id ())
}
$decl e_panic $func ($decl t 0, $decl m "")   {
  $prop tag "panic" $decl ty t  $decl id ($call fresh_id ())  $decl msg m
}

$decl e_local   $func ($decl t 0, $decl i 0) {
  $prop tag "local"   $decl ty t  $decl id ($call fresh_id ())  $decl slot i
}
$decl e_capture $func ($decl t 0, $decl i 0) {
  $prop tag "capture" $decl ty t  $decl id ($call fresh_id ())  $decl slot i
}
$decl e_global  $func ($decl t 0, $decl i 0) {
  $prop tag "global"  $decl ty t  $decl id ($call fresh_id ())  $decl fn i
}
$decl e_prim    $func ($decl t 0, $decl n "") {
  $prop tag "prim"   $decl ty t  $decl id ($call fresh_id ())  $decl name n
}
$decl e_extern  $func ($decl t 0, $decl y "") {
  $prop tag "extern" $decl ty t  $decl id ($call fresh_id ())  $decl sym y
}

$decl e_field $func ($decl t 0, $decl e proto_expr, $decl i 0)
  { $prop tag "field" $decl ty t  $decl id ($call fresh_id ())  $decl target $alloc e  $decl index i }

$decl e_new   $func ($decl t 0, $decl e proto_expr) {
  $prop tag "new"   $decl ty t  $decl id ($call fresh_id ())  $decl init $alloc e
}
$decl e_deref $func ($decl t 0, $decl e proto_expr) {
  $prop tag "deref" $decl ty t  $decl id ($call fresh_id ())  $decl src $alloc e
}
$decl e_copy  $func ($decl t 0, $decl e proto_expr) {
  $prop tag "copy"  $decl ty t  $decl id ($call fresh_id ())  $decl src $alloc e
}

$decl e_set $func ($decl t 0, $decl dst proto_expr, $decl v proto_expr) {
  $prop tag "set" $decl ty t  $decl id ($call fresh_id ())  $decl target $alloc dst
  $decl value $alloc v
}

$decl e_block $func ($decl t 0, $decl xs bslots.node) {
  $prop tag "block" $decl ty t  $decl id ($call fresh_id ())  $decl slots $alloc xs
}
$decl e_group $func ($decl t 0, $decl xs exprs.node) {
  $prop tag "group" $decl ty t  $decl id ($call fresh_id ())  $decl items $alloc xs
}

$decl e_closure $func ($decl t 0, $decl f 0, $decl cs exprs.node)
  { $prop tag "closure" $decl ty t  $decl id ($call fresh_id ())  $decl fn f  $decl captures $alloc cs }

$decl e_call $func ($decl t 0, $decl f proto_expr, $decl xs exprs.node, $decl tl P.boolean) {
  $prop tag "call" $decl ty t  $decl id ($call fresh_id ())  $decl callee $alloc f
  $decl args $alloc xs  $decl tail tl
}

$decl e_if $func ($decl t 0, $decl c proto_expr, $decl a proto_expr, $decl b proto_expr) {
  $prop tag "if" $decl ty t  $decl id ($call fresh_id ())  $decl cond $alloc c
  $decl then $alloc a  $decl els $alloc b
}

$decl e_switch $func ($decl t 0, $decl s proto_expr, $decl xs arms.node, $decl d proto_expr) {
  $prop tag "switch" $decl ty t  $decl id ($call fresh_id ())  $decl scrut $alloc s
  $decl arms $alloc xs  $decl default $alloc d
}

$decl e_do $func ($decl t 0, $decl a proto_expr, $decl b proto_expr) {
  $prop tag "do" $decl ty t  $decl id ($call fresh_id ())  $decl first $alloc a  $decl then $alloc b
}

$decl e_try $func ($decl t 0, $decl v proto_expr, $decl d 0, $decl ps exprs.node)
  { $prop tag "try" $decl ty t  $decl id ($call fresh_id ())  $decl value $alloc v  $decl disc d
    $decl pre $alloc ps }

$decl e_tobj $func ($decl t 0, $decl r proto_expr, $decl fs ints.node) {
  $prop tag "tobj" $decl ty t  $decl id ($call fresh_id ())  $decl ref $alloc r
  $decl fns $alloc fs
}

$decl e_tmem $func ($decl t 0, $decl o proto_expr, $decl i 0)
  { $prop tag "tmem" $decl ty t  $decl id ($call fresh_id ())  $decl obj $alloc o  $decl idx i }

$decl e_addr $func ($decl t 0, $decl x proto_expr)
  { $prop tag "addr" $decl ty t  $decl id ($call fresh_id ())  $decl src $alloc x }

// ---------------------------------------------------------------- functions
//
// One entry per *specialisation* (§4.9), since the program is monomorphic by
// the time it gets here. `slots` is the frame size §7.2 says is knowable: the
// parameters plus every `$decl` in the body, which is what the backend declares
// as C locals.
//
// `self_tail` is what §6a's cheap case needs: a direct self tail call becomes
// `while (1)` with the parameters updated in parallel. A mutually recursive
// group needs the whole group, so that is recorded on the program instead.

// `slots` is the *type* of every frame slot, in order — §7.2 makes a frame the
// sum of its slots, and a backend cannot declare one without knowing what it
// holds. The parameters take the first of them.
// `thunk` marks a top-level `$decl` that was *not* a `$func` — its body
// computes a value rather than being one. §4.10 initialises those once, in
// source order, so a backend has to give each a static and run them at start
// up; a zero-argument `$func` looks identical otherwise and must not be.
// `env` is the type of each value this function captured, in order (§7.3) —
// the body reads them out of the environment the closure carried in, so it has
// to know their shape, and the type is where that lives.
// `mod` is the short name of the module this function came from — `types`, `lexer` —
// or **"" for the entry file**. A *name* and not the module id, because an id is
// handed out in load order, so reordering the entry file's `$import`s would renumber
// every module and rename every function with it. The point of not using the table
// index is that a name survives an edit elsewhere, and an id gives that up. It exists so a function
// can be *named* by something other than its position in the table: §4.14 lets two modules bind the
// same name (`types.mpl` and `parser.mpl` both have a `show`), so the morphl name
// alone does not identify one.
//
// Two constructors rather than one with a default, which is this codebase's rule for
// the problem: a *short* call is not a defaulted call — §3.4 fixes a parameter's
// type, not its presence — so inference accepts `fn` with eight arguments while
// lowering emits exactly eight and `verify` rejects the arity. `fn` keeps its arity
// and the module-carrying case gets a name.
// `rank` is this function's position **within its own module**, counted as it was
// lowered. Together with `mod` it is a stable identity: `IR.fn.name` is not one,
// because every lifted `$func` literal is called "lambda" and §4.14 lets two modules
// bind the same member name. Editing one module renumbers only its own ranks, which
// is what makes a name survive an edit elsewhere — the whole point of not using the
// table index.
//
// **A pass that rebuilds a function must carry both across.** `mark_self` and
// `fold` do exactly that, and dropping them would give two functions one name; `cc`
// rejects the duplicate definition, so it is loud rather than silent.
// `pub` says whether a reference to this function can originate *outside its own
// output*, which is what decides its C linkage. It is a property of the function
// alone, and that is the point: the old rule asked whether some *other* module named
// it, so a module's emitted text depended on the whole program and could not be
// cached per module. §4.14 is what makes the local rule sound — a projection onto a
// module is the only way to name a function across that edge, and what it can name is
// a **member**. So a member is `pub` and a lifted `$func` literal, a §3.3 effect
// function and an entry-file global are not: nothing outside the file they are emitted
// in can spell their names.
//
// A specialisation's members are members too (§4.9 memoises per argument type, so two
// modules share one `$specialize P.list Int`), and they reach this through the same
// `$prop` path, so they are covered without a case of their own.
//
// It is deliberately *coarser* than the old rule — a member nobody imports still gets
// external linkage — which costs some `static` and buys a module's text being a
// function of its own source. Coarser in the safe direction: too many exports is
// bigger code, too few is a link error.
// **`mod` is placement and `nmod` is the name, and conflating them was a mistake
// worth recording.** `mod` is the **file** this function belongs in — its output —
// and it is a real source module or `mpl_req`, the output of code one module asked of
// another (lowering's `placed`), so the set of emitted files is exactly the set of files
// compiled. `nmod` is what the function is *named* from, which may be
// finer: a `$specialize`'s member or a props-bearing block literal's is named from
// the specialisation or the block, because that is its stable identity, but it is
// still emitted in the file whose source produced it.
//
// Making one field serve both put a block literal's module in an **output of its
// own** — `import_util_boxed_59449518500154401_b22_14.c`, which nothing compiled, so
// the program failed to link against its own code. `test-split`'s declared file list
// is what said so; a glob would have compiled whatever was there and passed.
$decl fn_p $func ($decl nm "", $decl ps ints.node, $decl res 0, $decl ns ints.node,
                  $decl bd proto_expr, $decl st P.boolean, $decl th P.boolean,
                  $decl ev ints.node, $decl md "", $decl rk 0, $decl pb P.boolean,
                  $decl nd "") {
  $decl name nm  $decl params ps  $decl result res  $decl slots ns
  $decl body $alloc bd  $decl self_tail st  $decl thunk th  $decl env ev
  $decl mod  md  $decl rank rk  $decl pub pb  $decl nmod nd
}

$decl fn_m $func ($decl nm "", $decl ps ints.node, $decl res 0, $decl ns ints.node,
                  $decl bd proto_expr, $decl st P.boolean, $decl th P.boolean,
                  $decl ev ints.node, $decl md "", $decl rk 0)
  $call fn_p (nm, ps, res, ns, bd, st, th, ev, md, rk, false, md)

$decl fn $func ($decl nm "", $decl ps ints.node, $decl res 0, $decl ns ints.node,
                $decl bd proto_expr, $decl st P.boolean, $decl th P.boolean,
                $decl ev ints.node)
  $call fn_m (nm, ps, res, ns, bd, st, th, ev, "", 0)

$decl proto_fn $call fn ("", ints.nil, 0, ints.nil, $call e_unit (0), false, false, ints.nil)
$decl fns      $specialize P.list proto_fn

// A copy marked `pub`. `lower_func` serves both a module member and an entry-file
// global, so the member path marks what it gets back rather than the constructor
// taking a flag it would have to thread through two more layers.
// A copy marked `pub` and given its discriminator. `lower_func` serves both a module
// member and an entry-file global, so the member path stamps what it gets back rather
// than the constructor taking flags it would have to thread through two more layers.
$decl fn_member $func ($decl f proto_fn, $decl rk 0)
  $call fn_p (f.name, f.params, f.result, f.slots, $call eval (f.body), f.self_tail,
      f.thunk, f.env, f.mod, rk, true, f.nmod)

$decl fn_export $func ($decl f proto_fn) $call fn_member (f, f.rank)

// ------------------------------------------------------------------ program
//
// `types` is the interned table: an index into it is a C struct name, and
// `T.same` is the interning key because de Bruijn binders make alpha-equivalent
// types identical (§5.5).
//
// `groups` holds the mutually recursive `$fwd` sets (§4.11, §5.5: "`$fwd` slots
// share one system of equations"). §6a contifies each into a single C function
// with a state variable, which needs the group, not just its members.

$decl group_of    $func ($decl xs ints.node) { $decl members xs }
$decl proto_group $call group_of (ints.nil)
$decl groups      $specialize P.list proto_group

// §3.3: "a non-`$decl` expression runs for effect and is discarded" — the value
// is discarded, not the expression. §4.10 initialises a file's items **once, in
// source order**, so such an item has a position among them and the backend has
// to keep it: `after` is the number of top-level `$decl`s that precede it, and
// `fn` the zero-argument function its expression was lifted into. `mpl_init`
// assigns globals in index order and runs an effect once the globals before it
// are assigned, which is exactly §4.10's order.
//
// Not a thunk: a thunk *is* a global and is named by its static. An effect has
// no name and nothing reads it, so it is an ordinary function that is called
// and whose result is dropped.
// `inmod` says which numbering `after` uses, and it is not decoration: a file's
// effect counts *fields* and a module's counts *lifted indices*, and the two
// spaces meet at `fnbase` — a bare expression as the entry file's last item has
// `after == fnbase`, and so does a module effect that happens to be the first
// lifted thing. Since `mpl_init` now runs the lifted region before the file's
// own globals, those two want opposite ends of the output, so the collision has
// to be resolvable. Lowering already knows which is which: `lower_effect` is
// called with a negative `after` for a module.
$decl effect $func ($decl a 0, $decl f 0, $decl im P.boolean)
  { $decl after a  $decl fn f  $decl inmod im }
$decl proto_effect $call effect (0, 0, false)
$decl effects      $specialize P.list proto_effect

// `fnbase` is where the entry file's own globals end and the lifted functions
// begin. A global's index is its position among the top-level `$decl`s, so the
// first `fnbase` entries are the entry file's and everything after them was
// lifted — a module's members (§4.14), a `$specialize`'s (§4.9), a `$func`
// literal's (§7.3), a §3.3 effect's. The backend needs the boundary because a
// file's effect numbers its place by field and a module's by lifted index, and
// the two spaces meet there; and because what was lifted into the entry file's
// output is assigned before the entry file's own globals (`mpl_init`).
//
// There is no module order here. It used to be carried, as the order `mpl_init` called
// every module's initialiser in before the entry file's first item — which hoisted a
// module's effects above whatever its importer wrote before the `$import`. Each
// `$import` now initialises its module where it is evaluated (§4.14), so the order is
// the program's own.
// `xreps` and `xsigs` are §6a facts about functions whose bodies the program does not hold
// (INCREMENTAL.md 3c: a module read from its record holds stubs): which of them report a
// pending call, and the callee types of their indirect tail calls. Emit's analysis starts
// from them (`reporter_ids`, `tail_sigs`).
// A source line for emit's `#line` (`mplc -g`): node `id` came from line `line` of `file`.
// Lowering notes one per item it lowers and one per function body, and only when asked to
// (`L.lines_on`); a node a pass makes has no note, and the line before it stands.
$decl lnote       $func ($decl i 0, $decl l 0, $decl f "")
  { $decl id i  $decl line l  $decl file f }
$decl proto_lnote $call lnote (0, 0, "")
$decl lnotes      $specialize P.list proto_lnote

$decl program $func ($decl ts T.tys.node, $decl fs fns.node, $decl gs groups.node,
                     $decl e 0, $decl efs effects.node, $decl fb 0, $decl xr ints.node,
                     $decl xg ints.node, $decl ln lnotes.node) {
  $decl types  ts  $decl funcs fs  $decl groups gs  $decl entry e  $decl effs efs
  $decl fnbase fb  $decl xreps $alloc xr  $decl xsigs $alloc xg  $decl lines $alloc ln
}

// §9.1: one output of `emit`, carrying the path it should be written to. It lives here
// rather than in `compiler` because `emit` is what builds them and cannot import its own
// caller; `compiler.emitted` holds the list.
$decl ofile       $func ($decl p "", $decl t "") { $decl path p  $decl text t }
$decl proto_ofile $call ofile ("", "")
$decl ofiles      $specialize P.list proto_ofile

$decl proto_program $call program (T.tys.nil, fns.nil, groups.nil, 0, effects.nil, 0)

// ------------------------------------------------------------------ interning
//
// **The table is indexed by a hash trie, because the linear scan was ~74% of a
// compiled build.** `perf` on the compiled compiler: lowering is 94.6% of the
// pipeline (parse+infer 2.0%, verify 1.5%, emit 1.8%), and inside lowering
// `same` 28.9% + `find_ty_at` 14.8% + `hash_of` 12.3% + `same_fields` 10.1% +
// `same_props` 7.0% + `same_tys` 4.8% = **77.9%**, all of it interning —
// `find_ty_at`'s callers are `find_ty` <- `ty_find` <- `intern`. An instrumented
// count agrees: 1,199,073 lookups over an average scan of 229 of 6,348 entries
// is 275M comparisons, which is the whole of lowering.
//
// `CLAUDE.md` named the fix and called it unreachable — "what interning actually
// wants is a content-addressed map, hash to bucket, which needs integer arrays,
// and BOOTSTRAP §2 keeps the root block's arrays monomorphic at `Str`". True of
// an *array*; a **trie** needs no arrays, only blocks. Ten levels gave 1,024
// buckets, so ~6 entries a bucket against a 229-entry scan. (The arrays are
// generic now, STDLIB.md P3, and a branch holds its children in one: below.)
//
// It is an *index*, not a replacement: §9.3 makes a type's identity its position,
// so the banker's queue still answers `ty_at` and `all_types`. The trie answers
// only "which index is this type", which is what the scan was for.
//
// Persistent, so §5.5's `take_snap`/`put_snap` save and restore it by saving one
// reference — the same reason the queue is snapshotted rather than undone.

$decl found $func ($decl ok P.boolean, $decl i 0) { $decl hit ok  $decl id i }

// An interned type and the index it was given.
$decl tyent       $func ($decl i 0, $decl t T.proto_ty) { $decl idx i  $decl ty t }
$decl proto_tyent $call tyent (0, T.t_bot)
$decl tyents      $specialize P.list proto_tyent

// §5.5: the recursion passes through storage — a leaf's list, and a branch's children
// as an array's elements — which is what gives it a layout. §4.8a makes this evaluate to
// the first member, an empty leaf: the empty trie. The `$union`'s second member is a
// type-only position, so its array's example may name the trie in progress.
$decl proto_trie $union (
  { $prop tag "leaf"   $decl items $alloc tyents.node },
  { $prop tag "branch" $decl kids $call array (0, proto_trie) }
)

$decl trie_leaf $func ($decl b tyents.node) { $prop tag "leaf" $decl items $alloc b }
$decl trie_branch $func ($decl ks $call array (0, proto_trie)) { $prop tag "branch" $decl kids ks }
$decl trie_empty $call trie_leaf (tyents.nil)

// §5.4 keeps a boxed field a reference where nothing expects a value, and a
// *result* position expects none — so a child read out of `lo`/`hi` goes through
// an identity at the intended type.
$decl tval_trie $func ($decl x proto_trie) x

// 1,021 is prime, which spreads the low bits: `hash_of` answers a small per-tag
// constant for each of the nineteen leaf types, and those would otherwise all
// land in one bucket.
//
// **A branch has 32 children, in an array, so a bucket is two levels down** (`trie_fan`,
// `trie_depth`). It had two, in `lo`/`hi`, and ten levels: lowering the language server's
// closure asks 840K times at ~2.8 entries a bucket, so the descent was the cost, ~5% of a
// warm `mplc build`. An array is never written once its branch is built — `trie_add` copies
// the one it changes — so the trie is as persistent as it was.
$decl trie_fan   32
$decl trie_depth 2
$decl bucket_of  $func ($decl h 0) $call mod (h, 1021)

// §4.7's catch-all pattern is a *name*, so it denotes the whole scrutinee and does
// not narrow — a leaf's `items` is not reachable through one. Each member that is
// projected gets its own explicit tag.
$decl trie_items $func ($decl tr proto_trie) $match tr (
  $case {$prop tag "leaf"} ($call tyents.val (tr.items)),
  $case tr tyents.nil
)

$decl trie_scan $func ($decl xs tyents.node, $decl t T.proto_ty) $match xs (
  $case {$prop tag "cons"}
    $if ($call T.same ($call T.tval (xs.head.ty), t)) ($call found (true, xs.head.idx))
        ($call trie_scan ($call tyents.val (xs.tail), t)),
  $case xs ($call found (false, 0))
)

// No depth counter: items live only at the bottom, so every node above it is a
// branch and a leaf met early is an empty subtree — which answers "absent", which
// is correct.
$decl trie_find $func ($decl tr proto_trie, $decl b 0, $decl t T.proto_ty) $match tr (
  $case {$prop tag "branch"}
    $call trie_find ($call tval_trie ($call at (tr.kids, $call mod (b, trie_fan))),
                     $call div (b, trie_fan), t),
  $case tr ($call trie_scan ($call trie_items (tr), t))
)

// A fresh copy of a branch's children, or `trie_fan` empty ones under a leaf (which,
// above the bottom, is an empty subtree).
$decl kids_copy $func ($decl src $call array (0, proto_trie), $decl dst $call array (0, proto_trie),
                       $decl i 0)
  $if ($call lt (i, $call alen (src)))
      ($do ($set ($call at (dst, i)) ($call at (src, i)))
           ($call kids_copy (src, dst, $call add (i, 1))))
      dst
$decl kids_of $func ($decl tr proto_trie) {
  $decl ks  $call array (trie_fan, proto_trie)
  $decl ret $match tr ($case {$prop tag "branch"} ($call kids_copy (tr.kids, ks, 0)), $case tr ks)
}.ret

// Rebuilds one path of `trie_depth` branches, copying each one's children.
$decl trie_add $func ($decl tr proto_trie, $decl b 0, $decl d 0, $decl e proto_tyent)
  $if ($call not ($call lt (d, trie_depth)))
      ($call trie_leaf ($call tyents.cons (e, $call trie_items (tr)))) {
        $decl ks  $call kids_of (tr)
        $decl i   $call mod (b, trie_fan)
        $decl w   $set ($call at (ks, i)) ($call trie_add ($call tval_trie ($call at (ks, i)),
                      $call div (b, trie_fan), $call add (d, 1), e))
        $decl ret $call trie_branch (ks)
      }.ret

// `trie_add` for a trie nothing else holds: a branch's children are written in place, and
// only a path through an empty subtree is built new (by `trie_add`). For a table built once
// and then read (`ix_of`, `hx_of`) or only ever replaced by its own update (emit's `emitted`,
// `em_ftags`, `em_dtags`), whose copies were 21 MB of a self-emit's peak; and for lowering's
// type tables, which `put_snap` rolls back by number instead (`trie_drop`, below).
$decl trie_put $func ($decl tr proto_trie, $decl b 0, $decl d 0, $decl e proto_tyent)
  $if ($call not ($call lt (d, trie_depth)))
      ($call trie_leaf ($call tyents.cons (e, $call trie_items (tr)))) ($match tr (
    $case {$prop tag "branch"} {
      $decl i   $call mod (b, trie_fan)
      $decl w   $set ($call at (tr.kids, i)) ($call trie_put ($call tval_trie ($call at (tr.kids,
                    i)), $call div (b, trie_fan), $call add (d, 1), e))
      $decl ret $call trie_branch (tr.kids)
    }.ret,
    $case tr ($call trie_add (tr, b, d, e))
  ))

// A trie filled in place (`trie_put`, `ix_own`) with bucket `b` put back to its entries below
// `n`: what a rollback needs of lowering's type tables (`put_snap`), which only ever gain
// entries, each numbered the next type index. A bucket is newest first, so the entries from
// `n` on are its head, and a leaf holding any is replaced by one without them; nothing else
// is written. A root that is a leaf is the empty trie a snapshot took before the first entry,
// which nothing has written since (an entry into it builds a new path). It is what lets those
// tables be written in place: the old versions a snapshot held were path copies, 31 MB of a
// self-emit's garbage (PERF.md, 2026-12-01).
$decl ents_below $func ($decl xs tyents.node, $decl n 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call lt (xs.head.idx, n)) xs ($call ents_below ($call tyents.val (xs.tail), n)),
  $case xs xs
)
$decl drop_at $func ($decl ks $call array (0, proto_trie), $decl i 0, $decl b 0, $decl n 0) {
  $decl kid $call tval_trie ($call at (ks, i))
  $decl ret $match kid (
      $case {$prop tag "branch"}
        $call drop_at (kid.kids, $call mod (b, trie_fan), $call div (b, trie_fan), n),
      $case kid {
        $decl xs   $call trie_items (kid)
        $decl ret2 $match xs (
            $case {$prop tag "cons"}
              $if ($call lt (xs.head.idx, n)) ()
                  ($do ($set ($call at (ks, i)) ($call trie_leaf ($call ents_below (xs, n))))
                       ()),
            $case xs ())
      }.ret2)
}.ret
$decl trie_drop $func ($decl tr proto_trie, $decl b 0, $decl n 0) $match tr (
  $case {$prop tag "branch"}
    $call drop_at (tr.kids, $call mod (b, trie_fan), $call div (b, trie_fan), n),
  $case tr ()
)

// The same trie as an **index**: entry `i` of a table, filed under `i mod 1021`, the
// bucket count the type index already uses. A table walked by position — `ty_at`,
// emit's `type_at` — took `nth` from the head every time, ~8% of a self-emit with
// the type table alone. A leaf is scanned by index, so this is right at any size.
$decl ix_bucket $func ($decl i 0) $call mod (i, 1021)
$decl ix_put $func ($decl tr proto_trie, $decl i 0, $decl t T.proto_ty)
  $call trie_add (tr, $call ix_bucket (i), 0, $call tyent (i, t))
// `ix_put` in place, for a trie nothing else holds (`trie_put`).
$decl ix_own $func ($decl tr proto_trie, $decl i 0, $decl t T.proto_ty)
  $call trie_put (tr, $call ix_bucket (i), 0, $call tyent (i, t))
$decl ix_scan $func ($decl xs tyents.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.idx, i)) ($call found (true,
      i)) ($call ix_scan ($call tyents.val (xs.tail), i)),
  $case xs ($call found (false, i))
)
$decl ix_ty $func ($decl xs tyents.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $if ($call eq_int (xs.head.idx,
      i)) ($call T.tval (xs.head.ty)) ($call ix_ty ($call tyents.val (xs.tail), i)),
  $case xs T.t_bot
)
$decl ix_leaf $func ($decl tr proto_trie, $decl b 0) $match tr (
  $case {$prop tag "branch"}
    $call ix_leaf ($call tval_trie ($call at (tr.kids, $call mod (b, trie_fan))),
                   $call div (b, trie_fan)),
  $case tr ($call trie_items (tr))
)
// Whether entry `i` is present, and the type at it (⊥ when absent — ask `ix_has` first
// where absence is possible).
$decl ix_has $func ($decl tr proto_trie, $decl i 0) ($call ix_scan ($call ix_leaf (tr,
    $call ix_bucket (i)), i)).hit
$decl ix_get $func ($decl tr proto_trie, $decl i 0) $call ix_ty ($call ix_leaf (tr,
    $call ix_bucket (i)), i)

$decl ix_fill $func ($decl tr proto_trie, $decl xs T.tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"} $call ix_fill ($call ix_own (tr, i, $call T.tval (xs.head)),
      $call T.tys.val (xs.tail), $call add (i, 1)),
  $case xs tr
)
// A whole table, indexed: for emit, which is handed the table complete.
$decl ix_of $func ($decl xs T.tys.node) $call ix_fill (trie_empty, xs, 0)

// Kept for `lower_dump` and for the one place a bare list is still searched.
$decl find_ty_at $func ($decl xs T.tys.node, $decl t T.proto_ty, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $if ($call T.same (xs.head, t)) ($call found (true, i))
        ($call find_ty_at (xs.tail, t, $call add (i, 1))),
  $case xs ($call found (false, i))
)

$decl find_ty $func ($decl ts T.tys.node, $decl t T.proto_ty) $call find_ty_at (ts, t, 0)

// The same table by **content**, as lowering's `tytrie` files it: emit asks `find_ty` at
// every argument, field and C type it writes, and the scan from the head was 10% of building
// the language server. `hx_find` answers what `find_ty` does on a hit — the first index
// holding the type, which interning makes the only one — and a miss falls back to the scan,
// whose `id` a caller may read.
// A whole table's worth of entries, so the recursion stays a tail call (§7.7).
$decl hx_own $func ($decl tr proto_trie, $decl i 0, $decl t T.proto_ty)
  $call trie_put (tr, $call bucket_of ($call T.hash_of (t)), 0, $call tyent (i, t))
$decl hx_fill $func ($decl tr proto_trie, $decl xs T.tys.node, $decl i 0) $match xs (
  $case {$prop tag "cons"}
    $call hx_fill ($call hx_own (tr, i, $call T.tval (xs.head)), $call T.tys.val (xs.tail),
        $call add (i, 1)),
  $case xs tr
)
$decl hx_of $func ($decl xs T.tys.node) $call hx_fill (trie_empty, xs, 0)
$decl hx_scan $func ($decl xs tyents.node, $decl t T.proto_ty, $decl ok P.boolean, $decl best 0)
  $match xs (
    $case {$prop tag "cons"}
      $if ($and $call T.same ($call T.tval (xs.head.ty), t)
                $if ok ($call lt (xs.head.idx, best)) true)
          ($call hx_scan ($call tyents.val (xs.tail), t, true, xs.head.idx))
          ($call hx_scan ($call tyents.val (xs.tail), t, ok, best)),
    $case xs ($call found (ok, best))
  )
$decl hx_find $func ($decl tr proto_trie, $decl ts T.tys.node, $decl t T.proto_ty) {
  $decl r   $call hx_scan ($call ix_leaf (tr, $call bucket_of ($call T.hash_of (t))), t, false, 0)
  $decl ret $if r.hit r ($call find_ty (ts, t))
}.ret

// ------------------------------------------------------------------ printing
//
// Enough to diff two lowerings and to read one by eye; the backend's own output
// is the real test.

$decl show_ints $func ($decl xs ints.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call show_ints (xs.tail, $call concat (acc, $call concat ($if ($call eq_str (acc, "")) "" " ",
        $call int_to_str (xs.head)))),
  $case xs acc
)

$fwd show

$decl show_list $func ($decl xs exprs.node, $decl acc "", $decl first P.boolean) $match xs (
  $case {$prop tag "cons"}
    $call show_list (xs.tail,
        $call concat (acc, $call concat ($if first "" " ", $call show (xs.head))), false),
  $case xs acc
)

$decl show_slots $func ($decl xs bslots.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call show_slots (xs.tail, $call concat (acc,
        $call concat (" [", $call concat ($call int_to_str (xs.head.slot),
        $call concat (" ", $call concat ($call show (xs.head.init), "]")))))),
  $case xs acc
)

$decl show_discs $func ($decl xs ints.node, $decl acc "", $decl first P.boolean) $match xs (
  $case {$prop tag "cons"}
    $call show_discs (xs.tail, $call concat (acc,
        $call concat ($if first "" ",", $call int_to_str (xs.head))), false),
  $case xs acc
)

$decl show_arms $func ($decl xs arms.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call show_arms (xs.tail, $call concat (acc,
        $call concat (" [", $call concat ($call show_discs (xs.head.discs, "", true),
        $call concat (" ", $call concat ($call show (xs.head.body), "]")))))),
  $case xs acc
)

// A `try`'s deferrals, after its discriminator; nothing when there are none.
$decl show_pre $func ($decl xs exprs.node, $decl acc "") $match xs (
  $case {$prop tag "cons"}
    $call show_pre ($call exprs.val (xs.tail), $call concat (acc,
        $call concat (" (pre ", $call concat ($call show (xs.head), ")")))),
  $case xs acc
)

$decl show $func ($decl e proto_expr) $match e (
  $case {$prop tag "int"}     $call concat ("(int ", $call concat ($call int_to_str (e.v), ")")),
  $case {$prop tag "float"}   $call concat ("(float ", $call concat (e.text, ")")),
  $case {$prop tag "str"}     $call concat ("(str \"", $call concat (e.text, "\")")),
  $case {$prop tag "bool"}    $if e.v "(bool true)" "(bool false)",
  $case {$prop tag "unit"}    "(unit)",
  $case {$prop tag "panic"}   $call concat ("(panic \"", $call concat (e.msg, "\")")),
  $case {$prop tag "local"}   $call concat ("(local ", $call concat ($call int_to_str (e.slot), ")")),
  $case {$prop tag "capture"} $call concat ("(capture ", $call concat ($call int_to_str (e.slot), ")")),
  $case {$prop tag "global"}  $call concat ("(global ", $call concat ($call int_to_str (e.fn), ")")),
  $case {$prop tag "prim"}    $call concat ("(prim ", $call concat (e.name, ")")),
  $case {$prop tag "extern"}  $call concat ("(extern \"", $call concat (e.sym, "\")")),
  $case {$prop tag "field"}
    $call concat ("(field ", $call concat ($call show (e.target),
        $call concat (" ", $call concat ($call int_to_str (e.index), ")")))),
  $case {$prop tag "new"}     $call concat ("(new ", $call concat ($call show (e.init), ")")),
  $case {$prop tag "deref"}   $call concat ("(deref ", $call concat ($call show (e.src), ")")),
  $case {$prop tag "copy"}    $call concat ("(copy ", $call concat ($call show (e.src), ")")),
  $case {$prop tag "set"}
    $call concat ("(set ", $call concat ($call show (e.target),
        $call concat (" ", $call concat ($call show (e.value), ")")))),
  $case {$prop tag "block"}
    $call concat ("(block", $call concat ($call show_slots (e.slots, ""), ")")),
  $case {$prop tag "group"}
    $call concat ("(group ", $call concat ($call show_list (e.items, "", true), ")")),
  $case {$prop tag "closure"}
    $call concat ("(closure ", $call concat ($call int_to_str (e.fn),
        $call concat (" ", $call concat ($call show_list (e.captures, "", true), ")")))),
  $case {$prop tag "call"}
    $call concat ($if e.tail "(tailcall " "(call ", $call concat ($call show (e.callee),
        $call concat (" ", $call concat ($call show_list (e.args, "", true), ")")))),
  $case {$prop tag "if"}
    $call concat ("(if ", $call concat ($call show (e.cond),
        $call concat (" ", $call concat ($call show (e.then),
        $call concat (" ", $call concat ($call show (e.els), ")")))))),
  $case {$prop tag "switch"}
    $call concat ("(switch ", $call concat ($call show (e.scrut),
        $call concat ($call show_arms (e.arms, ""),
        $call concat (" ", $call concat ($call show (e.default), ")"))))),
  $case {$prop tag "do"}
    $call concat ("(do ", $call concat ($call show (e.first),
        $call concat (" ", $call concat ($call show (e.then), ")")))),
  $case {$prop tag "try"}
    $call concat ("(try ", $call concat ($call show (e.value),
        $call concat (" ", $call concat ($call int_to_str (e.disc),
        $call concat ($call show_pre ($call exprs.val (e.pre), ""), ")"))))),
  $case {$prop tag "tobj"}
    $call concat ("(tobj ", $call concat ($call show (e.ref),
        $call concat (" [", $call concat ($call show_ints ($call ints.val (e.fns), ""), "])")))),
  $case {$prop tag "tmem"}
    $call concat ("(tmem ", $call concat ($call show (e.obj),
        $call concat (" ", $call concat ($call int_to_str (e.idx), ")")))),
  $case {$prop tag "addr"}    $call concat ("(addr ", $call concat ($call show (e.src), ")")),
  $case e "(?)"
)
