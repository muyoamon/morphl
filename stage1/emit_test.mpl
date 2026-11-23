// Tests for the C backend:
//
//   morphlc --run stage1/emit_test.mpl
//
// These check the emitted *text*, because that is all a morphl test can reach —
// it cannot invoke a C compiler. The properties that matter are the ones §6a
// and §7.7 turn on: a self tail call becomes a loop, and its parameters are
// updated in parallel. `zig build test-emit` runs the round trip through `cc`.

$decl I  $import "infer"
$decl L  $import "lower"
$decl E  $import "emit"
$decl IR $import "ir"
$decl Pa $import "parser"
$decl P  $import "prelude"
$decl concat $primitives.concat

$decl not P.not

$decl nl $func ($decl s "") $do ($call print (s)) ($call print ("\n"))

$decl check $func ($decl name "", $decl ok P.boolean)
  $if ok
      ($do ($call print ("ok   ")) ($call nl (name)))
      ($do ($call print ("FAIL ")) ($do ($call nl (name)) ($call panic (name))))

// Does `hay` contain `needle`? §8 gives `slice` and `len`, which is enough.
$decl has_at $func ($decl hay "", $decl needle "", $decl i 0)
  $if ($call lt ($call sub ($call len (hay), $call len (needle)), i)) false
      ($if ($call eq_str ($call slice (hay, i, $call add (i, $call len (needle))), needle)) true
           ($call has_at (hay, needle, $call add (i, 1))))

$decl has $func ($decl hay "", $decl needle "") $call has_at (hay, needle, 0)

// The index of the first occurrence, or -1 — for asserting that one thing is
// emitted before another.
$decl idx_at $func ($decl hay "", $decl needle "", $decl i 0)
  $if ($call lt ($call sub ($call len (hay), $call len (needle)), i)) -1
      ($if ($call eq_str ($call slice (hay, i, $call add (i, $call len (needle))), needle)) i
           ($call idx_at (hay, needle, $call add (i, 1))))

$decl idx $func ($decl hay "", $decl needle "") $call idx_at (hay, needle, 0)

// The last occurrence of `needle` at or before `limit`, or -1.
$decl last_idx_before $func ($decl hay "", $decl needle "", $decl from 0, $decl best -1,
                             $decl limit 0) {
  $decl i $call idx_at (hay, needle, from)
  $decl ret $if ($call lt (i, 0)) best
           ($if ($call lt (limit, i)) best
                ($call last_idx_before (hay, needle, $call add (i, 1), i, limit)))
}.ret

// The name of the struct whose definition body is `body`, **read off the output**.
// A struct's name is derived from its type's content, not from a table position, so
// hard-coding one makes a test that fails whenever anything about that type changes —
// exactly the reason a `verify` node index may not be hard-coded either. Three
// assertions here did hard-code `mpl_t1`, and the rename is what found them.
$decl struct_name_at $func ($decl code "", $decl body "") {
  $decl b $call idx (code, body)
  $decl s $call last_idx_before (code, "struct ", 0, -1, b)
  $decl ret $if ($call lt (s, 0)) ""
              ($call slice (code, $call add (s, 7), $call sub (b, 1)))
}.ret

$decl join_ofiles $func ($decl fs IR.ofiles.node, $decl acc "") $match fs (
  $case {$prop tag "cons"}
    $call join_ofiles ($call IR.ofiles.val (fs.tail), $call concat (acc, fs.head.text)),
  $case fs acc
)

$decl result $func ($decl c "", $decl n 0, $decl k 0)
  { $decl code c  $decl nerrs n  $decl nnotes k }

$decl compile $func ($decl src "") {
  $decl r     $call I.check_source (src, "", "")
  $decl ast   $call Pa.parse (src)
  $decl st    $call L.lstate ()
  $decl prims $call L.prims_from ($call I.eval_env (I.root_env), L.benv.nil)
  $decl prog  $call L.lower_file (st, $call Pa.nodes.val (ast.exprs), r.ty, prims)
  $decl est   $call E.estate ()
  // §9.1 makes `emit_program` answer a *list* of outputs, so the text these tests
  // search is all of them joined — which is valid to concatenate, declarations first.
  $decl c   $call join_ofiles ($call E.emit_program (est, prog), "")
  $decl ret $call result (c, $call Pa.diags.length ($call E.emit_errs (est), 0),
                $call Pa.diags.length ($call E.emit_notes (est), 0))
}.ret

// ---------------------------------------------------------------- the cases

$decl loop_src $call concat (
  "$decl count $func ($decl n 0, $decl acc 0) ",
  $call concat ("$if ($call eq_int (n, 0)) acc ($call count ($call sub (n, 1), $call add (acc, 1))) ",
                "$decl main $func () $call count (3, 0) "))

$decl loop_c $call compile (loop_src)

$decl t1 $call check ("a program with no unsupported construct emits cleanly",
  $call eq_int (loop_c.nerrs, 0))

// §7.7/§6a: the recursion is a loop, not a call.
$decl t2 $call check ("a self tail call becomes a loop",
  $if ($call has (loop_c.code, "while (1) {")) ($call has (loop_c.code, "continue;")) false)

// The sharp form: `main` may call `count`, but `count`'s own body must not —
// that call is what became the `continue`.
$decl body_of $func ($decl code "", $decl marker "") {
  $decl at   $call idx (code, marker)
  $decl rest $call slice (code, at, $call len (code))
  $decl nxt  $call idx ($call slice (rest, 1, $call len (rest)), "\nstatic ")
  $decl ret  $if ($call lt (nxt, 0)) rest ($call slice (rest, 0, nxt))
}.ret

$decl t3 $call check ("...and its own body does not call it",
  $call not ($call has ($call body_of (loop_c.code, "/* count */"), "mpl_f")))

// §6a's hazard: `$call f (b, a)` must not clobber `b` before reading it, so
// every new argument lands in a temporary before any slot is written.
$decl t4 $call check ("the parameters are updated in parallel",
  {
    $decl first_write $call idx (loop_c.code, "  s0 = t")
    $decl last_temp   $call idx (loop_c.code, "  s1 = t")
    $decl ret         $if ($call lt (0, first_write)) ($call lt (first_write, last_temp)) false
  }.ret)

// A binary intrinsic is an operator, not a call.
$decl t5 $call check ("§8's arithmetic is emitted infix",
  $if ($call has (loop_c.code, " == ")) ($call has (loop_c.code, " - ")) false)

// §7.3 gives every function value the same shape, so every function takes an
// environment — even one that captures nothing, which is handed NULL.
// Asserted on the *shape*, never on a name: a function's C name comes from its
// module and its rank now, so naming one here would break on any edit that shifts
// the rank — the same reason a `verify` node index may not be hard-coded.
$decl t6 $call check ("every function takes an environment",
  $if ($call has (loop_c.code, "(void *env)"))
      ($call has (loop_c.code, "(NULL")) false)

// §9 leaves the entry point to the build program; this is the stand-in. It takes
// the host's arguments because §8's `args` is emitted, and `mpl_argc`/`mpl_argv`
// are set *before* `mpl_init` so a top-level `$decl` initializer may read them.
$decl t7 $call check ("a top-level `main` gets a C main",
  $call has (loop_c.code, "int main(int argc, char **argv)"))

$decl t7b $call check ("and the host's arguments reach the runtime before mpl_init",
  $call has (loop_c.code, "mpl_argc = argc"))

// §3.1's `Float` is a C double, and §8's overloaded arithmetic on it is C's — chosen
// by the candidate, not the name: `mod` on a `Float` is the runtime's exact `mpl_fmod`.
$decl t8 $call check ("Float is a double and its mod the runtime's",
  {
    $decl r   $call compile ("$decl f $func ($decl x 0.5) $call mod (x, 2.0)  $decl main $func () 1 ")
    $decl ret $if ($call eq_int (r.nerrs, 0))
        ($if ($call has (r.code, "double s0")) ($call has (r.code, "mpl_fmod(")) false) false
  }.ret)

// And a program with no `main` is noted, not refused: it is a library, whose C is right
// and only does not link on its own. An error is what makes a driver stop.
$decl t9 $call check ("a program with no main is a note, not an error",
  {
    $decl r   $call compile ("$decl f $func ($decl n 0) n ")
    $decl ret $if ($call eq_int (r.nerrs, 0)) ($call lt (0, r.nnotes)) false
  }.ret)

// ------------------------------------------------------------------ blocks

$decl blk_src $call concat (
  "$decl point $func ($decl a 0, $decl b 0) { $decl x a  $decl y b } ",
  $call concat ("$decl seg $func ($decl p $call point (0,0), $decl q $call point (0,0)) { $decl lo p  $decl hi q } ",
  $call concat ("$decl tag1 { $prop tag \"t\"  $decl x 7 } ",
                "$decl main $func () $call add (($call seg ($call point (1,2), $call point (3,4))).hi.y, tag1.x) ")))

$decl blk_c $call compile (blk_src)

$decl t10 $call check ("a program using blocks emits cleanly",
  $call eq_int (blk_c.nerrs, 0))

// §7.2: the layout is the `$decl` order, so `point` is two fields by position.
//
// Every struct is *declared* first and defined separately, because §5.5 lets a
// type reach itself through storage and a pointer to a struct needs only the
// declaration. That is what lets a recursive type be laid out at all.
$decl t11 $call check ("a block becomes a struct in $decl order",
  $call has (blk_c.code, "{ int64_t f0; int64_t f1; };"))

$decl t11b $call check ("...declared before it is defined",
  {
    $decl nm $call struct_name_at (blk_c.code, "{ int64_t f0; int64_t f1; };")
    $decl ret  $if ($call eq_str (nm, "")) false
        ($call has (blk_c.code,
            $call concat ("typedef struct ", $call concat (nm, $call concat (" ",
                $call concat (nm, ";"))))))
  }.ret)

// §4.10: a prop is in the type but occupies no space, so this struct has one
// field, not two.
$decl t12 $call check ("a $prop takes no space in the struct",
  $call has (blk_c.code, "{ int64_t f0; };"))

// Blocks nest by value, and the inner struct must be declared first — which it
// is, because lowering interns a field's type before the block containing it,
// and §5.5 makes the nesting acyclic.
$decl t13 $call check ("a nested block is a struct of structs, declared in order",
  {
    $decl nm    $call struct_name_at (blk_c.code, "{ int64_t f0; int64_t f1; };")
    $decl inner $call idx (blk_c.code, "int64_t f0; int64_t f1; }")
    // The outer struct embeds the inner one twice, so it is spelled with the inner's
    // own name — which is why that name has to be read rather than assumed.
    $decl outer $call idx (blk_c.code,
                    $call concat (nm, $call concat (" f0; ", $call concat (nm, " f1; }"))))
    $decl ret $if ($call eq_str (nm, "")) false
        ($if ($call lt (0, inner)) ($call lt (inner, outer)) false)
  }.ret)

// §4.6 as a layout position.
$decl t14 $call check ("projection is a field by index",
  $call has (blk_c.code, ".f1;"))

// A top-level `$decl` that is not a `$func` has a static of its own (§4.10,
// initialised once in source order), and naming it reads that.
$decl t15 $call check ("global data is read from its static",
  $if ($call has (blk_c.code, "= mpl_g"))
      ($call has (blk_c.code, "(NULL);")) false)

// ----------------------------------------------------------------- strings

$decl str_c $call compile ($call concat (
  "$decl greet $func ($decl who \"\") $call $primitives.concat (\"hi \", who) ",
  "$decl main $func () $call greet (\"x\") "))

$decl t16 $call check ("a program using Str emits cleanly",
  $call eq_int (str_c.nerrs, 0))

// §3.1: pointer and length.
$decl t17 $call check ("Str is a pointer and a length",
  $call has (str_c.code, "typedef struct { const char *p; int64_t n; } mpl_str;"))

// A `Str` is bytes, not a C string, so every byte is an octal escape — `\x`
// would run on into a following hex digit.
$decl t18 $call check ("a string literal is escaped byte by byte",
  $call has (str_c.code, "(mpl_str){\"\\150\\151\\040\", 3}"))

// §8's string intrinsics are calls; only the arithmetic is infix.
$decl t19 $call check ("a string intrinsic is a call, not an operator",
  $call has (str_c.code, "= mpl_concat("))

// §9 leaves the entry point to the build program; a `Str` result is written
// out rather than printed as a number.
$decl t20 $call check ("a Str-returning main is printed as bytes",
  $call has (str_c.code, "mpl_print(mpl_f"))

// The escaping has to survive a quote, a backslash, a newline and a multi-byte
// code point — and the length is bytes, not characters (§3.1).
$decl tricky_c $call compile ($call concat (
  "$decl t \"a\\\"b\\\\c\\nd\\u{00e9}\" ",
  "$decl main $func () $call len (t) "))

$decl t21 $call check ("a quote, a backslash, a newline and UTF-8 all survive",
  $call has (tricky_c.code, "\\141\\042\\142\\134\\143\\012\\144\\303\\251\", 9}"))

// ----------------------------------------------------------------- storage

$decl sto_c $call compile ($call concat (
  "$decl c $mut $new 0 ",
  $call concat ("$decl bump $func ($decl by 0) $set c ($call add (c, by)) ",
                "$decl main $func () $do ($call bump (5)) c ")))

$decl t22 $call check ("a program using storage emits cleanly",
  $call eq_int (sto_c.nerrs, 0))

// §4.2: one allocation and one store. §7.4 makes `&T` a thin pointer.
// §7.6: frame storage is a C local, and a top-level `$new` is the program's frame — a
// `static` in the thunk that initialises it, which `mpl_init` runs once.
$decl t23 $call check ("a top-level $new is static storage, not an allocation",
  $if ($call has (sto_c.code, "static int64_t n"))
      ($if ($call has (sto_c.code, " = &n")) ($call has (sto_c.code, "int64_t * ")) false) false)

$decl loc_c $call compile ("$decl ival $func ($decl x 0) x  $decl f $func ($decl n 0) $call add ($call ival ($new n), 1)  $decl main $func () $call f (4) ")

$decl t23b $call check ("...and one in a function is a plain local, freed by its return",
  $if ($call has (loc_c.code, "  int64_t n"))
      ($call not ($call has (loc_c.code, "mpl_alloc((int64_t)sizeof(int64_t))"))) false)

// §4.4: writes *through* storage.
$decl t24 $call check ("$set writes through the pointer",
  $call has (sto_c.code, "  *t"))

// §4.10: a global is initialised once, in source order — not re-evaluated at
// each mention, which for storage would mean a different cell every time.
// §4.10: a global has a C variable of its own, assigned once by `mpl_init`. It is no
// longer `static`: §9.1's split means the module that reads it and the `mpl_init` that
// assigns it can be different translation units, so it is `extern` in the shared header
// and defined once beside `mpl_init`. The keyword was never the property under test.
$decl t25 $call check ("a global has a variable of its own, assigned once by mpl_init",
  $if ($call has (sto_c.code, "int64_t * mpl_g"))
      ($call has (sto_c.code, "(NULL);")) false)

$decl t26 $call check ("...and mpl_init runs before the entry point",
  {
    $decl i   $call idx (sto_c.code, "mpl_init();")
    $decl m   $call idx (sto_c.code, "int main(int argc, char **argv)")
    $decl ret $if ($call lt (0, m)) ($call lt (m, i)) false
  }.ret)

// §4.8b discards the first operand, so C is right that its temporary is never
// read — the cast says so rather than silencing the warning file-wide.
$decl t27 $call check ("a discarded $do operand is cast to void",
  $call has (sto_c.code, "  (void)t"))

// ------------------------------------------------------------------- match

$decl mat_c $call compile ($call concat (
  "$decl c { $prop k \"c\"  $decl r 3 } $decl q { $prop k \"q\"  $decl w 4 } ",
  $call concat ("$decl area $func ($decl s $union (c, q)) $match s ( ",
  $call concat ("$case {$prop k \"c\"} $call mul (s.r, s.r), ",
  $call concat ("$case {$prop k \"q\"} $call mul (s.w, s.w)) ",
                "$decl main $func () $call area (c) ")))))

$decl t28 $call check ("a program using $match emits cleanly",
  $call eq_int (mat_c.nerrs, 0))

// §7.5: a value of union type carries a discriminator.
$decl t29 $call check ("a union is a tag and the members",
  $call has (mat_c.code, "int64_t tag; union {"))

// §4.7's test, and nothing else reads it.
$decl t30 $call check ("$match is a switch on that discriminator",
  $if ($call has (mat_c.code, "switch ((int)")) ($call has (mat_c.code, ".tag) {")) false)

// §4.7: inside an arm the scrutinee is narrowed, which is what lets the body
// reach a field only that member has.
$decl t31 $call check ("an arm loads the member it selected",
  $call has (mat_c.code, ".u.m"))

// §7.4: using a member where the union is expected is a copy — here, the
// discriminated value.
$decl t32 $call check ("passing a member where a union is wanted injects it",
  $call has (mat_c.code, ".tag = "))

// §5.6 checked exhaustiveness, so the C default cannot be reached.
$decl t33 $call check ("the default is unreachable",
  $call has (mat_c.code, "default: mpl_panic("))

// ---------------------------------------------------------------- closures

$decl clo_c $call compile ($call concat (
  "$decl adder $func ($decl n 0) $func ($decl m 0) $call add (n, m) ",
  $call concat ("$decl apply $func ($decl f $func ($decl m 0) 0, $decl x 0) $call f (x) ",
                "$decl main $func () $call apply ($call adder (40), 2) ")))

$decl t34 $call check ("a program using closures emits cleanly",
  $call eq_int (clo_c.nerrs, 0))

// §7.3: two words, whatever the signature.
$decl t35 $call check ("a function value is a code pointer and an environment",
  $call has (clo_c.code, "typedef struct { void *code; void *env; } mpl_fun;"))

// The captures are copied where the literal stood, into an environment the
// pair points at — so the value outlives the frame they came from.
$decl t36 $call check ("the captures are copied into an environment",
  $if ($call has (clo_c.code, "typedef struct { int64_t c0; } mpl_env"))
      ($call has (clo_c.code, ".code = (void *)mpl_f")) false)

// And the lifted body reads them back out of it.
$decl t37 $call check ("the lifted body reads its captures from the environment",
  $call has (clo_c.code, " *)env)->c0"))

// §7.3 keeps captures out of the type, so the call site supplies the signature.
$decl t38 $call check ("an indirect call casts to the signature the type gives",
  $call has (clo_c.code, "(*)(void *, int64_t))"))

// --------------------------------------------------------------------- try

$decl try_c $call compile ($call concat (
  "$decl half $func ($decl n 0) $if ($call eq_int ($call mod (n, 2), 0)) ($call div (n, 2)) none ",
  $call concat ("$decl q $func ($decl n 0) $try ($call half (n)) none ",
                "$decl main $func () 0 ")))

$decl t39 $call check ("a program using $try emits cleanly",
  $call eq_int (try_c.nerrs, 0))

// §4.15: a conditional return from the nearest enclosing `$func`.
// The tag is 1, not 0, because a union's member list is canonically ordered now
// (`t_union` sorts by the same key `show` uses) — `<Int, none>` puts `Int` first.
// Pinning the number is fair game *because* of that: it is a function of the
// member set, where before the change it was an artifact of writing order.
$decl t40 $call check ("$try is a discriminator test and a return",
  $if ($call has (try_c.code, ".tag == 1) {")) ($call has (try_c.code, "  return ret;")) false)

// Nothing declares the failure: §4.15 widens the *inferred* result to include
// it, so the C function returns the union rather than the body's own type.
$decl t41 $call check ("the function's result is widened to carry the failure",
  $call has (try_c.code, "static mpl_t"))

// §4.15 again: what survives is `type(e) & ¬pat`, read straight out.
$decl t42 $call check ("what survives is the other member",
  $call has (try_c.code, ".u.m0;"))

// §4.15's shapes are root-block values, not callees — a prop-only block with
// no fields.
$decl t43 $call check ("none is emitted as a value",
  $call has (try_c.code, "){0}"))

// -------------------------------------------------- mutual and indirect tails

$decl mut_c $call compile ($call concat (
  "$fwd odd ",
  $call concat ("$decl even $func ($decl n 0) $if ($call eq_int (n, 0)) 1 ($call odd ($call sub (n, 1))) ",
  $call concat ("$decl odd $func ($decl n 0) $if ($call eq_int (n, 0)) 0 ($call even ($call sub (n, 1))) ",
                "$decl main $func () $call even (4) "))))

$decl t44 $call check ("a mutually tail-recursive group emits cleanly",
  $call eq_int (mut_c.nerrs, 0))

// §6a: one function, a state variable, one dispatch loop.
//
// The group function's *name* is not asserted, and must not be: it is derived from
// the group's first member (`mpl_grp<key>`), so it moves whenever that member does.
// Hard-coding `mpl_grp0` is what broke when the name stopped being the group's
// position in the program's group list — the same trap `mpl_t1` and `mpl_f0` set
// before it. The property is the signature and the loop.
$decl t45 $call check ("the group is contified into one dispatch loop",
  $if ($call has (mut_c.code, "mpl_grp"))
      ($if ($call has (mut_c.code, "(void *env, int64_t state"))
           ($call has (mut_c.code, "switch ((int)state) {")) false) false)

// A tail call to another member changes the state and re-enters the loop,
// rather than calling.
$decl t46 $call check ("a mutual tail call is a state change, not a call",
  $if ($call has (mut_c.code, "  state = 1;")) ($call has (mut_c.code, "  continue;")) false)

// Calls from outside the group are unchanged: each member keeps its name as a
// wrapper that enters at its own state.
$decl t47 $call check ("each member keeps a wrapper entering at its state",
  $if ($call has (mut_c.code, "return mpl_grp"))
      ($call has (mut_c.code, "(env, 1, s0);")) false)

// §6a's third case: a tail call through a function *value*. `apply`'s body is
// `$call f (x)` in tail position, and the target is unknown until run time, so
// there is no body to loop back into — the call is **reported** rather than made,
// and a driver runs the chain in one reused frame. Three things say so: the
// pending block is filled, the flag is set last, and the caller drives.
$decl t48 $call check ("an indirect tail call is reported, not made",
  $if ($call has (clo_c.code, "  mpl_tc_fn = "))
      ($call has (clo_c.code, "  mpl_tc = 1;")) false)

$decl t48b $call check ("the caller of a reporting function drives the chain",
  $call has (clo_c.code, "mpl_tcdrive(&"))

// The C signature is chosen per hop, because §6a's chain may change signature at
// every one: the reporter names the caller for its callee's signature, which reads the
// arguments back out of that signature's struct — so the driver has no list of
// signatures, and an output's text does not depend on the program's other ones.
$decl t48c $call check ("each hop names the caller for its signature",
  $if ($call has (clo_c.code, "static void mpl_tcdrive(void *out) {"))
      ($if ($call has (clo_c.code, "  mpl_tc_call = mpl_tcc"))
           ($call has (clo_c.code, "static void mpl_tcc")) false) false)

// Nothing is left claiming to be un-eliminated.
$decl t48d $call check ("no indirect tail call is left marked",
  $call not ($call has (clo_c.code, "not eliminated (6a)")))

// ------------------------------------------------------------------ unions

$decl uni_c $call compile ($call concat (
  "$decl c { $prop k \"c\"  $decl r 3 } $decl q { $prop k \"q\"  $decl w 4 } ",
  $call concat ("$decl s $union (c, q) ",
  $call concat ("$decl area $func ($decl x $union (c, q)) $match x ( ",
  $call concat ("$case {$prop k \"c\"} x.r, $case {$prop k \"q\"} x.w) ",
                "$decl main $func () $call area (s) ")))))

$decl t49 $call check ("a program using $union emits cleanly",
  $call eq_int (uni_c.nerrs, 0))

// §4.8a: the value is the *first* member, coerced to the join — so the tag is
// set where the union is built, not where it is matched.
$decl t50 $call check ("a union value is its first member, injected",
  $call has (uni_c.code, ".tag = "))

// §3.2 makes `Bool` the union `true | false`, but its discriminator is its own
// value — so it stays a machine word and a `$match` on one is an `$if`.
$decl bool_c $call compile ($call concat (
  "$decl f $mut $new ($union (false, true)) ",
  "$decl main $func () $match f ($case true 1, $case f 0) "))

$decl t51 $call check ("a Bool union stays a machine word",
  $if ($call eq_int (bool_c.nerrs, 0))
      ($call has (bool_c.code, "int64_t * mpl_g")) false)

$decl t52 $call check ("...and a $match on one is an $if, not a switch",
  $call not ($call has (bool_c.code, "switch")))

// ------------------------------------------------- recursive types (§5.5)
//
// A `μ` is laid out as its unrolling: the cons cell is a struct of its own and
// the union the `μ` names embeds it by value, so the cell has to be *defined*
// first — which is not the order they were interned in, since the cell names
// the `μ`. What makes that order exist is §5.5's guardedness: every recursive
// edge goes through storage, so it is a pointer, and a pointer needs only the
// forward declaration.
$decl rec_src $call concat (
  "$decl lst $template T { $prop nil { $prop tag \"nil\" } ",
  $call concat ("$prop node $union (nil, { $prop tag \"cons\"  $decl head T  $decl tail $new node }) ",
  $call concat ("$prop cons $func ($decl h T, $decl t node) { $prop tag \"cons\"  $decl head h  $decl tail $new t } } ",
                "$decl ints $specialize lst 0  $decl main $func () ($call ints.cons (1, ints.nil)).head ")))

$decl rec_c $call compile (rec_src)

$decl t53 $call check ("a program with a recursive type emits cleanly",
  $call eq_int (rec_c.nerrs, 0))

$decl t54 $call check ("the recursive field is a pointer, which is why the layout terminates",
  $call has (rec_c.code, " * f1; };"))

$decl t55 $call check ("the type a recursive binder names is a discriminated union (§7.5)",
  $call has (rec_c.code, "{ int64_t tag; union {"))

// --------------------------------------------- union into union (§7.4)
//
// §3.6 makes a union a set and §7.5 makes its order the discriminator, so
// using `<a,b>` where `<c,a,b>` is expected is a re-tag, not a copy: the same
// member sits at a different position in each.
$decl u2u_src $call concat (
  "$decl a { $prop tag \"a\"  $decl v 1 }  $decl b { $prop tag \"b\"  $decl v 2 } ",
  $call concat ("$decl c { $prop tag \"c\"  $decl v 3 }  $decl small $union (b, c)  $decl big $union (c, a, b) ",
                "$decl widen $func ($decl x big) $match x ($case {$prop tag \"a\"} x.v, $case x x.v) "))

$decl u2u_c $call compile ($call concat (u2u_src, "$decl main $func () $call widen (small) "))

$decl t56 $call check ("a union coerced into a larger union emits cleanly",
  $call eq_int (u2u_c.nerrs, 0))

$decl t57 $call check ("...as a switch on the source's discriminator",
  $call has (u2u_c.code, "switch ((int)"))

// `small` is `<b,c>` and `big` is `<a,b,c>`, both canonically ordered, so the
// source's `c` sits at position 1 and the target's at position 2 — the re-tag has
// to move it. That example matters: when the source's members happen to be a
// *prefix* of the target's canonical order the re-tag is the identity and this
// assertion would pass on a backend that wrongly copied the source's tag. It used
// to be such a case, which the ordering change exposed.
//
// Worth noting for later: identity re-tags are now common, and a switch whose
// every case writes the tag it read could be elided entirely.
$decl t58 $call check ("...that writes the target's position, not the source's",
  $call has (u2u_c.code, ".tag = 2;"))

// ------------------------------------------------- §4.16's function ABI entry
//
// §4.16's ABI mapping listed blocks, `&T`, `Int`, `Float`, `Str` and `array` and
// said nothing about a `$func`. The pair went out as the pair, which is a
// perfectly good C struct occupying two argument registers, so every argument
// after a callback was read from the wrong one — 1000 where 1042 was right, no
// `cc` complaint, no morphl diagnostic. The fixture answers 185 end to end; these
// pin the *shape*, since that is what the register layout turns on.
$decl cb_c $call compile ($call concat (
  "$decl dbl $func ($decl n 0) $call mul (n, 2) ",
  $call concat (
  "$decl ap $extern \"host_apply\" $func ($decl f dbl, $decl x 0) 0 ",
  "$decl main $func () $call ap (dbl, 21) ")))

$decl t59 $call check ("a callback parameter is a bare code pointer, not the pair",
  $call has (cb_c.code, "extern int64_t host_apply(mpl_fp"))
// A function-pointer type in C is a declarator, not a type name: as a *result* it
// wraps itself around the function's own name, which no concatenation of a type
// and a name produces. One typedef per function type makes every FFI position an
// identifier and the declarator grammar stops mattering.
$decl t60 $call check ("...spelt through a typedef",
  $call has (cb_c.code, "typedef int64_t (*mpl_fp"))
$decl t61 $call check ("the typedef precedes the declaration that names it",
  $call lt ($call idx (cb_c.code, "typedef int64_t (*mpl_fp"),
            $call idx (cb_c.code, "extern int64_t host_apply")))
$decl t62 $call check ("and the call site passes the code word alone",
  $call has (cb_c.code, ".code, "))

// The other direction. A C function pointer cannot be §7.3's `code`, because every
// morphl function takes `void *env` first and a C one does not — so the pair points
// at a generated adapter and carries the C pointer as its *environment*, which is
// exactly what that word is for and costs no allocation.
$decl pk_c $call compile ($call concat (
  "$decl dbl $func ($decl n 0) $call mul (n, 2) ",
  $call concat (
  "$decl pick $extern \"host_pick\" $func ($decl n 0) dbl ",
  "$decl main $func () { $decl f $call pick (0)  $decl r $call f (21) }.r ")))

$decl t63 $call check ("a function returned from C gets an adapter",
  $call has (pk_c.code, "static int64_t mpl_fpw"))
$decl t64 $call check ("...which calls through its environment",
  $call has (pk_c.code, ")env)("))
$decl t65 $call check ("...and the pair carries the C pointer there",
  $call has (pk_c.code, ".env = (void *)host_pick("))

// §6: a trait object is two pointers whatever its trait, its table is a static list of
// shims emitted once per implementation, and a member through it is a pair whose
// environment is the referent — so the call is an ordinary indirect one.
$decl tr_c $call compile ($call concat (
  "$decl shape { $prop area $func () 0 }  $decl r { $decl w 3  $prop area $func () r.w }  ",
  "$decl one $func ($decl s $traitsof shape) $call s.area ()  $decl main $func () $call one (r)"))
$decl t66 $call check ("a trait object is the referent and its table",
  $call has (tr_c.code, "typedef struct { void *ref; void *const *tbl; } mpl_tobj;"))
$decl t67 $call check ("the table is static and its entry a shim",
  $if ($call has (tr_c.code, "static void *const *mpl_tbl"))
      ($call has (tr_c.code, "(void *)mpl_tsh")) false)
// §4.10: the receiver is a reference, so the member's environment holds the referent's
// address — a copy (`e.c0 = *(…)env`) made in the shim's frame dangled once the member
// handed back an object over it.
$decl t68 $call check ("the shim passes the referent, not a copy of it",
  $if ($call has (tr_c.code, " e; e.c0 = (")) ($call not ($call has (tr_c.code, " e; e.c0 = *(")))
      false)
$decl t69 $call check ("a member through the object is the table's entry and the referent",
  $if ($call has (tr_c.code, ".tbl[0];")) ($call has (tr_c.code, ".ref;")) false)
$decl t70 $call check ("...and a coercion at a call takes the name's own storage",
  $call has (tr_c.code, ".ref = (void *)"))
// A program with no trait carries none of it, so its C is what it always was.
$decl t71 $call check ("no trait, no trait-object type",
  $call not ($call has (clo_c.code, "mpl_tobj")))

// §4.16 with a C prototype in the symbol: emitted with its name parenthesised, so it agrees
// with a header's declaration and a function-like macro of that name is not expanded; an
// argument cast to its C type and the result back.
$decl xp_c $call compile ("$decl abs $extern \"int abs(int)\" $func ($decl n 0) 0  $decl main $func () $call abs (-3) ")

$decl t72 $call check ("a C prototype is declared as written, its name parenthesised",
  $call has (xp_c.code, "int (abs)(int);"))
$decl t73 $call check ("...and called with each argument cast to its C type",
  $call has (xp_c.code, "(int64_t)((abs)((int)"))

// §7.4 on a function value: where the two C signatures differ — here a block result
// used as `()` — the coercion is a shim with the target's signature over the original
// pair; where they agree it is the pair itself, and nothing is generated.
$decl ad_c $call compile ("$decl run $func ($decl f $func ($decl n 0) ()) $call f (1)  $decl main $func () $call run ($func ($decl n 0) { $decl a n  $decl b n })")
$decl ad0_c $call compile ("$decl run $func ($decl f $func ($decl n 0) 0) $call f (1)  $decl main $func () $call run ($func ($decl n 0) n)")
// The shim's name is its content's (`ad_key`), so the test reads the shape, not the name.
$decl t74 $call check ("a coercion between C signatures that differ goes through a shim",
  $if ($call has (ad_c.code, "static int64_t mpl_ad_e_"))
      ($if ($call has (ad_c.code, "(void *env, int64_t a0)"))
           ($call has (ad_c.code, "(mpl_fun){(void *)mpl_ad_e_")) false) false)
$decl t75 $call check ("...which calls the original through its own signature and discards",
  $if ($call has (ad_c.code, "mpl_fun f = *(mpl_fun *)env;"))
      ($call has (ad_c.code, "  (void)r;\n  ret = 0;\n")) false)
$decl t76 $call check ("...and one between agreeing signatures is the pair, with no shim",
  $call not ($call has (ad0_c.code, "mpl_ad_")))

// §7.4 through a trait object: an entry whose member's C signature differs from the
// trait's is an adapter, and its table is named for the trait too; one that agrees keeps
// the member's own shim and the table its old name.
$decl tad_c $call compile ("$decl p { $prop mk $func () { $decl a 0 } }  $decl t $alloc { $prop mk $func () { $decl a 1  $decl b 2 } }  $decl u $func ($decl o $traitsof p) ($call o.mk ()).a  $decl main $func () $call u (t)")
$decl tad0_c $call compile ("$decl p { $prop mk $func () 0 }  $decl t $alloc { $prop mk $func () 1 }  $decl u $func ($decl o $traitsof p) $call o.mk ()  $decl main $func () $call u (t)")
$decl t77 $call check ("a table entry whose signature differs from the trait's is an adapter",
  $if ($call has (tad_c.code, "_a0(void *env)")) ($call has (tad_c.code, "_mpl_t")) false)
$decl t78 $call check ("...which passes the referent through to the member's shim",
  $call has (tad_c.code, "(env);\n"))
$decl t79 $call check ("...and one that agrees keeps the shim and the plain name",
  $call not ($call has (tad0_c.code, "_a0(void *env")))

// §5.1 lets a group stand for its first item and drop the rest; for now that is a note.
$decl gn_c $call compile ("$decl f $func ($decl n 0) n  $decl main $func () { $decl t (4, \"x\")  $decl ret $call f (t) }.ret")
$decl t80 $call check ("a group used as its first item is noted, not refused",
  $if ($call eq_int (gn_c.nerrs, 0)) ($call eq_int (gn_c.nnotes, 1)) false)
$decl t81 $call check ("...and reads the first item",
  $call has (gn_c.code, ".f0;"))

// A trait-to-trait adapter spells its member's signature from the parts of the member's
// type, and compiled alone nothing else interned `make`'s result: the adapter called it as
// answering `int64_t` and answered a zeroed `{a}`. The emit now reports a part it cannot
// spell, so the error count is the check, and the copy of `a` the proof of the fix.
$decl twu_c $call compile ("$decl wide_proto { $prop make $func ($decl n 0) { $decl a 0  $decl b 0 } }  $decl thin_proto { $prop make $func ($decl n 0) { $decl a 0 } }  $decl thin_a $func ($decl t $traitsof thin_proto) { $decl r $call t.make (8)  $decl ret r.a }.ret  $decl via $func ($decl w $traitsof wide_proto) $call thin_a (w)")
$decl t82 $call check ("an adapter's member result is interned, so its signature is spelt",
  $if ($call eq_int (twu_c.nerrs, 0)) ($call has (twu_c.code, "ret.f0 = r.f0;")) false)

// A member called through its receiver is a closure literal called where it stands; its
// environment is a local of the caller's frame, where the heap copy was never freed. A tail
// call that can come back round keeps the heap's, since it has to be a jump (§7.7).
$decl rv_c $call compile ("$decl mk $func ($decl n 0) { $decl o { $decl v n  $prop get $func ($decl k 0) $call add (o.v, k) }  $decl ret o }.ret  $decl main $func () { $decl o $call mk (3)  $decl a $call o.get (1)  $decl ret $call add (a, $call o.get (2)) }.ret")
$decl t83 $call check ("a receiver's member call takes its environment from the frame",
  $if ($call has (rv_c.code, "_e; mpl_env")) ($call not ($call has (rv_c.code, "sizeof(mpl_env")))
      false)
$decl rc_c $call compile ("$decl mk $func ($decl n 0) { $decl o { $decl v n  $prop down $func ($decl k 0) $if ($call lt (k, 1)) o.v ($call o.up ($call sub (k, 1)))  $prop up $func ($decl k 0) $call o.down (k) }  $decl ret o }.ret  $decl main $func () $call ($call mk (7)).down (10)")
$decl t84 $call check ("...but not one in a cycle of tail calls, which must be a jump",
  $if ($call has (rc_c.code, "_e; mpl_env")) ($call has (rc_c.code, "sizeof(mpl_env")) false)
// A member that calls itself passes its own environment on, to a call that returns before it
// does or, in tail position, to its own loop: that lets nothing out, so a sibling calling it
// still uses the frame. It used to count as letting the environment out, and every call into
// a recursive member — `std/map`'s `find`, from `has` — left eight bytes on the heap.
$decl rs_c $call compile ("$decl mk $func ($decl n 0) { $decl o { $decl v n  $prop sum $func ($decl k 0) $if ($call lt (k, 1)) 0 ($call add (k, $call o.sum ($call sub (k, 1))))  $prop find $func ($decl k 0) $if ($call lt (k, o.v)) ($call o.find ($call add (k, 1))) k  $prop both $func () $call add ($call o.sum (4), $call o.find (0)) }  $decl ret o }.ret  $decl main $func () { $decl o $call mk (3)  $decl ret $call o.both () }.ret")
$decl t85 $call check ("...nor one calling a member that calls itself",
  $if ($call eq_int (rs_c.nerrs, 0))
      ($if ($call has (rs_c.code, "_e; mpl_env")) ($call not ($call has (rs_c.code, "sizeof(mpl_env")))
           false)
      false)

$decl done $call nl ("all C backend tests passed")
