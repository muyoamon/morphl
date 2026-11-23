// std/rand: random numbers (OS.md). A generator is SplitMix64 — one 64-bit cell of state,
// fast, and good enough for simulation, sampling and shuffling, but predictable from its
// output, so never for a secret: `secure ()` is the kernel's randomness, for that and for a
// seed.
//
//   $decl R $import "std/rand"
//   $decl g $call R.new ($call R.seed ())   // or R.new (42), the same numbers every run
//   $call g.below (6)                       // 0 .. 5, each equally likely
//
// `new` is a constructor (§5.3a), as `std/vec`'s is: the generator is storage where it is
// called, or `$alloc $call R.new (…)`. A function taking one is written
// `$decl g $call R.new (0)`.

$decl C $import "std/core"
$decl I $import "std/io"

$decl box_ptr $primitives.box_ptr

// ------------------------------------------------------------------ the mix

// SplitMix64's constants (Steele, Lea and Flood, 2014), as the `Int`s their 64 bits are.
$decl golden -7046029254386353131
$decl mix1   -4658895280553007687
$decl mix2   -7723592293110705685

// A logical right shift, 1 <= n <= 63: §8's `shr` copies the sign in, so the top `n` bits
// are masked off.
$decl lshr $func ($decl x 0, $decl n 0)
  $call band ($call shr (x, n), $call sub_wrap ($call shl (1, $call sub (64, n)), 1))
$decl xshr $func ($decl x 0, $decl n 0) $call bxor (x, $call lshr (x, n))

// The state moved on by the golden gamma, and its mix.
$decl mix  $func ($decl z 0) {
  $decl z1  $call mul_wrap ($call xshr (z, 30), mix1)
  $decl z2  $call mul_wrap ($call xshr (z1, 27), mix2)
  $decl ret $call xshr (z2, 31)
}.ret
$decl step $func ($decl c $mut $new 0)
  $call mix ($set c ($call add_wrap ($call C.ival (c), golden)))

// 2^63 - 1, and 2^63 mod `n` for 0 < n: a draw of 63 bits at most `top - rest (n)` is
// accepted, which leaves the same number of draws for every remainder.
$decl top  9223372036854775807
$decl rest $func ($decl n 0) $call mod ($call add ($call mod (top, n), 1), n)

// ---------------------------------------------------------------- generator

$decl new $func ($decl seed 0) $new {
  $decl s $mut $new seed

  // Any 64-bit `Int`.
  $prop next $func () $call step (new.s)

  // Uniform in 0 .. n - 1; `n` must be positive. A draw in the last, partial span of `n` is
  // drawn again, so no remainder is likelier than another (it happens less than once in
  // two draws even for the worst `n`).
  $prop below $func ($decl n 0)
    $if ($call lt (0, n))
        ($call new.below_go (n, $call rest (n), $call lshr ($call new.next (), 1)))
        ($call panic ("std/rand: below needs a positive bound"))
  $prop below_go $func ($decl n 0, $decl r 0, $decl u 0)
    $if ($call lt ($call sub (top, r), u))
        ($call new.below_go (n, r, $call lshr ($call new.next (), 1)))
        ($call mod (u, n))

  // Uniform in lo .. hi - 1; `hi` must be above `lo`.
  $prop range $func ($decl lo 0, $decl hi 0) $call add (lo, $call new.below ($call sub (hi, lo)))

  // Uniform in [0, 1): the top 53 bits, which a `Float` holds exactly, over 2^53.
  $prop float $func ()
    $call div ($call to_float ($call lshr ($call new.next (), 11)), 9007199254740992.0)

  // `true` or `false`, equally likely.
  $prop coin $func () $call lt ($call new.next (), 0)
}

// ------------------------------------------------------------------- kernel

// 64 bits from the kernel's generator, `getrandom (2)`, which blocks only until the system
// has gathered enough entropy after boot. Eight bytes are never cut short once begun, so the
// only failure to retry is a signal before it began; any other — no such call, say —
// panics, since there is nothing random to answer instead.
$decl c_getrandom $extern "long getrandom(void *, unsigned long, unsigned int)"
  $func ($decl p 0, $decl n 0, $decl flags 0) 0
$decl e_intr 4

$decl kernel_try $func () {
  $decl c   $new 0
  $decl rc  $call c_getrandom ($call box_ptr (c), 8, 0)
  $decl e   $if ($call lt (rc, 0)) ($call errno ()) 0
  $decl ret { $decl got $call eq (rc, 8)  $decl again $call eq (e, e_intr)  $decl v $call C.ival (c)
              $decl err e }
}.ret
$decl secure_from $func ($decl k $call kernel_try ())
  $if k.got k.v
      ($if k.again ($call secure_from ($call kernel_try ()))
           ($call panic ($call $primitives.concat ("std/rand: getrandom failed: ",
                                                   $call I.describe (k.err)))))
$decl secure $func () $call secure_from ($call kernel_try ())

// A seed for `new` that differs every run.
$decl seed $func () $call secure ()
