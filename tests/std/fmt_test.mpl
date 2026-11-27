// std/fmt's tests, as inline checks run by `std/test`: `mplc tests/std/fmt_test.mpl -L . -o …`
// from the repository root. A failure is reported on stderr and fails the run; `main` answers how
// many passed, which `zig build test-std` compares.

$decl C $import "std/core"
$decl F $import "std/fmt"
$decl L $import "std/list"
$decl S $import "std/str"
$decl T $import "std/test"
$decl to_str $primitives.to_str

$decl ints $specialize L.list 0

// A block with a `show` member, and one whose `show` shows its fields through theirs.
// A field may not be initialised from a same-named outer binding (§4.1), hence `px`.
$decl point $func ($decl px 0, $decl py 0) {
  $decl p   {
    $decl x px
    $decl y py
    $prop show $func ($decl b F.text)
      $do ($call b.write ("("))
          ($do ($call F.int (b, p.x))
               ($do ($call b.write (", ")) ($do ($call F.int (b, p.y)) ($call b.write (")")))))
  }
  $decl ret p
}.ret
$decl segment $func ($decl pa ($call point (0, 0)), $decl pz ($call point (0, 0))) {
  $decl s   {
    $decl a pa
    $decl z pz
    $prop show $func ($decl b F.text)
      $do ($call F.show (b, s.a)) ($do ($call b.write (" -> ")) ($call F.show (b, s.z)))
  }
  $decl ret s
}.ret

// Through a trait object, for when the type is not known until run time.
$decl via_object $func ($decl x F.showable) {
  $decl b   $call S.text ()
  $decl w   $call x.show (b)
  $decl ret $call S.copy_out ($call b.view ())
}.ret

// What one writer produced, alone.
$decl one $func ($decl f $func ($decl b F.text) ()) {
  $decl b   $call S.text ()
  $decl w   $call f (b)
  $decl ret $call S.copy_out ($call b.view ())
}.ret
$decl is $func ($decl f $func ($decl b F.text) (), $decl want "") $call eq ($call one (f), want)

// Doubles a literal cannot spell — there is no exponent — made exactly: scaling by two is
// exact until the range runs out.
$decl twice $func ($decl x 0.0, $decl n 0)
  $if ($call eq (n, 0)) x ($call twice ($call mul (x, 2.0), $call sub (n, 1)))
$decl halve $func ($decl x 0.0, $decl n 0)
  $if ($call eq (n, 0)) x ($call halve ($call div (x, 2.0), $call sub (n, 1)))
// `F.float`'s text of `x`.
$decl fl $func ($decl x 0.0) $call one ($func ($decl b F.text) $call F.float (b, x))

// The double whose bits are `n`, through a word of raw memory.
$decl fval $func ($decl x 0.0) x
$decl bits $func ($decl n 0) {
  $decl a   $call $primitives.raw_alloc (8)
  $decl w   $set ($call $primitives.unbox (a, 0)) n
  $decl x   $call fval ($call $primitives.unbox (a, 0.0))
  $decl f   $call $primitives.raw_free (a)
  $decl ret x
}.ret
// xorshift64.
$decl next $func ($decl s 0) {
  $decl a   $call bxor (s, $call shl (s, 13))
  $decl b   $call bxor (a, $call shr (a, 7))
  $decl ret $call bxor (b, $call shl (b, 17))
}.ret
// How many of `n` doubles of random bits `F.float` writes as §8's `to_str` does.
$decl agree $func ($decl s 0, $decl n 0, $decl k 0)
  $if ($call eq (n, 0)) k
      ($call agree ($call next (s), $call sub (n, 1),
           $if ($call eq ($call fl ($call bits (s)), $call to_str ($call bits (s))))
               ($call add (k, 1)) k))

$decl fmax   $call mul ($call sub (2.0, $call halve (1.0, 52)), $call twice (1.0, 1023))
$decl tiny_f $call halve (1.0, 1074)

$decl main $func () {
  $decl r   $call T.suite ()
  $decl c1  $call r.expect ("int", $call is ($func ($decl b F.text) $call F.int (b, -42), "-42"))
  $decl c2  $call r.expect_all ("float", $array ($call is ($func ($decl b F.text) $call F.float (b, 2.5), "2.5"),
                                                 $call is ($func ($decl b F.text) $call F.float (b, 3.0), "3.0")))
  $decl c3  $call r.expect ("str and bool", $call is ($func ($decl b F.text)
                $do ($call F.str (b, "ok "))
                    ($do ($call F.bool (b, true)) ($call F.bool (b, $call eq (1, 2)))),
                "ok truefalse"))
  $decl c4  $call r.expect ("code", $call is ($func ($decl b F.text)
                $do ($call F.code (b, 233)) ($call F.code (b, 55296)), "é\u{fffd}"))
  $decl c5  $call r.expect ("put, by type", $call is ($func ($decl b F.text)
                $do ($call F.put (b, 1))
                    ($do ($call F.put (b, " "))
                         ($do ($call F.put (b, 0.5)) ($call F.put (b, false)))), "1 0.5false"))
  $decl p   $call point (3, -4)
  $decl c6  $call r.expect_eq ("render a show member", $call F.render (p), "(3, -4)")
  $decl sg  $call segment ($call point (1, 2), p)
  $decl c7  $call r.expect_eq ("...nested", $call F.render (sg), "(1, 2) -> (3, -4)")
  $decl c8  $call r.expect ("show into a text in use", $call is ($func ($decl b F.text)
                $do ($call b.write ("p = ")) ($call F.show (b, p)), "p = (3, -4)"))
  $decl xs  $call ($call ($call ($call ints.empty ()).push (3)).push (2)).push (1)
  $decl c9  $call r.expect ("sep_by", $call is ($func ($decl b F.text)
                $call F.sep_by (b, xs, ", ", F.int), "1, 2, 3"))
  $decl c10 $call r.expect ("sep_by of nothing", $call is ($func ($decl b F.text)
                $call F.sep_by (b, $call ints.empty (), ", ", F.int), ""))
  $decl c11 $call r.expect_all ("hex", $array ($call is ($func ($decl b F.text) $call F.hex (b, 255), "ff"),
                                               $call is ($func ($decl b F.text) $call F.hex (b, 0), "0")))
  $decl c12 $call r.expect_all ("radix", $array ($call is ($func ($decl b F.text) $call F.radix (b, 10, 2), "1010"),
                                                 $call is ($func ($decl b F.text) $call F.radix (b, -5, 10), "-5")))
  $decl c13 $call r.expect_all ("...at the ends of Int", $array ($call is ($func ($decl b F.text)
                                                                     $call F.hex (b, -9223372036854775808), "-8000000000000000"),
                                                                 $call is ($func ($decl b F.text)
                                                                     $call F.radix (b, 9223372036854775807, 36), "1y2p0ij32e8e7")))
  $decl c14 $call r.expect_all ("pad_left and pad_right", $array ($call is ($func ($decl b F.text) $call F.pad_left (b, "ab", 5, "."), "...ab"),
                                                                  $call is ($func ($decl b F.text) $call F.pad_right (b, "ab", 4, " "), "ab  ")))
  $decl c15 $call r.expect_all ("...counts code points, and never cuts", $array ($call is ($func ($decl b F.text) $call F.pad_left (b, "é", 3, " "), "  é"),
                                                                                 $call is ($func ($decl b F.text) $call F.pad_left (b, "abcd", 2, " "), "abcd")))
  $decl c16 $call r.expect_all ("zeros", $array ($call is ($func ($decl b F.text) $call F.zeros (b, 7, 3), "007"),
                                                 $call is ($func ($decl b F.text) $call F.zeros (b, -7, 4), "-007")))
  $decl c17 $call r.expect ("quoted", $call is ($func ($decl b F.text)
                $call F.quoted (b, "say \"hi\"\n\\ é\u{1}"), "\"say \\\"hi\\\"\\n\\\\ é\\u{1}\""))
  $decl c18 $call r.expect ("quoted plain", $call is ($func ($decl b F.text)
                $call F.quoted (b, "plain"), "\"plain\""))
  $decl c19 $call r.expect_eq ("a showable object", $call via_object (sg), "(1, 2) -> (3, -4)")
  // Checked against C's `%.*f`: ties to even on the double's exact value, so 2.675 (just
  // below) goes down and 0.125 (exact) goes to the even 2.
  $decl c20 $call r.expect_all ("fixed rounds the exact value", $array ($call eq ($call F.fixed_str (2.675, 2), "2.67"),
                                                                        $call eq ($call F.fixed_str (0.125, 2), "0.12"),
                                                                        $call eq ($call F.fixed_str (0.375, 2), "0.38"),
                                                                        $call eq ($call F.fixed_str (9.995, 2), "9.99")))
  $decl c21 $call r.expect_all ("...ties to even at no decimals", $array ($call eq ($call F.fixed_str (2.5, 0), "2"),
                                                                          $call eq ($call F.fixed_str (3.5, 0), "4"),
                                                                          $call eq ($call F.fixed_str (0.5, 0), "0"),
                                                                          $call eq ($call F.fixed_str (1.0, 0), "1")))
  $decl c22 $call r.expect_all ("...and the sign is kept", $array ($call eq ($call F.fixed_str (-1.5, 0), "-2"),
                                                                   $call eq ($call F.fixed_str (-0.0, 1), "-0.0"),
                                                                   $call eq ($call F.fixed_str (-0.001, 2), "-0.00"),
                                                                   $call eq ($call F.fixed_str (0.0, 3), "0.000")))
  $decl c23 $call r.expect_all ("...digits past the double's own", $array ($call eq ($call F.fixed_str (0.1, 20), "0.10000000000000000555"),
                                                                           $call eq ($call F.fixed_str (123.456, 3), "123.456"),
                                                                           $call eq ($call F.fixed_str (0.0000001, 3), "0.000")))
  $decl c24 $call r.expect_all ("...big whole numbers", $array ($call eq ($call F.fixed_str (10000000000000000000000.0, 1), "10000000000000000000000.0"),
                                                                $call eq ($call F.fixed_str (fmax, 0), "179769313486231570814527423731704356798070567525844996598917476803157260780028538760589558632766878171540458953514382464234321326889464182768467546703537516986049910576551282076245490090389328944075868508455133942304583236903222948165808559332123348274797826204144723168738177180919299881250404026184124858368")))
  $decl tiny $call F.fixed_str (tiny_f, 1074)
  $decl c25 $call r.expect_all ("...the smallest subnormal, every digit", $array ($call eq ($call len (tiny), 1076),
                                                                                  $call eq ($call slice (tiny, 0, 8), "0.000000"),
                                                                                  $call eq ($call slice (tiny, 1056, 1076), "19718265533447265625")))
  $decl c26 $call r.expect_all ("...not a number, nor infinite", $array ($call eq ($call F.fixed_str ($call div (0.0, 0.0), 2), "nan"),
                                                                         $call eq ($call F.fixed_str ($call div (1.0, 0.0), 2), "inf"),
                                                                         $call eq ($call F.fixed_str ($call div (-1.0, 0.0), 2), "-inf")))
  $decl c27 $call r.expect ("fixed writes into the text",
                $call is ($func ($decl b F.text) $call F.fixed (b, 3.14159, 2), "3.14"))
  // Digits written straight into the text, at their edges.
  $decl c28 $call r.expect ("int of the most negative",
                $call is ($func ($decl b F.text) $call F.int (b, -9223372036854775808),
                    "-9223372036854775808"))
  $decl c29 $call r.expect_all ("zeros of the most negative and of zero",
                $array ($call is ($func ($decl b F.text) $call F.zeros (b, -9223372036854775808, 22),
                            "-009223372036854775808"),
                        $call is ($func ($decl b F.text) $call F.zeros (b, 0, 3), "000")))
  $decl c30 $call r.expect_eq ("radix_str", $call F.radix_str (-255, 16), "-ff")
  $decl c31 $call r.expect_all ("fixed across limbs",
                $array ($call eq ($call F.fixed_str (123456789012.5, 1), "123456789012.5"),
                        $call eq ($call F.fixed_str (1000000000.0, 0), "1000000000")))
  // The shortest digits that read back, at the edges of `%g`'s layout and of the range.
  $decl c32 $call r.expect_all ("float, shortest", $array ($call eq ($call fl (0.1), "0.1"),
                                                           $call eq ($call fl ($call add (0.1, 0.2)), "0.30000000000000004"),
                                                           $call eq ($call fl (9007199254740993.0), "9007199254740992.0"),
                                                           $call eq ($call fl ($call neg (0.0)), "-0.0"),
                                                           $call eq ($call fl (123456789012345678.0), "1.2345678901234568e+17")))
  $decl c33 $call r.expect_all ("float, its layout", $array ($call eq ($call fl (100000000000000.0), "100000000000000.0"),
                                                             $call eq ($call fl (1000000000000000.0), "1e+15"),
                                                             $call eq ($call fl (0.0001), "0.0001"),
                                                             $call eq ($call fl (0.00001), "1e-05")))
  $decl c34 $call r.expect_all ("float, its range", $array ($call eq ($call fl (fmax), "1.7976931348623157e+308"),
                                                            $call eq ($call fl (tiny_f), "4.94065645841247e-324"),
                                                            $call eq ($call fl ($call halve (1.0, 1022)), "2.2250738585072014e-308"),
                                                            $call eq ($call fl ($call div (0.0, 0.0)), "nan")))
  $decl c35 $call r.expect_eq ("float as to_str, on random bits",
                $call agree (88172645463325252, 20000, 0), 20000)
  $decl c36 $call r.expect ("value: each primitive, a Str quoted, a block by its show",
                $call is ($func ($decl b F.text)
                    $do ($call F.value (b, 1))
                        ($do ($call b.write (" "))
                             ($do ($call F.value (b, 0.5))
                                  ($do ($call b.write (" "))
                                       ($do ($call F.value (b, "a\"b"))
                                            ($do ($call b.write (" "))
                                                 ($do ($call F.value (b, false))
                                                      ($do ($call b.write (" "))
                                                           ($call F.value (b, p))))))))),
                    "1 0.5 \"a\\\"b\" false (3, -4)"))
  $decl cell $new 7
  $decl c37 $call r.expect ("value of storage writes what it holds",
                $call is ($func ($decl b F.text) $call F.value (b, cell), "7"))
  $decl ret $call r.finish ()
}.ret
