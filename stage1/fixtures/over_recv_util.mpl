// `over_recv_ctor.mpl`'s module: a block whose overload member names its receiver.
$decl b {
  $decl w 7
  $prop scale $overload ($func ($decl k 0) $call mul (b.w, k), $func ($decl s "") $call len (s))
}
