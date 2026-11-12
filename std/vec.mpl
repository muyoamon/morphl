// std/vec: a growable array, `$specialize V.vec <example>` per element type —
// `$decl ivec $specialize V.vec 0` — owning its buffer (STDLIB.md, P3; TEXT.md, step 7).
//
// `ivec.new` is a constructor (§5.3a), as `std/str`'s `text` is: `$decl v $call ivec.new (8)`
// is frame storage of the scope it stands in, with room for 8, and its deferral frees the
// buffer when that scope ends; `$alloc $call ivec.new (8)` is a heap vec, its buffer freed by
// `$free`. The buffer is from `from`, an `M.any`, the root's unless it is given one —
// `$call ivec.new (8, allocator)` with an arena bound draws from the arena. A vec is storage,
// so a name bound to one is the vec and not a copy. `push` doubles the room when it runs out,
// so a run of pushes costs O(1) each, amortised. `get` and `set` panic outside
// `0 .. length () - 1`, which is a bug (§4.15), and `pop` answers an option. `items` is the
// elements as a `std/seq` sequence, from the front, and `as_array` as a `[T]` — §8's view of
// the buffer, valid until the vec next grows or is released, as a pointer is after `realloc`.

$decl C $import "std/core"
$decl L $import "std/list"
$decl M $import "std/mem"
$decl Q $import "std/seq"

$decl array_view $primitives.array_view
$decl size_of    $primitives.size_of

$decl in_range $func ($decl i 0, $decl n 0) $if ($call lt (i, 0)) false ($call lt (i, n))

// The state every vec has whatever its elements — its buffer's address, its room and its
// count — as cells of the vec's own, built where the vec is (§5.3a's composition). What
// reads a vec takes it as this, the prefix every vec has (§5.1): sibling props are typed
// against each other's placeholders, so the type has to be written before `new` is.
$decl proto_st $const $new {
  $decl p   $mut $new 0
  $decl cap $mut $new 0
  $decl n   $mut $new 0
}

$decl vec $template T {
  $prop list $specialize L.list T

  // An element read out of the array (§5.4: `at` answers a reference, and a function's
  // result keeps one), as `C.ival` reads an `Int`.
  $prop val $func ($decl x T) x

  // The bytes `k` elements take, and the buffer as an array of its room.
  $prop bytes $func ($decl k 0) $call mul (k, $call size_of (T))
  $prop elems $func ($decl s proto_st)
    $call array_view ($call C.ival (s.p), $call C.ival (s.cap), T)
  // A buffer of `k` elements from `al`, or none for no room.
  $prop fresh $func ($decl al M.any, $decl k 0)
    $if ($call lt (0, k)) {
      $decl b    $call al.alloc ($call bytes (k))
      $decl ret2 $if ($call eq (b, 0)) ($call panic ("vec: out of memory")) b
    }.ret2 0

  // `src`'s first `n` elements into `dst`; `src` is only read, so it may be a `const [T]`.
  $prop copy $func ($decl src $const ($call array_view (0, 0, T)),
                    $decl dst $call array_view (0, 0, T), $decl i 0, $decl n 0)
    $if ($call lt (i, n))
        ($do ($set ($call at (dst, i)) ($call at (src, i)))
             ($call copy (src, dst, $call add (i, 1), n)))
        ()

  // Each element from `j - 1` down to `i` moved up one place, and from `i + 1` up to
  // `n - 1` down one, in the array itself.
  $prop shift_up $func ($decl a $call array_view (0, 0, T), $decl i 0, $decl j 0)
    $if ($call lt (i, j))
        ($do ($set ($call at (a, j)) ($call at (a, $call sub (j, 1))))
             ($call shift_up (a, i, $call sub (j, 1))))
        ()
  $prop shift_down $func ($decl a $call array_view (0, 0, T), $decl i 0, $decl n 0)
    $if ($call lt ($call add (i, 1), n))
        ($do ($set ($call at (a, i)) ($call at (a, $call add (i, 1))))
             ($call shift_down (a, $call add (i, 1), n)))
        ()

  $prop length_of $func ($decl s proto_st) $call C.ival (s.n)
  $prop get_of    $func ($decl s proto_st, $decl i 0)
    $if ($call in_range (i, $call C.ival (s.n))) ($call val ($call at ($call elems (s), i)))
        ($call panic ("vec: get out of range"))

  // Room for `need` elements at least: a buffer of twice the room, the elements copied
  // across, and then the old one freed.
  $prop grow $func ($decl s proto_st, $decl al M.any, $decl need 0) {
    $decl k   $call C.ival (s.n)
    $decl c0  $call C.ival (s.cap)
    $decl nc  $call C.max_int ($call C.max_int ($call mul (c0, 2), need), 4)
    $decl nb  $call fresh (al, nc)
    $decl c   $call copy ($call elems (s), $call array_view (nb, nc, T), 0, k)
    // A vec with no room has had no buffer to free.
    $decl f   $if ($call eq (c0, 0)) () ($call al.free ($call C.ival (s.p), $call bytes (c0)))
    $decl s0  $set s.p nb
    $decl ret $set s.cap nc
  }.ret

  $prop new $func ($decl room 0, $decl from M.any) $new {
    $decl p   $mut $new ($call fresh (from, room))
    $decl cap $mut $new ($call C.max_int (room, 0))
    $decl n   $mut $new 0
    // Kept in a field, since a deferral may name only the block's own bindings (§4.15a);
    // the vec holds it as a reference, so it must end before the allocator does.
    $decl al  from
    $prop length   $func () $call C.ival (new.n)
    $prop is_empty $func () $call eq ($call C.ival (new.n), 0)
    $prop capacity $func () $call C.ival (new.cap)
    $prop push $func ($decl x T) {
      $decl k   $call C.ival (new.n)
      $decl g   $if ($call eq (k, $call C.ival (new.cap)))
                    ($call grow (new, new.al, $call add (k, 1))) 0
      $decl w   $set ($call at ($call elems (new), k)) x
      $decl ret $set new.n ($call add (k, 1))
    }.ret
    $prop get $func ($decl i 0) $call get_of (new, i)
    $prop set $func ($decl i 0, $decl x T)
      $if ($call in_range (i, $call C.ival (new.n))) ($set ($call at ($call elems (new), i)) x)
          ($call panic ("vec: set out of range"))
    // The last element, removed, as an option.
    $prop pop $func ()
      $if ($call eq ($call C.ival (new.n), 0)) none {
        $decl k    $call sub ($call C.ival (new.n), 1)
        $decl s    $set new.n k
        $decl ret2 $call C.some ($call val ($call at ($call elems (new), k)))
      }.ret2
    // `x` at position `i`, `0 .. length ()`, the elements from `i` on moved up one.
    $prop insert_at $func ($decl i 0, $decl x T)
      $if ($call in_range (i, $call add ($call C.ival (new.n), 1))) {
        $decl k    $call C.ival (new.n)
        $decl p    $call new.push (x)
        $decl u    $call shift_up ($call elems (new), i, k)
        $decl ret2 $set ($call at ($call elems (new), i)) x
      }.ret2 ($call panic ("vec: insert_at out of range"))
    // The element at `i` taken out, the ones after it moved down one.
    $prop remove_at $func ($decl i 0)
      $if ($call in_range (i, $call C.ival (new.n))) {
        $decl x    $call val ($call at ($call elems (new), i))
        $decl d    $call shift_down ($call elems (new), i, $call C.ival (new.n))
        $decl s    $set new.n ($call sub ($call C.ival (new.n), 1))
        $decl ret2 x
      }.ret2 ($call panic ("vec: remove_at out of range"))
    $prop clear $func () $set new.n 0
    $prop items $func () $call seq_from (new, 0)
    // The elements as an array, the buffer itself: valid until the vec grows or is released.
    $prop as_array $func () $call array_view ($call C.ival (new.p), $call C.ival (new.n), T)
    // The elements as a `std/list` list, in order.
    $prop to_list $func () $call list_go (new, $call sub ($call C.ival (new.n), 1),
                                          $call list.empty ())
    $defer $if ($call eq ($call C.ival (cap), 0)) ()
               ($call al.free ($call C.ival (p), $call bytes ($call C.ival (cap))))
  }

  // From the back, pushing, so the list comes out in order.
  $prop list_go $func ($decl s proto_st, $decl i 0, $decl acc ($call list.empty ()))
    $if ($call lt (i, 0)) acc
        ($call list_go (s, $call sub (i, 1), $call acc.push ($call get_of (s, i))))

  // A sequence over `s` from index `i`: what it reads is the vec as it is then.
  // A member reads only its receiver (§4.10), so the vec is a field.
  $prop seq_from $func ($decl s proto_st, $decl i 0) {
    $decl w   {
      $decl src  s
      $decl from i
      $prop is_empty $func () $call C.not ($call lt (w.from, $call length_of (w.src)))
      $prop head     $func () $call get_of (w.src, w.from)
      $prop rest     $func () $call seq_from (w.src, $call add (w.from, 1))
    }
    $decl ret w
  }.ret
}

// ---------------------------------------------------------------- sorted_vec

// A vec kept in the order `less` gives, by construction: `insert` puts an element after any
// equal to it, so equal elements keep the order they arrived in, and nothing can write a
// position — there is no `set` and no `push`. So `search` needs no precondition, unlike
// `std/seq`'s, which it is: a `sorted_vec` is `indexed_of` too.
//
//   $decl isv $specialize V.sorted_vec 0
//   $decl s   $call isv.new ($func ($decl a 0, $decl b 0) $call lt (a, b))
//
// Like a vec it is a constructor, and holds its vec as a part of its own (§5.3a).
// `insert` and `remove` move the elements after the position, O(n); `search`, `get`,
// `min` and `max` are O(log n) or better.
$decl sorted_vec $template T {
  $prop base $specialize vec T

  // The first position whose element `x` is less than: where `x` goes after its equals.
  $prop upper_go $func ($decl s proto_st, $decl x T,
                        $decl less $func ($decl a T, $decl b T) C.bool, $decl lo 0, $decl hi 0)
    $if ($call lt (lo, hi)) {
      $decl mid  $call div ($call add (lo, hi), 2)
      $decl ret2 $if ($call less (x, $call base.get_of (s, mid)))
                     ($call upper_go (s, x, less, lo, mid))
                     ($call upper_go (s, x, less, $call add (mid, 1), hi))
    }.ret2 lo

  $prop new $func ($decl l $func ($decl a T, $decl b T) C.bool, $decl room 0,
                   $decl from M.any) $new {
    $decl data $call base.new (room, from)
    $decl less l
    $prop length   $func () $call new.data.length ()
    $prop is_empty $func () $call new.data.is_empty ()
    $prop get      $func ($decl i 0) $call new.data.get (i)
    $prop insert   $func ($decl x T) {
      $decl i   $call upper_go (new.data, x, new.less, 0, $call new.data.length ())
      $decl ret $call new.data.insert_at (i, x)
    }.ret
    // The first position holding `x`, as an option.
    $prop search   $func ($decl x T) $call Q.search_by (new.data, x, new.less)
    // The first element equal to `x` taken out; whether there was one.
    $prop remove   $func ($decl x T) {
      $decl o   $call Q.search_by (new.data, x, new.less)
      $decl ret $match o (
          $case {$prop tag "some"} $do ($call new.data.remove_at (o.v)) true,
          $case o false
        )
    }.ret
    $prop min      $func ()
      $if ($call new.data.is_empty ()) none ($call C.some ($call new.data.get (0)))
    $prop max      $func ()
      $if ($call new.data.is_empty ()) none
          ($call C.some ($call new.data.get ($call sub ($call new.data.length (), 1))))
    $prop clear    $func () $call new.data.clear ()
    $prop items    $func () $call new.data.items ()
    $prop to_list  $func () $call new.data.to_list ()
  }
}
