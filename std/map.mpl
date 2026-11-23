// std/map: an ordered map, `$specialize M.map (<key example>, <value example>)` per pair of
// types — `$decl ages $specialize M.map ("", 0)` — over `std/vec` (STDLIB.md, D9).
//
//   $decl m $call ages.new (S.less)              // `std/str`'s order on `Str`
//   $call m.put ("ada", 36)          $call m.get ("ada")      // some 36
//
// A weight-balanced tree (Adams's, with Hirai and Yamamoto's parameters ⟨3, 2⟩, proved
// to keep the balance under insertion and deletion alike). Every node knows its subtree's
// size, which is what balances it and what reads the entries by position: `put`, `get`,
// `has`, `remove`, `key_at` and `slot` are O(log n), and the height is at most
// log₄⁄₃ (n + 1) — about 2.4 log₂ n. Two keys are the same key when neither is less than the
// other.
//
// The nodes are dense, five vecs side by side: keys and values, and each node's left child,
// right child and size, by node number. Node 0 is the empty tree, of size 0, and its left
// child is the root; node `t` ≥ 1 holds the key at `t - 1`. `remove` moves the last node
// into the removed one's place, so nothing is left to step over. Like a vec it is a
// constructor (§5.3a), holding its vecs as parts of its own: a frame map is released with its
// scope and `$alloc` of the call by `$free`, and `from`, an `M.any`, is what they draw from.

$decl C $import "std/core"
$decl M $import "std/mem"
$decl V $import "std/vec"

// Whether a subtree of `a` nodes may stand beside one of `b` (δ = 3, by weights, a size
// plus one), and whether a rotation that restores it is single (ρ = 2).
$decl balanced $func ($decl a 0, $decl b 0)
  $call C.not ($call lt ($call mul (3, $call add (a, 1)), $call add (b, 1)))
$decl single   $func ($decl a 0, $decl b 0)
  $call lt ($call add (a, 1), $call mul (2, $call add (b, 1)))

$decl map $template (K, V0) {
  $prop kvec $specialize V.vec K
  $prop vvec $specialize V.vec V0
  $prop ivec $specialize V.vec 0

  // The node at position `i` of `t`'s subtree, in key order, `0 <= i < size`: read off the
  // three structure vecs, which is all a sequence holds.
  $prop node_in $func ($decl ls V.proto_st, $decl rs V.proto_st, $decl ss V.proto_st,
                       $decl t 0, $decl i 0) {
    $decl l   $call ivec.get_of (ls, t)
    $decl n   $call ivec.get_of (ss, l)
    $decl ret $if ($call lt (i, n)) ($call node_in (ls, rs, ss, l, i))
                  ($if ($call eq (i, n)) t
                       ($call node_in (ls, rs, ss, $call ivec.get_of (rs, t),
                                       $call sub (i, $call add (n, 1)))))
  }.ret
  // Whether a sequence from position `i` is done: the root's size is the count.
  $prop past $func ($decl ls V.proto_st, $decl ss V.proto_st, $decl i 0)
    $call C.not ($call lt (i, $call ivec.get_of (ss, $call ivec.get_of (ls, 0))))

  // The keys, and the values, from position `i` in key order: what one reads is the map as
  // it is then. A member reads only its receiver (§4.10), so the vecs are fields.
  $prop kseq $func ($decl ks V.proto_st, $decl ls V.proto_st, $decl rs V.proto_st,
                    $decl ss V.proto_st, $decl i 0) {
    $decl w   {
      $decl kk ks
      $decl l  ls
      $decl r  rs
      $decl s  ss
      $decl at i
      $prop is_empty $func () $call past (w.l, w.s, w.at)
      $prop head     $func ()
        $call kvec.get_of (w.kk, $call sub ($call node_in (w.l, w.r, w.s,
                                                           $call ivec.get_of (w.l, 0), w.at), 1))
      $prop rest     $func () $call kseq (w.kk, w.l, w.r, w.s, $call add (w.at, 1))
    }
    $decl ret w
  }.ret
  $prop vseq $func ($decl vs V.proto_st, $decl ls V.proto_st, $decl rs V.proto_st,
                    $decl ss V.proto_st, $decl i 0) {
    $decl w   {
      $decl vv vs
      $decl l  ls
      $decl r  rs
      $decl s  ss
      $decl at i
      $prop is_empty $func () $call past (w.l, w.s, w.at)
      $prop head     $func ()
        $call vvec.get_of (w.vv, $call sub ($call node_in (w.l, w.r, w.s,
                                                           $call ivec.get_of (w.l, 0), w.at), 1))
      $prop rest     $func () $call vseq (w.vv, w.l, w.r, w.s, $call add (w.at, 1))
    }
    $decl ret w
  }.ret

  $prop new $func ($decl by $func ($decl a K, $decl b K) C.bool, $decl from M.any) $new {
    $decl ks    $call kvec.new (0, from)
    $decl vs    $call vvec.new (0, from)
    $decl lv    $call ivec.new (0, from)
    $decl rv    $call ivec.new (0, from)
    $decl sv    $call ivec.new (0, from)
    $decl less  by
    // What the last `put` or `remove` found: whether the key was new, the node taken out,
    // and the node `glue` lifted out of a subtree to join two.
    $decl added $mut $new 0
    $decl gone  $mut $new 0
    $decl took  $mut $new 0
    // Node 0, the empty tree, whose left child is the root.
    $decl head  $do ($call lv.push (0)) ($do ($call rv.push (0)) ($call sv.push (0)))

    $prop lft  $func ($decl t 0) $call new.lv.get (t)
    $prop rgt  $func ($decl t 0) $call new.rv.get (t)
    $prop size $func ($decl t 0) $call new.sv.get (t)
    $prop key  $func ($decl t 0) $call new.ks.get ($call sub (t, 1))
    $prop root $func () $call new.lv.get (0)

    $prop length   $func () $call new.ks.length ()
    $prop is_empty $func () $call new.ks.is_empty ()

    // `t`'s size from its children's.
    $prop fix $func ($decl t 0)
      $call new.sv.set (t, $call add ($call add ($call new.size ($call new.lft (t)),
                                                 $call new.size ($call new.rgt (t))), 1))
    // The rotations, each answering the subtree's new root.
    $prop single_l $func ($decl a 0) {
      $decl b   $call new.rgt (a)
      $decl w1  $call new.rv.set (a, $call new.lft (b))
      $decl w2  $call new.lv.set (b, a)
      $decl f1  $call new.fix (a)
      $decl f2  $call new.fix (b)
      $decl ret b
    }.ret
    $prop single_r $func ($decl a 0) {
      $decl b   $call new.lft (a)
      $decl w1  $call new.lv.set (a, $call new.rgt (b))
      $decl w2  $call new.rv.set (b, a)
      $decl f1  $call new.fix (a)
      $decl f2  $call new.fix (b)
      $decl ret b
    }.ret
    $prop double_l $func ($decl a 0) {
      $decl b   $call new.rgt (a)
      $decl c   $call new.lft (b)
      $decl w1  $call new.rv.set (a, $call new.lft (c))
      $decl w2  $call new.lv.set (b, $call new.rgt (c))
      $decl w3  $call new.lv.set (c, a)
      $decl w4  $call new.rv.set (c, b)
      $decl f1  $call new.fix (a)
      $decl f2  $call new.fix (b)
      $decl f3  $call new.fix (c)
      $decl ret c
    }.ret
    $prop double_r $func ($decl a 0) {
      $decl b   $call new.lft (a)
      $decl c   $call new.rgt (b)
      $decl w1  $call new.lv.set (a, $call new.rgt (c))
      $decl w2  $call new.rv.set (b, $call new.lft (c))
      $decl w3  $call new.rv.set (c, a)
      $decl w4  $call new.lv.set (c, b)
      $decl f1  $call new.fix (a)
      $decl f2  $call new.fix (b)
      $decl f3  $call new.fix (c)
      $decl ret c
    }.ret
    $prop rot_l $func ($decl t 0) {
      $decl r   $call new.rgt (t)
      $decl ret $if ($call single ($call new.size ($call new.lft (r)),
                                   $call new.size ($call new.rgt (r))))
                    ($call new.single_l (t)) ($call new.double_l (t))
    }.ret
    $prop rot_r $func ($decl t 0) {
      $decl l   $call new.lft (t)
      $decl ret $if ($call single ($call new.size ($call new.rgt (l)),
                                   $call new.size ($call new.lft (l))))
                    ($call new.single_r (t)) ($call new.double_r (t))
    }.ret
    // `t` with its size made right and, if one child outweighs the other, rotated: one
    // insertion or deletion below it needs no more.
    $prop balance $func ($decl t 0) {
      $decl f   $call new.fix (t)
      $decl sl  $call new.size ($call new.lft (t))
      $decl sr  $call new.size ($call new.rgt (t))
      $decl ret $if ($call C.and ($call balanced (sl, sr), $call balanced (sr, sl))) t
                    ($if ($call lt (sr, sl)) ($call new.rot_r (t)) ($call new.rot_l (t)))
    }.ret

    // The node holding `k` in `t`'s subtree, or 0.
    $prop find $func ($decl t 0, $decl k K)
      $if ($call eq (t, 0)) 0
          ($if ($call new.less (k, $call new.key (t))) ($call new.find ($call new.lft (t), k))
               ($if ($call new.less ($call new.key (t), k))
                    ($call new.find ($call new.rgt (t), k)) t))
    $prop has    $func ($decl k K) $call lt (0, $call new.find ($call new.root (), k))
    $prop get    $func ($decl k K) {
      $decl t   $call new.find ($call new.root (), k)
      $decl ret $if ($call eq (t, 0)) none ($call C.some ($call new.vs.get ($call sub (t, 1))))
    }.ret
    $prop get_or $func ($decl k K, $decl d V0) {
      $decl t   $call new.find ($call new.root (), k)
      $decl ret $if ($call eq (t, 0)) d ($call new.vs.get ($call sub (t, 1)))
    }.ret

    // A new node of `k` and `v`, its number.
    $prop leaf $func ($decl k K, $decl v V0) {
      $decl pk  $call new.ks.push (k)
      $decl pv  $call new.vs.push (v)
      $decl pl  $call new.lv.push (0)
      $decl pr  $call new.rv.push (0)
      $decl ps  $call new.sv.push (1)
      $decl a   $set new.added 1
      $decl ret $call new.ks.length ()
    }.ret
    // `t`'s subtree with `k` mapped to `v`, its root.
    $prop ins $func ($decl t 0, $decl k K, $decl v V0)
      $if ($call eq (t, 0)) ($call new.leaf (k, v))
          ($if ($call new.less (k, $call new.key (t)))
               ($do ($call new.lv.set (t, $call new.ins ($call new.lft (t), k, v)))
                    ($call new.balance (t)))
               ($if ($call new.less ($call new.key (t), k))
                    ($do ($call new.rv.set (t, $call new.ins ($call new.rgt (t), k, v)))
                         ($call new.balance (t)))
                    ($do ($call new.vs.set ($call sub (t, 1), v)) t)))
    // `k` mapped to `v`, replacing what it was mapped to; whether `k` is new.
    $prop put $func ($decl k K, $decl v V0) {
      $decl a0  $set new.added 0
      $decl w   $call new.lv.set (0, $call new.ins ($call new.root (), k, v))
      $decl ret $call eq ($call C.ival (new.added), 1)
    }.ret

    // `t`'s subtree without its least node, or its greatest, which `took` names.
    $prop drop_min $func ($decl t 0)
      $if ($call eq ($call new.lft (t), 0)) ($do ($set new.took t) ($call new.rgt (t)))
          ($do ($call new.lv.set (t, $call new.drop_min ($call new.lft (t))))
               ($call new.balance (t)))
    $prop drop_max $func ($decl t 0)
      $if ($call eq ($call new.rgt (t), 0)) ($do ($set new.took t) ($call new.lft (t)))
          ($do ($call new.rv.set (t, $call new.drop_max ($call new.rgt (t))))
               ($call new.balance (t)))
    // Two subtrees, every key of `l` before every key of `r`, as one: the heavier gives up
    // its node nearest the other to be the root.
    $prop glue $func ($decl l 0, $decl r 0)
      $if ($call eq (l, 0)) r
          ($if ($call eq (r, 0)) l
               ($if ($call lt ($call new.size (r), $call new.size (l))) {
                  $decl l2   $call new.drop_max (l)
                  $decl m    $call C.ival (new.took)
                  $decl w1   $call new.lv.set (m, l2)
                  $decl w2   $call new.rv.set (m, r)
                  $decl ret2 $call new.balance (m)
                }.ret2 {
                  $decl r2   $call new.drop_min (r)
                  $decl m    $call C.ival (new.took)
                  $decl w1   $call new.lv.set (m, l)
                  $decl w2   $call new.rv.set (m, r2)
                  $decl ret2 $call new.balance (m)
                }.ret2))
    // `t`'s subtree without `k`, its root; `gone` names the node taken out.
    $prop del $func ($decl t 0, $decl k K)
      $if ($call eq (t, 0)) 0
          ($if ($call new.less (k, $call new.key (t)))
               ($do ($call new.lv.set (t, $call new.del ($call new.lft (t), k)))
                    ($call new.balance (t)))
               ($if ($call new.less ($call new.key (t), k))
                    ($do ($call new.rv.set (t, $call new.del ($call new.rgt (t), k)))
                         ($call new.balance (t)))
                    ($do ($set new.gone t)
                         ($call new.glue ($call new.lft (t), $call new.rgt (t))))))
    // The node whose child is `n`, walking from `p`, whose child toward `k` is `c`.
    $prop parent_of $func ($decl k K, $decl p 0, $decl c 0, $decl n 0)
      $if ($call eq (c, n)) p
          ($call new.parent_of (k, c, $if ($call new.less (k, $call new.key (c)))
                                          ($call new.lft (c)) ($call new.rgt (c)), n))
    // Node `g`, out of the tree, filled by the last node, so the vecs stay dense.
    $prop compact $func ($decl g 0) {
      $decl last $call new.ks.length ()
      $decl mv   $if ($call eq (g, last)) () {
          $decl p    $call new.parent_of ($call new.key (last), 0, $call new.root (), last)
          $decl w0   $if ($call eq ($call new.lft (p), last)) ($call new.lv.set (p, g))
                         ($call new.rv.set (p, g))
          $decl w1   $call new.ks.set ($call sub (g, 1), $call new.key (last))
          $decl w2   $call new.vs.set ($call sub (g, 1), $call new.vs.get ($call sub (last, 1)))
          $decl w3   $call new.lv.set (g, $call new.lft (last))
          $decl w4   $call new.rv.set (g, $call new.rgt (last))
          $decl w5   $call new.sv.set (g, $call new.size (last))
          $decl ret3 ()
        }.ret3
      $decl p1   $call new.ks.pop ()
      $decl p2   $call new.vs.pop ()
      $decl p3   $call new.lv.pop ()
      $decl p4   $call new.rv.pop ()
      $decl p5   $call new.sv.pop ()
      $decl ret  ()
    }.ret
    // `k` and its value taken out; whether there was one.
    $prop remove $func ($decl k K) {
      $decl g0  $set new.gone 0
      $decl w   $call new.lv.set (0, $call new.del ($call new.root (), k))
      $decl g   $call C.ival (new.gone)
      $decl ret $if ($call eq (g, 0)) false ($do ($call new.compact (g)) true)
    }.ret

    // How many keys of `t`'s subtree are less than `k`, after `acc`.
    $prop rank $func ($decl t 0, $decl k K, $decl acc 0)
      $if ($call eq (t, 0)) acc
          ($if ($call new.less ($call new.key (t), k))
               ($call new.rank ($call new.rgt (t), k,
                    $call add (acc, $call add ($call new.size ($call new.lft (t)), 1))))
               ($call new.rank ($call new.lft (t), k, acc)))
    // The node at position `i`, in key order.
    $prop node_at $func ($decl i 0)
      $if ($call V.in_range (i, $call new.ks.length ()))
          ($call node_in (new.lv, new.rv, new.sv, $call new.root (), i))
          ($call panic ("map: position out of range"))
    // Where `k` is, or would go: how many keys are less than it.
    $prop slot     $func ($decl k K) $call new.rank ($call new.root (), k, 0)
    // Whether position `i` holds `k`: `slot` already says it is not less than `k`.
    $prop holds    $func ($decl i 0, $decl k K)
      $if ($call lt (i, $call new.ks.length ()))
          ($call C.not ($call new.less (k, $call new.key_at (i)))) false
    // The entries by position, in key order.
    $prop key_at   $func ($decl i 0) $call new.ks.get ($call sub ($call new.node_at (i), 1))
    $prop value_at $func ($decl i 0)
      $call new.vs.get ($call sub ($call new.node_at (i), 1))
    $prop min_key  $func ()
      $if ($call new.ks.is_empty ()) none
          ($call C.some ($call new.ks.get ($call sub ($call new.node_at (0), 1))))
    $prop max_key  $func ()
      $if ($call new.ks.is_empty ()) none
          ($call C.some ($call new.ks.get ($call sub ($call new.node_at (
              $call sub ($call new.ks.length (), 1)), 1))))
    // The keys and the values as `std/seq` sequences, in key order: O(log n) a step.
    $prop keys     $func () $call kseq (new.ks, new.lv, new.rv, new.sv, 0)
    $prop values   $func () $call vseq (new.vs, new.lv, new.rv, new.sv, 0)
    // The tree's height, the longest path from the root: at most log₄⁄₃ (n + 1).
    $prop height_of $func ($decl t 0)
      $if ($call eq (t, 0)) 0
          ($call add (1, $call C.max_int ($call new.height_of ($call new.lft (t)),
                                          $call new.height_of ($call new.rgt (t)))))
    $prop height   $func () $call new.height_of ($call new.root ())
    // Empty, keeping its room.
    $prop clear    $func () {
      $decl c1  $call new.ks.clear ()
      $decl c2  $call new.vs.clear ()
      $decl c3  $call new.lv.clear ()
      $decl c4  $call new.rv.clear ()
      $decl c5  $call new.sv.clear ()
      $decl ret $do ($call new.lv.push (0)) ($do ($call new.rv.push (0)) ($call new.sv.push (0)))
    }.ret
  }
}
