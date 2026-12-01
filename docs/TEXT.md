# Owned text: design note

Status: **decided; steps 1–7 are in, with a constructor's receiver** — SPEC (§2.1, §2.2,
§3.1, §4.10, §5.3a, §7.6, §8, §11) and BOOTSTRAP (§1, §2) say what is decided, SPEC §11 says it is being implemented, both stages
have `$primitives`, which the compiler builds its text through, `$alloc` of a
constructing call allocates the block, the byte type, `view` and the FFI group are
`$primitives`' members, and `std/str` has text and views, which `std/fmt` and `std/io` write
through. The plan is at the end. STRINGS.md made text cheap to build
(one `concat_all`, O(L)); this note is about who owns the bytes and when they are released.

| | question | decided |
|---|---|---|
| T1 | what a `Str` is | a **non-owning view**: static bytes, a slice, or bytes lent by an owner |
| T2 | where allocating string operations go | behind a new keyword, **`$primitives`**, for the compiler alone |
| T3 | who owns bytes | `std/str`'s **text**, one type that is both builder and string |
| T4 | a text's lifetime | a **constructor**: frame by default, `$alloc` of the call for the heap |
| T5 | what a view of a text is | a value holding a **reference** to the text, so §5.3a confines it |
| T6 | mutation while a view exists | text is **append-only**; other changes bump a **generation** that views check |
| T7 | bytes | a **byte type**, `$primitives.u8`, written through `unbox` |

## The problem

SPEC §7.6 opens: "Only `$new` and `$alloc` allocate, and there are no references into value
fields, so storage is the only thing to manage." That is false today. `concat`, `concat_all`,
`int_to_str`, the `to_str` overloads, `from_code`, `read_file` and `str_from_ptr` each make a
new run of bytes, through `mpl_alloc` (a `malloc`), and nothing ever frees them. A `Str` is a
value, not storage, so `$free` cannot take one, and no allocator ever sees one. The bytes
have no owner and no lifetime in the spec: every string a program builds lives until it
exits.

For the compiler that is tolerable: it runs once, and STORAGE.md §C found its garbage
interleaved with what it keeps, so phase arenas would reclaim little. For anything that runs
long it is not. The language server already works around it by checking each document in a
child process.

STRINGS.md fixed the *cost* of building text and left the *ownership* where it was. Its
S3, no byte buffer, is right at the language level and still holds: nothing here adds a new
kind of runtime value. What changes is that the buffer becomes **library**, owned by
`std/str` and made from storage the language already accounts for.

## T1. `Str` is a view

A `Str` stays what §3.1 says: two words, pointer and length, valid UTF-8, immutable to its
reader. What it no longer does is own anything. Its bytes are one of three things:

- **a literal**, static, living as long as the program;
- **a slice of another view**, the same bytes;
- **bytes an owner lends**, valid while the owner lives (T5).

The operations that only read stay in the root block: `len`, `slice`, `byte`, `eq`, and the
platform's `print`, `eprint` and `write_file`. None of them allocates.

## T2. `$primitives`

The operations that allocate move behind a keyword: **`$primitives`**, arity 0, valid only as
the target of a projection (`$primitives.concat`) and as the initializer of a whole-member
alias (`$decl concat $primitives.concat`). Evaluating it alone is an error: a value of the
whole set is a large record nothing needs.

| moves to `$primitives` | replaced for programs by |
|---|---|
| `concat`, `concat_all` | `std/str`'s text |
| `int_to_str`, `to_str` | `std/fmt`, writing digits into a text as slices of `"0123456789"` |
| `from_code` | `std/str`, encoding the code point into bytes |
| `read_file` | `std/io`, reading through `$extern` into a text (it already declares `read` and `memmove`) |
| `str_from_ptr` | `std/str`, copying into a text |

**Why a keyword.** §2.1 forbids an identifier starting with `$`, so `$primitives` can never be
shadowed: `$primitives.concat` means the primitive in every file, and a library's own `concat`
can never be mistaken for it. Every use is visible to `grep`. A built-in module
(`$import "core:prim"`) was the alternative; it needs a loader that serves a virtual file, and
its members can be shadowed once bound.

**Who uses it.** The compiler, through its prelude, and `std/`. It runs under stage 0, which
cannot run `std/` (BOOTSTRAP §1.2 refuses FFI, and `std/` is compiled-only, STDLIB D8), so
it keeps building text the way it does now, `P.join_chunks` over `$primitives.concat_all`, and
keeps not freeing it. That leak is a property of the bootstrap, not of the language. Nothing
stops a user writing `$primitives`; the `$` says it is outside the language, and a lint can
say so later, once there are suppressible warnings.

**What it gains.** The byte type (T7), and one new primitive, `$primitives.view (addr, n)`: the bytes at `addr` as a
`Str`, **unchecked** — no copy and no UTF-8 validation. It is sound only in `std/str`, which
writes nothing but bytes copied from views and code points it encoded itself, so what it
views is valid by construction. The whole FFI group moves here too — `str_ptr`,
`str_from_ptr`, `array_ptr`, `box_ptr`, `unbox`, `raw_alloc`, `raw_free` — so the unsafe set
is behind one keyword; `unbox` is the one door from an address to a reference (T7).

## T3. One type: text

`std/str`'s **text** is a growable buffer, and it is the builder and the string at once:

```
$decl t $call S.text ()
$call t.write ("hello, ")
$call t.write (name)
$call I.print_line ($call t.view ())
```

A text holds an address from `allocator.alloc`, a capacity, a length and a generation
(T6). Writing copies the bytes in at once, growing the buffer by doubling.

**This reverses STRINGS.md's choice for the library**, and the reason is ownership. STRINGS.md
S3 preferred a list of pieces joined once, which copies L bytes, over a doubling buffer,
which copies about 2L–3L. That was right while every `Str` lived forever. A piece is now a
borrowed view, and a list of them joined later reads freed memory if any piece's owner went
first. Copying at `write` is the only design whose correctness does not depend on the caller
keeping every piece alive, and the difference is a constant factor, not the O(L log n)
STRINGS.md removed. The compiler keeps the pieces design, since its strings never die.

**Its bytes are valid UTF-8 by construction.** It is written with views, which are valid, and
with code points it encodes itself. Any operation that cuts it (`truncate (n)`) panics when
`n` would split a code point, as `slice` does.

## T4. A text's lifetime: a constructor, or `$alloc` of one

`S.text` is a **constructor** (§5.3a): its body is a `$new`, so its caller provides the
storage.

```
$decl text $func () $new {
  $decl addr $mut $alloc ($call allocator.alloc (16))
  …
  $defer $call allocator.free ($call C.ival (addr))
}
```

- **Frame text is the default.** `$decl t $call S.text ()` puts the text in this scope's
  frame. `t` owns it, and its deferral frees the buffer when the scope ends. §5.3a's rules
  confine it already: it cannot be returned unless the caller constructs too, cannot be
  stored (A0), and cannot be passed in a tail call (A4). So a frame text can neither leak nor
  outlive its scope, and both are checked at compile time.
- **Heap text is `$alloc` of the call.** `$decl h $alloc $call S.text ()` allocates the
  constructed block instead, and its deferral becomes the allocator's: run by `$free h`, or
  when the arena that made it is released (§7.6, "an `$alloc` block's deferrals are the
  allocator's to run"). It can be stored and returned, and releasing it is the author's
  responsibility, as for any `&^T`.

**`$alloc` of a constructing call is new**, and it is `$alloc $new …`, since a constructing
call is "frame storage of the scope it stands in, exactly as if that `$new` were written at
the call". Three things make it sound and cheap:

- **It replaces a reading that was a trap.** Before, `$alloc` of a constructing call read
  the place through as a value (A0): the block was built in the frame and copied. Stage 0
  then ran its deferrals when the frame ended, while the copy lived on — releasing what the
  storage still held — and the compiled program already ran them at `$free`, so the two
  stages disagreed on the same program. Now both mean the allocated block, and stage 0,
  which releases nothing, refuses one with deferrals, as it refuses `$alloc { … $defer … }`.
- **The deferral rule already fits.** §4.15a lets a constructed block's deferrals name only
  the block's own bindings, the file's top level and the root block. That is what a deferral
  needs when it runs at `$free` or at an arena's release, outside every frame.
- **The machinery exists.** Lowering returns a constructed block by value and the caller
  wraps it (`ctor_site`). Wrapping it in an `$alloc` node, and handing `drop` to the allocator
  as a finaliser rather than to the frame, is what `$alloc { … $defer … }` already does
  (DEFER.md, step 4).

`$mut $alloc $call S.text ()` works the same way. A fallible constructor answers `<&T, none>`,
so `$alloc` of one answers `<&^T, none>`.

**A text drawing from another allocator keeps it in a field**, and frees through the field,
since the deferral may not name the constructor's parameters. The allocator is `S.text`'s
parameter `from`, an **`M.any`**: `std/mem`'s trait of an allocator's two members,
`alloc (size)` and `free (addr, size)` (STORAGE.md B2). `M.root` is the root's raw memory as
such a value, and the default; an arena conforms as it is, so `$call S.text (allocator)` with
an arena bound draws from it. A trait object refers to its allocator, which the text may
keep because its caller lent it (A0 is about age): a frame text from a frame arena ends
first, and a heap text needs a heap arena. A parameter named `allocator` defaulted to
`allocator` would read the slot it initialises, which is why it is `from`. The root's own
`allocator` conforms too: its marker type carries `alloc`, `free (addr, size)` and `defer_at`
as typed props, and a trait object of it is a table of three small lifted functions over
§8's intrinsics, so `$call S.text (allocator)` works wherever it is written.

**A text's state is its own storage** (§5.3a's composition): four cells, the buffer's
address, its capacity, the bytes used and the generation, built where the text is — in the
caller's frame for a frame text, beside the block for `$alloc`. Only the buffer comes from
the allocator. A constructor that wants a text holds one, as `std/io`'s `to_text` does.

**A function that hands back text constructs.** Its body is the `$new`, a tail call to a
constructor, or an `$if`/`$match` whose arms are such calls. Because a call inside a block is
never in tail position, a helper cannot compute in a block and then return a text. Two idioms
cover it:

- **Write into a text the caller owns.** This is what `std/fmt` already does: every writer
  takes a builder first and answers unit. The caller constructs; helpers borrow and write.
- **Compute in the arguments of a tail-called constructor**:
  `$func (n) $call S.concat (S.digits (n), "!")`.

## T5. A view is a reference

`t.view ()`, and every slice of one, answers a **view**:

```
{ $decl of <&const text>  $decl at 0  $decl n 0  $decl gen 0 }
```

The owner, an offset, a length, and the generation it was made under (T6). It holds a
reference, so §5.3a confines it without new machinery:

- `view` returns its receiver, a borrowed place, which R2 allows. At the caller the result
  holds the caller's own place, so a view of a frame text cannot be returned, stored or
  passed in a tail call. To return it, **promote** it: copy it into a heap text, or construct.
- A view of a heap text holds an `&^const` reference, which is not frame-bound, so it can be
  stored and returned. From there it is the author's responsibility, as the text is.
- `$const` stops writing through the view.

`std/str` provides the operations on views: `len`, `byte`, `eq`, `slice`, `find`,
`starts_with`, `split` and the rest. Each reads through the owner's current buffer.

**The guard is only as deep as the API.** A view read out as a plain `Str` is an ordinary value
§5.3a does not track. So users never hold a raw `Str` of a text. Extraction is one function,
`S.raw_str (v)`, valid until the text next grows or its owner ends, and it is called only for the
length of a platform call: `std/io`'s `print_line` and `write` take a view and extract it
inside.
Literals stay plain `Str`, which is fine, since they are static.

## T6. Mutation under a view: append-only, with a generation

Two different bugs hide here: a view's **content changing** (a view of `"abc"` reading `"abd"`
later, breaking what §3.1 promises a reader), and its **bytes moving** (the buffer reallocated,
and the old address read).

**Text only grows.** Appending never changes bytes already written, so a view's bytes never
change. A view holds an offset, not an address, so a reallocation does not touch it: each read
goes through the owner's current buffer. As long as the owner lives, a view is stable, and a
frame owner's life is checked (T4).

**Anything else bumps the generation.** `clear` (to reuse the buffer) and `truncate` add one to
the text's generation. A view recorded the generation it was made under, and reading it panics
when the two differ.

**Why not a reference count with a panic on mutation.** It was weighed and lost on two counts
specific to morphl:

- **It cannot be sound.** A count is released by a deferral when the view dies, so a view
  would be a constructed object. §5.4 reads a reference as its pointee wherever a value is
  expected, so a view's block can be copied out as a plain value, uncounted and with no
  deferral. Once the original's scope ends the count is zero while the copy is still readable.
  morphl cannot forbid copying a value.
- **It panics on correct code.** The count drops at the end of the view's scope, not after its
  last use, so `$decl v (view)`, a use of `v`, then `$call t.write ("x")` panics with `v` never
  read again. That is the shape Rust needed non-lexical lifetimes for, here as a run-time
  failure. It also forbids `t.write (t.view ())`.

| | reference count | append-only + generation |
|---|---|---|
| sound against copies | no | **yes**: a copy carries its generation |
| view dropped, then mutation | panics until the view's scope ends | **fine** |
| stale view read after `clear` | caught, at the mutation | caught, at the read |
| `t.write (t.view ())` | panics | **works**, if `write` reads its source after growing |
| cost per view | a constructed object and two count updates | four words |
| cost per read | none | one comparison |

The count's advantage, general mutation, is kept: `clear` and `truncate` exist and are safe.
They invalidate the views outstanding, loudly, at their next read.

**The hazard left** is a raw `Str` extracted before a growth, which is why extraction is
confined to platform calls (T5).

## T7. Bytes

A byte type exists: one byte of storage. There is no syntax for a type, so it is reached
through an example value, **`$primitives.u8`** — behind the keyword, since its uses are byte
storage and C `char` buffers, both unsafe already, and the root's `byte (s, i)` already
answers an `Int`. Two conversions go with it: `$primitives.to_u8 (n)`, which **panics** when
`n` is outside 0..255, as checked `Int` arithmetic does (truncating is spelled
`band (n, 255)`), and `$primitives.of_u8 (b)`, its `Int`.

`std/str` writes bytes through `unbox`, which answers an `&^mut` reference of the example's
type at an address:

```
$set ($call $primitives.unbox ($call add (addr, i), $primitives.u8))
     ($call $primitives.to_u8 (c))
```

Bulk copies, a view into the buffer, go through `$extern "memcpy"` with `$primitives.str_ptr`, since a byte
loop in morphl is slow for large text and `std/` is compiled-only, so `$extern` is available.

**Reinterpretation was considered and dropped.** A `$as A B` keyword (B's bits read as A) would
have covered byte writes and the unchecked view; `unbox` and `$primitives.view` cover both
without a new form, and widening types belongs to a different design.

## Spec changes

- **§2.2**: `$primitives`, arity 0, a projection target or a whole-member alias only.
- **§3.1**: a `Str` is a non-owning view of valid UTF-8 bytes (static, a slice, or lent by
  storage). A view used after its storage is released is the author's error, as `&^T` is.
- **§5.3a**: `$alloc` of a constructing call allocates the constructed block; its deferrals
  are the allocator's.
- **§7.6**: "only `$new` and `$alloc` allocate" holds for every program; `$primitives` is the
  stated exception, and its bytes are never released.
- **§8**: the table splits into views (root), `$primitives` (the allocating and unsafe names),
  and what library modules own. The byte type and its conversions are added.
- **BOOTSTRAP §1**: the compiler's subset reaches the allocating operations through
  `$primitives`, via the prelude. **§2**'s table moves with §8's.

## Settled in step 1

- **The byte type** is `$primitives.u8`, with `to_u8` and `of_u8` (T7).
- **An `Int` outside 0..255** converted to a byte panics (T7).
- **The allocator parameter** of `S.text` is `from`, an `M.any` (T4; it was `ator`, an
  `{alloc, free}` of functions, until step 5d).
- **`str_ptr` and `array_ptr`** move to `$primitives` with the rest of the FFI group (T2).

## Open

1. **Arrays.** `array (n, x)` and `args` allocate outside `$new`/`$alloc` too, so the same
   principle applies: an array becomes a view and owning sequences live in `std/vec`. Step 7
   did it, and `args` is made once and shared, a `const [Str]` (SPEC §8).
2. **A lint for `$primitives` outside `std/` and the compiler**, which waits on suppressible
   warnings.

## Plan

1. **This note**, and the SPEC and BOOTSTRAP text. Done.
2. **`$primitives`.** Done, for the six members that build strings (`concat`, `concat_all`,
   `to_str`, `int_to_str`, `from_code`, `read_file`); the FFI group, the byte type and `view`
   join in step 4. Each stage keeps the member list (`builtins.primitives`, `infer.mpl`'s
   `prim_members`) and a Zig test checks they agree. A member resolves in the root itself —
   stage 0's root scope, inference's `root_env`, lowering's `st.rootenv` — so a file's own
   `concat`, even one calling the member, does not stand in for it, and it lowers to the
   `prim` node a root name does: the compiler's C still calls `mpl_concat` directly at every
   site. `$primitives` alone and a non-member are refused in both stages. Each compiler
   module aliases what it calls after its imports (`$decl concat $primitives.concat`), which
   left its ~1,590 call sites as they were and cost the emitted compiler one thunk per alias
   (5,383,402 → 5,397,774 bytes). Two regenerations: the keyword first, then its uses.
   `primitives.mpl` and the `test-reject` case `primitives_bad.mpl` are the fixtures.
3. **`$alloc` of a constructing call.** Done. Lowering already handed the built block's
   `drop` to the allocator (`alloc_fin`), but it built the block in the frame and allocated
   a copy; now `ctor_site` allocates it once, from the allocator at the `$alloc` (`ctalloc`),
   and registers the `drop` with its `defer_at` inside the built arm. Inference types a
   fallible one `<&^T, none>` (`T.to_alloc`, shared), where it said `&^<T, none>`, and
   `$free`'s routing follows a `$try` to its operand and counts such a result as allocated
   (`T.alloc_res`) — without both, the block could be built and never named to be freed.
   Stage 0 refuses one with deferrals, as it refuses `$alloc { … $defer … }`; it used to run
   them when the frame ended, while the compiled program ran them at `$free`. Fixtures:
   `ctor_alloc.mpl` (frame and heap from one constructor, `$free`, never freed, `$mut`,
   fallible built and not; compiled only) and `tests/std/mem_test.mpl`'s arena case (13).
4. **The byte type**, `$primitives.view`, and the FFI group's move. Done. `u8` is a leaf
   type (`T.t_u8`, rendered `u8`, `uint8_t` in C, `y` in an interface); `u8`, `to_u8`,
   `of_u8` and `view` have no root binding, so both passes type them from one table,
   `T.prim_extra`, and the FFI group's members are the root's names, which `std/` and the
   language server now reach only through the keyword. `to_u8` outside 0..255 panics
   (`mpl_to_u8`), `of_u8` is a cast, and `view` is a pointer and a length with no copy.
   Inference recognises `unbox`, `box_ptr` and the array intrinsics by their marker type
   alone, as lowering always did, so an alias by any name is the intrinsic (it used to need
   the intrinsic's own name too). Stage 0 knows every member and refuses the byte ones
   ("outside the bootstrap subset"), as it refuses the FFI group. Fixtures: `bytes.mpl`
   (bytes through `unbox` into raw memory and an array of bytes, each read back by `view`,
   both conversions as values; compiled only) and `test-panic`'s `byte_range.mpl`.
4b. **A constructor's receiver.** Done. T3's `$call t.write (…)` needs `S.text`'s members to
   reach the text, and §4.10 gave a receiver only to a block a `$decl` binds — a
   constructor's block is its function's body, so its members could name nothing. SPEC §4.10
   now makes the constructor's own name the receiver inside its block's members, the
   storage the call built: `Pa.recv_target` and its qualifier and kind see through a
   `$func` whose body is a `$new` (`Pa.ctor_of`), inference claims it in `infer_decl_item`'s
   `$func` branch, and lowering at the entry file's and a module's `$func` (a block's local
   one already went through `recv_enter`). A member holding the receiver is a borrowed place
   at the caller, so §5.3a keeps a view of a frame text in its frame. Stage 0 refuses one,
   since it resolves the name through the scope it was written in, where it is the function.
   `ctor_recv.mpl` (also in `test-split`) is the fixture.
5. **`std/str`'s text and views**, with `std/fmt` and `std/io` moved onto them. Done. A text's
   state is a header of four words in raw memory (address, capacity, used, generation), since
   a constructed block's deferral can release raw memory and cannot `$free` a field; the
   buffer is the root's `raw_alloc`, so a heap text from an arena frees it when the arena runs
   the text's deferral. A view's owner is typed `&const {hd}`, the
   prefix every text has (§5.1): sibling props are typed against placeholders, so `write`'s
   parameter could not name `view`'s result, and the prefix can be written before `text`.
   `write` takes a `Str` or a view and copies before freeing the old buffer, so
   `t.write (t.view ())` works; `raw_str` takes either, and `std/str` overloads `len`, `byte`,
   `slice`, `eq`, `find`, `starts_with`, `ends_with` and `contains` over the two. `copy_out`
   copies a view into a `Str` of its own, which is how `std/fmt`'s `render` and `std/io`'s
   `read_all` answer one. `std/fmt`'s writers take a text (`F.text`); `std/io`'s
   `print_line`, `eprint_line` and `write` take a `Str` or a view, and `to_text` keeps a
   text's header itself, through `S.header`, `S.put`, `S.whole` and `S.drop_header`, since a
   block can hold neither a frame text (A0) nor an `$alloc`ed one its deferral could free.
   The builder stays for `std/json` and the language server until step 5e.
   `tests/std/str_test.mpl` covers growth, a view across growth, `t.write (t.view ())`, code points,
   `truncate` and `clear`, a heap text `$free`d and one in an arena; `tests/std/str_panics.mpl`
   the stale views and a cut inside a code point, one run each; all run under ASan. Two
   compiler fixes came with it. A projection whose value is a function no longer releases its
   target's storage: `($call mk ()).m ()` released the constructed block before `m` ran,
   which the receiver made observable (`ctor_recv.mpl`'s case G). And the C runtime hands no
   `mem*` call the null pointer of an empty `Str`, which an empty text's view is.
5b. **The rest of the view API, and `std/fmt` writing into the text.** Done. `std/str`
   overloads `split`, `trim`, `trim_start`, `trim_end` and `codes` over views. A view's
   `split` answers a sequence of views found as it is walked, not a list, since a list's
   cells may not hold a view of a frame text (A0). `std/fmt` builds no `Str` on a write path:
   `int` and `radix` write their digits, `pad_left`, `pad_right` and `zeros` their fill,
   `quoted` its escapes, and `fixed` its digits into a scratch text whose view it copies
   across in two slices, with the point between. `radix_str` and `fixed_str` are
   `copy_out`s of a text. What is left of the root's allocating names in it is `to_str` on a
   `Float` and the text of a panic.
5c. **`ator`.** Done. `S.text (ator)` takes an allocator's two operations, `{alloc, free}`
   (T4), defaulted to `S.root_ator`; `std/mem`'s `M.ator (a)` makes an arena's. The text keeps
   it in a field, draws its header and its buffer from it, and its deferral frees both
   through it. Emit needed one thing: a reference to a block coerced to a reference to its
   §5.1 prefix is a pointer cast (`layout_prefix` in `same_layout_refs`) — the view's owner,
   `&const {hd}`, from a text that now has a second field, was refused as "cannot coerce".
   `tests/std/str_test.mpl` checks the arena hands out exactly the header and the buffers, and a
   heap text drawing from the arena it lives in, released with it.
5d. **The allocator trait, and a text's state its own.** Done. `std/mem` has `M.any`, the
   trait of `alloc (size)` and `free (addr, size)`, and `M.root`, the root's raw memory as a
   conforming value; `M.ator` and `S.root_ator` are gone. `S.text (from)` takes an `M.any`,
   defaulted to the root's, so `$call S.text (allocator)` with an arena bound draws from it,
   and keeps the trait object, a reference its caller lent. Its state is four cells of its
   own, built by composition, so the header in raw memory and its helpers (`S.header`,
   `S.put`'s header form, `S.drop_header`) are gone, and a view's owner is `&const` of the
   cells' prefix, `S.proto_st`. `std/io`'s `to_text` holds a text. One checker change: a
   global is no capture (`caps_frame` skips what `is_glob` finds), since it is a static read
   where it is, so a constructor naming a module whose type holds a top-level `$new` — every
   user of `std/str` — may still be `$alloc`ed; `alloc_lent` also reads a projected callee's
   type (`S.text`), not only a name's. `compose_alloc.mpl`'s `dropped` is a top-level `$new`
   again. The heap-text-in-its-own-arena test `$alloc`s the arena. A member naming its
   receiver is first typed quietly, against a receiver whose block is not typed yet, and
   what that typing noted of its places outlived it: `text.al` read as ⊥ there, which A4's
   check takes for a value coerced to a trait object, so `write`'s tail call was refused.
   `prop_ty` now puts `cx.placed` and `cx.slotref` back after it, and the members tail-call
   again (`infer_test`'s `tc05`/`tc06`).
5e. **`std/json` and the language server onto the text.** Done, and the builder is gone.
   `J.write (t, v)` writes a value into a text and `J.text` is its `copy_out`; a string with
   an escape is decoded into a frame text, and one without is a slice of the document, as
   before. The server reads its input into one text, `carry`: a message's body and what
   follows it are copied out before it is emptied for the rest, and a reply's header is
   written after its body, whose size it gives. What it built with `concat` — the temporary
   paths, a diagnostic from another file, the two failure messages, a root under the
   workspace — is written into a frame text, a header name is compared without lowering it
   first, and a URI's `%XX` is read with `J.hex_val` rather than `J.hex4` over `"00"`. A
   decoded `%XX` above 127 was written as the code point of that value, not the byte, as it
   always had been, so `caf%C3%A9` named `cafÃ©`; the escapes of a code point's UTF-8
   encoding are now read as that code point, and ones that encode none stay as written. `tests/std/str_test.mpl` lost the builder's six checks (55 to 49); `test-lsp`'s
   recorded session replies byte for byte as before.
5f. **A double's digits written into the text.** Done. `F.float` writes what `to_str`
   answers — the shortest of 15, 16 and 17 significant digits that reads back, in `%g`'s
   layout, `.0` after a whole number — without building a `Str`, and `F.fixed` writes `nan`
   and the infinities itself; what is left of `to_str` in `std/` is gone. Every step is
   exact: the digits are `m · 2^e · 10^k` rounded down by division and corrected against
   `q + 1/2`, ties to even, and they read back when they lie between the halfway points to
   the neighbouring doubles (on one when `m` is even). The whole numbers live in raw
   memory, `raw_alloc`ed and freed per comparison, since list cells are never reclaimed: the
   first cut on `std/list` limbs took ~200 KB a double. `tests/std/fmt_test.mpl` checks the
   layout's and the range's edges and 20,000 doubles of random bits against `to_str` (31 to
   35); a million more agreed. Each call to one of a text's members allocated an 8-byte
   environment for its receiver that was never freed, about 22 of them a double; emit now
   keeps a closure literal's environment in the caller's frame when it is called where it
   stands and nothing can hold it past the call (CLAUDE.md, "Closures are in"), and
   `std/str`'s `put_code` and `view_slice` no longer make a capturing `$func` per call. A
   million `F.float`s into one text now run in 30 MB.
6. **The root's allocating names removed.** Done, with the FFI group: the root block binds
   none of the thirteen names §8 puts behind `$primitives` (`concat concat_all to_str
   int_to_str from_code read_file`, `str_ptr str_from_ptr array_ptr box_ptr unbox raw_alloc
   raw_free`). Stage 0 leaves them out of the root scope and answers the keyword from its
   builtin table; inference types them in `prim_env` and binds each in `root_env` as
   `$p:<name>`, which no source can write, and both passes look the keyword's member up
   there — lowering is handed the same environment, so it needed only the key. Emit is
   untouched: a member lowers to the `prim` node a root name did. What called the names
   aliases them after its imports, as the compiler's modules already did — the stage-1
   drivers, suites and fixtures, which stage 0 runs, and `std/`'s modules and tests; the
   language server reads files through `I.read`. Two fixtures call `box_ptr`, `unbox` and
   `array_ptr` through the keyword itself: lowering recognised those by the `prim` node it
   is handed, which a call through a top-level alias is not; it now knows them by their
   marker types, as inference does, and inference a module's alias (`M.unbox`) too
   (`ffi_alias.mpl`). Test programs inside the suites' strings write `$primitives.name`. The Zig root-block test checks the root binds
   none of them.
7. **Arrays**, by the same principle. A `[T]` is a view, and what is handed out of an owner
   is a plain `[T]`, unsafe by declaration like `&^T`: one taken before a `push` that grows
   the buffer dangles, as a pointer does after `realloc`. A checked view, as a text's is
   (T6), would be a library type, and neither `concat_all` nor `run` could take it.
   7a. **`array` is `$primitives`', with `size_of` and `array_view`.** Done. The root binds
   `at`, `alen` and `args` and no `array`; `$primitives.array` is the intrinsic it was, and
   everything that called it aliases it after its imports. `size_of (example)` is an `Int`,
   the C size of the example's type, which is what an array of it steps by; `array_view
   (addr, n, example)` is the `[T]` over the `n` elements at an address, nothing copied, a
   negative `n` panicking as `array`'s does. Both take an example because §3 has no syntax
   for a type, and are bound at markers (`T.ffi_size`, `T.ffi_aview`), so an alias of
   either is the intrinsic. Stage 0 refuses both with the FFI group. Two regenerations:
   the members first, then the root's `array` removed. `array_view.mpl` (213024, compiled
   only) and the `test-reject` case `array_root.mpl`.
   7b. **`std/vec` owns its buffer.** Done. `ivec.new (cap, from)` is a constructor whose
   cells — the buffer's address, its room, the count — are its own and whose buffer is
   drawn from `from`, an `M.any` defaulting to the root's, sized by `size_of` and read as a
   `[T]` by `array_view`; its deferral frees the buffer, so a frame vec is released with its
   scope and `$alloc` of the call by `$free`. A vec is storage, so a name bound to one is
   the vec. What reads one takes it as `proto_st`, the cells' prefix, as `std/str` does,
   since sibling props are typed against each other's placeholders. `as_array` hands out
   the `[T]`. `sorted_vec` and `std/map` are constructors holding their vecs as parts of
   their own (§5.3a's composition), and `std/str`'s `concat_all` puts its pieces in raw
   memory it frees once they are copied. Two compiler fixes came with it. Inference claimed
   a constructor's receiver only for a `$decl` (`infer_decl_item`), so in a `$prop`
   constructor — `$prop new $func () $new { … }`, which lowering always handled — `new.n`
   read the prop itself and the member came out ⊥ with no error; `prop_ty` claims it now
   (`infer_test`'s `ct05`/`ct06`). And lowering's `src_unseen` looks through a reference,
   since a parameter defaulted to a constructor's call is one: the source of the members it
   reaches was never lowered first, and the read was refused ("names its receiver and was
   reached before its block was lowered"). `tests/std/vec_test.mpl` (31) and `tests/std/map_test.mpl`
   (17) count, through an allocator of their own, the bytes a vec holds while it lives and
   that none are left after.
