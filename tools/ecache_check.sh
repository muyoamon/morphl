#!/bin/bash
# The emitted-text and lowering caches (INCREMENTAL.md step 3c) against emitting and lowering
# everything.
#
#   tools/ecache_check.sh <mplc> <workdir>
#
# Two copies of the tree under <workdir>, each with a build of two targets: the language server
# and a stub importing what the server imports. In `a` the stub is built first, so its modules'
# outputs are cached, then the server, which takes them from the cache; then `std/str.mpl` gains
# a member and the server is built again, so `str` and what imports it miss and the rest hit. In
# `b` the same edit is made first and the server is built once, with nothing cached. The two
# servers must be linked from the same objects, which are named by their C's hash: so every
# output the cache supplied is byte-identical to the one emitting would have made, and `main.c`
# and `mpl_req.c`, which no cache holds, are what lowering everything would have made of them
# with the unchanged modules read from their lowering records.
#
# First, the premise the cache rests on, directly: every std test, the server, the stub and
# every fixture that imports something are emitted (`emit_files`), and a module's output must
# be the same text in every program that has it. Only `main.c` and `mpl_req.c` may differ.
set -u
mplc=$(realpath "$1")
mkdir -p "$2" || exit 1
# A fresh directory per run, removed at the end: a build step's output directory is the same
# one every time, and what an earlier run cached there would make `b` no reference at all.
w=$(mktemp -d "$(realpath "$2")/run.XXXXXX") || exit 1
case "$w" in "$(realpath "$2")"/run.*) trap 'rm -rf -- "$w"' EXIT ;; *) exit 1 ;; esac
repo=$(pwd)
fail() { echo "ecache_check: $*"; exit 1; }

setup() {
  mkdir -p "$w/$1" || fail "mkdir $1"
  cp -r "$repo/stage1" "$repo/std" "$repo/lsp" "$w/$1/" || fail "copy $1"
  { grep -E '^\$decl [A-Za-z]+ +\$import' "$repo/lsp/morphl_lsp.mpl"
    echo '$decl main $func () ""'; } > "$w/$1/lsp/zz_stub.mpl"
  cat > "$w/$1/build.mpl" <<'EOF'
$decl B $import "std/build"
$decl main $func () {
  $decl p   $call B.project ()
  $decl r   $call p.roots ($array ".")
  $decl l   $call p.exe ("morphl-lsp", "lsp/morphl_lsp.mpl")
  $decl l1  $call l.roots ($array "stage1")
  $decl s   $call p.exe ("stub", "lsp/zz_stub.mpl")
  $decl s1  $call s.roots ($array "stage1")
  $decl ret $call p.done ()
}.ret
EOF
}
edit() { echo '$decl ecache_probe $func () 7' >> "$w/$1/std/str.mpl" || fail "edit $1"; }
build() {
  (cd "$w/$1" && ulimit -v 8000000 && ulimit -c 0 && "$mplc" build "$2" > build.log 2>&1) \
    || { cat "$w/$1/build.log"; fail "mplc build $2 in $1"; }
}
objs() { tail -n +3 "$w/$1/.morphl/obj/bin-morphl-lsp.used" | grep -v '\.[el]$' | sort; }
ents() { grep -c '\.e$' "$w/$1/.morphl/obj/bin-morphl-lsp.used"; }
# The lowering records the last build read rather than wrote: named on its record, older than
# the marker made before it.
lrs() { (cd "$w/$1/.morphl/obj" && grep '\.l$' bin-morphl-lsp.used \
         | while read -r f; do [ "$f" -nt "$w/mark" ] || echo "$f"; done | wc -l); }

setup a
setup b

ef="$w/emit_files"
"$mplc" stage1/emit_files.mpl > "$ef.c" 2> "$w/ef.err" || { cat "$w/ef.err"; fail "emit_files"; }
# -O2: at -O1 emitting the server overflows the default stack, as `mplc` would.
cc -O2 -w -o "$ef" "$ef.c" || fail "cc emit_files"
k=0
for p in tests/std/*_test.mpl lsp/morphl_lsp.mpl "$w/a/lsp/zz_stub.mpl" \
         $(grep -l '\$import' stage1/fixtures/*.mpl); do
  k=$((k + 1))
  mkdir -p "$w/em/$k"
  (ulimit -v 8000000; ulimit -c 0; "$ef" "$p" "$w/em/$k" stage1 . > /dev/null 2>&1) \
    || fail "emit_files $p"
done
# Sorted by name before `uniq -d`, which sees only neighbours: sorted by hash, two versions of
# one output were never side by side, and `std/os`'s differing between programs went unseen.
bad=$(cd "$w/em" && md5sum */*.c | grep -v -e '/main\.c$' -e '/mpl_req\.c$' \
      | sed 's|  [0-9]*/|  |' | sort -u | awk '{print $2}' | sort | uniq -d)
[ -z "$bad" ] || fail "a module's output differs between programs: $bad"
shared=$(cd "$w/em" && ls */*.c | sed 's|^[0-9]*/||' | sort | uniq -d | wc -l)
build a stub
touch "$w/mark"; sleep 1
build a morphl-lsp
n1=$(ents a)
r1=$(lrs a)
edit a
touch "$w/mark"; sleep 1
build a morphl-lsp
n2=$(ents a)
r2=$(lrs a)
edit b
build b morphl-lsp
diff <(objs a) <(objs b) > "$w/objs.diff" || { cat "$w/objs.diff"; fail "a cached build used other objects"; }

# Every std test through one cache, as `mplc test` builds them: each reads the records and the
# emitted text the tests before it wrote, in programs that load modules in other orders. `d`
# builds the same tests with every record and every cached output removed before each, so each
# is lowered and emitted whole; each test must link from the same objects. (It once could not:
# a module's output named declarations it took from the program that emitted it.)
mkdir -p "$w/c" "$w/d" || fail "mkdir c d"
for t in c d; do cp -r "$repo/stage1" "$repo/std" "$repo/tests" "$repo/lsp" "$repo/build.mpl" "$w/$t/" \
  || fail "copy $t"; done
(cd "$w/c" && ulimit -v 8000000 && ulimit -c 0 && "$mplc" test > test.log 2>&1) \
  || { tail -5 "$w/c/test.log"; fail "mplc test through one cache"; }
tests=$(sed -n 's/^mplc build: \([^ ]*\) -> .*/\1/p' "$w/c/test.log")
[ "$(echo "$tests" | wc -w)" -ge 10 ] || fail "mplc test built few tests: $tests"
nr=0
for t in $tests; do
  u=".morphl/obj/bin-$(echo "$t" | tr / -).used"
  nr=$((nr + $(grep -c '\.l$' "$w/c/$u")))
  find "$w/d/.morphl/obj" -maxdepth 1 -name '*.[el]' -delete 2>/dev/null
  (cd "$w/d" && ulimit -v 8000000 && ulimit -c 0 && "$mplc" test "$t" > build.log 2>&1) \
    || { cat "$w/d/build.log"; fail "mplc test $t in d"; }
  diff <(tail -n +3 "$w/c/$u" | grep -v '\.[el]$' | sort) \
       <(tail -n +3 "$w/d/$u" | grep -v '\.[el]$' | sort) > "$w/t.diff" \
    || { cat "$w/t.diff"; fail "$t through the shared cache used other objects"; }
done
# What a record must ask for although its load found it made. `z` and `x` both specialise
# `P.list` at `w`'s `foo` and call a member lowered on first use; in program `pa`, `z` is loaded
# first and makes them, so `x`'s load only finds them. Program `pb` imports `x` alone, read from
# its record: what `x`'s code calls must be made all the same. `g` builds the same two with the
# records and cached outputs removed before `pb`, and `pb` must link from the same objects.
pair() {
  mkdir -p "$w/$1/src" || fail "mkdir $1"
  cp -r "$repo/stage1" "$repo/std" "$w/$1/" || fail "copy $1"
  printf '%s\n' '$decl P $import "prelude"' '$decl foo { $decl a 0  $decl b "" }' > "$w/$1/src/w.mpl"
  for m in z x; do
    printf '%s\n' '$decl P $import "prelude"' '$decl W $import "w"' \
      "\$decl ${m}s \$specialize P.list W.foo" \
      "\$decl ${m}n \$func () \$call ${m}s.length (\$call ${m}s.cons (W.foo, ${m}s.nil), 0)" \
      > "$w/$1/src/$m.mpl"
  done
  printf '%s\n' '$decl Z $import "z"' '$decl X $import "x"' \
    '$decl main $func () $call add ($call Z.zn (), $call mul (10, $call X.xn ()))' \
    > "$w/$1/src/pa.mpl"
  printf '%s\n' '$decl X $import "x"' '$decl main $func () $call X.xn ()' > "$w/$1/src/pb.mpl"
  cat > "$w/$1/build.mpl" <<'EOF2'
$decl B $import "std/build"
$decl main $func () {
  $decl p   $call B.project ()
  $decl r   $call p.roots ($array ".")
  $decl a   $call p.exe ("pa", "src/pa.mpl")
  $decl a1  $call a.roots ($array ("stage1", "src"))
  $decl b   $call p.exe ("pb", "src/pb.mpl")
  $decl b1  $call b.roots ($array ("stage1", "src"))
  $decl ret $call p.done ()
}.ret
EOF2
}
pair f
pair g
build f pa
touch "$w/mark"; sleep 1
build f pb
[ "$(cd "$w/f" && ./.morphl/bin/pb)" = 1 ] || fail "pb read from records answers otherwise"
pr=$(cd "$w/f/.morphl/obj" && grep '\.l$' bin-pb.used \
     | while read -r f; do [ "$f" -nt "$w/mark" ] || echo "$f"; done | wc -l)
[ "$pr" -ge 3 ] || fail "pb read $pr records"
build g pa
find "$w/g/.morphl/obj" -maxdepth 1 -name '*.[el]' -delete
build g pb
diff <(tail -n +3 "$w/f/.morphl/obj/bin-pb.used" | grep -v '\.[el]$' | sort) \
     <(tail -n +3 "$w/g/.morphl/obj/bin-pb.used" | grep -v '\.[el]$' | sort) > "$w/p.diff" \
  || { cat "$w/p.diff"; fail "pb through records used other objects"; }
[ "$n1" -ge 10 ] && [ "$n2" -ge 10 ] || fail "the cache was barely used: $n1 and $n2 entries"
[ "$r1" -ge 10 ] && [ "$r2" -ge 5 ] || fail "few modules read from records: $r1 and $r2"
echo "ecache_check: same $(objs a | wc -l) objects, $n1 then $n2 cache entries used," \
     "$r1 then $r2 modules read from lowering records;" \
     "$(echo "$tests" | wc -w) std tests through one cache, $nr records named;" \
     "$shared outputs shared by programs, each the same text in every one of $k"
