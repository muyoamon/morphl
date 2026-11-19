#!/bin/bash
# The emitted-text cache (INCREMENTAL.md step 3c) against emitting everything.
#
#   tools/ecache_check.sh <mplc> <workdir>
#
# Two copies of the tree under <workdir>, each with a build of two targets: the language server
# and a stub importing what the server imports. In `a` the stub is built first, so its modules'
# outputs are cached, then the server, which takes them from the cache; then `std/str.mpl` gains
# a member and the server is built again, so `str` and what imports it miss and the rest hit. In
# `b` the same edit is made first and the server is built once, with nothing cached. The two
# servers must be linked from the same objects, which are named by their C's hash: so every
# output the cache supplied is byte-identical to the one emitting would have made.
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
objs() { tail -n +3 "$w/$1/.morphl/obj/bin-morphl-lsp.used" | grep -v '\.e$' | sort; }
ents() { grep -c '\.e$' "$w/$1/.morphl/obj/bin-morphl-lsp.used"; }

setup a
setup b

ef="$w/emit_files"
"$mplc" stage1/emit_files.mpl > "$ef.c" 2> "$w/ef.err" || { cat "$w/ef.err"; fail "emit_files"; }
# -O2: at -O1 emitting the server overflows the default stack, as `mplc` would.
cc -O2 -w -o "$ef" "$ef.c" || fail "cc emit_files"
k=0
for p in std/*_test.mpl lsp/morphl_lsp.mpl "$w/a/lsp/zz_stub.mpl" \
         $(grep -l '\$import' stage1/fixtures/*.mpl); do
  k=$((k + 1))
  mkdir -p "$w/em/$k"
  (ulimit -v 8000000; ulimit -c 0; "$ef" "$p" "$w/em/$k" stage1 . > /dev/null 2>&1) \
    || fail "emit_files $p"
done
bad=$(cd "$w/em" && md5sum */*.c | grep -v -e '/main\.c$' -e '/mpl_req\.c$' \
      | sed 's|  [0-9]*/|  |' | sort -u | awk '{print $2}' | uniq -d)
[ -z "$bad" ] || fail "a module's output differs between programs: $bad"
shared=$(cd "$w/em" && ls */*.c | sed 's|^[0-9]*/||' | sort | uniq -d | wc -l)
build a stub
build a morphl-lsp
n1=$(ents a)
edit a
build a morphl-lsp
n2=$(ents a)
edit b
build b morphl-lsp
diff <(objs a) <(objs b) > "$w/objs.diff" || { cat "$w/objs.diff"; fail "a cached build used other objects"; }
[ "$n1" -ge 10 ] && [ "$n2" -ge 10 ] || fail "the cache was barely used: $n1 and $n2 entries"
echo "ecache_check: same $(objs a | wc -l) objects, $n1 then $n2 cache entries used;" \
     "$shared outputs shared by programs, each the same text in every one of $k"
