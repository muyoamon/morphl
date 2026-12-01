#!/bin/bash
# Walk the seed forward: check every committed bootstrap/mplc.c is what its predecessor's mplc
# produces from the commit's own compiler source, src/ (stage1/ before the move; BOOTSTRAP §0.1).
#
#   tools/reseed.sh [--scratch] [--from <commit>] [<end>]
#
# The walk starts at the tag `bootstrap-seed` (or <commit>) with that commit's committed C, and
# checks first that it reproduces itself. With --scratch it starts from nothing instead: stage 0 is
# built at the tag in a worktree, emits the tag's src/mplc.mpl, and that C must equal the tag's
# bootstrap/mplc.c (~4 min, under stage 0's 3 GB cap). --scratch needs the tag as the start.
#
# Then, for each first-parent commit up to <end> (default HEAD) that changes bootstrap/mplc.c, the
# previous step's binary emits that commit's src/mplc.mpl, and emitting is repeated with the
# result until it matches the commit's bootstrap/mplc.c or MAX rounds pass, as in a regeneration
# (tools/regen.sh). The next step's binary is compiled from the commit's C, which is what that
# commit's mplc is. A mismatch is a finding, not an obstacle: that commit's C is not what its
# predecessor produced from its source (BOOTSTRAP §0.1 — bisect along the walk).
#
# Each commit's source is read out with `git archive`, so the working tree is never touched and
# the walk can run on a dirty tree. Every step's status is checked explicitly: `set -e` is ignored
# inside an && / || list (CLAUDE.md).

MAX=4
scratch=0
from=bootstrap-seed
end=HEAD
while [ $# -gt 0 ]; do
    case "$1" in
        --scratch) scratch=1 ;;
        --from) from=$2; shift ;;
        -h|--help) sed -n '2,20p' "$0" | sed 's/^# \{0,1\}//'; exit 0 ;;
        -*) echo "reseed: unknown option $1" >&2; exit 2 ;;
        *) end=$1 ;;
    esac
    shift
done

cd "$(dirname "$0")/.." || exit 1
start=$(git rev-parse --verify -q "$from^{commit}") || { echo "reseed: no commit $from" >&2; exit 1; }
stop=$(git rev-parse --verify -q "$end^{commit}") || { echo "reseed: no commit $end" >&2; exit 1; }
git merge-base --is-ancestor "$start" "$stop" || { echo "reseed: $from is not an ancestor of $end" >&2; exit 1; }
if [ $scratch = 1 ] && [ "$start" != "$(git rev-parse -q --verify 'bootstrap-seed^{commit}')" ]; then
    echo "reseed: --scratch starts at bootstrap-seed; stage 0 is not the authority after it" >&2
    exit 2
fi

W=$(mktemp -d "${TMPDIR:-/tmp}/mplc-reseed.XXXXXX") || exit 1
wt=""
fail() {
    echo "reseed: FAIL $* (work files in $W)" >&2
    [ -n "$wt" ] && git worktree remove --force "$wt" > /dev/null 2>&1
    exit 1
}
short() { git rev-parse --short "$1"; }
# The compiler's source is `src/` since the layout moved, `stage1/` in every commit before.
dir_of() { if git cat-file -e "$1:src/mplc.mpl" 2> /dev/null; then echo src; else echo stage1; fi; }
tree() {  # tree <commit> -> extracts its compiler source and bootstrap/mplc.c into $W/<commit>
    local d="$W/$1"
    mkdir -p "$d" || fail "mkdir $d"
    git archive "$1" "$(dir_of "$1")" bootstrap/mplc.c | tar -x -C "$d" \
        || fail "git archive $(short "$1")"
    test -s "$d/bootstrap/mplc.c" || fail "$(short "$1") has no bootstrap/mplc.c"
}
emit() {  # emit <binary> <commit> <out>: the binary compiles that commit's mplc.mpl
    local sd
    sd=$(dir_of "$2")
    ( cd "$W/$2" && ulimit -v 8000000 && "$1" "$sd/mplc.mpl" ) > "$3" 2> "$3.err" \
        || { cat "$3.err" >&2; fail "emit of $(short "$2") by $1"; }
    test -s "$3" || fail "$3 is empty"
}
build() {  # build <c> <exe>; -O1 as regen.sh does: each binary is run a handful of times
    cc -O1 -w -o "$2" "$1" || fail "cc -O1 $1"
}

t0=$SECONDS
tree "$start"
seedc="$W/$start/bootstrap/mplc.c"

if [ $scratch = 1 ]; then
    wt="$W/stage0"
    git worktree add --detach "$wt" "$start" > /dev/null 2>&1 || fail "git worktree add"
    echo "reseed: building stage 0 at $(short "$start")"
    ( cd "$wt" && zig build -Doptimize=ReleaseFast ) > "$W/zig.log" 2>&1 \
        || { cat "$W/zig.log" >&2; fail "zig build at $(short "$start")"; }
    echo "reseed: stage 0 emitting mplc.mpl (~3.5 min)"
    sd=$(dir_of "$start")
    ( cd "$wt" && ulimit -v 3000000 && ./zig-out/bin/morphlc --run "$sd/emit_c.mpl" "$sd/mplc.mpl" ) \
        > "$W/stage0.c" 2> "$W/stage0.err" || { tail -5 "$W/stage0.err" >&2; fail "stage 0 emit"; }
    test -s "$W/stage0.c" || fail "stage 0 emitted nothing"
    git worktree remove --force "$wt" > /dev/null 2>&1; wt=""
    cmp -s "$W/stage0.c" "$seedc" || fail "stage 0's C differs from $(short "$start")'s bootstrap/mplc.c"
    echo "reseed: $(short "$start"): stage 0's C is the committed C"
fi

build "$seedc" "$W/b0"
emit "$W/b0" "$start" "$W/self.c"
cmp -s "$W/self.c" "$seedc" || fail "$(short "$start")'s bootstrap/mplc.c does not reproduce itself"
echo "reseed: $(short "$start"): reproduces itself, $(wc -c < "$seedc") bytes"

bin="$W/b0"
steps=0
for c in $(git rev-list --reverse --first-parent "$start..$stop" -- bootstrap/mplc.c); do
    tree "$c"
    want="$W/$c/bootstrap/mplc.c"
    b=$bin
    n=1
    while :; do
        emit "$b" "$c" "$W/$c.r$n.c"
        cmp -s "$W/$c.r$n.c" "$want" && break
        [ $n -lt $MAX ] || fail "$(short "$c") $(git log -1 --format=%s "$c"): no match after $MAX rounds"
        build "$W/$c.r$n.c" "$W/$c.r$n"
        b="$W/$c.r$n"
        n=$((n + 1))
    done
    build "$want" "$W/$c.bin"
    rm -rf "$W/$c" "$W/$c".r*  # keep only the binary the next step needs
    [ "$bin" != "$W/b0" ] && rm -f "$bin"
    bin="$W/$c.bin"
    steps=$((steps + 1))
    echo "reseed: $(short "$c") matches after $n round(s): $(git log -1 --format=%s "$c")"
done

echo "reseed: OK, $steps step(s) from $(short "$start") to $(short "$stop"), $((SECONDS - t0))s"
rm -rf "$W"
