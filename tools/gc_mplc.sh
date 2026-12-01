#!/bin/bash
# A collected mplc, as a stopgap while the compiler's garbage is freed by ownership (RECLAIM.md).
#
#   tools/gc_mplc.sh [out]          # default: zig-out/bin/mplc-gc
#
# Compiles the committed bootstrap/mplc.c over Boehm's collector (libgc): gc_shim.h maps malloc,
# calloc, realloc and free to it. Not part of the build and nothing uses it; it exists for a run
# that does not fit in memory otherwise, and goes once the frees make it pointless. A self-emit
# peaked at 304 MB against 668 MB with it, ~25% slower.
#
# -ftrivial-auto-var-init=zero keeps stale stack bytes (copied into a nil node's unused union
# bytes) out of the conservative scan: 373 MB without it. With it gcc reports one
# -Wmaybe-uninitialized about a local the flag has zeroed, so that warning is off here.
here=$(cd "$(dirname "$0")" && pwd)
root=$(dirname "$here")
out=${1:-$root/zig-out/bin/mplc-gc}
mkdir -p "$(dirname "$out")" || exit 1
cc -O2 -Wall -Wno-unused-function -Wno-unused-but-set-variable -Wno-maybe-uninitialized \
  -ftrivial-auto-var-init=zero -include "$here/gc_shim.h" \
  -o "$out" "$root/bootstrap/mplc.c" -lgc || { echo "gc_mplc: cc failed" >&2; exit 1; }
echo "$out"
