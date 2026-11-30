/* The collected build of `mplc` (RECLAIM.md): `zig build stage2 -Dgc=true` compiles
   `mplc.c` with this header `-include`d, so every allocation the emitted C makes is
   Boehm's and garbage nothing frees is collected. The emitted C is unchanged; without
   `-Dgc` none of this is compiled.

   Sound for the compiler because every `free` in its runtime is of the runtime's own
   allocation (`GC_FREE` takes only what `GC_MALLOC` made), an address held as an `Int`
   (`box_ptr`, `str_ptr`, `array_ptr`) is still its value where a conservative scan finds
   it, the compiler declares no `$extern`, and it runs one thread. A new runtime helper
   that keeps an address where the collector does not look - memory from `mmap`, say -
   breaks that silently; the collected build runs the test suite for that reason.

   The headers `mplc.c` includes come first, so their declarations of `malloc` and the
   rest are read before the macros exist; including them again there does nothing. */
#ifndef MPL_GC_SHIM
#define MPL_GC_SHIM
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <errno.h>
#include <spawn.h>
#include <sys/wait.h>
#include <sys/stat.h>
#include <dirent.h>
#include <gc.h>

__attribute__((constructor)) static void mpl_gc_start(void) { GC_INIT(); }

#define malloc(n) GC_MALLOC(n)
#define calloc(n, k) GC_MALLOC((n) * (k))
#define realloc(p, n) GC_REALLOC(p, n)
#define free(p) GC_FREE(p)
#endif
