// extern_twice.mpl's module: `labs` in the plain form, `int64_t labs(int64_t)`.
$decl labs $extern "labs" $func ($decl n 0) 0
$decl abs  $func ($decl n 0) $call labs (n)
