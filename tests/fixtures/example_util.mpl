// `example.mpl`'s module: a template using its generic only as §8's example.
$decl size_of    $primitives.size_of
$decl array_view $primitives.array_view
$decl sized $template T {
  $prop size  $func () $call size_of (T)
  $prop empty $func () $call alen ($call array_view (0, 0, T))
}
