// `$and`'s second operand is a condition of its own (§2.2), so it must be `Bool` as the first
// must: `$and true 5` is refused, where `$if true 5 false` would answer `<Int, false>`.
$decl x $and true 5
