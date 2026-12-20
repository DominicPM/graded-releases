val AliasWidthShadow : (bits(64), int, int) -> bool
function AliasWidthShadow(carrier, outer, inner) = {
  let 'n = outer;
  assert(constraint(0 <= 'n & 'n <= 63));
  if outer == 1 then {
    let 'n = inner;
    assert(constraint(0 <= 'n & 'n <= 63));
    let x : bits('n) = Ones(n);
    return(carrier == 0xffffffffffffffff & UInt(x) == 3)
  } else false
}

/* A shadow applies only to its own branch; the outer size is restored. */
val AliasWidthRestore : (bits(64), int, int) -> bool
function AliasWidthRestore(carrier, outer, inner) = {
  let 'n = outer;
  assert(constraint(0 <= 'n & 'n <= 63));
  let inner_ok = if outer == 1 then {
    let 'n = inner;
    assert(constraint(0 <= 'n & 'n <= 63));
    let value : bits('n) = Ones(n);
    UInt(value) == 3
  } else false;
  let outer_value : bits('n) = Ones(n);
  return(carrier == 0xffffffffffffffff & inner_ok & UInt(outer_value) == 1)
}

/* A source binder also shadows a size supplied by a signature parameter. */
val SignatureAlias : forall 'n, 0 <= 'n <= 63. (bits(64), int('n), int) -> bool
function SignatureAlias(carrier, outer, inner) = {
  let 'n = inner;
  assert(constraint(0 <= 'n & 'n <= 63));
  let value : bits('n) = Ones(n);
  return(carrier == 0xffffffffffffffff & outer == 1 & UInt(value) == 3)
}
