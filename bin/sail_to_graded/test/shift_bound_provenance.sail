/* Override the checked prelude external with a model-defined body. */
function _shl_int(m, n) = 128

val OverrideWidth : bits(64) -> bool
function OverrideWidth(carrier) = {
  let 'width = _shl_int(1, 0);
  assert(constraint('width >= 0));
  let x : bits('width) = Ones(width);
  return(carrier == 0xffffffffffffffff & UInt(x) > 18446744073709551616)
}

/* A finite-result shift primitive can also have a model-defined body. */
function _shl1(m, n) = 8
val OverrideSmallWidth : bits(1) -> bool
function OverrideSmallWidth(carrier) = {
  let 'width = _shl1(1, 0);
  let x : bits('width) = Ones(width);
  return(carrier == 0b1 & UInt(x) > 1)
}
