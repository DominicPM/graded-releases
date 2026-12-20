val GetWidth : unit -> int
function GetWidth() = 128
val BranchWidth : (bool, bits(64)) -> bool
function BranchWidth(flag, carrier) = {
  let 'width = GetWidth();
  assert(constraint('width >= 0));
  if flag then {
    let 'width = _shl_int(1, 0);
    assert(constraint('width >= 0));
    let x : bits('width) = Ones(width);
    UInt(x) > 18446744073709551616
  } else {
    let y : bits('width) = Ones(width);
    UInt(y) > 18446744073709551616
  }
}
val GetShift : unit -> int
function GetShift() = 7
val GetSmall : unit -> int
function GetSmall() = 0
val RightHandShadow : (bool, bits(64)) -> bool
function RightHandShadow(flag, carrier) = {
  let 'shift = GetShift();
  assert(constraint('shift >= 0));
  let 'width = _shl_int(1, shift);
  assert(constraint('width >= 0));
  if flag then {
    let 'shift = GetSmall();
    assert(constraint('shift == 0));
    let x : bits('width) = Ones(width);
    carrier == 0xffffffffffffffff & UInt(x) > 18446744073709551616
  } else false
}

/* A non-shadowed, checked default shift still supplies its width equation. */
val GoodBound : forall 'n, 0 <= 'n <= 5. (bits(64), int('n)) -> bool
function GoodBound(carrier, n) = {
  let 'width = _shl_int(1, n);
  assert(constraint('width >= 0));
  let x : bits('width) = Ones(width);
  return(carrier == 0xffffffffffffffff & UInt(x) > 0)
}

/* A local type binder cannot replace a same-named signature parameter. */
val SignatureShadow : forall 'shift, 0 <= 'shift <= 7. (bits(64), int('shift), bool) -> bool
function SignatureShadow(carrier, shift, flag) = {
  let 'width = _shl_int(1, shift);
  assert(constraint('width >= 0));
  if flag then {
    let 'shift = GetSmall();
    assert(constraint('shift == 0));
    let x : bits('width) = Ones(width);
    carrier == 0xffffffffffffffff & UInt(x) > 18446744073709551616
  } else false
}
