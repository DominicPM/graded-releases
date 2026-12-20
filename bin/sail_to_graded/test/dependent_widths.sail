/* Dependent widths: a function generic in its width 'N, as the ASL writes
   AddWithCarry, called at a width chosen at run time from an operand bit,
   which the rewrites monomorphise into the 32- and 64-bit cases; each case
   knows the operand bit, so a test of the bit in it is decided. */

val AddWithCarry : forall 'N, 'N > 0. (bits('N), bits('N), bits(1)) -> (bits('N), bits(4))

function AddWithCarry (x, y, carry_in) = {
    let 'unsigned_sum = UInt(x) + UInt(y) + UInt(carry_in);
    let 'signed_sum = SInt(x) + SInt(y) + UInt(carry_in);
    let result : bits('N) = unsigned_sum['N - 1 .. 0];
    let n : bits(1) = [result['N - 1]];
    let z : bits(1) = if IsZero(result) then 0b1 else 0b0;
    let c : bits(1) = if UInt(result) == unsigned_sum then 0b0 else 0b1;
    let v : bits(1) = if SInt(result) == signed_sum then 0b0 else 0b1;
    return((result, ((n @ z) @ c) @ v))
}

val AddImmediate : (bits(1), bits(64), bits(12)) -> (bits(64), bits(4))

function AddImmediate (sf, operand, imm12) = {
    let 'datasize = if sf == 0b1 then 64 else 32;
    let x : bits('datasize) = operand['datasize - 1 .. 0];
    let imm : bits('datasize) = ZeroExtend(imm12, datasize);
    let (result, nzcv) = AddWithCarry(x, imm, 0b0);
    return((ZeroExtend(result, 64), nzcv))
}

val LowDigit : (bits(1), bits(64)) -> bits(64)

function LowDigit (sf, operand) = {
    let 'datasize = if sf == 0b1 then 64 else 32;
    let x : bits('datasize) = operand['datasize - 1 .. 0];
    let low : bits(1) = if sf == 0b0 then 0b1 else [x[0]];
    ZeroExtend(low, 64)
}
