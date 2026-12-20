/* Slices with variable bounds: a field of a word whose position and width
   are run-time integers, and an update of such a field, as the model's
   bitfield-move and element accessors take them. */

val ExtractField : forall 'width, 0 < 'width <= 64. (bits(64), int, int('width)) -> bits('width)

function ExtractField (x, lsb, width) = {
    assert(0 <= lsb & lsb + width <= 64);
    x[lsb + width - 1 .. lsb]
}

val InsertField : forall 'width, 0 < 'width <= 64. (bits(64), int, bits('width)) -> bits(64)

function InsertField (x, lsb, field) = {
    assert(0 <= lsb & lsb + 'width <= 64);
    var result = x;
    result[lsb + 'width - 1 .. lsb] = field;
    return(result)
}

val Element : (bits(128), int, int) -> bits(64)

function Element (vector, index, esize) = {
    assert(esize == 8 | esize == 16 | esize == 32 | esize == 64);
    assert(0 <= index & (index + 1) * esize <= 128);
    let 'esize = esize;
    ZeroExtend(vector[(index + 1) * esize - 1 .. index * esize], 64)
}
