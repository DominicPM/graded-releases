/* Two widths that each take one of the same values by different tests: the
   branches of the first do not hide the literals of the second, as in the
   model's decode_dup_advsimd_elt (WidthPair). */

val WidthPair : (bits(1), bits(1)) -> (bits(128), bits(128), int, int)

function WidthPair (q, r) = {
    let 'index_size = if r == 0b1 then 128 else 64;
    let 'data_size = if q == 0b1 then 128 else 64;
    let first : bits('index_size) = Zeros(index_size);
    let second : bits('data_size) = Ones(data_size);
    (ZeroExtend(first, 128), ZeroExtend(second, 128), index_size, data_size)
}
