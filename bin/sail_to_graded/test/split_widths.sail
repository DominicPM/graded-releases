/* A call at a runtime byte count to a function over words of eight times
   that count passes the count and uses the caller's holding dimension. */

register Log : bits(64)

val Write : forall 'size, 1 <= 'size & 'size <= 8. (int('size), bits(8 * 'size)) -> unit

function Write (size, data) = {
    Log = ZeroExtend(data, 64)
}

val Read : forall 'size, 8 <= 'size & 'size <= 16. int('size) -> (bool, bits(8 * 'size))

function Read size = {
    (true, sail_zero_extend(Log, 8 * size))
}

val WriteHalf : forall 'size, 'size in {4, 8}. (int('size), bits(8 * 'size)) -> unit

function WriteHalf (size, data) = {
    let 'half = ediv_nat(size, 2);
    let low : bits(8 * 'half) = data[8 * half - 1 .. 0];
    Write(half, low)
}

/* A width that no type of the dimension class names, as the size of a
   memory access of as many digits as a word has, is split into its
   possible constant widths, and
   the words of a tuple that is returned are each resized. */

val Fetch : forall 'N, 'N in {64, 128}. (bits('N), int('N)) -> (bool, bits('N))

function Fetch (x, N) = {
    let (ok, y) = Read(ediv_nat(N, 8));
    (ok, y | x)
}

/* An UNKNOWN word of a width known only at run time is a choice at each
   width that Sail proves it may have, as the request is of a word of that
   width, and not of the word that holds it. */

val ChooseHalf : forall 'size, 'size in {4, 8}. (int('size), bits(8 * 'size)) -> bits(64)

function ChooseHalf (size, data) = {
    let 'half = ediv_nat(size, 2);
    chosen : bits(8 * 'half) = undefined;
    ZeroExtend(chosen, 64) | ZeroExtend(data[8 * half - 1 .. 0], 64)
}

/* A width that only the body names, as the size of a memory access computed
   from a parameter, can also be split into constant widths. */

val WriteBytes : forall 'datasize, 'datasize in {32, 64}. (int('datasize), bits('datasize)) -> unit

function WriteBytes (datasize, data) = {
    let 'dbytes = ediv_nat(datasize, 8);
    Write(dbytes, data)
}
