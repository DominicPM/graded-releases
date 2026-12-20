/* A function called at a width bounded at run time whose body also has a
   width known only at run time: the width of the register part that it
   writes is held at the width of the register, as in the model's V_set
   (Store) called with the data size of FMOV (Move). */

register Wide : bits(256)

val Limit : unit -> int

function Limit () = 128

val Store : forall 'width, 'width in {16, 32, 64}. (int('width), bits('width)) -> unit

function Store (width, value) = {
    let 'vlen = if width == 64 then Limit() else 128;
    assert(vlen == 128 | vlen == 256);
    Wide[vlen - 1 .. 0] = ZeroExtend(value, vlen)
}

val Execute : forall 'width, 'width in {16, 32, 64}. (int('width), bits('width)) -> unit

function Execute (width, value) = Store(width, value)

val Move : bits(2) -> unit

function Move (kind) = {
    size : {16, 32, 64} = 16;
    match kind {
      0b00 => { size = 32 },
      0b01 => { size = 64 },
      _ => { size = 16 }
    };
    let 'size = size;
    Execute(size, Zeros(size))
}

register SelectLarge : bool

function PayloadSize () -> int = if SelectLarge then 2 else 1

/* A stateful result is named by Sail's temporary before it determines
   the width of a register slice. */
function ClearPayload () -> unit = {
    var size : int = 0;
    if SelectLarge then {
        size = PayloadSize();
        let 'size = size;
        assert(size == 1 | size == 2);
        Wide[8 * size - 1 .. 0] = Zeros(8 * size)
    };
    ()
}

/* The joined word may be twice as wide as any declaration in the
   fragment. Its capacity comes from the checked bound on width. */
function Middle forall 'n, 1 <= 'n <= 256.
    (high : bits(256), low : bits(256), width : int('n)) -> bits(256) = {
    let 'width = width;
    let joined : bits(2 * 'width) = high[width - 1 .. 0] @ low[width - 1 .. 0];
    ZeroExtend(joined[width .. 1], 256)
}

/* The size of this intermediate depends on which branch ran. */
function Overlay forall 'n ('extended : Bool), 1 <= 'n <= 256.
    (value : bits(256), width : int('n), extended : bool('extended)) -> bits(256) = {
    let 'capacity = if extended then 2 * width else width;
    let padding : bits('capacity) = sail_ones(capacity);
    let overlaid = sail_zero_extend(value[width - 1 .. 0], capacity) & padding;
    sail_zero_extend(overlaid[width - 1 .. 0], 256)
}

/* The word capacity depends on a divisor fixed by the signature. */
val TileMask : forall 'vl 'esize 'total,
    'vl in {16, 32, 48} & 'esize == 8
    & 'total == div('vl, 'esize) * (div('vl, 'esize) * 'esize).
    (int('vl), int('esize), int('total)) -> int
function TileMask (vl, esize, total) = unsigned(Ones(total))
