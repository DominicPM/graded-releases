/* Registers: a general-purpose register file indexed by number, its read
   and write accessors with an operand width, and a system register read
   whose result depends on the exception level, after TPIDR_EL0_SysRegRead. */

register _R : vector(31, bits(64))

register TPIDR_EL0 : bits(64)

register PSTATE_EL : bits(2)

val X_read : forall 'width, 'width in {32, 64}. (int, int('width)) -> bits('width)

function X_read (n, width) = {
    assert(0 <= n & n <= 31);
    if n == 31 then Zeros(width) else (_R[n])[width - 1 .. 0]
}

val X_set : forall 'width, 'width in {32, 64}. (int, int('width), bits('width)) -> unit

function X_set (n, width, value) = {
    assert(0 <= n & n <= 31 & (width == 32 | width == 64));
    if n != 31 then {
        _R[n] = ZeroExtend(value, 64)
    }
}

val TPIDR_EL0_Read : int -> unit

function TPIDR_EL0_Read t = {
    let el : bits(2) = PSTATE_EL;
    if el == 0b00 | el == 0b01 then {
        X_set(t, 64, TPIDR_EL0)
    } else {
        X_set(t, 64, TPIDR_EL0)
    }
}
