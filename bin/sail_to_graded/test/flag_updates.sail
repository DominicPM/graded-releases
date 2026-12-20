/* Updates of a register's fields, after the add/subtract-with-carry
   execute function: the carry flag is read before the flags are written
   as one group, which is one modification of the register however its
   reads fall. */

struct Flags = {
  N : bits(1),
  Z : bits(1),
  C : bits(1),
  V : bits(1)
}

register PSTATE : Flags

val AddCarry : bits(4) -> bits(4)

function AddCarry x = {
    let carry : bits(4) = ZeroExtend(PSTATE.C, 4);
    let nzcv : bits(4) = x + carry;
    (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = nzcv;
    nzcv
}

/* Flags written from a widened word, as the logical shifted-register
   execute function writes them: the split word that Sail names, used
   only through its slices, is ascribed its type. */

val SetLow : bits(2) -> unit

function SetLow x = {
    (PSTATE.N @ PSTATE.Z @ PSTATE.C @ PSTATE.V) = ZeroExtend(x, 4)
}
