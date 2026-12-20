/* A function whose integer parameters are widths that only its body's types
   name is translated once for each of their values. An assertion that fails for
   the values of a branch fails the computation there, and what follows it,
   which those values could not give types, is not translated: the exclusive
   and pair accesses of the model assert that the width left by a half is a
   width of the registers, which no value with equal halves satisfies. */

register Pairs : bits(64)

val Join : forall 'datasize 'elsize, 'datasize in {32, 64} & 'elsize in {32, 64}.
  (int('datasize), int('elsize), bool) -> unit

function Join (datasize, elsize, pair) = {
    let data : bits('datasize) = Zeros(datasize);
    if pair then {
        assert(constraint('datasize - 'elsize == 32));
        let high : bits('datasize - 'elsize) = data['datasize - 1 .. 'elsize];
        Pairs = ZeroExtend(high, 64)
    } else {
        Pairs = ZeroExtend(data, 64)
    }
}
