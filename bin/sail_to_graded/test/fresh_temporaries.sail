/* Temporaries for results Sail leaves unnamed, after PACMult: two
   results of one function in one expression are two variables, the
   second named other_ after the first, while a later result of the
   function, when the earlier ones are no longer used, takes the name
   again. */

register Last : bits(4)

val Step : bits(4) -> bits(4)

function Step x = {
    Last = x;
    x
}

val Mix : bits(8) -> bits(4)

function Mix x = {
    let mixed : bits(4) = Step(x[7 .. 4]) | Step(x[3 .. 0]);
    mixed | Step(mixed)
}

/* Results of one function of variables, after the widening multiplies:
   each is named after its variable, as operand1_int for
   Int(operand1, unsigned), Sail's asl_ prefix dropped. */

val asl_Int : (bits(4), bool) -> int

function asl_Int (x, is_unsigned) = {
    Last = x;
    if is_unsigned then UInt(x) else SInt(x)
}

val Widen : (bits(4), bits(4), bits(4), bool) -> int

function Widen (operand1, operand2, operand3, is_unsigned) =
    asl_Int(operand3, is_unsigned) + asl_Int(operand1, is_unsigned) * asl_Int(operand2, is_unsigned)
