/* The variable ? of a pattern, which tests the matched value, is named
   matched. */

let Block : bits(4) = 0b0001

let Table : bits(4) = 0b0010

val Kind : bits(64) -> int

function Kind entry = {
    match entry[3 .. 0] {
      ? if ? == Block => 1,
      ? if ? == Table => 2,
      _ => 0
    }
}

/* Several clauses of one constructor share the temporary that Sail
   introduces when it rewrites their numeric patterns. */
enum CounterKind = { Direct, Indirect }

function CounterIndex (kind : CounterKind, index : range(1, 6)) -> int =
    match (kind, index) {
        (Indirect, 1) => 10,
        (Indirect, 2) => 20,
        _ => 0
    }

/* The fallback keeps the field being matched even after Sail rewrites the
   literal patterns and renames the remaining binder. */
bitfield Command : bits(8) = { opcode : 3 .. 0 }

function CommandIndex(cmd : Command) -> nat =
    match cmd[opcode] {
        0x0 => 16,
        0x1 => 17,
        code => unsigned(code)
    }
