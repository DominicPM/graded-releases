/* Exhaustive matches on words, after DecodeShift: a match on a two-digit
   word with one arm for each of its four values, which the rewrites turn
   into a chain of tests ending in an UNKNOWN value, has its last arm as
   its otherwise branch; a match that leaves values out keeps the UNKNOWN
   value. */

enum ShiftType = {ShiftType_LSL, ShiftType_LSR, ShiftType_ASR, ShiftType_ROR}

val DecodeShift : bits(2) -> ShiftType

function DecodeShift op = {
    match op {
      0b00 => {
          return(ShiftType_LSL)
      },
      0b01 => {
          return(ShiftType_LSR)
      },
      0b10 => {
          return(ShiftType_ASR)
      },
      0b11 => {
          return(ShiftType_ROR)
      }
    }
}

val DecodeShiftPartly : bits(2) -> ShiftType

function DecodeShiftPartly op = {
    match op {
      0b00 => {
          return(ShiftType_LSL)
      },
      0b01 => {
          return(ShiftType_LSR)
      }
    }
}

/* A match that assigns several variables, after the logical decoders:
   each arm's values are the arm, with no tuple bound only to be
   returned. */

enum LogicalOp = {LogicalOp_AND, LogicalOp_ORR, LogicalOp_EOR}

val DecodeOpc : bits(2) -> (LogicalOp, bool)

function DecodeOpc opc = {
    setflags : bool = undefined;
    op : LogicalOp = undefined;
    match opc {
      0b00 => {
          op = LogicalOp_AND;
          setflags = false
      },
      0b01 => {
          op = LogicalOp_ORR;
          setflags = false
      },
      0b10 => {
          op = LogicalOp_EOR;
          setflags = false
      },
      0b11 => {
          op = LogicalOp_AND;
          setflags = true
      }
    };
    (op, setflags)
}

/* A guarded tuple match carries the original locals into its fallback. */
enum ExecutionWidth = {Width32, Width64, Width128}

function DecodeMode(width : ExecutionWidth, mode : bits(4)) -> bool =
    match (width, mode) {
      (_, 0x0) => true,
      (Width32, 0x1) => true,
      (Width64, 0x8) => true,
      (_, _) => false
    }
