/* Computations that return early, as the ASL's IsOriginalSVEEnabled,
   SecurityStateAtEL and GPTL0Size do: a body whose abrupt endings are
   returns or exceptions. The parts that do not return keep the
   function's exceptions and are lifted into the body, each return ends
   it, and the function boundary gives the value returned and throws the
   exceptions on, so a caller calls it as any other computation. */

union exception = {
    Error_Unreachable : unit
}

enum SecurityState = {SS_NonSecure, SS_Secure, SS_Realm}

register ControlBits : bits(2)

register SecureState : bits(1)

register Granule : bits(4)

val Unreachable : unit -> unit

function Unreachable () = throw(Error_Unreachable())

val Enabled : bool -> bool

function Enabled at_zero = {
    disabled : bool = undefined;
    if at_zero then {
        return(false)
    };
    match ControlBits {
      [_, bitzero] => {
          disabled = true
      },
      0b01 => {
          disabled = at_zero
      },
      0b11 => {
          disabled = false
      }
    };
    if disabled then {
        return(false)
    };
    SecureState = 0b0;
    true
}

val StateAt : bool -> SecurityState

function StateAt realm = {
    if realm then {
        match ControlBits {
          0b01 => {
              return(SS_NonSecure)
          },
          0b11 => {
              return(SS_Realm)
          },
          _ => {
              Unreachable()
          }
        }
    };
    return(if SecureState == 0b1 then SS_NonSecure else SS_Secure)
}

val GranuleSize : unit -> int

function GranuleSize () = {
    match Granule {
      0b0000 => {
          return(30)
      },
      0b0100 => {
          return(34)
      },
      _ => {
          Unreachable()
      }
    };
    return(30)
}

val SecureAndEnabled : bool -> bool

function SecureAndEnabled at_zero = StateAt(false) == SS_Secure & Enabled(at_zero)

/* A comparison in a condition survives into a body with early returns and
   exceptions; the generated enumeration has no equality instance. */
val SecureNestedReturn : SecurityState -> bool
function SecureNestedReturn state = {
    if ControlBits == 0b01 & state == SS_Secure then {
        if SecureState == 0b1 then return(true);
        Unreachable()
    };
    return(false)
}

val NotSecureNestedReturn : SecurityState -> bool
function NotSecureNestedReturn state = {
    if ControlBits == 0b01 & state != SS_Secure then {
        if SecureState == 0b1 then return(true);
        Unreachable()
    };
    return(false)
}
