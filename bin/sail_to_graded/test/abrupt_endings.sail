/* Abrupt endings: nothing runs after a computation that throws, so a
   branch that throws before an assignment, as REV's decoder does for an
   encoding reserved at one width, is the throw itself once the width's
   test decides it. */

union exception = {
    Error_Undefined : unit,
    Error_Reserved : unit
}

register Size : bits(8)

val Containers : forall 'size 'datasize, 'size in {16, 32, 64} & 'datasize in {32, 64}.
  (int('size), int('datasize)) -> unit

function Containers (size, datasize) = {
    let value : bits('datasize) = sail_zero_extend(get_slice_int(8, size, 0), datasize);
    Size = value[7 .. 0]
}

val ContainerSize : (bits(1), bits(2)) -> unit

function ContainerSize (sf, opc) = {
    let 'datasize = if sf == 0b1 then 64 else 32;
    size : {16, 32, 64} = 16;
    match opc {
      0b00 => {
          size = 16
      },
      0b01 => {
          size = 16
      },
      0b10 => {
          size = 32
      },
      0b11 => {
          if sf == 0b0 then {
              throw(Error_Undefined())
          };
          size = 64
      }
    };
    let 'size = size;
    Containers(size, datasize)
}

/* A fixed configuration decides the guard even through a local binding. */
type config_width : Int = 64
let ConfigWidth = sizeof(config_width)

val ConfiguredBranch : bits(8) -> unit
scattered function ConfiguredBranch

function clause ConfiguredBranch(value if {
        let check = unsigned(value);
        ConfigWidth == 32 & check > 0
    }) = throw(Error_Undefined())
function clause ConfiguredBranch(value) = { Size = value }
end ConfiguredBranch

function CheckedEncoding(enc : bits(2), reserved : bool) -> unit = {
    let choice : int = undefined;
    if reserved then {
        match enc {
            0b00 => throw(Error_Undefined()),
            0b01 => throw(Error_Reserved()),
            _ => throw(Error_Undefined())
        };
        Size = get_slice_int(8, choice, 0)
    } else {
        Size = 0xFF
    }
}
