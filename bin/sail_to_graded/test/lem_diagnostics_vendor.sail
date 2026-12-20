/* A same-named vendor external is not the selected Lem implementation. */
val print_endline = pure "vendor_print" : string -> unit
val Invoke : unit -> unit
function Invoke () = print_endline("hello")
