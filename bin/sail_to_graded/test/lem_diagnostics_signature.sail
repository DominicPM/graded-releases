/* The expected binding with an incompatible type is not admitted. */
val print_endline = pure "print_endline" : int -> unit
val Invoke : unit -> unit
function Invoke () = print_endline(7)
