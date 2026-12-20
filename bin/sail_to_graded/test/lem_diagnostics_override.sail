/* A model-defined body takes precedence over the selected diagnostic contract. */
function print_endline message = ()
val Invoke : unit -> unit
function Invoke () = print_endline("hello")
