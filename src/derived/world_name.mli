(** The stable names of the named worlds, as source syntax and the wire
    protocol write them, such as ["W+Cc"] or ["C+Dc+BPI"]: the logical
    coordinate, then the choice coordinate and the Boolean prime ideal
    theorem where present.  The paper typesets the principles [Kp], [Cc]
    and [Dc] as KP, CC and DC; these names are what documents and clients
    write, so presentation may change without changing them. *)

(** The name of a world. *)
val name : World.t -> string

(** The world of a name, if any. *)
val of_name : string -> World.t option
