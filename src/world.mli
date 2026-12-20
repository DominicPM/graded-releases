(** The named worlds of the paper's Figure 1 and their order, documented in
    [src/trusted/world.mli].  It is compiled separately, in the library
    [graded_trusted]; this module binds it, with every type equal to the
    original. *)

include module type of struct include Graded_trusted.World end
