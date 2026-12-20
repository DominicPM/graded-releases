(** Hash tables keyed by theorems up to physical identity: two theorems
    with equal statements but different provenance are different keys.  A
    theorem is hashed by {!Kernel.node_hash} of its conclusion in constant
    time, so a table answers membership in constant expected time where a
    search of a list with [List.memq] takes time linear in its length. *)

include Hashtbl.S with type key = Kernel.thm

val membership : Kernel.thm list -> Kernel.thm -> bool
(** [membership theorems] builds a table of the theorems, in time linear in
    their number, and returns the test of whether a theorem is physically
    one of them: [List.memq] over [theorems] at constant expected cost a
    query. *)
