(** Hash tables keyed by theorems up to physical identity: two theorems
    with equal statements but different provenance are different keys.  A
    theorem is hashed in constant time by {!Kernel.node_hash} of its
    conclusion, its grade and its first hypothesis, so that a fact lifted to
    several grades or restated under hypotheses does not crowd one bucket.
    A table answers membership in constant expected time where a search of a
    list with [List.memq] takes time linear in its length. *)

include Hashtbl.S with type key = Kernel.thm

val membership : Kernel.thm list -> Kernel.thm -> bool
(** [membership theorems] builds a table of the theorems, in time linear in
    their number, and returns the test of whether a theorem is physically
    one of them: [List.memq] over [theorems] at constant expected cost a
    query. *)
