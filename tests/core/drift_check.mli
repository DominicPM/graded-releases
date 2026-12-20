(** Checking generated Graded theories against the source library, for the drift tests.

    A generated theory is loaded over [src/mathematics] with one loader shared by every check of
    a test executable, so the closure of its imports is loaded once. *)

(** [verdict name text] loads the theory [text] named [name]. [None] if it checks; otherwise the
    first failure, rendered as the prover reports it. *)
val verdict : string -> string -> string option

(** The line number in a rendered failure ("memory:///Name.grd:LINE:COLUMN: ..."), if there is one. *)
val line_of_failure : string -> int option

(** [lemma_at text line] is the name of the lemma that contains the [line]th line of [text] (counted
    from 1), if a [lemma] line precedes it. *)
val lemma_at : string -> int -> string option

(** [replace_once ~sub ~by text] replaces the first occurrence of [sub]. Fails if there is none. *)
val replace_once : sub:string -> by:string -> string -> string

(** [replace_after ~marker ~sub ~by text] replaces the first occurrence of [sub] after the first
    occurrence of [marker]. Fails if either is missing. *)
val replace_after : marker:string -> sub:string -> by:string -> string -> string
