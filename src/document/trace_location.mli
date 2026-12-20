(** Source ranges as the locations of traced proof work: the constructor
    that tells {!Proof_trace} about documents without its knowing them. *)

type Proof_trace.place += Range of Source.range  (** A range in a source snapshot. *)

val of_range : theory:Theory_name.t -> Source.range -> Proof_trace.location
(** A range of the theory [theory] as a trace location, displayed as
    [Theory.Name:line] with the one-based line of the range's start, so that
    a profile tells apart the theories whose files share a base name. *)

val range : Proof_trace.location -> Source.range option
(** The range a location was made from, if it was made from one. *)
