(** Independent pieces of a translated monadic first-success search.

    The function translator may use this after translating and simplifying
    an explicitly selected, nonrecursive, total machine function. It keeps
    the existing representation when the search does not have a supported
    form. Each piece runs its own alternatives and returns an optional
    result. The dispatcher evaluates pieces in the original order and runs
    the original residual on a miss. A machine failure is propagated by
    bind, without trying another piece. *)

type signature = {
  constraints : string;  (** The rendered class constraint prefix, including its separator. *)
  parameters : (string * string) list;  (** Argument names and their rendered types. *)
  result : string;  (** The value type inside the original total machine result. *)
}

type part = {
  name : string;
  typ : string;
  body : Graded.term;
  references : string list;
}

type split = {
  parts : part list;
  dispatch : Graded.term;
}

(** Extract pieces with at least [minimum] alternatives, extending a piece
    if the next alternative still needs one of its local binders.
    [reserved] tests model-wide name collisions. Piece references are free
    names other than the arguments, for the output owner to resolve. A
    successful split has at least two independent pieces. *)
val split :
  minimum:int -> reserved:(string -> bool) -> name:string ->
  signature -> Graded.term -> split option
