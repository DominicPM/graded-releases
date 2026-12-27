(** Defaults a constant's declaration gives its type variables, as
    [default γ = α + β] gives the width of a concatenation of words.

    Elaboration takes a default for a use of the constant only where nothing
    else has determined that variable once the term or statement has been
    read: the default is a way of writing less, never a constraint, and the
    kernel sees nothing of it. Like the constant it belongs to, a default is
    known wherever its theory is loaded. *)

type default = { variable : string; value : Kernel.simple_type }
(** One default: the type variable of the constant's type it is for, and the
    type it takes, written in the constant's other type variables. *)

type t

val empty : t

val is_empty : t -> bool

val constants : t -> string list
(** The constants given defaults, in name order. *)

val find : t -> string -> default list
(** The defaults of a constant, by canonical name, in declaration order; the
    empty list for a constant that declares none. *)

val check : Kernel.simple_type -> default list -> unit
(** Check defaults against the type of the constant they belong to: each
    is for a type variable of that type, no variable has two, each default
    is written in the type's other variables, and no default depends on
    itself through the others. A breach is refused with {!Refusal.Refused},
    saying which. *)

val add : Kernel.signature -> string -> default list -> t -> t
(** Check that each default belongs to the signature, check it against the
    declared constant's type, and record it.
    A constant gives its defaults once; another is refused with
    {!Refusal.Refused}. *)

val merge : t list -> t
(** Join tables. Two entries for the same constant must agree in declaration
    order and types; conflicting entries raise {!Context_merge.Conflict}. *)
