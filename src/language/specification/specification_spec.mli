(** A named constant characterised by a closed predicate. Constructing this
    presentation does not assert its unique existence or declare a constant. *)
type t = { name : Ident.t; context : Ident.t list; predicate : Kernel.term }

(** [context] identifies the leading class dictionaries of the specified
    constant, in declaration order. It affects elaboration, never the unique
    existence obligation: the predicate quantifies over those dictionaries. *)

val goal : Class_registry.state -> t -> Kernel.term
(** Validate the predicate and form its unique-existence obligation. The
    predicate must be a closed abstraction of type [constant_type -> prop],
    and its free type variables must occur in [constant_type]; each class of
    the context must be declared in the registry, and the leading argument
    types of the constant must be their dictionary types. A refusal raises
    {!Refusal.Refused}. *)
