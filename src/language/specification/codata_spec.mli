(** Observation presentations. Recursive observations may have index arguments. *)
type result = Value of Kernel.simple_type | Recursive of Kernel.simple_type list
  | Nested of { parameter : Kernel.simple_type; body : Kernel.simple_type }
type observation = { name : Ident.t; result : result }
type t = { name : Ident.t; parameters : string list; observations : observation list }

(** A field of a view constructor: a value of an existing type, or the codata
    itself at its declared parameters. *)
type field = Field of Kernel.simple_type | Self

type alternative = { constructor : Ident.t; fields : field list }

(** The constructor form [codata T α = C₁ … | C₂ …]: codata observed by one
    view into a layer with an alternative for each constructor. Names are
    canonical. *)
type view = { name : Ident.t; parameters : string list; alternatives : alternative list }

val nested_parameter : result -> Kernel.simple_type option
(** The live parameter of a nested result; [None] for any other result. *)

val is_nested : result -> bool
