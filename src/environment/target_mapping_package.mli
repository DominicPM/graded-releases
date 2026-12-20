(** Named source packages for extensible target mappings. Provider identity is
    nominal; neither a package name nor registration grants native authority. *)
type evidence = {label : string; theorem : Kernel.thm; origin : Source.range option}
type description = {name : Ident.t; origin : Source.range option;
                    types : Kernel.simple_type list; terms : Kernel.term list;
                    evidence : evidence list}
type context = private {control : Search_control.t; signature : Kernel.signature; bound : World.t option}
type 'a provider
type t
val provider : name:string -> describe:('a -> description) ->
  validate:(context -> 'a -> unit) -> same:(Search_control.t -> 'a -> 'a -> bool) ->
  map_origins:(Search_control.t -> (Source.range -> Source.range) -> 'a -> 'a) -> 'a provider
(** Callbacks must respect the supplied control and bind all payload fields.
    They retain responsibility for the actual source model, certificates and
    target requests. Generic checks do not replace these obligations. *)

val pack : 'a provider -> 'a -> t
val project : 'a provider -> t -> 'a option
val provider_name : t -> string
val description : t -> description
val check_bounds : ?control:Search_control.t -> t -> unit
(** Structural limits only; this performs no source admission. *)

val validate : ?control:Search_control.t -> Kernel.signature -> t -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> t -> unit
(** Check immutable description snapshots, nominal signature membership, closed
    terms/witnesses, current bound when supplied, and provider obligations.
    A refusal raises {!Refusal.Refused}; cancellation/resource exceptions propagate. *)

val same : ?control:Search_control.t -> t -> t -> bool
val map_origins : ?control:Search_control.t -> (Source.range -> Source.range) -> t -> t
(** Relocation may change locations only, retaining actual source identities. *)
