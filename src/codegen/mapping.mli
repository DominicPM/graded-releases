(** Structured native mappings. External contracts grant no proof authority. *)
type contract = External_contract.t = {label : string; statement : string; source : Graded.Source.range option}
type operation_kind = Function | Constant

(** What an external operation promises. An [Implementation] implements its
    source constant. An [Oracle] replaces a constant declared with
    [[oracle]] (see {!Graded.Code_registry.entry}) by any code of its type:
    it need not agree with the constant's definition, and its contract is
    the weaker one stated by {!external_operation}. *)
type role = Implementation | Oracle

type operation = private {source : Graded.Kernel.term; target : string list;
                         kind : operation_kind; role : role; arity : int; contract : contract}
type codecs = {
  to_native : string list;
  from_native : string list;
  constant_safe : bool;
}
(** The conversions between the backend's ordinary representation of a
    source type and its external target type. *)

type numerals = {
  decimal : string list;
  of_decimal : string list;
}
(** The conversions between the target type and the decimals of
    [Term_view] numerals, by which a term codec writes and reads a numeric
    carrier's values: [decimal] takes a value to its decimal, and
    [of_decimal] a decimal to its value. *)

type representation = private {
  source_type : Graded.Kernel.simple_type;
  target : string list;
  codecs : codecs option;
  (** [None] for a carrier that is its own representation: an opaque
      quotient whose generated code holds the target type itself. *)
  numerals : numerals option;
  (** How a term codec writes and reads the carrier's values, if it may. *)
  contract : contract;
}
type t
val empty : t
val external_operation : ?role:role -> Graded.Kernel.signature -> source:Graded.Kernel.term ->
  target:string list -> kind:operation_kind -> contract:contract -> (operation, Problem.t list) result
(** An [Implementation], the default, must implement the actual source
    declaration under the selected representations, in source argument
    order, without effects, failure or divergence. An [Oracle] need only
    return some value of the source type under those representations,
    without effects or failure, and within the work hook of its scope.
    Native calls are curried in OCaml and uncurried in Rust. A nullary
    [Function] uses a unit/empty-argument call; [Constant] uses a native
    value reference. None of these obligations is discharged here.
    Validating a mapping entry ({!validate}) also refuses an [Oracle] on a
    constant not declared with [[oracle]]. *)

val oracle_declared : Graded.Theory.t -> Graded.Kernel.term -> bool
(** Whether a source term is a constant, applied to whatever dictionaries,
    that its theory declares with [[oracle]]. *)

val operation_name : operation -> string
(** The qualified name of the source constant an operation maps, at
    whatever dictionaries it is applied to. *)

val external_representation : ?codecs:codecs -> ?numerals:numerals -> Graded.Kernel.signature -> source_type:Graded.Kernel.simple_type ->
  target:string list -> contract:contract -> (representation, Problem.t list) result
(** Representation conversion contracts require total pure functions, preserving
    the source values and introducing no failure. [to_native] converts the
    backend's ordinary representation into [target]; [from_native] converts
    [target] back into the ordinary representation. Both must be inverses on
    the represented carrier. [constant_safe] additionally requests that
    [to_native] is suitable as a constructor in native constant initializers;
    it does not promise that [from_native] is constant-compatible. Native
    validation still checks that the target compiler accepts each initializer.
    Without codecs the target type is the carrier's own representation, so
    values cross every boundary unconverted; each backend admits that only for
    an opaque quotient. [numerals] are total pure functions too, inverse to
    each other on the carrier's values and the decimals that denote them.
    Target paths are syntax structure, never raw source
    fragments, and are checked by each backend. *)

val make : operations:operation list -> representations:representation list -> (t, Problem.t list) result
(** Conflicting exact typed declarations/representations fail, including duplicate
    packages. No implicit precedence or process-global mapping state. *)

val make_entries : ?control:Graded.Search_control.t -> Mapping_entry.t list -> (t, Problem.t list) result
val merge : ?control:Graded.Search_control.t -> t list -> (t, Problem.t list) result
(** Index all proposed providers under actual typed subjects, refusing conflicts.
    Packing/indexing does not replace [validate] or generator capability checks. *)

val make_families : Mapping_entry.family list -> (t, Problem.t list) result
(** Families with the same source type pattern conflict. Merging keeps every
    family of its inputs. *)

val families : t -> Mapping_entry.family list

val instance : t -> Graded.Kernel.simple_type -> bool
(** Whether a family of the map covers this ground type, so that an entry at
    it is an instance made on demand rather than a selection of its own. A
    program that no longer uses such an instance, as when partial
    publication sets aside the roots that used it, has not misselected it. *)

val instantiate : Mapping_entry.context -> contexts:Graded.Theory.t list -> t -> Graded.Kernel.simple_type ->
  (t, Problem.t list) result
(** Add the entry of the one family covering a ground source type that has no
    exact representation entry. An exact entry takes precedence, a type no
    family covers leaves the map unchanged, and two covering families
    conflict. The instance is validated before it is added. A type with type
    variables has no static width to choose storage, so no family instance:
    the map is unchanged and the type keeps the presentation it has without
    a view, such as its comprehension's. *)

type measure = private {dictionary : Graded.Kernel.term; value : Graded.Kernel.term; label : string;
                        site : Graded.Source.range option}
(** A family's runtime presentation of class dictionaries: a dictionary [e]
    of an instance of the type of [dictionary] is the natural
    [value[dictionary := e]] at run time. Code may use such a dictionary only
    through that value or by passing it on, so the natural determines every
    result the dictionary contributes to. *)

val measures : t -> measure list
(** The measures of the selected families, in selection order. *)

val measured_dictionary : t -> Graded.Kernel.simple_type -> measure option
(** The one measure presenting dictionaries of a type. A type that two
    measures cover, or none, has none. *)

val measured : t -> Graded.Kernel.term -> (measure * Graded.Kernel.term) option
(** Recognise a term that is exactly a measure's value at a dictionary [e],
    at some type instance, and return the measure and [e]. [e]'s type must be
    presented by that measure alone. *)

val presented_natural : t -> Graded.Kernel.term -> Graded.Kernel.term option
(** The natural that a dictionary built by instances is at run time: for a
    term [e] that is not a variable, at a type that one measure presents,
    whose free variables are all dictionaries that measures present,
    [value[dictionary := e]]. Code obtains it by evaluating that term, since
    a dictionary built from its methods, such as a superclass field of an
    instance, has no other presentation. A closed [e] is a ground
    instance's dictionary; an open one, such as the superclass field of an
    instance over class-constrained parameters, reads the naturals of those
    parameters' dictionaries. *)

val same_entries : ?control:Graded.Search_control.t -> t -> t -> bool
(** Exact handoff check: both maps must retain the same opaque entry objects at
    the same typed subjects, and the same families. Equivalent repacking is deliberately not inferred.
    This grants no source evidence or provider capability and replaces neither
    [validate] nor the actual generator's support check. *)

val operation : t -> Graded.Kernel.term -> operation option
val representation : t -> Graded.Kernel.simple_type -> representation option
val operations : t -> operation list
val representations : t -> representation list

(** Generic queries include every provider. Legacy [operation(s)] and
    [representation(s)] above recover only the external-contract payloads. *)
val is_external_entry : Mapping_entry.t -> bool
(** Recognise only the two actual builtin external-contract providers; printed
    provider names confer no identity or certification. *)

val external_contract : Mapping_entry.t -> contract option
(** Recover the original contract from a recognized external payload, including
    codata observation contracts. *)

val entries : t -> Mapping_entry.t list

val presentation_entries : t -> Mapping_entry.t list
(** The entries presenting a datatype pattern, each kept once per pattern;
    consumers choose by matching the pattern against an actual type. *)

val operation_entry : t -> Graded.Kernel.term -> Mapping_entry.t option
val representation_entry : t -> Graded.Kernel.simple_type -> Mapping_entry.t option
val protected_types : t -> Graded.Kernel.simple_type list
val source_protected_types : ?control:Graded.Search_control.t -> t -> Graded.Kernel.simple_type list
(** Constructor structure protected during source normalization. The nominal
    built-in external representation provider retains an ordinary source core
    with ABI conversions, so only that provider is excluded here. All other
    providers retain their exhaustive type protections. This is not opaque-type
    admission; [protected_types] still reports every declared protection. *)

val protected_terms : t -> Graded.Kernel.term list

val case_protections : t -> Graded.Kernel.simple_type list * Graded.Kernel.term list
(** The types and terms whose source cases stay ordinary source IR rather
    than becoming native matches: the protections of every operation and
    representation provider, except the types of the nominal built-in external
    representation, which keeps an ordinary source core. A presentation
    protects nothing here, since its type's constructors are the target's own
    and every backend matches on them natively. *)

val validate : Mapping_entry.context -> t -> (unit, Problem.t list) result
(** Revalidate every entry under the current signature, world and selection.
    Generic provider insertion is not yet exposed. *)

val obligation : contract -> string
val json : ?control:Graded.Search_control.t -> t -> Graded_wire.Json.t
(** Bounded structural source types and explicit external-contract provenance. *)
