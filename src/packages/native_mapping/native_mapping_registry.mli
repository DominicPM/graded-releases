(** Immutable source representation packages. Checked source certificates and
    target storage requests remain separate; packages certify no native code. *)
type narrowing = Exact | Mask

type request = Native_mapping_spec.request = { backend : string; containers : int list; origin : Source.range option }
(** A backend's storage request, as {!Native_mapping_spec.request} describes it. *)

type target = { backend : string; storage_bits : int; narrowing : narrowing; origin : Source.range option }
(** One chosen container. [Exact] exactly when the logical width equals
    [storage_bits]; otherwise [Mask], low-bit masking within the container. *)

type evidence = Native_natural_model.evidence = { fact : Ident.t; theorem : Kernel.thm; origin : Source.range option }
type entry = private {
  name : Ident.t;
  source_type : Kernel.simple_type;
  width : int;
  encode : Kernel.term;
  decode : Kernel.term;
  model : Native_natural_model.t;
  certificate : evidence;
  width_equality : Kernel.thm;
  representation_definition : Kernel.thm;
  representation_laws : Kernel.thm;
  requests : request list;
  origin : Source.range option;
}

type family
(** A checked view of every ground instance of a source type with type
    parameters, such as [word α] at each dimension [α]. A family's width is a
    term, not a number; it has no storage until an instance fixes its width. *)

val width_numeral : ?control:Search_control.t -> int -> Kernel.term
(** The reference natural's actual successor numeral. Widths are bounded by
    4096 for package construction, independently of any backend's capabilities. *)

val narrowing : width:int -> storage_bits:int -> narrowing
(** [Exact] when the widths agree, [Mask] otherwise. *)

val make : ?control:Search_control.t -> Kernel.signature -> name:Ident.t ->
  source_type:Kernel.simple_type -> width:int -> encode:Kernel.term -> decode:Kernel.term ->
  model:Native_natural_model.t -> certificate:evidence -> width_equality:Kernel.thm -> requests:request list ->
  origin:Source.range option -> entry
(** Require a closed exact instance of the generic source representation
    predicate's expanded range and roundtrip laws, against a constructor-anchored
    arithmetic [model], plus a closed proof that its actual width equals [width_numeral
    width]. The projection/abstraction terms and source type use kernel nominal
    identity. Each backend has at most one request, whose containers are
    distinct, ascending and between 1 and 4096 bits; the widest must hold the
    logical width. Backends must separately validate their actual storage
    capabilities. Invalid packages raise {!Refusal.Refused}. *)

val validate : ?control:Search_control.t -> Kernel.signature -> entry -> unit
val admit : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> entry -> unit
(** Recheck nominal membership, closure, actual model definitions, constructor
    laws, source range/roundtrips, width evidence and requests; [admit] checks
    every retained witness and operation against the current request bound.
    Cancellation and resource exhaustion propagate. *)

val make_family : ?control:Search_control.t -> Kernel.signature -> name:Ident.t ->
  source_type:Kernel.simple_type -> dictionaries:Kernel.term list -> width:Kernel.term ->
  encode:Kernel.term -> decode:Kernel.term -> model:Native_natural_model.t -> certificate:evidence ->
  requests:request list -> origin:Source.range option -> family
(** A family over the type parameters of [source_type]. The [dictionaries] are
    distinct free variables, the class dictionaries of those parameters, and
    are the only free variables of [width], [encode] and [decode]. The closed
    certificate quantifies exactly these dictionaries, outermost and in order,
    over the same expanded representation laws that {!make} requires. A ground
    source type belongs in {!make}. Invalid families raise
    {!Refusal.Refused}. *)

val validate_family : ?control:Search_control.t -> Kernel.signature -> family -> unit
val admit_family : ?control:Search_control.t -> bound:World.t -> Kernel.signature -> family -> unit

val family_name : family -> Ident.t
val family_type : family -> Kernel.simple_type
val family_dictionaries : family -> Kernel.term list
val family_width : family -> Kernel.term
val family_encode : family -> Kernel.term
val family_decode : family -> Kernel.term
val family_model : family -> Native_natural_model.t
val family_certificate : family -> evidence
val family_requests : family -> request list
val family_origin : family -> Source.range option

val instance : family -> source_type:Kernel.simple_type ->
  ((Kernel.simple_type * Kernel.type_variable) list * Kernel.simple_type list) option
(** The type substitution making a ground [source_type] an instance of the
    family's source type, and the class types its dictionaries take there.
    [None] for any other type. *)

val instance_width : family -> source_type:Kernel.simple_type -> dictionaries:Kernel.term list -> Kernel.term
(** The family's width at an instance, given closed dictionaries of the class
    types {!instance} reports. The caller must still prove it equal to a
    numeral; nothing is evaluated here. Raises {!Refusal.Refused} otherwise. *)

val instantiate : ?control:Search_control.t -> Kernel.signature -> family -> source_type:Kernel.simple_type ->
  dictionaries:Kernel.term list -> width:int -> width_equality:Kernel.thm -> entry
(** The ground package at an instance: the certificate instantiated at the
    instance type and specialised to [dictionaries], with the projection and
    abstraction it then states, checked as by {!make} against [width_equality],
    a closed proof that {!instance_width} equals [width_numeral width]. The
    entry keeps the family's name, requests and origin. *)

(** Relocate only source metadata, preserving unchanged entry identity. *)
val map_entry_origins : ?control:Search_control.t -> (Source.range -> Source.range) -> entry -> entry
val map_family_origins : ?control:Search_control.t -> (Source.range -> Source.range) -> family -> family

val target : ?capacity:(storage_bits:int -> int option) -> entry -> backend:string -> target
(** The first requested container whose capacity holds the logical width.
    [capacity ~storage_bits] is the widest logical width the backend stores in
    that container, or [None] when it has no such container; by default every
    container holds its own width. Raises {!Refusal.Refused}, naming the
    package and backend, when the package has no request for [backend] or no
    container fits. *)

val admits_target : entry -> target -> bool
(** Whether [target] is one of the entry's requested containers for its
    backend, holds the logical width, carries the derived narrowing and keeps
    the request's origin. Backend capacity is the backend's own check. *)

val select : ?control:Search_control.t -> ?capacity:(storage_bits:int -> int option) -> bound:World.t ->
  Kernel.signature -> backend:string -> entry list -> (entry * target) list
(** Validate selected packages and choose each one's {!target}. Two selected
    packages for the same actual source type/backend conflict, including aliases;
    the caller chooses any override explicitly. No target-name dispatch occurs. *)
