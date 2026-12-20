(** Typed extensible mapping proposals. Provider identity is nominal OCaml type
    identity; names, metadata and retained theorems grant no certification. *)
type subject =
  | Representation of Graded.Kernel.simple_type
      (** An opaque native representation of exactly this source type, whose
          constructor structure is protected from source normalisation. *)
  | Operation of Graded.Kernel.term
  | Presentation of Graded.Kernel.simple_type
      (** A presentation of every instance of this source type pattern through
          the target's own type, keeping the source constructors: nothing is
          protected, and consumers match the pattern against actual types. *)
type origins = {declaration : Graded.Source.range option; selection : Graded.Source.range option}
type evidence = {label : string; theorem : Graded.Kernel.thm; origin : Graded.Source.range option}
type protection = {types : Graded.Kernel.simple_type list; terms : Graded.Kernel.term list}
type context = private {
  control : Graded.Search_control.t;
  theory : Graded.Theory.t;
  world : Graded.World.t;
  original_selection : Source_selection.t option;
}
val context : ?control:Graded.Search_control.t -> ?world:Graded.World.t ->
  ?original_selection:Source_selection.t -> Graded.Theory.t -> context

type 'a provider
type t
val provider : name:string -> subject:('a -> subject) ->
  validate:(context -> 'a -> (unit, Problem.t list) result) ->
  evidence:('a -> evidence list) -> protection:('a -> protection) -> 'a provider
(** The provider must recheck its actual model/selected-body obligations, never
    accept a kind string, flag or theorem name as semantic evidence. The generic
    envelope additionally checks every actual identity, witness and world.
    Successful validation is not source execution or native/byte certification. *)

val provider_with_metadata : name:string -> subject:('a -> subject) ->
  validate:(context -> 'a -> (unit, Problem.t list) result) ->
  evidence:('a -> evidence list) -> protection:('a -> protection) ->
  metadata:('a -> Graded_wire.Json.t) -> 'a provider
(** As {!provider}, with descriptive provider-specific report data. Metadata
    grants no proof or execution authority and is not validation evidence. *)

val pack : ?declaration:Graded.Source.range -> ?selection:Graded.Source.range ->
  'a provider -> 'a -> t
(** Packing retains immutable subject/witness/protection snapshots, but performs
    no admission. Provider payloads must be immutable; validation refuses any
    divergence from retained snapshots before and after its callback. This checks
    those validation points, not later asynchronous mutation. Provider-specific validation must also
    bind every payload field later used by its backend implementation. *)

val project : 'a provider -> t -> 'a option
(** Only the very same provider identity can recover its typed payload. *)

val provider_name : t -> string
val subject : t -> subject
val origins : t -> origins
val evidence : t -> evidence list
val protection : t -> protection
(** Includes the representation/operation subject itself. *)

val metadata : t -> Graded_wire.Json.t
(** Provider-specific descriptive report data, or [Null]. *)

val check_bounds : ?control:Graded.Search_control.t -> t -> unit
(** Charge the request control for every type and term node the entry
    retains, before indexing proposed entries; no admission. *)

val validate : context -> t -> (unit, Problem.t list) result
(** Validate provider obligations and independently require current nominal
    signature/world membership, closed witnesses and closed actual terms.
    Shared cancellation/resource failures propagate. A success is
    remembered for the context's request control, theory and world, so a
    repeated validation of the entry within that request costs one step. *)

type family
(** A proposal covering every ground instance of a source type with type
    parameters. Instances are produced on demand, each an ordinary entry that
    is validated before use; the family itself represents no type. *)

val family : ?declaration:Graded.Source.range -> ?selection:Graded.Source.range ->
  ?measure:(Graded.Kernel.term * Graded.Kernel.term) -> name:string -> label:string ->
  pattern:Graded.Kernel.simple_type -> validate:(context -> (unit, Problem.t list) result) ->
  instantiate:(context -> contexts:Graded.Theory.t list -> Graded.Kernel.simple_type -> (t, Problem.t list) result) ->
  unit -> family
(** [instantiate] receives a ground instance of [pattern] and the checked
    import closure in which to find the family's declaring theory. It must
    recheck all of its own evidence, as a provider does. *)

val family_measure : family -> (Graded.Kernel.term * Graded.Kernel.term) option
(** The family's measure [(d, n)], when it declares one: [d] is a variable of
    the class dictionary type of its parameters and [n] a natural term in
    which [d] is the only free variable, such as a width. A dictionary [e] is
    then presented at run time by the natural [n[d := e]]. *)

val family_provider_name : family -> string
val family_label : family -> string
val family_pattern : family -> Graded.Kernel.simple_type
val family_origins : family -> origins
val matches : family -> Graded.Kernel.simple_type -> bool
(** A type, ground or not, that is an instance of the family's pattern. *)

val covers : family -> Graded.Kernel.simple_type -> bool
(** A ground type that is an instance of the family's pattern. *)

val validate_family : context -> family -> (unit, Problem.t list) result
val instantiate_family : context -> contexts:Graded.Theory.t list -> family -> Graded.Kernel.simple_type ->
  (t, Problem.t list) result
(** The family's entry at a covered type, which must represent exactly that
    type and pass {!validate}. *)
