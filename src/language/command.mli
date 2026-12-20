(** Parsed commands, independent of their execution. Each declaration already
    contains typed terms and canonical identifiers. *)
type t =
  | Reflection of Reflection_spec.t
  (** An explicit checked interface, reconstructed by source processing. *)
  | Native_mapping of Native_mapping_spec.t
  (** A typed request requiring frontend proof reconstruction before registration. *)
  | Notation of Mixfix.t
  | Include of Ident.t list
  | Rule_set of Ident.t
  (** [ruleset name]: a rule set, with no members until facts are
      registered in it by its name as an attribute. *)
  | Attributes of { name : Ident.t; attributes : Attribute.t list }
  | Type of { spec : Datatype_spec.t; fields : Ident.t option list list; deriving : Derivation_spec.request option }
  (** A datatype, with the names of its constructors' fields, one list for
      each constructor in declared order and one entry for each argument,
      [None] where the field is unnamed, and the derivations its
      [deriving] clause asks for. *)
  | Derivation of Derivation_spec.registration
  (** [derivation name by handler …], checked by the handler when it is declared. *)
  | Registration of Derivation_spec.vocabulary
  (** [register handler where …], the vocabulary of an automation handler,
      checked by the handler when it is declared. *)
  | Deriving of { request : Derivation_spec.request; invariance : Kernel.thm option }
  (** [deriving … for T], at a datatype declared before, or at a
      comprehension type with the proof of its invariance under its host's
      map. *)
  | Codata of Codata_spec.t
  | Codata_view of Codata_spec.view
  (** [codata T α = C₁ … | C₂ …]: codata with constructors, observed through
      one view into a layer datatype. *)
  | Corec of Corec_spec.t
  | Class of Type_class_spec.t
  | Subtype of Subtype_spec.t
  | Quotient of Quotient_spec.t * Kernel.thm
  (** A quotient with a proof of its equivalence obligation. *)
  | Specification of Specification_spec.t * Kernel.thm
  | Instance of Instance_spec.t * Kernel.thm
  | Definition of { spec : Definition_spec.t; oracle : bool }
  (** A definition by one equation, an untrusted oracle when [oracle] holds,
      as [def f [oracle]] writes: its equation gives a reference value,
      which an export may replace by any code of its type. *)
  | Function of { spec : Definition_spec.t; simp : bool }
  | Match_function of { spec : Match_spec.t; simp : bool }
  (** A function by its equations, which join the simplifier unless [simp] is
      false, as [fun f [simp del]] writes: they are then recorded as
      [f.simps] all the same, for a proof to cite. *)
  | Mutual_function of { specs : Definition_spec.t list; simp : bool }
  (** Functions defined together, [fun f : … and g : … where …], each by
      its own equations, which may call all of them. *)
  | Partial_function of Match_spec.t
  (** [partial fun]: a function by recursive equations that need not
      terminate, defined through the graph they describe on the arguments
      where they do. *)
  | Type_alias of Type_alias.entry
  | Pattern of Pattern_alias.entry
  | Relation of Relation_spec.t
  | Import of { path : Ident.t; alias : string option; opened : bool; public : bool }
  | Open of Ident.t
  | Hide_pattern of Ident.t
  | Hide of Ident.t  (** [hide notation name], until the enclosing scope ends. *)
  | Namespace of Ident.t
  | Include_scope of Ident.t list
  (** [context includes bundles where]: a scope, closed by [End], in which the
      bundles are active and no name is qualified. Notation and automation they
      carry are gone after the [End]. *)
  | End
  | Defaulted of { command : t; constant : Ident.t; defaults : Type_default.default list }
  (** A declaration of [constant] whose header gives defaults for type
      variables of its type, as [default γ = α + β] does: the declaration,
      and then the defaults, registered once the constant exists. *)
