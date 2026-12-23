[@@@warning "+4"]

(** Parsed commands, independent of their execution. Each declaration already
    contains typed terms and canonical identifiers. *)
type t =
  | Reflection of Reflection_spec.t
  | Native_mapping of Native_mapping_spec.t
  | Notation of Mixfix.t
  | Include of Ident.t list
  | Rule_set of Ident.t
  | Attributes of { name : Ident.t; attributes : Attribute.t list }
  | Type of { spec : Datatype_spec.t; fields : Ident.t option list list; deriving : Derivation_spec.request option }
  | Derivation of Derivation_spec.registration
  | Registration of Derivation_spec.vocabulary
  | Deriving of { request : Derivation_spec.request; invariance : Kernel.thm option }
  | Codata of Codata_spec.t
  | Codata_view of Codata_spec.view
  | Corec of Corec_spec.t
  | Class of Type_class_spec.t
  | Subtype of Subtype_spec.t
  | Quotient of Quotient_spec.t * Kernel.thm
  | Specification of Specification_spec.t * Kernel.thm
  | Instance of Instance_spec.t * Kernel.thm
  | Definition of { spec : Definition_spec.t; oracle : bool }
  | Function of { spec : Definition_spec.t; simp : bool }
  | Match_function of { spec : Match_spec.t; simp : bool }
  | Mutual_function of { specs : Definition_spec.t list; simp : bool }
  | Partial_function of Match_spec.t
  | Type_alias of Type_alias.entry
  | Pattern of Pattern_alias.entry
  | Relation of Relation_spec.t
  | Import of { path : Ident.t; alias : string option; opened : bool; public : bool }
  | Open of Ident.t
  | Hide_pattern of Ident.t
  | Hide of Ident.t
  | Namespace of Ident.t
  | Include_scope of Ident.t list
  (** Open a scope, closed by [End], in which the named bundles are active and
      no name is qualified. *)
  | End
  | Defaulted of { command : t; constant : Ident.t; defaults : Type_default.default list }
