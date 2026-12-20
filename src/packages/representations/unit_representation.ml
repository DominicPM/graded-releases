[@@@warning "+4"]

(** Minimal conservative representation used by datatype construction.
    Its constants are named in the prelude theory [Prelude.Unit], which documents
    them and adds their notation; further operations and laws live in the
    source library. This module introduces no user axiom. *)
module type S = Unit_representation_intf.S

module Make (E : Environment.S) = struct
  let environment = E.environment

  (** The unit type: the comprehension type [{p:prop | p = T}], whose single
      element represents [T].  Everything here is at grade [I]. *)

  open Kernel
  open Syntax
  open Conversion
  open Logic

  (** The comprehension type [{p:prop | p = T}]. *)
  let st =
    let p = make_variable ("p", prop_type) in
    Environment.declare environment (fun signature -> Subtype.define signature
        (Subtype_spec.of_predicate ~name:(Ident.of_string "Prelude.Unit.unit")
           ~representation:(Ident.of_string "Prelude.Unit.rep") (make_abstraction (p, make_equation (p, truth_term)))))

  (** The type [Unit.unit]. *)
  let unit_ty = st.Subtype.ty

  (** [⊢ Unit.rep Unit.Unit = ⊤]. *)
  let unit_rep = Environment.declare environment (fun signature -> new_specification signature "Prelude.Unit.Unit" (Subtype.unique_element st truth_term (reflexive truth_term)))

  (** The element [Unit.Unit]. *)
  let unit_tm = make_constant (Environment.signature environment) ("Prelude.Unit.Unit", [])

  (** [⊢ ∀x:Unit.unit. x = Unit.Unit]. *)
  let unit_unique =
    let x = make_variable ("x", unit_ty) in
    let rep_x_true = Subtype.member_rep st x in
    let same = transitivity rep_x_true (sym unit_rep) in
    generalise x (modus_ponens (specialise unit_tm (specialise x st.Subtype.injective)) same)

  (** The nullary constructor interface, derived from uniqueness.  The
      recursion principle takes its result value explicitly, so it does
      not require an inhabitant of an arbitrary result type, nor does the
      eliminator [Prelude.Unit.unit.case : α → unit → α] specified from it,
      with its equation [⊢ ∀f1. unit.case f1 Unit = f1]. *)
  let case_simps =
    let x = make_variable ("x", unit_ty) in
    let pred = make_variable ("P", make_function_type (unit_ty, prop_type)) in
    let premise = make_application (pred, unit_tm) in
    let induct = generalise pred (discharge premise (generalise x
        (equality_modus_ponens (sym (apply_to_term pred (specialise x unit_unique))) (assumption premise)))) in
    let result_ty = make_type_variable "α" in
    let a = make_variable ("a", result_ty) in
    let g = make_variable ("g", make_function_type (unit_ty, result_ty))
    and h = make_variable ("h", make_function_type (unit_ty, result_ty)) in
    let property fn = make_equation (make_application (fn, unit_tm), a) in
    let witness = make_abstraction (x, a) in
    let existence = exists (make_exists (g, property g)) witness (beta_conversion (make_application (witness, unit_tm))) in
    let both = make_conjunction (property g, property h) in
    let on_g, on_h = conjunct_pair (assumption both) in
    let at_unit fn law = transitivity (apply_to_term fn (specialise x unit_unique)) law in
    let pointwise = transitivity (at_unit g on_g) (sym (at_unit h on_h)) in
    let equal = transitivity (sym (Schemas.eta g)) (transitivity (abstraction_congruence x pointwise) (Schemas.eta h)) in
    let recursion = generalise a (uexists_intro existence (generalise_list [g; h] (discharge both equal))) in
    let name = Ident.of_string "Prelude.Unit.unit" in
    let eliminator = Eliminator.specify environment ~datatype:name ~constructors:[ "Prelude.Unit.Unit", [] ] ~ty:unit_ty ~recursion ~result_ty in
    let entry =
      Datatype_registry.make ~eliminator:eliminator.Eliminator.eliminator ~ty:unit_ty
        ~constructors:[Datatype_registry.constructor ~name:(Ident.of_string "Prelude.Unit.Unit")
            ~constant:unit_tm ~arguments:[]]
        ~shape:(Datatype_registry.general_shape []) ~injective:[] ~induct ~cases:unit_unique ~recursion ~result_ty () in
    Environment.register_datatype environment name entry;
    Eliminator.register environment ~datatype:name entry eliminator;
    eliminator.Eliminator.eliminator.equations

end
