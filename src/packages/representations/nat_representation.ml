[@@@warning "+4"]

(** Constructor laws and registry entries for the primitive natural numbers. *)
module type S = Nat_representation_intf.S

module Make (E : Environment.S) = struct
  let environment = E.environment

  (** The datatype package needs the Peano properties before source checking.
      Derive them from primitive recursion using local existential witnesses;
      no predecessor, zero test, or arithmetic constant is declared here. *)

  open Kernel
  open Syntax
  open Conversion
  open Logic

  (** The variable [n : nat]. *)
  let n = make_variable ("n", nat_type)

  (** The variable [m : nat]. *)
  let m = make_variable ("m", nat_type)

  (** Successor is injective: apply a locally chosen predecessor, then
      eliminate that witness from the resulting closed theorem. *)
  let suc_inj =
    let x = make_variable ("x", nat_type) in
    let recursion = existence (beta_rule
        (Schemas.nat_recursion zero_term (make_abstractions ([n; x], n)))) in
    let predecessor, equations = destruct_exists (conclusion recursion) in
    let pre_suc = right_conjunct (assumption equations) in
    let h = make_equation (make_successor m, make_successor n) in
    let same = transitivity (sym (specialise m pre_suc))
        (transitivity (apply_to_term predecessor (assumption h)) (specialise n pre_suc)) in
    choose predecessor recursion (generalise_list [m; n] (discharge h same))

  (** Zero differs from every successor: a locally chosen recursive predicate
      reflects zero to truth and every successor to falsity. *)
  let suc_not_zero =
    let x = make_variable ("x", prop_type) in
    let recursion = existence (beta_rule
        (Schemas.nat_recursion truth_term (make_abstractions ([n; x], falsity_term)))) in
    let is_zero, equations = destruct_exists (conclusion recursion) in
    let definition = assumption equations in
    let h = make_equation (make_successor n, zero_term) in
    let at_suc = specialise n (right_conjunct definition) and at_zero = left_conjunct definition in
    let contradiction = transitivity (sym at_suc) (transitivity (apply_to_term is_zero (assumption h)) at_zero) in
    choose is_zero recursion (generalise n (not_intro (discharge h (equality_modus_ponens (sym contradiction) truth))))

  (** [⊢ ∀m n. (Suc m = Suc n) = (m = n)], a rewrite. *)
  let suc_inj_eq =
    let h = make_equation (make_successor m, make_successor n) and e = make_equation (m, n) in
    generalise_list [ m; n ]
      (implication_antisymmetry_rule
         (discharge h (modus_ponens (specialise_list [ m; n ] suc_inj) (assumption h)))
         (discharge e (apply_to_term (make_constant (Environment.signature environment) ("Suc", [])) (assumption e))))

  (** [⊢ ∀n. (Suc n = Zero) = ⊥], a rewrite. *)
  let suc_not_zero_eq = generalise n (to_equals_falsity (specialise n suc_not_zero))

  (** [⊢ ∀n. (Zero = Suc n) = ⊥], a rewrite. *)
  let zero_not_suc_eq =
    let h = make_equation (zero_term, make_successor n) in
    generalise n (to_equals_falsity (not_intro (discharge h (modus_ponens (not_elim (specialise n suc_not_zero)) (sym (assumption h))))))

  (** The numeral [Suc (... (Suc Zero))] with the given number of successors. *)
  let mk_numeral k =
    let rec successors remaining value =
      if remaining <= 0 then value else successors (remaining - 1) (make_successor value) in
    successors k zero_term

  (** The rewrites that decide equality between numerals. *)
  let peano_rewrites = [ suc_inj_eq; suc_not_zero_eq; zero_not_suc_eq ]

  (** [⊢ ¬(j = k)] for the numerals of distinct [j] and [k], at [I]. *)
  let numeral_ne j k =
    if j = k then Refusal.refuse (Printf.sprintf "numeral distinctness: %d and %d are the same numeral" j k)
    else from_equals_falsity (Rewrite.rewrite_conversion peano_rewrites (make_equation (mk_numeral j, mk_numeral k)))

  (** Register the theory's computational rules with the theory's simplifier. *)
  let () = Environment.add_simps environment peano_rewrites

  (** Induction on the outermost universally quantified natural number. *)
  let induction_tactic = Tactics.induction_tac Schemas.nat_induction_ax

  (** [⊢ ∀n. n = Zero ∨ (∃m. n = Suc m)]: every number is zero or a successor.
      The kernel's [nat] is not a declared datatype, so nothing else supplies a
      cases theorem for it. *)
  let cases =
    let open Tactics in
    prove ~bound:World.intuitionistic
      (make_forall (n, make_disjunction (make_equation (n, zero_term), make_exists (m, make_equation (n, make_successor m)))))
      (induction_tactic >> Iprover.iprover [])

  (** Its split rule, so that a function waiting on a number can be got past. *)
  let () = Environment.add_rules environment Split [ Simp.mk_split cases ]

  (** The non-recursive eliminator [nat.case : α → (nat → α) → nat → α],
      specified from primitive recursion as a declared type's is, with its
      equations [⊢ ∀f1 f2. nat.case f1 f2 Zero = f1] and
      [⊢ ∀f1 f2 n. nat.case f1 f2 (Suc n) = f2 n]. *)
  let eliminator =
    Eliminator.specify environment ~datatype:(Ident.of_string "nat") ~constructors:[ "Zero", []; "Suc", [ Datatype_registry.Rec ] ]
      ~ty:nat_type ~recursion:Schemas.nat_recursion_ax ~result_ty:alpha_type

  let case_simps = eliminator.Eliminator.eliminator.equations

  (** The numbers are primitive rather than declared, but they are presented
      by two constructors, a unique recursion principle and an eliminator
      exactly as a declared type is, so they are entered in the registry that
      equation compilation and pattern parsing read. The simplifier and the
      splitter already hold the constructor rules; the eliminator gets its
      case-analysis notation, rules and code as a declared type's does. *)
  let () =
    let entry =
      Datatype_registry.make ~eliminator:eliminator.Eliminator.eliminator ~ty:nat_type
        ~constructors:
          [
            Datatype_registry.constructor ~name:(Ident.of_string "Zero") ~constant:zero_term ~arguments:[];
            Datatype_registry.constructor ~name:(Ident.of_string "Suc")
              ~constant:(make_constant (Environment.signature environment) ("Suc", []))
              ~arguments:[ Datatype_registry.Rec ];
          ]
        ~shape:(Datatype_registry.general_shape [ zero_not_suc_eq; suc_not_zero_eq ]) ~injective:[ suc_inj_eq ]
        ~induct:Schemas.nat_induction_ax ~cases ~recursion:Schemas.nat_recursion_ax ~result_ty:alpha_type () in
    Environment.register_datatype environment (Ident.of_string "nat") entry;
    Eliminator.register environment ~datatype:(Ident.of_string "nat") entry eliminator

end
