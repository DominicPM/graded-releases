[@@@warning "+4"]

(** Minimal conservative representation used by datatype construction.
    Its constants are named in the prelude theory [Prelude.Product], which documents
    them and adds their notation; further operations and laws live in the
    source library. This module introduces no user axiom. *)
module type S = Product_representation_intf.S

module Make (E : Environment.S) = struct
  let environment = E.environment

  (** Binary products, derived without any product axiom (Proposition 7.1).
      [α × β] is the comprehension type of the singleton relations
      [E a b = λx y. x = a ∧ y = b] in [α → β → prop]; pairing and the
      projections are introduced by unique specification.  Everything here is
      at grade [I], whether or not a factor is empty.

      Free variables in the law statements below are implicitly universally
      quantified. Explicit inner quantifiers retain their scopes. *)

  open Kernel
  open Syntax
  open Conversion
  open Logic

  (** The variable [a : α]. *)
  let a = make_variable ("a", alpha_type)

  (** The variable [b : β]. *)
  let b = make_variable ("b", beta_type)

  (** The variable [u : α]. *)
  let u = make_variable ("u", alpha_type)

  (** The variable [v : α]. *)
  let v = make_variable ("v", alpha_type)

  (** The variable [w : β]. *)
  let w = make_variable ("w", beta_type)

  (** The variable [w' : β]. *)
  let w' = make_variable ("w'", beta_type)

  (** The bound variable [x : α] of singleton relations. *)
  let x = make_variable ("x", alpha_type)

  (** The bound variable [y : β] of singleton relations. *)
  let y = make_variable ("y", beta_type)

  (** The singleton relation [E a b = λx y. x = a ∧ y = b]. *)
  let singleton a b = make_abstractions ([ x; y ], make_conjunction (make_equation (x, a), make_equation (y, b)))

  (** The comprehension type of singleton relations. *)
  let st =
    let r = make_variable ("r", make_function_type (alpha_type, make_function_type (beta_type, prop_type))) in
    Environment.declare environment (fun signature -> Subtype.define signature
        (Subtype_spec.of_predicate ~name:(Ident.of_string "Prelude.Product.product")
           ~representation:(Ident.of_string "Prelude.Product.rep") (make_abstraction (r, make_exists (u, make_exists (w, make_equation (r, singleton u w)))))))

  (** The type [α × β]. *)
  let prod_ty = st.Subtype.ty

  (** Apply [prod_rep] to a term. *)
  let rep_of t = make_application (st.Subtype.rep, t)

  (** [|- prod_rep l1 = prod_rep l2 ==> l1 = l2]. *)
  let inj l1 l2 = specialise l2 (specialise l1 st.Subtype.injective)

  (** From [|- E a b = E a' b'] derive [|- a = a' /\ b = b']. *)
  let singleton_eq eq a b =
    equality_modus_ponens (beta_rule (apply_to_theorem (apply_to_theorem eq a) b)) (conj (reflexive a) (reflexive b))

  (** From [|- a = a'] and [|- b = b'] derive [|- E a b = E a' b']. *)
  let singleton_congr a_eq b_eq =
    let a0 = left_side (conclusion a_eq) and b0 = left_side (conclusion b_eq) in
    let x_eq = apply_to_term (operator (make_equation (x, a0))) a_eq in
    let y_eq = apply_to_term (operator (make_equation (y, b0))) b_eq in
    let body = application_congruence (apply_to_term (make_constant (Environment.signature environment) ("/\\", [])) x_eq) y_eq in
    abstraction_congruence x (abstraction_congruence y body)

  (** [⊢ ∀a b. Product.rep (Product.pair a b) = E a b]. *)
  let pair_rep =
    let e_ab = singleton a b in
    let inner = exists (make_exists (w, make_equation (e_ab, singleton a w))) b (reflexive e_ab) in
    let member =
      exists (make_exists (u, make_exists (w, make_equation (e_ab, singleton u w)))) a inner
    in
    let unique_s = Subtype.unique_element st e_ab member in
    Environment.declare environment (fun signature -> new_specification signature "Prelude.Product.pair" (Schemas.unique_skolem [ a; b ] (generalise_list [ a; b ] unique_s)))

  (** The constant [Product.pair : α → β → α × β]. *)
  let pair_tm = make_constant (Environment.signature environment) ("Prelude.Product.pair", [])

  (** The variable [p : prod α β]. *)
  let p = make_variable ("p", prod_ty)

  (** [prod_rep p]. *)
  let rep_p = rep_of p

  (** [?w. prod_rep p = E c w]. *)
  let has_w c = make_exists (w, make_equation (rep_p, singleton c w))

  (** [?u. prod_rep p = E u c]. *)
  let has_u c = make_exists (u, make_equation (rep_p, singleton u c))

  (** [|- ?u w. prod_rep p = E u w]. *)
  let decomposed = Subtype.member_rep st p

  (** The first component is unique. *)
  let uniq_u =
    let hyp_tm = make_conjunction (has_w u, has_w v) in
    let h1, h2 = conjunct_pair (assumption hyp_tm) in
    let pat1 = make_equation (rep_p, singleton u w) and pat2 = make_equation (rep_p, singleton v w') in
    let eq_e = transitivity (sym (assumption pat1)) (assumption pat2) in
    let u_eq_v = left_conjunct (singleton_eq eq_e u w) in
    generalise_list [ u; v ] (discharge hyp_tm (choose w h1 (choose w' h2 u_eq_v)))

  (** The second component is unique. *)
  let uniq_w =
    let hyp_tm = make_conjunction (has_u w, has_u w') in
    let h1, h2 = conjunct_pair (assumption hyp_tm) in
    let pat1 = make_equation (rep_p, singleton u w) and pat2 = make_equation (rep_p, singleton v w') in
    let eq_e = transitivity (sym (assumption pat1)) (assumption pat2) in
    let w_eq = right_conjunct (singleton_eq eq_e u w) in
    generalise_list [ w; w' ] (discharge hyp_tm (choose u h1 (choose v h2 w_eq)))

  (** [|- ?w u. prod_rep p = E u w]. *)
  let swapped =
    let pat = make_equation (rep_p, singleton u w) in
    let base = exists (make_exists (w, has_u w)) w (exists (has_u w) u (assumption pat)) in
    choose u decomposed (choose w (assumption (has_w u)) base)

  (** Introduce a projection by unique choice and unique specification. *)
  let projection name existence uniqueness =
    Environment.declare environment (fun signature -> new_specification signature name (Schemas.unique_skolem [ p ] (generalise p (uexists_intro existence uniqueness))))

  (** [⊢ ∀p. ∃w. Product.rep p = E (Product.fst p) w]. *)
  let fst_spec = projection "Prelude.Product.fst" decomposed uniq_u

  (** [⊢ ∀p. ∃u. Product.rep p = E u (Product.snd p)]. *)
  let snd_spec = projection "Prelude.Product.snd" swapped uniq_w

  (** The constant [Product.fst : α × β → α]. *)
  let fst_tm = make_constant (Environment.signature environment) ("Prelude.Product.fst", [])

  (** The constant [Product.snd : α × β → β]. *)
  let snd_tm = make_constant (Environment.signature environment) ("Prelude.Product.snd", [])

  (** [pair a b]. *)
  let pair_ab = make_applications (pair_tm, [ a; b ])

  (** [|- prod_rep (pair a b) = E a b]. *)
  let pr = specialise_list [ a; b ] pair_rep

  (** [⊢ ∀a b. Product.fst (Product.pair a b) = a]. *)
  let fst_pair =
    let fp = make_application (fst_tm, pair_ab) in
    let pat = make_equation (rep_of pair_ab, singleton fp w) in
    let eq_e = transitivity (sym pr) (assumption pat) in
    let a_eq = sym (left_conjunct (singleton_eq eq_e a b)) in
    generalise_list [ a; b ] (choose w (specialise pair_ab fst_spec) a_eq)

  (** [⊢ ∀a b. Product.snd (Product.pair a b) = b]. *)
  let snd_pair =
    let sp = make_application (snd_tm, pair_ab) in
    let pat = make_equation (rep_of pair_ab, singleton u sp) in
    let eq_e = transitivity (sym pr) (assumption pat) in
    let b_eq = sym (right_conjunct (singleton_eq eq_e a b)) in
    generalise_list [ a; b ] (choose u (specialise pair_ab snd_spec) b_eq)

  (** [⊢ ∀p. Product.pair (Product.fst p) (Product.snd p) = p]. *)
  let pair_eta =
    let fp = make_application (fst_tm, p) and sp = make_application (snd_tm, p) in
    let h1 = assumption (make_equation (rep_p, singleton fp w)) in
    let h2 = assumption (make_equation (rep_p, singleton u sp)) in
    let w_eq = right_conjunct (singleton_eq (transitivity (sym h1) h2) fp w) in
    let rep_p_eq = transitivity h1 (singleton_congr (reflexive fp) w_eq) in
    let same = transitivity (specialise_list [ fp; sp ] pair_rep) (sym rep_p_eq) in
    let eq = modus_ponens (inj (make_applications (pair_tm, [ fp; sp ])) p) same in
    generalise p (choose u (specialise p snd_spec) (choose w (specialise p fst_spec) eq))

  (** [⊢ ∀a b a' b'. (Product.pair a b = Product.pair a' b') = (a = a' ∧ b = b')]. *)
  let pair_inj_eq =
    let a' = make_variable ("a'", alpha_type) and b' = make_variable ("b'", beta_type) in
    let pab = make_applications (pair_tm, [ a; b ]) and pab' = make_applications (pair_tm, [ a'; b' ]) in
    let h = assumption (make_equation (pab, pab')) in
    let fst_eq = transitivity (sym (specialise_list [ a; b ] fst_pair)) (transitivity (apply_to_term fst_tm h) (specialise_list [ a'; b' ] fst_pair)) in
    let snd_eq = transitivity (sym (specialise_list [ a; b ] snd_pair)) (transitivity (apply_to_term snd_tm h) (specialise_list [ a'; b' ] snd_pair)) in
    let back =
      let e = assumption (make_conjunction (make_equation (a, a'), make_equation (b, b'))) in
      let ea, eb = conjunct_pair e in
      application_congruence (apply_to_term pair_tm ea) eb
    in
    generalise_list [ a; b; a'; b' ] (implication_antisymmetry_rule (discharge (conclusion h) (conj fst_eq snd_eq)) (discharge (hypotheses back |> Internal_error.head) back))

  (** Register the theory's computational rules with the theory's simplifier. *)
  let () = Environment.add_simps environment [ fst_pair; snd_pair; pair_inj_eq ]

  (** Product elimination and the universal property. *)
  let cases =
    let target = make_exists (a, make_exists (b, make_equation (p, make_applications (pair_tm, [a; b])))) in
    let fp = make_application (fst_tm, p) and sp = make_application (snd_tm, p) in
    let inner = substitute [fp, to_variable a] (snd (destruct_exists target)) in
    generalise p (exists target fp (exists inner sp (sym (specialise p pair_eta))))

  (** [∀P. (∀a b. P (Product.pair a b)) ⇒ ∀p. P p]. *)
  let induction =
    let pred = make_variable ("P", make_function_type (prod_ty, prop_type)) in
    let premise = make_iterated_forall ([a; b], make_application (pred, pair_ab)) in
    let at = specialise_list [make_application (fst_tm, p); make_application (snd_tm, p)] (assumption premise) in
    generalise pred (discharge premise (generalise p (equality_modus_ponens (apply_to_term pred (specialise p pair_eta)) at)))

  (** The product type of the given factors. *)
  let mk_product_type left right = substitute_types [(left, to_type_variable alpha_type); (right, to_type_variable beta_type)] prod_ty

  (** Pair two terms, inferring both factor types. *)
  let mk_pair left right =
    let a = type_of left and b = type_of right in
    let pair = Syntax.at_type pair_tm (make_function_type (a, make_function_type (b, mk_product_type a b))) in
    make_applications (pair, [left; right])

  (** Every product is a pair, read as a split rule, so that the reasoner can
      take one apart where {!fst_pair} or {!snd_pair} is waiting on it. *)
  let () = Environment.add_rules environment Split [ Simp.mk_split cases ]

  (** [⊢ ∀f. ∃!g. ∀a b. g (Product.pair a b) = f a b], at a result type [γ]:
      a function on pairs is determined by its values on pairs, and every
      function of two arguments is one. *)
  let recursion =
    let cty = make_type_variable "γ" in
    let f = make_variable ("f", make_function_type (alpha_type, make_function_type (beta_type, cty))) in
    let g = make_variable ("g", make_function_type (prod_ty, cty)) and h = make_variable ("h", make_function_type (prod_ty, cty)) in
    let property g = make_iterated_forall ([ a; b ], make_equation (make_application (g, pair_ab), make_applications (f, [ a; b ]))) in
    let witness = make_abstraction (p, make_applications (f, [ make_application (fst_tm, p); make_application (snd_tm, p) ])) in
    let computes =
      let reduced = beta_conversion (make_application (witness, pair_ab)) in
      let components = application_congruence (apply_to_term f (specialise_list [ a; b ] fst_pair)) (specialise_list [ a; b ] snd_pair) in
      generalise_list [ a; b ] (transitivity reduced components) in
    let existence = exists (make_exists (g, property g)) witness computes in
    let both = make_conjunction (property g, property h) in
    let on_g, on_h = conjunct_pair (assumption both) in
    let at_pair g hyp =
      let eta = specialise p pair_eta in
      transitivity (sym (apply_to_term g eta)) (specialise_list [ make_application (fst_tm, p); make_application (snd_tm, p) ] hyp) in
    let pointwise = transitivity (at_pair g on_g) (sym (at_pair h on_h)) in
    let equal = transitivity (sym (Schemas.eta g)) (transitivity (abstraction_congruence p pointwise) (Schemas.eta h)) in
    generalise f (uexists_intro existence (generalise_list [ g; h ] (discharge both equal)))

  (** The variable [f : α → β → γ], a function of a pair's components. *)
  let f = make_variable ("f", make_function_type (alpha_type, make_function_type (beta_type, make_type_variable "γ")))

  (** [⊢ ∀f p. Prelude.Product.uncurry f p = f (Prelude.Product.fst p)
      (Prelude.Product.snd p)]: the product's eliminator, specified by
      projections rather than from {!recursion}, so it is total without any
      case analysis on the pair. Tuple patterns in binders expand to it. The
      specification is published as [Prelude.Product.uncurry.def], as every
      bootstrap definition's is. *)
  let uncurry_def =
    let value = make_applications (f, [ make_application (fst_tm, p); make_application (snd_tm, p) ]) in
    let y = make_variable ("y", type_of value) and y' = make_variable ("y'", type_of value) in
    let both = make_conjunction (make_equation (y, value), make_equation (y', value)) in
    let at_y, at_y' = conjunct_pair (assumption both) in
    let unique = uexists_intro (exists (make_exists (y, make_equation (y, value))) value (reflexive value))
        (generalise_list [ y; y' ] (discharge both (transitivity at_y (sym at_y')))) in
    Environment.declare environment (fun signature ->
        new_specification signature "Prelude.Product.uncurry" (Schemas.unique_skolem [ f; p ] (generalise_list [ f; p ] unique)))

  (** The constant [Prelude.Product.uncurry]. *)
  let uncurry_tm = make_constant (Environment.signature environment) ("Prelude.Product.uncurry", [])

  (** [⊢ ∀a b. Prelude.Product.uncurry f (Prelude.Product.pair a b) = f a b],
      for the variable [f]. *)
  let uncurry_pair_opened =
    let unfolded = specialise_list [ f; pair_ab ] uncurry_def in
    let components = application_congruence (apply_to_term f (specialise_list [ a; b ] fst_pair)) (specialise_list [ a; b ] snd_pair) in
    generalise_list [ a; b ] (transitivity unfolded components)

  (** The eliminator, with its one equation {!uncurry_pair}. *)
  let eliminator = Eliminator.make ~combinator:uncurry_tm ~branches:[ f ] ~opened:[ uncurry_pair_opened ]

  (** [⊢ ∀f a b. Prelude.Product.uncurry f (Prelude.Product.pair a b) = f a b]. *)
  let uncurry_pair = Internal_error.head eliminator.Eliminator.eliminator.equations

  (** Products are entered in the datatype registry, as the numbers are: one
      constructor of two fields, its injectivity, the elimination and
      induction above, the recursion principle and the eliminator [uncurry].
      Equation compilation then reads a tuple pattern like any other
      constructor pattern, and case analysis on a pair compiles to
      [uncurry]. *)
  let () =
    let name = Ident.of_string "Prelude.Product.product" in
    let entry =
      Datatype_registry.make ~eliminator:eliminator.Eliminator.eliminator ~ty:prod_ty
        ~constructors:
          [ Datatype_registry.constructor ~name:(Ident.of_string "Prelude.Product.pair") ~constant:pair_tm
              ~arguments:[ Datatype_registry.Field alpha_type; Datatype_registry.Field beta_type ] ]
        ~shape:(Datatype_registry.general_shape []) ~injective:[ pair_inj_eq ] ~induct:induction ~cases ~recursion
        ~result_ty:(make_type_variable "γ") () in
    Environment.register_datatype environment name entry;
    Eliminator.register environment ~datatype:name entry eliminator

end
