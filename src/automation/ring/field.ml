[@@@warning "+4"]

(** Field equations by clearing denominators.  See the interface for what is
    proved; the comments here say how each step is justified. *)

open Kernel
open Syntax
open Conversion
open Logic

type environment = Algebra_laws.environment

let fail fmt = Printf.ksprintf (fun message -> Refusal.refuse ("field: " ^ message)) fmt

(* The two sides, once their denominators are cleared, are not one
   polynomial. A refusal of the goal where it is not met under a
   cancellation of denominators, which can still make them one. *)
exception Sides_differ of string

let operations = Algebra_laws.operations

(** {1 The carrier's operations and laws} *)

type carrier = {
  env : environment;
  goal : Tactics.goal;
  ty : simple_type;
  scope : (string * simple_type) list;
  invert : term;
  multiply : term;
  one : term;
  zero : term;
  registered : (string list * thm) list Lazy.t;
  distributing : conversion Lazy.t;  (** The rewrites of {!distributing}. *)
}

let operation (env : environment) scope name arity ty =
  Algebra_laws.operation env.signature ~resolve:env.resolve ~scope name arity ty

let carrier (env : environment) (goal : Tactics.goal) ty =
  let scope = Tactics.goal_scope goal in
  let required name arity =
    match operation env scope (operations ^ name) arity ty with
    | Some f -> f
    | None -> fail "%s has no field structure here: %s does not resolve at it%s" (env.show_type ty) (operations ^ name)
                (Algebra_laws.missing_operation env ~scope (operations ^ name) arity ty) in
  { env; goal; ty; scope;
    invert = required "invert" 1; multiply = required "multiply" 1; one = required "one_value" 1;
    zero = required "zero_value" 1;
    registered = lazy (Algebra_laws.registered ~resolve:env.resolve ~is_class:env.is_class
                         ~dictionaries:env.dictionaries ~scope ty env.laws);
    distributing = lazy (fail "the distributing laws are not yet established") }

let inverse c t = make_application (c.invert, t)
let times c a b = make_applications (c.multiply, [ a; b ])
let nonzero c t = make_negation (make_equation (t, c.zero))

(** A law at the carrier, stated over the variables given and proved from
    the laws the library registers [[algebra]] (with [fixed] beside them),
    within the goal's bound, generalised over its variables; [None] when it
    cannot be established here. *)
let law ?(fixed = []) c vars statement =
  let simp = Simp.with_control c.env.simplifier c.env.control in
  Algebra_laws.establish c.env simp ~bound:c.goal.bound
    (fun () -> fixed, Algebra_laws.relevant (Lazy.force c.registered) [ statement ]) statement
  |> Option.map (generalise_list vars)

(** The law, or a refusal naming it and who registers it. *)
let required_law ?fixed c vars statement =
  match law ?fixed c vars statement with
  | Some th -> th
  | None ->
      fail "cannot establish %s at %s%s" (c.env.show statement) (c.env.show_type c.ty)
        (Algebra_laws.missing_law c.env ~bound:c.goal.bound ~mentions:[ statement ] statement
           ~prove:(fun env -> Option.is_some (law ?fixed { c with env; registered = lazy
                     (Algebra_laws.registered ~resolve:env.resolve ~is_class:env.is_class
                        ~dictionaries:env.dictionaries ~scope:c.scope c.ty env.laws) } vars statement)))

(** The rewrites that bring every inverse down to an inverse of a factor
    that is neither a product, a power with a numeral exponent, an inverse,
    one nor a negation, and write a quotient as a product with an inverse:
    [x / y = x ⋅ y⁻¹], [(x ⋅ y)⁻¹ = x⁻¹ ⋅ y⁻¹], [(x⁻¹)⁻¹ = x], [1⁻¹ = 1], and,
    where the carrier has them, [(-x)⁻¹ = -(x⁻¹)] and [(x ^ n)⁻¹ = (x⁻¹) ^ n].
    The first three are required. *)
let distributing c =
  let x = make_variable ("field_x", c.ty) and y = make_variable ("field_y", c.ty) in
  let n = make_variable ("field_n", nat_type) in
  let op name arity = operation c.env c.scope (operations ^ name) arity c.ty in
  let quotient = match op "fraction" 2 with
    | None -> []
    | Some fraction ->
        let fixed = List.filter_map (Algebra_laws.specialise ~resolve:c.env.resolve ~is_class:c.env.is_class
                                       ~dictionaries:c.env.dictionaries ~scope:c.scope c.ty)
            (c.env.facts (operations ^ "fraction.def")) in
        [ required_law ~fixed c [ x; y ]
            (make_equation (make_applications (fraction, [ x; y ]), times c x (inverse c y))) ] in
  let negation = match op "negate" 1 with
    | None -> []
    | Some negate ->
        Option.to_list (law c [ x ] (make_equation (inverse c (make_application (negate, x)),
                                                    make_application (negate, inverse c x)))) in
  let power = match op "pow" 2 with
    | None -> []
    | Some pow ->
        Option.to_list (law c [ x; n ] (make_equation (inverse c (make_applications (pow, [ x; n ])),
                                                       make_applications (pow, [ inverse c x; n ])))) in
  quotient
  @ [ required_law c [ x; y ] (make_equation (inverse c (times c x y), times c (inverse c x) (inverse c y)));
      required_law c [ x ] (make_equation (inverse c (inverse c x), x));
      required_law c [] (make_equation (inverse c c.one, c.one)) ]
  @ negation @ power

(** [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1], the law that clears a denominator. *)
let cancellation c =
  let x = make_variable ("field_x", c.ty) in
  required_law c [ x ] (make_implication (nonzero c x, make_equation (times c x (inverse c x), c.one)))

(** {1 Denominators}

    Each argument of an inverse is normalised as a polynomial, so that one
    denominator written two ways is one atom, and the rewrites above are
    applied again to what that exposes, such as a product. *)

(* [⊢ t = t'] with each inverse's argument, beneath applications, written as
   its polynomial. *)
let rec normalise_denominators c n t =
  match as_application t with
  | Some (f, a) when alpha_equal f c.invert ->
      let inner = normalise_denominators c n a in
      let normal, _ = Ring.normalise n (right_side (conclusion inner)) in
      apply_to_term c.invert (transitivity inner normal)
  | Some (f, a) ->
      application_congruence (normalise_denominators c n f) (normalise_denominators c n a)
  | None -> reflexive t

(* [⊢ t = t'] with quotients written as products, inverses brought down to
   their factors, and each denominator written as its polynomial. *)
let prepared c n t =
  let push = Lazy.force c.distributing in
  let first = push t in
  let normal = normalise_denominators c n (right_side (conclusion first)) in
  transitivity (transitivity first normal) (push (right_side (conclusion normal)))

(** {1 Clearing denominators}

    Write [u] for the inverse atoms [f⁻¹] of a side, and give each the
    largest power [m] in which it occurs on either side.  A side [x], a sum
    of monomials [c M ∏ u^e], is then [U ⋅ P] with [U = ∏ u^m] and [P = ∑ c M
    ∏ f^(m − e)], free of these inverses: both are the polynomial [∑ c M ∏
    u^e ∏ (f ⋅ u)^(m − e)], the first once each [f ⋅ u] is one, which is
    [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1] at [f], under the hypothesis [f ≠ 0].  The two sides
    are equal when their [P] are, which [ring] decides. *)

(* A term with some factors [f ⋅ u] marked, built as the term with each mark
   one and the term with each mark that product, with their equality under
   the marks' hypotheses. *)
type marked = Plain of term | Mark of int | Product of marked * marked | Sum of marked * marked

let rec unmarked c ones = function
  | Plain t -> (t, t, reflexive t)
  | Mark j -> let product, equation = ones.(j) in (c.one, product, sym equation)
  | Product (a, b) ->
      let one_a, mark_a, th_a = unmarked c ones a and one_b, mark_b, th_b = unmarked c ones b in
      (times c one_a one_b, times c mark_a mark_b, application_congruence (apply_to_term c.multiply th_a) th_b)
  | Sum (a, b) ->
      let plus = match operation c.env c.scope (operations ^ "add") 1 c.ty with
        | Some add -> add | None -> fail "%s has no addition here" (c.env.show_type c.ty) in
      let one_a, mark_a, th_a = unmarked c ones a and one_b, mark_b, th_b = unmarked c ones b in
      (make_applications (plus, [ one_a; one_b ]), make_applications (plus, [ mark_a; mark_b ]),
       application_congruence (apply_to_term plus th_a) th_b)

let product c = function
  | [] -> c.one
  | first :: rest -> List.fold_left (times c) first rest

let repeat k x = List.init k (fun _ -> x)

(* [⊢ a = b] when the two normalise to one polynomial. *)
let identity n a b =
  let th_a, p = Ring.normalise n a and th_b, q = Ring.normalise n b in
  if p = q then Some (transitivity th_a (sym th_b)) else None

(* [⊢ a = b] when the two normalise to one polynomial once the goal's
   equational assumptions are used as rewrites, as [ring] uses them. *)
let identity_by_assumptions c n a b = Ring.identity_by_assumptions c.env c.goal n a b

let ring_identity c n a b = match identity n a b with
  | Some th -> th
  | None -> Replay_fault.fault ~source:"field" "internal inference failed: %s and %s are not one polynomial" (c.env.show a) (c.env.show b)

let multiplicity i (m : int list) = List.length (List.filter (( = ) i) m)

(** [⊢ x = U ⋅ P] under the hypotheses [f ≠ 0], with [P] free of the
    denominators' inverses, for [x] of the polynomial [p]. *)
let cleared c n ones denominators (x, (p : Ring.polynomial)) =
  let inverses = List.map fst denominators in
  let summand (t : Ring.mterm) =
    let whole = Plain (Ring.render n (Ring.polynomial [ t ])) in
    let marks = List.concat (List.mapi (fun j (i, m) -> repeat (m - multiplicity i t.m) (Mark j)) denominators) in
    List.fold_left (fun term mark -> Product (term, mark)) whole marks in
  let marked = match List.map summand (p :> Ring.mterm list) with
    | [] -> Plain (Ring.render n Ring.zero)
    | first :: rest -> List.fold_left (fun sum t -> Sum (sum, t)) first rest in
  let with_ones, with_products, equation = unmarked c ones marked in
  let numerator = List.map (fun (t : Ring.mterm) ->
      let rest = { t with m = List.filter (fun i -> not (List.mem i inverses)) t.m } in
      product c (Ring.render n (Ring.polynomial [ rest ]) :: List.concat_map (fun (i, m) ->
          repeat (m - multiplicity i t.m) (Ring.atom_term n i |> destruct_application |> snd)) denominators)) (p :> Ring.mterm list) in
  let numerator = match numerator with
    | [] -> Ring.render n Ring.zero
    | first :: rest -> List.fold_left (Ring.plus n) first rest in
  let scale = product c (List.concat_map (fun (i, m) -> repeat m (Ring.atom_term n i)) denominators) in
  let to_ones = ring_identity c n x with_ones in
  let to_cleared = ring_identity c n with_products (times c scale numerator) in
  (transitivity (transitivity to_ones equation) to_cleared, scale, numerator)

(** {1 Side conditions}

    A denominator [f] is nonzero by a fact [g ≠ 0] of the goal with [g],
    written as the denominators are, equal to [h ⋅ f] for [h] one, minus one,
    or the rest of a monomial [g] whose atom [f] is, as [ring] proves; or,
    for a numeral, by a law registered [[algebra]], such as that no numeral
    is zero in an ordered domain. *)

let nonzero_side c t = match as_negation t with
  | Some body ->
      (match as_equation body with
       | Some (a, b) when alpha_equal b c.zero && type_equal (type_of a) c.ty -> Some a
       | Some (a, b) when alpha_equal a c.zero && type_equal (type_of b) c.ty -> Some b
       | Some _ -> None
       | None -> None)
  | None -> None

(* [⊢ f ≠ 0] from [⊢ g ≠ 0] and [⊢ g = h ⋅ f]. *)
let from_multiple c fact g equation h f =
  let zero_f = make_equation (f, c.zero) in
  let assumed = Kernel.assume ~context:(Context.of_terms c.goal.ctx) zero_f in
  let n = Ring.normaliser c.env c.goal c.ty in
  let scaled = application_congruence (apply_to_term c.multiply (reflexive h)) assumed in
  let g_zero = transitivity (transitivity equation scaled) (ring_identity c n (times c h c.zero) c.zero) in
  let fact = match destruct_equation (destruct_negation (conclusion fact)) with
    | a, _ when alpha_equal a g -> fact
    | _ -> not_intro (discharge (make_equation (g, c.zero))
                        (modus_ponens (not_elim fact) (sym (Kernel.assume ~context:(Context.of_terms c.goal.ctx)
                                                               (make_equation (g, c.zero)))))) in
  not_intro (discharge zero_f (modus_ponens (not_elim fact) g_zero))

let cited c n f =
  let _, pf = Ring.normalise n f in
  List.find_map (fun (_, fact) ->
      match nonzero_side c (conclusion fact) with
      | None -> None
      | Some g ->
          (* A fact that cannot be written so, or whose proof fails, is no
             evidence, and the others still are. *)
          try
            let written = prepared c n g in
            let _, pg = Ring.normalise n (right_side (conclusion written)) in
            let negative = Ring.polynomial (List.map (fun (t : Ring.mterm) -> { t with c = Big_integer.neg t.c }) (pf :> Ring.mterm list)) in
            let cofactor = match (pf :> Ring.mterm list), (pg :> Ring.mterm list) with
              | _ when pg = pf -> Some c.one
              | _ when pg = negative -> Some (Ring.render n (Ring.polynomial [ { c = Big_integer.neg Big_integer.one; m = [] } ]))
              | [ { c = one; m = [ atom ] } ], [ ({ m; _ } as monomial) ] when Big_integer.is_one one && List.mem atom m ->
                  let rec remove = function [] -> [] | i :: rest -> if i = atom then rest else i :: remove rest in
                  Some (Ring.render n (Ring.polynomial [ { monomial with m = remove m } ]))
              | _ -> None in
            Option.bind cofactor (fun h ->
                Option.map (fun equation -> from_multiple c fact g (transitivity written equation) h f)
                  (identity n (right_side (conclusion written)) (times c h f)))
          with Refusal.Refused _ -> None) c.goal.asl

let closed_nonzero c f =
  (* Closed but for the dictionaries of the carrier's classes. *)
  if List.exists (fun v -> not (c.env.is_class (type_of v))) (free_variables f) then None
  else law c [] (nonzero c f)

(** {1 The method} *)

(* The atoms of a polynomial that are inverses of a denominator, with the
   largest multiplicity each has in a monomial. *)
let denominators c n (polynomials : Ring.polynomial list) =
  let atoms = List.sort_uniq Int.compare (List.concat_map (fun (p : Ring.polynomial) -> List.concat_map (fun (t : Ring.mterm) -> t.m) (p :> Ring.mterm list)) polynomials) in
  List.filter_map (fun i ->
      match as_application (Ring.atom_term n i) with
      | Some (f, _) when alpha_equal f c.invert ->
          let m = List.fold_left (fun m (p : Ring.polynomial) -> List.fold_left (fun m (t : Ring.mterm) -> max m (multiplicity i t.m)) m (p :> Ring.mterm list)) 0 polynomials in
          Some (i, m)
      | Some _ -> None
      | None -> None) atoms

let maximum_depth = 4

(** [⊢ l = r] under hypotheses [f ≠ 0] for its denominators [f]. *)
let rec equate c ~depth l r =
  let n = Ring.normaliser c.env c.goal c.ty in
  let th_l = prepared c n l and th_r = prepared c n r in
  let l' = right_side (conclusion th_l) and r' = right_side (conclusion th_r) in
  let _, pl = Ring.normalise n l' and _, pr = Ring.normalise n r' in
  let denominators = denominators c n [ pl; pr ] in
  let core =
    if pl = pr || denominators = [] then
      match identity_by_assumptions c n l' r' with
      | Some th -> th
      | None ->
          let difference = Ring.difference_of pl pr in
          raise (Sides_differ (Printf.sprintf "the two sides differ by %s" (c.env.show (Ring.render n difference))))
    else
      let law = cancellation c in
      let context = Context.of_terms c.goal.ctx in
      let ones = Array.of_list (List.map (fun (i, _) ->
          let u = Ring.atom_term n i in
          let f = snd (destruct_application u) in
          times c f u, modus_ponens (specialise f law) (Kernel.assume ~context (nonzero c f))) denominators) in
      let th_x, scale, p_l = cleared c n ones denominators (l', pl) in
      let th_y, _, p_r = cleared c n ones denominators (r', pr) in
      let differ () =
        let _, ql = Ring.normalise n p_l and _, qr = Ring.normalise n p_r in
        fail "clearing the denominators %s leaves sides that differ by %s"
          (String.concat ", " (List.map (fun (i, _) -> c.env.show (snd (destruct_application (Ring.atom_term n i))))
                                 denominators))
          (c.env.show (Ring.render n (Ring.difference_of ql qr))) in
      (* Numerators with inverses of their own, from a denominator that has
         one, are equated as the sides were. *)
      let numerators = match identity_by_assumptions c n p_l p_r with
        | Some th -> th
        | None when depth < maximum_depth ->
            (try equate c ~depth:(depth + 1) p_l p_r with Sides_differ _ -> differ ())
        | None -> differ () in
      transitivity th_x (transitivity (application_congruence (apply_to_term c.multiply (reflexive scale)) numerators) (sym th_y)) in
  transitivity th_l (transitivity core (sym th_r))

let prove (env : environment) (goal : Tactics.goal) =
  Mechanism_usage.(note_engine Field_normaliser);
  let ty = match as_equation goal.w with
    | Some (l, _) when not (type_equal (type_of l) prop_type) -> type_of l
    | _ -> fail "the goal is not an equation between field elements" in
  let c = carrier env goal ty in
  (match Ring.normaliser env goal ty with
   | _ -> ()
   | exception Refusal.Refused {reason = message; _} -> fail "%s%s" message (Ring.lacking env goal ty));
  let c = { c with distributing = Lazy.from_val (Rewrite.pure_rewrite_conversion ~control:env.control (distributing c)) } in
  let canonical = Rewrite.ground_dictionaries_conversion env.dictionaries in
  let w_th = canonical goal.w in
  let l, r = destruct_equation (right_side (conclusion w_th)) in
  let th = try equate c ~depth:0 l r with Sides_differ message -> fail "%s" message in
  let th = equality_modus_ponens (sym w_th) th in
  (* Each denominator's hypothesis is discharged by a fact or a law, or is
     left to a subgoal of its own, shown as the goal's terms are. *)
  let n = Ring.normaliser env goal ty in
  let conditions = List.filter_map (fun hypothesis ->
      Option.map (fun f -> hypothesis, f) (nonzero_side c hypothesis)) (hypotheses th) in
  let proved, open_conditions = List.fold_left (fun (th, open_conditions) (hypothesis, f) ->
      match cited c n f with
      | Some proof -> modus_ponens (discharge hypothesis th) proof, open_conditions
      | None -> match closed_nonzero c f with
        | Some proof -> modus_ponens (discharge hypothesis th) proof, open_conditions
        | None -> th, open_conditions @ [ hypothesis ]) (th, []) conditions in
  let subgoals = List.map (fun condition -> { goal with w = condition }) open_conditions in
  let justify proofs =
    let th = List.fold_left2 (fun th condition proof -> modus_ponens (discharge condition th) proof) proved open_conditions proofs in
    match Tactics.accept_as "field" th goal with
    | [], justification -> justification []
    | _ :: _, _ -> Replay_fault.fault ~source:"field" "internal inference failed: the theorem does not close the goal" in
  (subgoals, justify)

let field_tactic env goal =
  Proof_trace.span Proof_trace.Engine "field" ~detail:(fun () -> Trace_printing.summary goal.Tactics.w) @@ fun () ->
  Replay_fault.confine ~procedure:"field" @@ fun () ->
  prove env goal
