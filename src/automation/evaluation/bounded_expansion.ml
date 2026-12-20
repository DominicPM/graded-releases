open Kernel
open Syntax

let name = "bounded_quantifiers"

let limit = 65536

let less_name = Algebra_laws.order ^ "less"

(* A quantifier bounded by a closed natural: [∀x. x < n ⇒ body] or
   [∃x. x < n ∧ body], with [less] the comparison at its dictionary. *)
type shape = { universal : bool; variable : term; less : term; bound : term; body : term }

let shape t =
  let guarded universal x guard body =
    match strip_applications guard with
    | (Constant ({ name; _ }, _) as head), [ dictionary; y; n ]
      when name = less_name && alpha_equal y x && type_equal (type_of x) nat_type
           && List.is_empty (free_variables n) ->
        Some { universal; variable = x; less = make_application (head, dictionary); bound = n; body }
    | _ -> None in
  match as_forall t with
  | Some (x, b) -> (match as_implication b with Some (g, body) -> guarded true x g body | None -> None)
  | None ->
      match as_exists t with
      | Some (x, b) -> (match as_conjunction b with Some (g, body) -> guarded false x g body | None -> None)
      | None -> None

(* The two laws of the natural order the converse direction splits by,
   [⊢ ∀m x. x < Suc m ⇒ x < m ∨ x = m] and [⊢ ∀x. ¬x < Zero]. *)
type laws = { split : thm; empty : thm }

let prove_laws env less =
  let x = make_variable ("x", nat_type) and m = make_variable ("m", nat_type) in
  let below a b = make_applications (less, [ a; b ]) in
  let prove w =
    let goal = { Tactics.ctx = [ x; m ]; asl = []; ambient = []; w; bound = World.intuitionistic } in
    match Linear_arithmetic.omega_prove env [] goal with
    | Ok theorem when World.leq (grade theorem) World.intuitionistic -> theorem
    | Ok _ -> failwith "bounded_quantifiers: the order laws of the naturals are not intuitionistic here"
    | Error reason -> failwith reason in
  let split = prove (make_implication (below x (make_successor m),
                                       make_disjunction (below x m, make_equation (x, m)))) in
  let empty = prove (make_negation (below x zero_term)) in
  { split = Logic.generalise_list [ m; x ] split; empty = Logic.generalise x empty }

(* [⊢ p] from [⊢ p = q] and [⊢ q], and its converse. *)
let forward equation theorem = Logic.modus_ponens (fst (Logic.equality_implication_rule equation)) theorem

let backward equation theorem = Logic.modus_ponens (snd (Logic.equality_implication_rule equation)) theorem

let procedure (env : Algebra_laws.environment) =
  let env = Algebra_laws.with_ancestry env in
  let goal = { Tactics.ctx = []; asl = []; ambient = []; w = truth_term; bound = World.intuitionistic } in
  let numerals = lazy (Evaluation.numerals env goal) in
  (* The laws proved for each comparison met, by its dictionary. *)
  let laws = ref [] in
  let one = lazy (Algebra_laws.operation env.signature ~resolve:env.resolve ~scope:[]
                    (Algebra_laws.operations ^ "one_value") 1 nat_type) in
  fun _ t ->
    match shape t, Lazy.force numerals with
    | Some s, Some numerals ->
        (try
           let control = env.control in
           (* [⊢ n = k] for the bound's value [k], a numeral. *)
           let value =
             if Evaluation.numeral_literal numerals s.bound then Conversion.reflexive s.bound
             else match Evaluation.numeral_value numerals s.bound with
               | Some theorem when Evaluation.numeral_literal numerals (right_side (conclusion theorem)) -> theorem
               | Some _ | None -> raise Simp.Not_applicable in
           let bound = right_side (conclusion value) in
           let count = match Evaluation.natural_machine_value numerals bound with
             | Some count when count <= limit -> count
             | Some _ | None -> raise Simp.Not_applicable in
           let one = match Lazy.force one with Some one -> one | None -> raise Simp.Not_applicable in
           let laws = match List.find_opt (fun (less, _) -> alpha_equal less s.less) !laws with
             | Some (_, found) -> found
             | None -> let found = prove_laws env s.less in laws := (s.less, found) :: !laws; found in
           let below a b = make_applications (s.less, [ a; b ]) in
           let predicate = make_abstraction (s.variable, s.body) in
           (* The numerals as a source writes them, [1] as the literal one. *)
           let literal j = if j = 1 then one else Evaluation.natural_machine_term numerals j in
           let instance j = right_side (conclusion (Conversion.beta_conversion (make_application (predicate, literal j)))) in
           let instances = List.init count (fun j -> Search_control.step control; instance j) in
           (* [⊢ j < n] for [j] below the value. *)
           let inside j =
             match Evaluation.numeral_value numerals (below (literal j) s.bound) with
             | Some decided -> Logic.from_equals_truth decided
             | None -> raise Simp.Not_applicable in
           (* [⊢ P x = P j] from [⊢ x = j]. *)
           let at equation =
             let congruent = Conversion.apply_to_term predicate equation in
             let left = Conversion.beta_conversion (left_side (conclusion congruent)) in
             let right = Conversion.beta_conversion (right_side (conclusion congruent)) in
             transitivity (transitivity (Conversion.sym left) congruent) right in
           (* From [h : x < k], with [k] the numeral of [j], a proof of the
              goal: [case i e] proves it from [e : ⊢ x = i] for each [i]
              below [j], and [x < 0] refutes the rest. *)
           let rec descend h k j case goal =
             let predecessor = if j = 0 then zero_term else literal (j - 1) in
             let view = if j = 0 then zero_term else make_successor predecessor in
             match Evaluation.numeral_value numerals (make_equation (k, view)) with
             | None -> raise Simp.Not_applicable
             | Some decided ->
                 let view = Logic.from_equals_truth decided in
                 let h = forward (Conversion.apply_to_term (make_application (s.less, s.variable)) view) h in
                 if j = 0 then
                   Logic.contradiction goal (Logic.modus_ponens (Logic.not_elim (Logic.specialise s.variable laws.empty)) h)
                 else
                   let split = Logic.modus_ponens (Logic.specialise_list [ predecessor; s.variable ] laws.split) h in
                   let lower = below s.variable predecessor in
                   let equal = make_equation (s.variable, predecessor) in
                   Logic.disj_cases split
                     (descend (Conversion.assumption lower) predecessor (j - 1) case goal)
                     (case (j - 1) (Conversion.assumption equal)) in
           let x_below_n = below s.variable s.bound in
           let x_below = forward (Conversion.apply_to_term (make_application (s.less, s.variable)) value)
               (Conversion.assumption x_below_n) in
           let expansion, to_instances, from_instances =
             if s.universal then
               let expansion = make_conjunctions instances in
               let to_instances quantified =
                 Logic.list_conj (List.init count (fun j ->
                     Logic.modus_ponens (Logic.specialise (literal j) quantified) (inside j))) in
               let from_instances conjunction =
                 let parts = Array.of_list (Logic.conj_parts count conjunction) in
                 let case i equation = backward (at equation) parts.(i) in
                 Logic.generalise s.variable
                   (Logic.discharge x_below_n (descend x_below bound count case s.body)) in
               expansion, to_instances, from_instances
             else
               let expansion = if count = 0 then falsity_term else make_disjunctions instances in
               let to_instances quantified =
                 let witnessed = make_conjunction (x_below_n, s.body) in
                 let assumed = Conversion.assumption witnessed in
                 let holds = Logic.right_conjunct assumed in
                 let case i equation = Logic.disj_inject instances i (forward (at equation) holds) in
                 let below_value = forward (Conversion.apply_to_term (make_application (s.less, s.variable)) value)
                     (Logic.left_conjunct assumed) in
                 Logic.choose s.variable quantified (descend below_value bound count case expansion) in
               let from_instances disjunction =
                 if count = 0 then Logic.contradiction t disjunction
                 else Logic.disj_elim instances disjunction (fun j holds ->
                     Logic.exists t (literal j) (Logic.conj (inside j) holds)) 0 in
               expansion, to_instances, from_instances in
           let quantified = Conversion.assumption t and instances = Conversion.assumption expansion in
           Logic.implication_antisymmetry_rule
             (Logic.discharge t (to_instances quantified))
             (Logic.discharge expansion (from_instances instances))
         with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> raise Simp.Not_applicable)
    | (Some _ | None), _ -> raise Simp.Not_applicable
