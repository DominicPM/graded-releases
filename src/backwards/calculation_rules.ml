(** Transitivity and symmetry rules for calculations, described by which
    antecedents they compose. A description only selects a rule: every use
    instantiates the checked theorem and discharges its premises by proof. *)
type transitivity = { theorem : Kernel.thm; first : int; second : int; count : int }
type t = { transitivity : transitivity list; symmetry : Kernel.thm list }

let empty = {transitivity = []; symmetry = []}

(* A relation's endpoints are its last two arguments: a class method such
   as [≤] takes its dictionary first, so [x ≤ y] is [le d x y]. *)
let endpoints term = match List.rev (snd (Syntax.strip_applications term)) with
  | right :: left :: _ -> Some (left, right)
  | _ -> None

let describe theorem =
  let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
  let rec scan premises body candidates =
    if List.length premises > 64 then Refusal.refuse "trans: a calculation rule may have at most 64 antecedents";
    let candidates = match endpoints body with
      | None -> candidates
      | Some (start, finish) ->
          List.fold_left (fun candidates (first, p) ->
              List.fold_left (fun candidates (second, q) ->
                  match endpoints p, endpoints q with
                  | Some (x, y), Some (y', z) when first <> second
                      && Kernel.alpha_equal x start && Kernel.alpha_equal y y' && Kernel.alpha_equal z finish ->
                      {theorem; first; second; count = List.length premises} :: candidates
                  | _ -> candidates) candidates (List.mapi (fun i p -> i, p) premises))
            candidates (List.mapi (fun i p -> i, p) premises) in
    match (Syntax.as_implication body) with
    | Some (premise, body) -> scan (premises @ [premise]) body candidates
    | None -> candidates in
  match scan [] body [] with
  | [rule] -> rule
  | [] -> Refusal.refuse "trans: expected premises relating x to y and y to z, with a conclusion relating x to z"
  | _ -> Refusal.refuse "trans: more than one pair of premises can compose; state a more specific rule"

(* Rules are sets: a theorem registered twice, by any route, is one rule. *)
let compare_transitivity a b =
  match Syntax.compare_thm a.theorem b.theorem with
  | 0 -> Stdlib.compare (a.first, a.second, a.count) (b.first, b.second, b.count)
  | order -> order

let add_trans rules theorems =
  let added = List.map describe theorems in
  {rules with transitivity = List.sort_uniq compare_transitivity (added @ rules.transitivity)}

let add_sym rules theorems =
  List.iter (fun theorem ->
      let _, body = Syntax.strip_forall (Kernel.conclusion theorem) in
      let premise, conclusion = Syntax.destruct_implication body in
      match endpoints premise, endpoints conclusion with
      | Some (x, y), Some (y', x') when Kernel.alpha_equal x x' && Kernel.alpha_equal y y' -> ()
      | _ -> Refusal.refuse "sym: expected a rule that reverses the endpoints of a binary relation") theorems;
  {rules with symmetry = List.sort_uniq Syntax.compare_thm (theorems @ rules.symmetry)}

let merge sets = {
  transitivity = Context_merge.union ~compare:compare_transitivity (List.map (fun set -> set.transitivity) sets);
  symmetry = Context_merge.union ~compare:Syntax.compare_thm (List.map (fun set -> set.symmetry) sets);
}

let difference left right = if left == right then {transitivity = []; symmetry = []} else {
  transitivity = Context_merge.difference ~compare:compare_transitivity left.transitivity right.transitivity;
  symmetry = Context_merge.difference ~compare:Syntax.compare_thm left.symmetry right.symmetry;
}

let same left right =
  List.equal (fun a b -> compare_transitivity a b = 0) left.transitivity right.transitivity
  && List.equal (fun a b -> Syntax.compare_thm a b = 0) left.symmetry right.symmetry

let apply ~control ~facts rule left right =
  Search_control.step control;
  let _, theorem = Logic.specialise_all_variables (Kernel.free_variables_of_list [Kernel.conclusion left; Kernel.conclusion right]) rule.theorem in
  let rec premises count acc body =
    if count = 0 then List.rev acc else
    let p, body = Syntax.destruct_implication body in premises (count - 1) (p :: acc) body in
  let premises = premises rule.count [] (Kernel.conclusion theorem) |> Array.of_list in
  let pattern = Syntax.make_conjunction (premises.(rule.first), premises.(rule.second)) in
  let target = Syntax.make_conjunction (Kernel.conclusion left, Kernel.conclusion right) in
  let protected = Kernel.context rule.theorem @ Kernel.free_variables_of_list (Kernel.hypotheses rule.theorem) in
  let substitution = Dictionary_matching.higher_match ~fixed:(Rewrite.hypothesis_types rule.theorem) protected pattern target in
  let theorem = Conversion.instantiate_substitution substitution theorem |> Conversion.beta_rule in
  let rec discharge index theorem =
    if index = rule.count then theorem else (
      Search_control.step control;
      let premise, _ = Syntax.destruct_implication (Kernel.conclusion theorem) in
      (* Matching is up to eta, so a premise may name a function outright
         where the fact writes it as an abstraction. *)
      let proof = if index = rule.first then Matching.eta_bridge premise left
        else if index = rule.second then Matching.eta_bridge premise right else
        match List.find_opt (fun fact -> Kernel.alpha_equal (Kernel.conclusion fact) premise) facts with
        | Some proof -> proof
        | None when Kernel.alpha_equal premise Syntax.truth_term -> Logic.truth
        | None -> Refusal.refuse "the calculation rule has an unproved side condition" in
      discharge (index + 1) (Logic.modus_ponens theorem proof)) in
  discharge 0 theorem

(* Routes that reach one statement may differ in grade, as a registered rule
   and transitivity can: the one at the weakest grade is taken, so a
   calculation never depends on more than one of its routes needs. *)
let choose results =
  let statement a b =
    Kernel.alpha_equal (Kernel.conclusion a) (Kernel.conclusion b)
    && List.equal Kernel.alpha_equal (Kernel.hypotheses a) (Kernel.hypotheses b)
    && List.equal Kernel.alpha_equal (Kernel.context a) (Kernel.context b) in
  match List.sort_uniq Syntax.compare_thm results with
  | [] -> Refusal.refuse "no calculation rule composes these facts with the available side conditions"
  | first :: rest ->
      if not (List.for_all (statement first) rest) then
        Refusal.refuse "several calculation rules give different results; select a rule explicitly";
      let results = first :: rest in
      let weakest result = List.for_all (fun other -> World.leq (Kernel.grade result) (Kernel.grade other)) results in
      match List.find_opt weakest results with
      | Some result -> result
      | None -> Refusal.refuse "several calculation rules give the result at incomparable grades; select a rule explicitly"

(* An equation on either side of a relation replaces the endpoint it
   meets, whatever the relation: [x = y] then [y ≤ z] gives [x ≤ z], and
   [x ≤ y] then [y = z] gives [x ≤ z]. Two equations compose by [transitivity]. *)
let substitute left right =
  let equation th = Syntax.is_equation (Kernel.conclusion th) in
  let split th = match List.rev (snd (Syntax.strip_applications (Kernel.conclusion th))) with
    | last :: middle :: _ ->
        let prefix t = match t with
          | Kernel.Application (f, _, _) -> f
          | _ -> Refusal.refuse "calculation: expected a relation" in
        prefix (prefix (Kernel.conclusion th)), middle, last
    | _ -> Refusal.refuse "calculation: expected a relation" in
  match equation left, equation right with
  | true, false ->
      let relation, start, finish = split right in
      let _, y = Syntax.destruct_equation (Kernel.conclusion left) in
      if not (Kernel.alpha_equal y start) then Refusal.refuse "calculation: the equation does not meet the relation";
      Kernel.equality_modus_ponens (Conversion.apply_to_theorem (Conversion.apply_to_term relation (Conversion.sym left)) finish) right
  | false, true ->
      let relation, start, finish = split left in
      let y, _ = Syntax.destruct_equation (Kernel.conclusion right) in
      if not (Kernel.alpha_equal finish y) then Refusal.refuse "calculation: the equation does not meet the relation";
      Kernel.equality_modus_ponens (Conversion.apply_to_term (Kernel.make_application (relation, start)) right) left
  | _ -> Refusal.refuse "calculation: substitution needs exactly one equation"

let compose ~control ~bound ~facts ?(dictionaries = Dictionary_matching.no_dictionaries) ?explicit rules left right =
  (* Two facts may reach one class dictionary along different routes of
     superclass coercions; in the canonical route the elaborator writes,
     they meet where they should. *)
  let canonical = Conversion.conversion_rule (Dictionary_matching.canonical_dictionaries_conversion dictionaries) in
  let left = canonical left and right = canonical right in
  let descriptors = match explicit with None -> rules.transitivity | Some ths -> List.map describe ths in
  let results = List.filter_map (fun rule ->
      Search_control.step control;
      if not (World.leq (Kernel.grade rule.theorem) bound) then None else
      try Some (apply ~control ~facts rule left right) with Refusal.Refused _ -> None) descriptors in
  let results = match explicit with
    | Some _ -> results
    | None ->
        let results = try Kernel.transitivity left right :: results with Refusal.Refused _ -> results in
        try substitute left right :: results with Refusal.Refused _ -> results in
  choose results

(* A fact is reversed beneath its universal quantifiers and the conditions
   it rests on: [∀x y. P ⇒ l = r] becomes [∀x y. P ⇒ r = l]. A class-generic
   fact quantifies its dictionary first, which is one more parameter. *)
let rec beneath reverse theorem =
  let statement = Kernel.conclusion theorem in
  if Syntax.is_forall statement then
    let variable, _ = Syntax.destruct_forall statement in
    let avoid = Kernel.free_variables_of_list (statement :: Kernel.hypotheses theorem) @ Kernel.context theorem in
    let fresh = Kernel.variant avoid variable in
    Logic.generalise fresh (beneath reverse (Logic.specialise fresh theorem))
  else if Syntax.is_implication statement then
    let condition, _ = Syntax.destruct_implication statement in
    Logic.discharge condition (beneath reverse (Logic.undischarge theorem))
  else reverse theorem

let reverse_equation theorem =
  beneath (fun theorem ->
      if Syntax.is_equation (Kernel.conclusion theorem) then Conversion.sym theorem
      else Refusal.refuse "the fact is not an equation, so it has no reverse") theorem

(* [⊢ ¬(r = l)] from [⊢ ¬(l = r)]: [r = l] would give [l = r]. *)
let reverse_disequation theorem =
  let left, right = Syntax.destruct_equation (Syntax.destruct_negation (Kernel.conclusion theorem)) in
  let reversed = Syntax.make_equation (right, left) in
  let absurd = Logic.modus_ponens (Logic.not_elim theorem) (Conversion.sym (Conversion.assumption reversed)) in
  Logic.not_intro (Logic.discharge reversed absurd)

let symmetric ~control rules theorem =
  beneath (fun theorem ->
      let statement = Kernel.conclusion theorem in
      if Syntax.is_equation statement then Conversion.sym theorem
      else if Option.fold ~none:false ~some:Syntax.is_equation (Syntax.as_negation statement) then
        reverse_disequation theorem
      else
      match List.filter_map (fun rule ->
          Search_control.step control;
          try Some (Rewrite.match_mp ~control rule theorem) with Refusal.Refused _ -> None) rules.symmetry
            |> List.sort_uniq Syntax.compare_thm with
      | [result] -> result
      | [] -> Refusal.refuse "the fact is neither an equation, a disequation nor a relation with a symmetry rule"
      | _ -> Refusal.refuse "several symmetry rules give different results") theorem
