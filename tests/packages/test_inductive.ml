(* Inductive and coinductive relations, derived by conservative extension. *)

open Graded
open Kernel
open Syntax
open Parser
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let anonymous statement = {Relation_spec.label = None; statement}

(** The relation a declaration of one defines. *)
let define spec = match (Inductive.define environment spec).relations with
  | [ relation ] -> relation
  | _ -> failwith "expected one relation"

let () =
  run "relation rule labels are distinct within their owner" (fun () ->
      List.iter (fun label ->
          let before = Environment.signature environment in
          let source = "coinductive labels : nat → prop where base: labels Zero | " ^ label
                       ^ ": labels n ⇒ labels (Suc n)" in
          let spec = Parser.parse_relation (Environment.syntax environment) source in
          refused_with "duplicate generated fact" ("inductive: rule name labels." ^ label ^ " is already used")
            (fun () -> Inductive.define environment spec);
          check "a rejected name leaves the signature unchanged"
            (Signature.same_declarations before (Environment.signature environment)))
        ["base"; "cases"]);
  run "lower-level entry points" (fun () ->
      let rules = parse_term (Environment.syntax environment) "(r:nat→prop) Zero ∧ (∀n. r n ⇒ r (Suc (Suc n)))" in
      let before = List.length (Rules.rules (Environment.snapshot environment).reasoner) in
      let full = Inductive.new_inductive_definition environment (Ident.of_string "ev_full") rules in
      let closure = Inductive.new_inductive_closure environment (Ident.of_string "ev_closure") rules in
      (* Printed without layout, which depends on the length of the name. *)
      let show th = Printer.string_of_thm (Printer.options (Environment.syntax environment)) th
                    |> String.to_seq |> Seq.filter (fun c -> c <> ' ' && c <> '\n') |> String.of_seq in
      let renamed th =
        let text = show th and from = "ev_closure" in
        let n = String.length from in
        let buffer = Buffer.create (String.length text) in
        let rec go i =
          if i >= String.length text then ()
          else if i + n <= String.length text && String.sub text i n = from then (Buffer.add_string buffer "ev_full"; go (i + n))
          else (Buffer.add_char buffer text.[i]; go (i + 1)) in
        go 0; Buffer.contents buffer in
      check "a closure has the same rules"
        (List.for_all2 (fun a b -> show a = renamed b) full.Inductive.rules closure.Inductive.closure_rules);
      check_eq "and the same induction" ~show:Fun.id (show full.Inductive.induct) (renamed closure.Inductive.closure_induct);
      check "neither is registered with the reasoner"
        (List.length (Rules.rules (Environment.snapshot environment).reasoner) = before));
  run "monotonicity" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      refused_with "a negative occurrence is rejected"
        "inductive: the premise ¬bad x is not monotone in bad: ¬bad x uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> Inductive.define environment (relation "inductive bad : α→prop where ¬(bad x) ⇒ bad x"));
      refused_with "a rule must conclude the relation"
        "inductive: the rule ∀x. bad2 x ⇒ ⊤ does not conclude an application of the relation"
        (fun () -> Inductive.define environment (relation "inductive bad2 : α→prop where bad2 x ⇒ ⊤"));
      let spec = relation "inductive bad3 : nat→prop where bad3 Zero" in
      let n = make_variable ("n", nat_type) and bad3 = make_variable ("bad3", make_function_type (nat_type, prop_type)) in
      refused_with "an unbound rule variable is named"
        "inductive: the variable n is free in the rules, but it is neither a parameter nor bound by its rule"
        (fun () -> Inductive.define environment { spec with rules = [ anonymous (make_application (bad3, n)) ] });
      refused_with "a relation in an implication's antecedent is negative"
        "inductive: the premise bad4 x ⇒ ⊥ is not monotone in bad4: bad4 x ⇒ ⊥ uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> Inductive.define environment (relation "inductive bad4 : α→prop where (bad4 x ⇒ ⊥) ⇒ bad4 x"));
      refused_with "a relation applied to itself in a premise"
        "inductive: the premise bad5 (bad5 x) applies bad5 as bad5 (bad5 x), but it takes exactly 1 argument, none mentioning bad5"
        (fun () -> Inductive.define environment (relation "inductive bad5 : prop→prop where bad5 (bad5 x) ⇒ bad5 x"));
      refused_with "a relation under a function of the premise"
        "inductive: the premise P bad6 is not monotone in bad6: P bad6 uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> Inductive.define environment (relation "inductive bad6 : α→prop where P bad6 ⇒ bad6 x")));
  run "malformed conclusions and headers" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      refused_with "a conclusion that mentions the relation in its arguments"
        "inductive: the rule ∀x. bad7 x ⇒ bad7 (bad7 x) mentions bad7 in the arguments of its conclusion"
        (fun () -> Inductive.define environment (relation "inductive bad7 : prop→prop where bad7 x ⇒ bad7 (bad7 x)"));
      let spec = relation "inductive bad8 : nat→prop where bad8 Zero" in
      refused_with "a relation without rules" "inductive: expected at least one rule"
        (fun () -> Inductive.define environment { spec with rules = [] });
      let other = make_variable ("other", make_function_type (nat_type, prop_type)) in
      refused_with "rules that conclude another relation"
        "inductive: the rule other Zero concludes other, not bad8, the relation the header declares"
        (fun () -> Inductive.define environment { spec with rules = [ anonymous (make_application (other, zero_term)) ] });
      let p = ("p", nat_type) in
      refused_with "a parameter listed twice" "inductive: the parameter p is listed more than once"
        (fun () -> Inductive.define environment { spec with parameters = [ p; p ] });
      refused_with "the relation as its own parameter" "inductive: the relation bad8 cannot also be a parameter"
        (fun () -> Inductive.define environment { spec with parameters = [ ("bad8", make_function_type (nat_type, prop_type)) ] });
      let missing = Ident.of_string "Missing.class" in
      refused_with "a class context without a dictionary parameter to lead"
        "inductive: class context does not match the leading dictionary parameters"
        (fun () -> Inductive.define environment { spec with context = [ missing ] });
      refused_with "a class context naming no class" "inductive: unknown class Missing.class"
        (fun () -> Inductive.define environment { spec with context = [ missing ]; parameters = [ p ] });
      let bad8 = make_variable ("bad8", make_function_type (nat_type, prop_type)) in
      refused_with "a rule that binds the relation's name" "inductive: the rules bind bad8, which shadows the relation"
        (fun () -> Inductive.define environment
            { spec with rules = [ anonymous (make_forall (bad8, make_application (bad8, zero_term))) ] }));
  run "coinductive relations are checked alike" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      refused_with "a negative premise"
        "inductive: the premise ¬cobad x is not monotone in cobad: ¬cobad x uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> Inductive.define environment (relation "coinductive cobad : α→prop where ¬(cobad x) ⇒ cobad x"));
      refused_with "a conclusion that is not the relation"
        "inductive: the rule ∀x. cobad2 x ⇒ ⊤ does not conclude an application of the relation"
        (fun () -> Inductive.define environment (relation "coinductive cobad2 : α→prop where cobad2 x ⇒ ⊤"));
      let forever = define
          (relation "coinductive forever : nat → prop where forever (Suc n) ⇒ forever n") in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic
          (Parser.parse_term (Environment.syntax environment) "∀n. forever n ⇒ ⊤") in
      refused_with "coinduction does not prove membership's consequences" "rule_induction_tactic: not the relation's induction"
        (fun () -> Inductive.rule_induction_tactic forever goal));
  run "a rejected relation declares nothing" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      let signature () = Environment.signature environment in
      List.iter (fun (name, text, relation_name) ->
          let before = signature () in
          refused_with name
            (Printf.sprintf "inductive: the premise ¬%s x is not monotone in %s: ¬%s x uses it other than under \
               conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a \
               registered monotone operator" relation_name relation_name relation_name)
            (fun () -> Inductive.define environment (relation text));
          check (name ^ " left no declarations") (Signature.same_declarations (signature ()) before))
        ["a negative inductive rule", "inductive recover : prop→prop where ¬(recover x) ⇒ recover x", "recover";
         "a negative coinductive rule", "coinductive corecover : prop→prop where ¬(corecover x) ⇒ corecover x", "corecover"];
      ignore (Inductive.define environment (relation "inductive taken : nat→prop where taken Zero"));
      List.iter (fun (name, text) ->
          let before = signature () in
          refused_with name "inductive: constant taken is already declared" (fun () -> Inductive.define environment (relation text));
          check (name ^ " left no declarations") (Signature.same_declarations (signature ()) before))
        ["an inductive name already declared", "inductive taken : nat→prop where taken Zero";
         "a coinductive name already declared", "coinductive taken : nat→prop where taken (Suc n) ⇒ taken n"];
      let spec = relation "inductive loose : nat→prop where loose Zero" in
      let x = make_variable ("x", make_type_variable "β") and loose = make_variable ("loose", make_function_type (nat_type, prop_type)) in
      refused_with "a type variable the constant's type does not mention"
        "inductive: the type variable β occurs in the rules but not in the type of loose or of its parameters"
        (fun () -> Inductive.define environment
            { spec with rules = [ anonymous (make_forall (x, make_implication (make_equation (x, x), make_application (loose, zero_term)))) ] });
      ignore (Inductive.define environment (relation "inductive recover : prop→prop where recover x")));
  run "curried premises" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      let show th = Printer.string_of_thm (Printer.options (Environment.syntax environment)) th in
      let star = define
          (relation "inductive star : (α → α → prop) → α → α → prop where star r x x | r x y ⇒ star r y z ⇒ star r x z") in
      check_eq "a curried rule is stated as written" ~show:Fun.id
        "; ⊢ ∀r x y z. r x y ⇒ star r y z ⇒ star r x z @ I" (show (List.nth star.Inductive.rules 1));
      let flat text = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      check_eq "and its premises are conjoined in the cases" ~show:Fun.id
        "; ⊢ ∀a0 a1 a2. star a0 a1 a2 ⇔ (∃r x. a0 = r ∧ a1 = x ∧ a2 = x) ∨ (∃r x y z. (a0 = r ∧ a1 = x ∧ a2 = z) ∧ r x y ∧ star r y z) @ I"
        (flat (show star.Inductive.cases));
      let costar = define
          (relation "coinductive costar : (α → α → prop) → α → α → prop where r x y ⇒ costar r y z ⇒ costar r x z") in
      check_eq "a coinductive curried rule is stated as written" ~show:Fun.id
        "; ⊢ ∀r x y z. r x y ⇒ costar r y z ⇒ costar r x z @ I" (show (List.hd costar.Inductive.rules));
      refused_with "a curried premise is checked for monotonicity like any other"
        "inductive: the premise P x ∧ ¬bad9 x is not monotone in bad9: ¬bad9 x uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> Inductive.define environment (relation "inductive bad9 : α→prop where P x ⇒ ¬(bad9 x) ⇒ bad9 x")));
  run "a single relation is defined as before" (fun () ->
      (* A relation alone is the case m = 1 of a group defined together:
         its theorems are those it had before groups existed. *)
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      let flat text = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      let show th = flat (Printer.string_of_thm (Printer.options (Environment.syntax environment)) th) in
      let theorems (relation : Inductive.t) = List.map show (relation.induct :: relation.cases :: relation.rules) in
      List.iter (fun (text, expected) ->
          check_eq text ~show:(String.concat "\n") expected (theorems (define (relation text))))
        [ "inductive single_any : nat → prop where (∀m. single_any m) ⇒ single_any n | (∃m. single_any m ∨ m = n) ⇒ single_any (Suc n)",
          [ "; ⊢ ∀r. (∀n. (∀m. r m) ⇒ r n) ∧ (∀n. (∃m. r m ∨ m = n) ⇒ r (Suc n)) ⇒ (∀a0. single_any a0 ⇒ r a0) @ I";
            "; ⊢ ∀a0. single_any a0 ⇔ (∃n. a0 = n ∧ (∀m. single_any m)) ∨ (∃n. a0 = Suc n ∧ (∃m. single_any m ∨ m = n)) @ I";
            "; ⊢ ∀n. (∀m. single_any m) ⇒ single_any n @ I";
            "; ⊢ ∀n. (∃m. single_any m ∨ m = n) ⇒ single_any (Suc n) @ I" ];
          "coinductive single_forever : nat → prop where single_forever (Suc n) ⇒ single_forever n",
          [ "; ⊢ ∀r. (∀a0. r a0 ⇒ (∃n. a0 = n ∧ r (Suc n))) ⇒ (∀a0. r a0 ⇒ single_forever a0) @ I";
            "; ⊢ ∀a0. single_forever a0 ⇔ (∃n. a0 = n ∧ single_forever (Suc n)) @ I";
            "; ⊢ ∀n. single_forever (Suc n) ⇒ single_forever n @ I" ];
          "coinductive single_costar : (α → α → prop) → α → α → prop where r x y ⇒ single_costar r y z ⇒ single_costar r x z",
          [ "; ⊢ ∀r. (∀a0 a1 a2. r a0 a1 a2 ⇒ (∃r' x y z. (a0 = r' ∧ a1 = x ∧ a2 = z) ∧ r' x y ∧ r r' y z)) ⇒ (∀a0 a1 a2. r a0 a1 a2 ⇒ single_costar a0 a1 a2) @ I";
            "; ⊢ ∀a0 a1 a2. single_costar a0 a1 a2 ⇔ (∃r x y z. (a0 = r ∧ a1 = x ∧ a2 = z) ∧ r x y ∧ single_costar r y z) @ I";
            "; ⊢ ∀r x y z. r x y ⇒ single_costar r y z ⇒ single_costar r x z @ I" ] ]);
  run "strong induction states the membership of each premise" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      let flat text = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      let show th = flat (Printer.string_of_thm (Printer.options (Environment.syntax environment)) th) in
      let strong (relation : Inductive.t) = match relation.strong_induct with
        | Some theorem -> show theorem
        | None -> "none" in
      List.iter (fun (text, expected) -> check_eq text ~show:Fun.id expected (strong (define (relation text))))
        [ "inductive strong_any : nat → prop where strong_any Zero | (∃m. strong_any m ∨ m = n) ⇒ strong_any (Suc n)",
          "; ⊢ ∀r. r Zero ∧ (∀n. (∃m. strong_any m ∧ r m ∨ m = n) ⇒ r (Suc n)) ⇒ (∀a0. strong_any a0 ⇒ r a0) @ I";
          "inductive strong_star : (α → α → prop) → α → α → prop where strong_star r x x | r x y ⇒ strong_star r y z ⇒ strong_star r x z",
          "; ⊢ ∀r. (∀r' x. r r' x x) ∧ (∀r' x y z. r' x y ⇒ strong_star r' y z ∧ r r' y z ⇒ r r' x z) ⇒ (∀a0 a1 a2. strong_star a0 a1 a2 ⇒ r a0 a1 a2) @ I";
          "coinductive strong_forever : nat → prop where strong_forever (Suc n) ⇒ strong_forever n", "none" ];
      let parity = Inductive.define environment
          (relation "inductive strong_even : nat → prop and strong_odd : nat → prop where strong_even Zero | strong_odd n ⇒ strong_even (Suc n) | strong_even n ⇒ strong_odd (Suc n)") in
      check_eq "in a group it takes a predicate for every relation" ~show:Fun.id
        "; ⊢ ∀r_strong_even r_strong_odd. r_strong_even Zero ∧ (∀n. strong_odd n ∧ r_strong_odd n ⇒ r_strong_even (Suc n)) ∧ (∀n. strong_even n ∧ r_strong_even n ⇒ r_strong_odd (Suc n)) ⇒ (∀a0. strong_odd a0 ⇒ r_strong_odd a0) @ I"
        (strong (List.nth parity.relations 1));
      let rules = parse_term (Environment.syntax environment) "(r:nat→prop) Zero ∧ (∀n. r n ⇒ r (Suc (Suc n)))" in
      check "a construction's relation has none"
        (Option.is_none (Inductive.new_inductive_definition environment (Ident.of_string "strong_internal") rules).strong_induct));
  run "relations defined together" (fun () ->
      let syntax = Environment.syntax environment in
      let flat text = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      let show th = flat (Printer.string_of_thm (Printer.options (Environment.syntax environment)) th) in
      let predicate name = make_variable (name, make_function_type (nat_type, prop_type)) in
      let group names text =
        Inductive.new_mutual_inductive_definition environment
          (List.map (fun name -> (Ident.of_string ("group_" ^ name), predicate name)) names) (parse_term syntax text) in
      let parity = group [ "even"; "odd" ] "even Zero ∧ (∀n. odd n ⇒ even (Suc n)) ∧ (∀n. even n ⇒ odd (Suc n))" in
      let even, odd = match parity.relations with [ even; odd ] -> even, odd | _ -> failwith "two relations" in
      check_eq "each relation has the rules that conclude it" ~show:(String.concat "\n")
        [ "; ⊢ group_even Zero @ I"; "; ⊢ ∀n. group_odd n ⇒ group_even (Suc n) @ I"; "; ⊢ ∀n. group_even n ⇒ group_odd (Suc n) @ I" ]
        (List.map show (even.rules @ odd.rules));
      check_eq "and its own cases" ~show:Fun.id
        "; ⊢ ∀a0. group_odd a0 ⇔ (∃n. a0 = Suc n ∧ group_even n) @ I" (show odd.cases);
      check_eq "its induction takes a predicate for every relation" ~show:Fun.id
        "; ⊢ ∀even odd. even Zero ∧ (∀n. odd n ⇒ even (Suc n)) ∧ (∀n. even n ⇒ odd (Suc n)) ⇒ (∀a0. group_odd a0 ⇒ odd a0) @ I"
        (show odd.induct);
      check_eq "and the group's induction concludes for all of them" ~show:Fun.id
        "; ⊢ ∀even odd. even Zero ∧ (∀n. odd n ⇒ even (Suc n)) ∧ (∀n. even n ⇒ odd (Suc n)) ⇒ (∀a0. group_even a0 ⇒ even a0) ∧ (∀a0. group_odd a0 ⇒ odd a0) @ I"
        (show parity.mutual_induct);
      let one = Logic.modus_ponens (Logic.specialise zero_term (List.nth odd.rules 0)) (List.hd even.rules) in
      check "a rule of one relation applies to a member of the other"
        (show one = "; ⊢ group_odd (Suc Zero) @ I" && hypotheses one = []);
      let three = group [ "zero"; "one"; "two" ]
          "zero Zero ∧ (∀n. two n ⇒ zero (Suc n)) ∧ (∀n. zero n ⇒ one (Suc n)) ∧ (∀n. (∃m. one m ∧ m = n) ∨ two n ⇒ two (Suc n))" in
      check "three relations, a premise under an existential and a disjunction"
        (List.length three.relations = 3 && List.for_all (fun (relation : Inductive.t) -> is_constructive relation.cases) three.relations);
      check_eq "the cases of a relation whose premise names two" ~show:Fun.id
        "; ⊢ ∀a0. group_two a0 ⇔ (∃n. a0 = Suc n ∧ ((∃m. group_one m ∧ m = n) ∨ group_two n)) @ I"
        (show (List.nth three.relations 2).cases);
      refused_with "a negative occurrence of another relation of the group"
        "inductive: the premise ¬odd n is not monotone in odd: ¬odd n uses it other than under conjunction, disjunction, a quantifier, an implication whose antecedent does not mention it or a registered monotone operator"
        (fun () -> group [ "even"; "odd" ] "even Zero ∧ (∀n. ¬(odd n) ⇒ even (Suc n)) ∧ (∀n. even n ⇒ odd (Suc n))");
      refused_with "a relation of the group that no rule concludes" "inductive: no rule concludes odd"
        (fun () -> group [ "even"; "odd" ] "even Zero ∧ (∀n. odd n ⇒ even (Suc n))");
      refused_with "a premise applying one relation to another"
        "inductive: the premise even (odd n) applies even as even (odd n), but it takes exactly 1 argument, none mentioning even or odd"
        (fun () -> Inductive.new_mutual_inductive_definition environment
            [ (Ident.of_string "group_bad_even", make_variable ("even", make_function_type (prop_type, prop_type)));
              (Ident.of_string "group_bad_odd", make_variable ("odd", make_function_type (nat_type, prop_type))) ]
            (parse_term syntax "(∀n. (even:prop→prop) ((odd:nat→prop) n) ⇒ even ⊤) ∧ (odd:nat→prop) Zero")));
  run "relations declared together" (fun () ->
      let relation text = Parser.parse_relation (Environment.syntax environment) text in
      let flat text = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      let show th = flat (Printer.string_of_thm (Printer.options (Environment.syntax environment)) th) in
      let spec = relation "inductive tree_even (step : nat → nat) : nat → prop and tree_odd : nat → prop where tree_even Zero | tree_odd n ⇒ tree_even (step n) | tree_even n ⇒ tree_odd (step n)" in
      check "the header declares both relations, sharing the parameters"
        (List.map (fun (relation : Relation_spec.relation) -> Ident.to_string relation.name) spec.relations = [ "tree_even"; "tree_odd" ]
         && List.map fst spec.parameters = [ "step" ]);
      let group = Inductive.define environment spec in
      let even, odd = match group.relations with [ even; odd ] -> even, odd | _ -> failwith "two relations" in
      check_eq "each relation takes the parameters and has its own rules" ~show:(String.concat "\n")
        [ "step:nat → nat; ⊢ tree_even step Zero @ I"; "step:nat → nat; ⊢ ∀n. tree_odd step n ⇒ tree_even step (step n) @ I";
          "step:nat → nat; ⊢ ∀n. tree_even step n ⇒ tree_odd step (step n) @ I" ]
        (List.map show (even.rules @ odd.rules));
      check_eq "the induction names its predicates after the relations" ~show:Fun.id
        "step:nat → nat; ⊢ ∀r_tree_even r_tree_odd. r_tree_even Zero ∧ (∀n. r_tree_odd n ⇒ r_tree_even (step n)) ∧ (∀n. r_tree_even n ⇒ r_tree_odd (step n)) ⇒ (∀a0. tree_even step a0 ⇒ r_tree_even a0) @ I"
        (show even.induct);
      let cogroup = Inductive.define environment
          (relation "coinductive tree_left : nat → prop and tree_right : nat → prop where tree_right (Suc n) ⇒ tree_left n | tree_left (Suc n) ⇒ tree_right n") in
      let left = List.hd cogroup.relations in
      check_eq "a coinductive group's relation unfolds by its own rule" ~show:Fun.id
        "; ⊢ ∀a0. tree_left a0 ⇔ (∃n. a0 = n ∧ tree_right (Suc n)) @ I" (show left.cases);
      check_eq "and its coinduction assumes every relation consistent" ~show:Fun.id
        "; ⊢ ∀r_tree_left r_tree_right. (∀a0. r_tree_left a0 ⇒ (∃n. a0 = n ∧ r_tree_right (Suc n))) ∧ (∀a0. r_tree_right a0 ⇒ (∃n. a0 = n ∧ r_tree_left (Suc n))) ⇒ (∀a0. r_tree_left a0 ⇒ tree_left a0) @ I"
        (show left.induct);
      check_eq "and the group's joint coinduction concludes for both" ~show:Fun.id
        "; ⊢ ∀r_tree_left r_tree_right. (∀a0. r_tree_left a0 ⇒ (∃n. a0 = n ∧ r_tree_right (Suc n))) ∧ (∀a0. r_tree_right a0 ⇒ (∃n. a0 = n ∧ r_tree_left (Suc n))) ⇒ (∀a0. r_tree_left a0 ⇒ tree_left a0) ∧ (∀a0. r_tree_right a0 ⇒ tree_right a0) @ I"
        (show cogroup.mutual_induct);
      refused_reporting "parameters after a later relation"
        "the parameters of relations defined together are written once, after the first relation's name"
        (fun () -> relation "inductive bad_one : nat → prop and bad_two (p : nat) : nat → prop where bad_one p");
      refused_reporting "a relation declared twice" "the relation bad_twice is declared more than once"
        (fun () -> relation "inductive bad_twice : nat → prop and bad_twice : nat → prop where bad_twice Zero");
      refused_with "and a group presented with it twice" "inductive: the relation bad_twice is declared more than once"
        (fun () ->
            let spec = relation "inductive bad_twice : nat → prop where bad_twice Zero" in
            Inductive.define environment { spec with relations = spec.relations @ spec.relations });
      refused_with "a rule concluding a relation the group does not declare"
        "inductive: the rule other Zero concludes other, not bad_three or bad_four, the relations the header declares"
        (fun () ->
            let spec = relation "inductive bad_three : nat → prop and bad_four : nat → prop where bad_three Zero | bad_four Zero" in
            Inductive.define environment
              { spec with rules = [ anonymous (make_application (make_variable ("other", make_function_type (nat_type, prop_type)), zero_term)) ] });
      refused_with "a relation of the group that no rule concludes" "inductive: no rule concludes bad_six"
        (fun () -> Inductive.define environment (relation "inductive bad_five : nat → prop and bad_six : nat → prop where bad_five Zero"));
      refused_with "a type variable one relation's type does not mention"
        "inductive: the type variable α occurs in the rules but not in the type of bad_seven or of its parameters"
        (fun () -> Inductive.define environment
            (relation "inductive bad_seven : nat → prop and bad_eight : α → prop where bad_seven Zero | bad_eight x"));
      check "a rejected group declares nothing"
        (match constant_type_opt (Environment.signature environment) "bad_five" with Some _ -> false | None -> true));
  finish ()
