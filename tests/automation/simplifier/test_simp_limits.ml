(* The simplifier's work budget, cancellation and procedure diagnostics. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

let () =
  run "erasing rules do not evaluate discarded operands" (fun () ->
      let define text = Environment.declare environment (fun signature ->
          new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) text)) in
      let keep = define "erase_keep = λ(x:prop) (y:prop). x" in
      let identity = define "erase_identity = λ(x:prop). x" in
      let identity_constant = left_side (conclusion identity) in
      let visited = define "erase_visited = ⊤" in
      let variable = make_variable ("ignored", prop_type) in
      let eraser = beta_rule (apply_to_theorem (apply_to_theorem keep truth_term) variable) in
      let identity = generalise variable (beta_rule (apply_to_theorem identity variable)) in
      let inspect ss = Simp.add_proc ss "observe discarded operand" (Some (fst (destruct_constant (left_side (conclusion visited)))))
          (fun _ _ -> failwith "discarded operand was visited") in
      let ss = inspect (Simp.addsimps Simp.basic_ss [generalise variable eraser; identity]) in
      let term = make_applications (left_side (conclusion keep),
          [make_application (identity_constant, truth_term); left_side (conclusion visited)]) in
      let result = Simp.simp_conversion ss term in
      check "the normalized prefix exposes the erasing rule"
        (alpha_equal (left_side (conclusion result)) term && alpha_equal (right_side (conclusion result)) truth_term
         && List.is_empty (hypotheses result) && List.is_empty (context result) && is_constructive result);
      let direct = make_applications (left_side (conclusion keep), [truth_term; left_side (conclusion visited)]) in
      check "an already exposed rule skips its operand too"
        (alpha_equal (right_side (conclusion (Simp.simp_conversion ss direct))) truth_term);
      let left = make_variable ("left", prop_type) and left' = make_variable ("left'", prop_type)
      and right = make_variable ("right", prop_type) and right' = make_variable ("right'", prop_type) in
      let first = make_equation (left, left') and second = make_equation (right, right') in
      let congruence = generalise_list [left; left'; right; right'] (discharge first (discharge second
          (application_congruence (apply_to_term (left_side (conclusion keep)) (assumption first)) (assumption second)))) in
      fails_with "an explicit congruence still governs operand traversal" "discarded operand was visited"
        (fun () -> Simp.simp_conversion (Simp.addcongs ss [congruence]) direct);
      let conditional = generalise variable (discharge variable eraser) in
      let conditional = inspect (Simp.addsimps Simp.basic_ss [conditional; identity]) in
      fails_with "an operand a condition uses cannot be skipped" "discarded operand was visited"
        (fun () -> Simp.simp_conversion conditional term);
      let classical = inspect (Simp.addsimps Simp.basic_ss [lift (World.classical) (generalise variable eraser); identity]) in
      fails_with "a rule beyond the proof grade cannot erase an operand" "discarded operand was visited"
        (fun () -> Simp.simp_conversion (Simp.with_bound classical World.intuitionistic) term);
      let exhausted = try ignore (Simp.simp_conversion
          (Simp.configure ss {Search_control.default with max_steps = 1}) term); false
        with Search_control.Resource_limit _ -> true in
      check "erasing rewrites retain the shared work limit" exhausted);
  run "conditional erasing rules wait for normalized inputs" (fun () ->
      let define text = Environment.declare environment (fun signature ->
          new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) text)) in
      let keep = define "conditional_keep = λ(x:prop) (y:prop). x" in
      let identity = define "conditional_identity = λ(x:prop). x" in
      let left = make_variable ("left", prop_type) and ignored = make_variable ("ignored", prop_type) in
      let equation = beta_rule (apply_to_theorem (apply_to_theorem keep left) ignored) in
      let conditional = generalise_list [left; ignored] (discharge left equation) in
      let identity_rule = generalise left (beta_rule (apply_to_theorem identity left)) in
      let conditions = ref 0 in
      let ss = Simp.set_solver (Simp.addsimps Simp.basic_ss [conditional; identity_rule])
          (fun _ condition ->
             incr conditions;
             if not (alpha_equal condition truth_term) then failwith "condition attempted before input normalization";
             Some truth) in
      let term = make_applications (left_side (conclusion keep),
          [make_application (left_side (conclusion identity), truth_term); truth_term]) in
      let result = Simp.simp_conversion ss term in
      check "conditional proof search starts after its input reaches normal form"
        (!conditions = 1 && alpha_equal (left_side (conclusion result)) term && alpha_equal (right_side (conclusion result)) truth_term
         && List.is_empty (hypotheses result) && List.is_empty (context result) && is_constructive result));
  run "unconditional rewrite budget" (fun () ->
      let f = Environment.declare environment (fun signature -> new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) "budget_f = λ(x:prop). x")) in
      let g = Environment.declare environment (fun signature -> new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) "budget_g = λ(x:prop). x")) in
      let h = Environment.declare environment (fun signature -> new_basic_definition signature (Parser.parse_term ~scope:set_scope (Environment.syntax environment) "budget_h = λ(x:prop). x")) in
      let x = make_variable ("x", prop_type) in
      let unfold d = beta_rule (apply_to_theorem d x) in
      let step a b = generalise x (transitivity (unfold a) (sym (unfold b))) in
      (* A rule beside its own reverse is not added, so the cycle goes
         through three rules, none the reverse of another. *)
      let ss = Simp.configure (Simp.addsimps Simp.empty_ss [step f g; step g h; step h f])
          {Search_control.default with max_steps = 50} in
      let tm = Parser.parse_term ~scope:set_scope (Environment.syntax environment) "budget_f ⊤" in
      let exhausted = try ignore (Simp.simp_conversion ss tm); false
        with Search_control.Resource_limit _ -> true in
      check "cycle has finite work" exhausted;
      let cancelled = try ignore (Simp.simp_conversion (Simp.configure Simp.basic_ss {Search_control.default with cancelled = (fun () -> true)}) truth_term); false
        with Search_control.Cancelled -> true in
      check "cancellation is distinguished" cancelled);
  run "simplifier procedure diagnostics" (fun () ->
      let broken = Simp.add_proc Simp.empty_ss "broken" None (fun _ _ -> failwith "procedure bug") in
      fails_with "unexpected errors propagate" "procedure bug"
        (fun () -> Simp.simp_conversion broken truth_term);
      let invalid = Simp.add_proc Simp.empty_ss "invalid" None (fun _ _ -> truth) in
      invalid_with "an invalid conversion is a bug in the procedure" "simp procedure invalid: invalid conversion result"
        (fun () -> Simp.simp_conversion invalid truth_term);
      let nested = Simp.add_proc (Simp.configure Simp.empty_ss {Search_control.default with max_steps = 10}) "nested" None
          (fun ss tm -> Simp.simp_conversion ss tm) in
      check "nested procedures share the work budget"
        (try ignore (Simp.simp_conversion nested truth_term); false
         with Search_control.Resource_limit _ -> true));
  finish ()
