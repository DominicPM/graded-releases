(* Tactics refuse foreign hypotheses and contexts early, and carry
   declaration support through matching. *)

open Graded
open Kernel
open Syntax
open Conversion
open Logic
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Sets.Set.Basic"] end)
open Fixture

let () =
  run "early tactic rejection" (fun () ->
      let goal = Tactics.mk_goal ~bound:World.intuitionistic truth_term in
      refused_with "unexpected hypothesis" "accept_tac: unexpected hypotheses"
        (fun () -> Tactics.accept_tac (assume ~context:(Context.of_terms []) truth_term) goal);
      refused_with "unexpected context" "accept_tac: variables outside the goal's context"
        (fun () -> Tactics.accept_tac (weaken [make_variable ("x", alpha_type)] truth) goal);
      let th = Tactics.prove ~bound:World.intuitionistic truth_term
        Tactics.(accept_tac (assume ~context:(Context.of_terms []) truth_term) <|> accept_tac truth) in
      check "alternative gets tried" (List.is_empty (hypotheses th));
      (* A theorem-tactic refuses a theorem about variables the goal does
         not have, rather than leave a proof that finalisation refuses. *)
      let x = make_variable ("x", alpha_type) and p = make_variable ("p", prop_type) in
      let about_x statement = weaken [x] (assume ~context:(Context.of_terms [p]) statement) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[p] p in
      List.iter (fun (what, statement, tactic) ->
          refused_with (what ^ " refuses foreign variables") (what ^ ": variables outside the goal's context")
            (fun () -> tactic (about_x statement) goal))
        [ "mp_tac", truth_term, Tactics.mp_tac;
          "x_choose_tac", make_exists (p, p), Tactics.x_choose_tac (make_variable ("q", prop_type));
          "disj_cases_tac", make_disjunction (p, p), Tactics.disj_cases_tac;
          "contr_tac", falsity_term, Tactics.contr_tac ];
      let assumed = Tactics.prove ~bound:World.intuitionistic (make_implication (p, p))
          Tactics.(disch_then mp_tac >> disch_tac >> first_assum accept_tac) in
      check "an antecedent assumed by disch_then is still accepted" (List.is_empty (hypotheses assumed)));
  run "finalisation accepts what a goal's facts rest on and nothing else" (fun () ->
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type)
      and r = make_variable ("r", prop_type) in
      let fact = left_conjunct (assumption (make_conjunction (p, q))) in
      let goal w = {(Tactics.mk_goal ~bound:World.intuitionistic ~ctx:[p; q; r] w) with asl = ["fact", fact]} in
      check "a fact's own hypothesis is available"
        (Option.is_none (Tactics.finalisation_failure (goal p) fact));
      check "a hypothesis nothing in the goal supplies is refused"
        (Tactics.finalisation_failure (goal r) (assumption r) = Some Tactics.Unexpected_hypotheses));
  run "declaration support at tactic boundaries" (fun () ->
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type) in
      let existence = exists (make_exists (p, make_equation (p, truth_term))) truth_term (reflexive truth_term) in
      let condition = make_conjunction (make_equation (p, truth_term), make_equation (q, truth_term)) in
      let left, right = conjunct_pair (assumption condition) in
      let uniqueness = generalise_list [p; q] (discharge condition (transitivity left (sym right))) in
      let witness = Environment.declare environment (fun signature -> new_specification signature "supported_field_witness"
          (lift (World.classical)
             (uexists_intro existence uniqueness))) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (conclusion witness) in
      refused_with "a specification's support survives at the boundary"
        "accept_tac: grade C exceeds the goal's grade I"
        (fun () -> Tactics.accept_tac witness goal);
      let c = make_constant (Environment.signature environment) ("supported_field_witness", []) in
      let st = Environment.declare environment (fun signature -> Subtype.define signature
        (Subtype_spec.of_predicate ~name:(Ident.of_string "supported_field")
           ~representation:(Ident.of_string "supported_field_rep") (make_abstraction (p, make_conjunction (p, make_equation (c, truth_term)))))) in
      let x = make_variable ("x", alpha_type) and y = make_variable ("y", st.ty) in
      let schema = generalise x (discharge truth_term (reflexive x)) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (make_equation (y, y)) in
      refused_with "matching checks the instantiated type support"
        "match_mp_tac: grade C exceeds the goal's grade I"
        (fun () -> Tactics.match_mp_tac schema goal);
      let member = conj truth witness in
      let unique = Subtype.unique_element st truth_term member in
      ignore (Environment.declare environment (fun signature -> new_specification signature
          "supported_field_element" unique));
      let dt = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data supported_container = Support_container supported_field")) in
      check "datatype retains its field type's support"
        (World.equal (grade dt.induct) (World.classical)));
  finish ()
