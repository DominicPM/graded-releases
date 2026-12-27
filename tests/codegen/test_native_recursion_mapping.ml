(** Recursion models are checked against the shapes of their computation type and laws. *)
open Graded
open Check
module P = Native_recursion_package
let header = {|theory RecursionMappingExample where
open import Data.List.Basic as List
open import Data.List.Relation as ListRelation
open import Data.Sum.Basic
open import Language.Extraction.Recursion
|}
let recursion ?(source = "computation α β") ?(relation = "evaluates") ?(return = "evaluates_return_iff")
    ?(results = "call_results_nil_iff call_results_cons_iff") () =
  Printf.sprintf {|/// Selected recursive definitions run by finite evaluation.
native_mapping recursion : %s where
  recursion %s
  return %s
  recur evaluates_recur_iff
  calls evaluates_calls_iff
  results %s
  bind evaluates_bind_iff
|} source relation return results
let branching ?(source = "branching α β ρ") ?(relation = "branch_evaluates")
    ?(settle = "branch_evaluates_settle_iff") () =
  Printf.sprintf {|/// Recursions through a function-space field.
native_mapping branching : %s where
  recursion %s
  settle %s
  branch branch_evaluates_branch_iff
|} source relation settle
let sequential = {|
/// A finite call step may continue with a computation selected by the
/// actual result of its first recursive call. No result is chosen in advance.
data sequential_computation α β
  = SequenceReturn β
  | SequenceRecur α (β → β)
  | SequenceCalls α (list α) (β → list β → β)
  | SequenceBind α (β → sequential_computation α β)

/// Every call and every continuation has an actual finite derivation.
inductive sequence_evaluates : (α → sequential_computation α β) →
    sequential_computation α β → β → prop where
  sequence_evaluates body (SequenceReturn value) value |
  sequence_evaluates body (body input) value ⇒
    sequence_evaluates body (SequenceRecur input continuation) (continuation value) |
  sequence_evaluates body (body input) value ⇒
    (∀p. p ∈ pairs ⇒ sequence_evaluates body (body (fst p)) (snd p)) ⇒
    sequence_evaluates body (SequenceCalls input (List.map fst pairs) continuation)
      (continuation value (List.map snd pairs)) |
  sequence_evaluates body (body input) value ⇒
    sequence_evaluates body (continuation value) result ⇒
    sequence_evaluates body (SequenceBind input continuation) result

/// Returning an actual result never needs an inhabitant of another type.
lemma sequence_evaluates_return_iff:
  fixes body : α → sequential_computation α β
    and value result : β
  shows sequence_evaluates body (SequenceReturn value) result ⇔ result = value
using sequence_evaluates.cases[of body (SequenceReturn value) result]
by (auto intro: sequence_evaluates.intros)

/// A pure continuation receives the actual recursively evaluated result.
lemma sequence_evaluates_recur_iff:
  fixes body : α → sequential_computation α β
    and input : α
    and continuation : β → β
    and result : β
  shows sequence_evaluates body (SequenceRecur input continuation) result ⇔
    (∃value. sequence_evaluates body (body input) value ∧ result = continuation value)
using sequence_evaluates.cases[of body (SequenceRecur input continuation) result]
by (auto intro: sequence_evaluates.intros)

/// The continuation is evaluated at the first call's actual result;
/// neither a native callback nor an arbitrary witness supplies that result.
lemma sequence_evaluates_bind_iff:
  fixes body : α → sequential_computation α β
    and input : α
    and continuation : β → sequential_computation α β
    and result : β
  shows sequence_evaluates body (SequenceBind input continuation) result ⇔
    (∃value. sequence_evaluates body (body input) value ∧
      sequence_evaluates body (continuation value) result)
using sequence_evaluates.cases[of body (SequenceBind input continuation) result]
by (auto intro: sequence_evaluates.intros)

/// Ordered results of a finite list of actual selected-body evaluations.
/// This uses the existing pointwise list relation without choosing values.
def sequence_call_results : (α → sequential_computation α β) → list α → list β → prop where
  sequence_call_results body inputs values = ListRelation.related
    (λinput value. sequence_evaluates body (body input) value) inputs values

/// An empty batch tail has exactly the empty result list.
lemma sequence_call_results_nil_iff [simp]:
  fixes body : α → sequential_computation α β
  shows sequence_call_results body [] values ⇔ values = []
by (simp only: sequence_call_results.def ListRelation.related.simps)

/// A nonempty tail exposes its actual first evaluation and remaining results.
lemma sequence_call_results_cons_iff [simp]:
  fixes body : α → sequential_computation α β
  shows sequence_call_results body (input # inputs) values ⇔
    (∃value rest. values = value # rest ∧ sequence_evaluates body (body input) value ∧ sequence_call_results body inputs rest)
by (simp only: sequence_call_results.def ListRelation.cons_iff)

/// Every actual batch tail has exactly as many results as requested inputs.
lemma sequence_call_results_length:
  assumes sequence_call_results body inputs values
    shows List.length inputs = List.length values
using assms
by (auto simp only: sequence_call_results.def intro: ListRelation.length)

/// A batch sequence_evaluates its first input and an ordered witness for every
/// remaining input. Mapping the pairs enforces the exact result-list arity.
lemma sequence_evaluates_calls_pairs_iff:
  fixes body : α → sequential_computation α β
    and input : α
    and inputs : list α
    and continuation : β → list β → β
    and result : β
  shows sequence_evaluates body (SequenceCalls input inputs continuation) result ⇔
    (∃value pairs. sequence_evaluates body (body input) value ∧
      List.map fst pairs = inputs ∧
      (∀p. p ∈ pairs ⇒ sequence_evaluates body (body (fst p)) (snd p)) ∧
      result = continuation value (List.map snd pairs))
using sequence_evaluates.cases[of body (SequenceCalls input inputs continuation) result]
by (auto intro: sequence_evaluates.intros)

/// A batch unfolds into its actual first evaluation and ordered tail results.
/// The result-list relation enforces exact arity before the pure continuation.
lemma sequence_evaluates_calls_iff:
  fixes body : α → sequential_computation α β
    and input : α
    and inputs : list α
    and continuation : β → list β → β
    and result : β
  shows sequence_evaluates body (SequenceCalls input inputs continuation) result ⇔
    (∃value values. sequence_evaluates body (body input) value ∧ sequence_call_results body inputs values ∧
      result = continuation value values)
by (auto simp only: sequence_evaluates_calls_pairs_iff sequence_call_results.def ListRelation.related_iff_pairs)


native_mapping sequential : sequential_computation α β where
  recursion sequence_evaluates
  return sequence_evaluates_return_iff
  recur sequence_evaluates_recur_iff
  calls sequence_evaluates_calls_iff
  results sequence_call_results_nil_iff sequence_call_results_cons_iff
  bind sequence_evaluates_bind_iff
|}
let independent = {|
/// An independent-call model uses pure continuations and ordered batches.
data independent_computation α β
  = IndependentReturn β
  | IndependentRecur α (β → β)
  | IndependentCalls α (list α) (β → list β → β)

/// Every call and every continuation has an actual finite derivation.
inductive independent_evaluates : (α → independent_computation α β) →
    independent_computation α β → β → prop where
  independent_evaluates body (IndependentReturn value) value |
  independent_evaluates body (body input) value ⇒
    independent_evaluates body (IndependentRecur input continuation) (continuation value) |
  independent_evaluates body (body input) value ⇒
    (∀p. p ∈ pairs ⇒ independent_evaluates body (body (fst p)) (snd p)) ⇒
    independent_evaluates body (IndependentCalls input (List.map fst pairs) continuation)
      (continuation value (List.map snd pairs))

/// Returning an actual result never needs an inhabitant of another type.
lemma independent_evaluates_return_iff:
  fixes body : α → independent_computation α β
    and value result : β
  shows independent_evaluates body (IndependentReturn value) result ⇔ result = value
using independent_evaluates.cases[of body (IndependentReturn value) result]
by (auto intro: independent_evaluates.intros)

/// A pure continuation receives the actual recursively evaluated result.
lemma independent_evaluates_recur_iff:
  fixes body : α → independent_computation α β
    and input : α
    and continuation : β → β
    and result : β
  shows independent_evaluates body (IndependentRecur input continuation) result ⇔
    (∃value. independent_evaluates body (body input) value ∧ result = continuation value)
using independent_evaluates.cases[of body (IndependentRecur input continuation) result]
by (auto intro: independent_evaluates.intros)

/// Ordered results of a finite list of actual selected-body evaluations.
/// This uses the existing pointwise list relation without choosing values.
def independent_call_results : (α → independent_computation α β) → list α → list β → prop where
  independent_call_results body inputs values = ListRelation.related
    (λinput value. independent_evaluates body (body input) value) inputs values

/// An empty batch tail has exactly the empty result list.
lemma independent_call_results_nil_iff [simp]:
  fixes body : α → independent_computation α β
  shows independent_call_results body [] values ⇔ values = []
by (simp only: independent_call_results.def ListRelation.related.simps)

/// A nonempty tail exposes its actual first evaluation and remaining results.
lemma independent_call_results_cons_iff [simp]:
  fixes body : α → independent_computation α β
  shows independent_call_results body (input # inputs) values ⇔
    (∃value rest. values = value # rest ∧ independent_evaluates body (body input) value ∧ independent_call_results body inputs rest)
by (simp only: independent_call_results.def ListRelation.cons_iff)

/// Every actual batch tail has exactly as many results as requested inputs.
lemma independent_call_results_length:
  assumes independent_call_results body inputs values
    shows List.length inputs = List.length values
using assms
by (auto simp only: independent_call_results.def intro: ListRelation.length)

/// A batch independent_evaluates its first input and an ordered witness for every
/// remaining input. Mapping the pairs enforces the exact result-list arity.
lemma independent_evaluates_calls_pairs_iff:
  fixes body : α → independent_computation α β
    and input : α
    and inputs : list α
    and continuation : β → list β → β
    and result : β
  shows independent_evaluates body (IndependentCalls input inputs continuation) result ⇔
    (∃value pairs. independent_evaluates body (body input) value ∧
      List.map fst pairs = inputs ∧
      (∀p. p ∈ pairs ⇒ independent_evaluates body (body (fst p)) (snd p)) ∧
      result = continuation value (List.map snd pairs))
using independent_evaluates.cases[of body (IndependentCalls input inputs continuation) result]
by (auto intro: independent_evaluates.intros)

/// A batch unfolds into its actual first evaluation and ordered tail results.
/// The result-list relation enforces exact arity before the pure continuation.
lemma independent_evaluates_calls_iff:
  fixes body : α → independent_computation α β
    and input : α
    and inputs : list α
    and continuation : β → list β → β
    and result : β
  shows independent_evaluates body (IndependentCalls input inputs continuation) result ⇔
    (∃value values. independent_evaluates body (body input) value ∧ independent_call_results body inputs values ∧
      result = continuation value values)
by (auto simp only: independent_evaluates_calls_pairs_iff independent_call_results.def ListRelation.related_iff_pairs)


native_mapping independent : independent_computation α β where
  recursion independent_evaluates
  return independent_evaluates_return_iff
  recur independent_evaluates_recur_iff
  calls independent_evaluates_calls_iff
  results independent_call_results_nil_iff independent_call_results_cons_iff
|}
let foundation =Foundation.create (Bootstrap.create ())
let loader = ref (Theory_loader.create ?verifier:(Library_fixture.verifier ()) foundation)
let load text =
  let workspace = Graded_editor.Workspace.create "../src/mathematics" in
  let read name = match Theory_name.to_string name with
    | "RecursionMappingExample" -> Ok (Source.make ~uri:"memory:///RecursionMappingExample.grd" ~version:0 text)
    | _ -> Graded_editor.Workspace.read workspace name in
  let result = Theory_loader.load !loader ~read (Theory_name.of_string "RecursionMappingExample") in
  (match result with Ok (current, _) -> loader := current | Error _ -> ());
  result
let loaded_entry = function Ok (_, entry) -> entry | Error diagnostic -> failwith (Diagnostic.to_string diagnostic)
let entries theory = List.filter_map P.project (Target_mapping_registry.entries (Theory.environment theory).target_mappings)
let refused expected text = match load text with
  | Ok _ -> false
  | Error diagnostic ->
      let message = Diagnostic.to_string diagnostic in
      let rec includes at = at + String.length expected <= String.length message &&
        (String.sub message at (String.length expected) = expected || includes (at + 1)) in
      includes 0 || (Printf.printf "refused without %S: %s\n" expected message; false)
let () =
  run "the recursion model registers its datatypes, relation and laws" (fun () ->
      let checked = loaded_entry (load (header ^ recursion ())) in
      let named name = List.find_opt (fun (entry : P.entry) -> Ident.to_string entry.name = name)
          (entries checked.theory) in
      check "the library's own model is imported with its theory"
        (Option.is_some (named "Language.Extraction.Recursion.model"));
      let entry = match named "RecursionMappingExample.recursion" with
        | Some entry -> entry | None -> failwith "the example declares a recursion model" in
      let model name = "Language.Extraction.Recursion." ^ name in
      check "canonical package name" (Ident.to_string entry.name = "RecursionMappingExample.recursion");
      check "the computation constructors come from its declaration, in order"
        (entry.computation = model "computation" && entry.return_ = model "Return"
         && entry.recur = model "Recur" && entry.calls = model "Calls"
         && entry.bind = Some (model "Bind"));
      check "the list type is the one the many-call constructor holds"
        (entry.list = "Data.List.Basic.list" && entry.nil = "Data.List.Basic.Nil" && entry.cons = "Data.List.Basic.Cons");
      check "the relation is the one written" (entry.relation = model "evaluates");
      check "every role is bound in order" (List.map (fun (law : P.law) -> Ident.to_string law.fact) entry.laws
          = List.map model ["evaluates_return_iff"; "evaluates_recur_iff"; "evaluates_calls_iff";
                            "call_results_nil_iff"; "call_results_cons_iff"; "evaluates_bind_iff"]);
      check "documentation is retained" (Option.is_some
          (Theory.documentation checked.theory {Documentation.kind = Mapping; name = entry.name}));
      check "the package revalidates in its signature"
        (try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false));
  run "a checked sequential model binds its actual-result continuation law" (fun () ->
      let checked = loaded_entry (load (header ^ sequential)) in
      let entry = List.find (fun (entry : P.entry) ->
          Ident.to_string entry.name = "RecursionMappingExample.sequential") (entries checked.theory) in
      check "the fourth constructor is an explicit capability"
        (entry.bind = Some "RecursionMappingExample.SequenceBind");
      check "the final law is the checked sequential evaluation statement"
        ((P.find entry P.Bind).fact = Ident.of_string "RecursionMappingExample.sequence_evaluates_bind_iff");
      check "the package revalidates in the actual signature"
        (try P.validate (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false);
      let without_binding = String.concat "\n" (List.filter (fun line ->
          String.trim line <> "bind sequence_evaluates_bind_iff") (String.split_on_char '\n' sequential)) in
      check "the sequential constructor needs its actual law"
        (refused "bind law" (header ^ without_binding));
      let wrong_binding = String.concat "\n" (List.map (fun line ->
          if String.trim line = "bind sequence_evaluates_bind_iff" then
            "  bind sequence_evaluates_return_iff" else line) (String.split_on_char '\n' sequential)) in
      check "a closed unrelated evaluation law cannot supply bind semantics"
        (refused "does not mention RecursionMappingExample.SequenceBind" (header ^ wrong_binding)));
  run "custom independent-call models do not require a bind capability" (fun () ->
      let checked = loaded_entry (load (header ^ independent)) in
      let entry = List.find (fun (entry : P.entry) ->
          Ident.to_string entry.name = "RecursionMappingExample.independent") (entries checked.theory) in
      check "an independent datatype has no invented sequential constructor" (entry.bind = None);
      check "the original five roles remain its complete capability"
        (List.map (fun (law : P.law) -> law.role) entry.laws =
          [P.Return; P.Recur; P.Calls; P.Results_nil; P.Results_cons]);
      check "asking for the bind law it lacks breaks the caller's precondition, not a search"
        (match P.find entry P.Bind with _ -> false | exception Invalid_argument _ -> true));
  run "the model is checked by its shapes" (fun () ->
      check "the source type is a computation datatype"
        (refused "three constructors" (header ^ recursion ~source:"sum α β" ()));
      check "the source type is generic in both parameters"
        (refused "two distinct type variables" (header ^ recursion ~source:"computation α α" ()));
      check "the relation has the evaluation type"
        (refused "does not have its required type" (header ^ recursion ~relation:"call_results" ()));
      check "a law states evaluation"
        (refused "does not mention Language.Extraction.Recursion.evaluates" (header ^ recursion ~return:"Data.List.Basic.append_nil" ()));
      check "a law states its own constructor"
        (refused "does not mention Language.Extraction.Recursion.Return" (header ^ recursion ~return:"evaluates_recur_iff" ()));
      check "both results laws are written"
        (refused "results" (header ^ recursion ~results:"call_results_nil_iff" ()));
      check "a model has no class context"
        (refused "no class context" (header ^ recursion ~source:"Foundations.DecidableEquality.eq α ⇒ computation α β" ())));
  run "a branching model is a second kind, told apart by its laws" (fun () ->
      let checked = loaded_entry (load (header ^ branching ())) in
      let named name = List.find_opt (fun (entry : P.branching) -> Ident.to_string entry.name = name)
          (List.filter_map P.project_branching (Target_mapping_registry.entries (Theory.environment checked.theory).target_mappings)) in
      let model name = "Language.Extraction.Recursion." ^ name in
      check "the library's own branching model is imported with its theory"
        (Option.is_some (named (model "branching_model")));
      let entry = match named "RecursionMappingExample.branching" with
        | Some entry -> entry | None -> failwith "the example declares a branching model" in
      check "the constructors come from its declaration, in order"
        (entry.computation = model "branching" && entry.settle = model "Settle" && entry.branch = model "Branch");
      check "both laws are bound in order" (List.map (fun (law : P.law) -> Ident.to_string law.fact) entry.laws
          = List.map model ["branch_evaluates_settle_iff"; "branch_evaluates_branch_iff"]);
      check "a branching model is no finite model"
        (not (List.exists (fun (entry : P.entry) -> Ident.to_string entry.name = "RecursionMappingExample.branching")
                (entries checked.theory)));
      check "the package revalidates in its signature"
        (try P.validate_branching (Theory.signature checked.theory) entry; true with Refusal.Refused _ -> false);
      check "a branching model has no return law to find"
        (match P.find_branching entry P.Return with _ -> false | exception Invalid_argument _ -> true));
  run "the branching model is checked by its shapes" (fun () ->
      check "the relation has the branching evaluation type"
        (refused "does not have its required type" (header ^ branching ~relation:"evaluates" ()));
      check "the source type is generic in its three parameters"
        (refused "three distinct type variables" (header ^ branching ~source:"branching α β α" ()));
      check "a law states its own constructor"
        (refused "does not mention Language.Extraction.Recursion.Settle"
           (header ^ branching ~settle:"branch_evaluates_branch_iff" ())));
  finish ()
