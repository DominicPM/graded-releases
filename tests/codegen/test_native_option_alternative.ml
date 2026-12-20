(** The alternative of two native options, bound by its short-circuit law,
    evaluates its second operand only when the first is absent. *)
open Graded
open Graded_codegen
open Check

let chosen = function Ok value -> value | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))
let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "NativeOptionAlternative" {|theory NativeOptionAlternative where
open import Data.Boolean.Basic
open import Data.List.Basic
open import Data.Maybe.Basic
open import Data.Maybe.Combination
import Language.Extraction.Mappings.Boolean
import Language.Extraction.Mappings.List
import Language.Extraction.Recursion

def alternative_law : (maybe α → maybe α → maybe α) → prop where
  alternative_law choose =
    ((∀b. choose Nothing b = b) ∧ (∀x b. choose (Just x) b = Just x))

lemma maybe_or_else:
  shows alternative_law or_else
by (simp add: alternative_law.def)

native_mapping chosen_option : maybe α where
  option Nothing Just
  or_else maybe_or_else
  target rust option
  target ocaml option

def fallback : maybe bool → bool → maybe bool where
  fallback first b = or_else first (Just b)

fun branching : list bool → maybe bool where
  branching [] = Nothing |
  branching (b # bs) = or_else (Just b) (or_else (branching bs) (branching bs))
|}

(* [branching] calls itself twice in the fallback of a present option: on a
   list of 64 entries, an eager fallback makes 2^64 calls, and a lazy one
   none. *)
let roots = ["NativeOptionAlternative.fallback"; "NativeOptionAlternative.branching"]
let candidate backend =
  let profile = if backend = "rust" then Compatibility.rust.id else Compatibility.ocaml.id in
  let configuration = chosen (Profile.parse (Source.make ~uri:"memory:///native-option-alternative.toml" ~version:0
      (Printf.sprintf {|version = 1
theories = ["NativeOptionAlternative"]
roots = [%s]
mappings = ["Language.Extraction.Mappings.Boolean.boolean", "Language.Extraction.Mappings.List.list", "NativeOptionAlternative.chosen_option"]
[targets.native]
profile = %S
|} (String.concat ", " (List.map (Printf.sprintf "%S") roots)) profile))) in
  let mappings, target = chosen (Mapping_configuration.assemble ~backend theory (List.hd configuration.targets)) in
  let plan = Plan.build ~mappings ~registry:Backend.defaults ~profile ~contexts theory roots in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let result = Generation.build ~registry:Backend.defaults ~target theory plan in
  if not (Generation.successful result) then failwith (String.concat "\n" (List.map Problem.text result.problems));
  Option.get result.candidate

let source (candidate : Native.candidate) =
  (List.find (fun (artifact : Native.artifact) -> artifact.role = Source) candidate.artifacts).contents
let contains text part =
  let rec from at = at + String.length part <= String.length text
                    && (String.sub text at (String.length part) = part || from (at + 1)) in
  from 0

let () =
  run "a bound OCaml alternative evaluates its fallback only when the first option is absent" (fun () ->
      let candidate = candidate "ocaml" in
      check "the alternative is no call of the source function" (not (contains (source candidate) "or_else"));
      Native_client.ocaml ~client:{|let () =
  assert (fallback None true = Some true && fallback (Some false) true = Some false);
  assert (branching [] = None);
  assert (branching (List.init 64 (fun index -> index mod 2 = 0)) = Some true)|} candidate);
  run "a bound Rust alternative evaluates its fallback only when the first option is absent" (fun () ->
      let candidate = candidate "rust" in
      check "the alternative is no call of the source function" (not (contains (source candidate) "or_else"));
      Native_client.rust ~external_client:true ~client:{|use std::collections::VecDeque;
fn main() {
    assert!(fallback(None, true) == Some(true) && fallback(Some(false), true) == Some(false));
    assert!(branching(VecDeque::new()) == None);
    assert!(branching((0..64).map(|index| index % 2 == 0).collect()) == Some(true));
}|} candidate);
  finish ()
