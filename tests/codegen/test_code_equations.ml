(** Code equations: a proved equation registered with [[code]] replaces its
    constant's executable presentation, for kernel computation and code
    generation alike, and is refused unless its left side applies the
    constant to variables and constructor patterns. Code equations at one
    closed instance present a class-constrained constant only there. *)
open Graded
open Graded_codegen
open Check

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Problem.text problems))

let client = {|theory CodeClient where
open import Data.Boolean.Basic
open import Data.List.Basic
import Language.Extraction.Recursion

/// The elements of a list reversed onto an accumulator.
fun reverse_onto : list α → list α → list α where
  reverse_onto Nil acc = acc |
  reverse_onto (h # t) acc = reverse_onto t (h # acc)

/// Reversal by appending each head after the reversed tail.
fun backwards : list α → list α where
  backwards Nil = Nil |
  backwards (h # t) = backwards t ++ [h]

/// Reversing onto an accumulator appends it to the reversal.
lemma reverse_onto_backwards:
  shows reverse_onto xs acc = backwards xs ++ acc
by (induct xs arbitrary: acc) (auto simp: append_assoc)

/// Reversal computes in one pass through the accumulator.
lemma backwards_code [code]:
  shows backwards xs = reverse_onto xs Nil
by (simp add: reverse_onto_backwards)

/// Whether a list has a first element, stated by a witness that no
/// computation can find.
def inhabited : list α → prop where
  inhabited xs = (∃h t. xs = h # t)

/// A list has a first element when it is a cons.
lemma inhabited_code [code]:
  shows inhabited xs = (case xs of Nil ⇒ ⊥ | h # t ⇒ ⊤)
by (cases xs) (auto simp: inhabited.def)

/// A computation reads the code equations, not the definition.
lemma inhabited_singleton:
  shows inhabited [True]
by compute

/// The reversal computes through the accumulator.
lemma backwards_three:
  shows backwards [True; False; False] = [False; False; True]
by compute
|}

let instance_client = {|theory InstanceCode where
open import Data.Boolean.Basic
import Language.Extraction.Recursion

/// A shade, light or dark.
data shade = Light | Dark

/// Types with a value to fall back on.
class fallback α where
  /// The value to fall back on.
  default_value : α

/// The fallback of a shade is the dark one.
instance fallback shade where
  def default_value : shade where default_value = Dark
by truth

/// The fallback of a Boolean is false.
instance fallback bool where
  def default_value : bool where default_value = False
by truth

/// The fallback, specified by a property that presents no computation.
specification settled : fallback α ⇒ α → α where (settled x = default_value) = ⊤
  by (unique; (witness (λd : fallback α. λx : α. default_value) | intro); repeat (intro | ext); simp)

/// At shades, the settled value is the dark one.
lemma settled_shade [code]:
    fixes x : shade
    shows settled x = Dark
using settled.spec[of x]
by (simp add: fallback_shade.unfoldings)

/// The settled tone of a shade.
def tone : shade → shade where
  tone x = settled x

/// The settled flag of a Boolean, which no code equation presents.
def settled_flag : bool → bool where
  settled_flag b = settled b

/// A computation reads the instance code equations at shades.
lemma tone_light:
  shows tone Light = Dark
by compute
|}

let generate theory contexts ~profile root =
  let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///code.toml" ~version:0
      (Printf.sprintf "version = 1\ntheories = [\"InstanceCode\"]\nroots = [%S]\n[targets.test]\nprofile = %S\n"
         root profile))) in
  let plan = Plan.build ~registry:Backend.defaults ~profile ~contexts theory [root] in
  if not (Plan.successful plan) then failwith (Plan.text plan);
  let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
  if not (Generation.successful generated) then
    failwith (String.concat "\n" (List.map Problem.text generated.problems));
  String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
      if artifact.role = Native.Source then Some artifact.contents else None)
      (Option.get generated.candidate).artifacts)

let () =
  run "instance code equations present a constant at their instance only" (fun () ->
      let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "InstanceCode"
          instance_client in
      List.iter (fun profile ->
          let source = generate theory contexts ~profile "InstanceCode.tone" in
          check ("the tone is generated through the instance code equation:\n" ^ source)
            (contains source "Dark" && contains source "settled"))
        [Compatibility.ocaml.id; Compatibility.rust.id];
      let elsewhere = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
          ["InstanceCode.settled_flag"] in
      check ("another instance keeps the specification, which presents nothing:\n" ^ Plan.text elsewhere)
        (not (Plan.successful elsewhere)));
  run "instance code equations apply their constant to one closed instance" (fun () ->
      let refused = instance_client ^ {|
/// Not one instance: the equations apply the constant at two.
lemma settled_both [code]:
  shows settled Light = Dark ∧ settled True = False
using settled.spec[of Light] settled.spec[of True]
by (simp add: fallback_shade.unfoldings fallback_bool.unfoldings)
|} in
      match Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "InstanceCode" refused with
      | _ -> check "code equations at two instances are refused" false
      | exception Failure message ->
          check ("the constant and the rule are named: " ^ message)
            (contains message "the dictionaries of the code equations for InstanceCode.settled must be variables, \
                               or one closed instance for them all"));
  run "a computation and the generated code use a constant's code equations" (fun () ->
      let theory, contexts = Library_fixture.load_export (Foundation.create (Bootstrap.create ())) "CodeClient" client in
      let parsed = chosen (Profile.parse (Source.make ~uri:"memory:///code.toml" ~version:0
          (Printf.sprintf "version = 1\ntheories = [\"CodeClient\"]\nroots = [\"CodeClient.backwards\"]\n\
                           [targets.test]\nprofile = %S\n" Compatibility.ocaml.id))) in
      let plan = Plan.build ~registry:Backend.defaults ~profile:Compatibility.ocaml.id ~contexts theory
          ["CodeClient.backwards"] in
      if not (Plan.successful plan) then failwith (Plan.text plan);
      let generated = Generation.build ~registry:Backend.defaults ~target:(List.hd parsed.targets) theory plan in
      if not (Generation.successful generated) then
        failwith (String.concat "\n" (List.map Problem.text generated.problems));
      let source = String.concat "\n" (List.filter_map (fun (artifact : Native.artifact) ->
          if artifact.role = Native.Source then Some artifact.contents else None)
          (Option.get generated.candidate).artifacts) in
      check ("the reversal is generated through the accumulator:\n" ^ source)
        (contains source "let backwards xs = reverse_onto xs" && not (contains source "backwards t")));
  run "code equations must apply their constant to constructor patterns" (fun () ->
      let refused = {|theory CodeRefused where
open import Data.List.Basic

/// Reversal by appending each head after the reversed tail.
fun backwards : list α → list α where
  backwards Nil = Nil |
  backwards (h # t) = backwards t ++ [h]

/// Not a presentation: the left side applies the constant to an append.
lemma backwards_append [code]:
  shows backwards (xs ++ [x]) = x # backwards xs
by (induct xs) auto
|} in
      match Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "CodeRefused" refused with
      | _ -> check "a code equation on an append is refused" false
      | exception Failure message ->
          check ("the constant and the rule are named: " ^ message)
            (contains message "the left side of each code equation for CodeRefused.backwards must apply it to \
                               variables and constructor patterns"));
  finish ()
