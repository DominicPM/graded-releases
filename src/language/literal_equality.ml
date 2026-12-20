[@@@warning "+4"]

(** The equality test of literal patterns, read from the registered
    derivation of decidable equality; see the interface. *)

open Kernel
open Syntax

module Vocabulary = struct
  type t = {
    method_ : term;
    truth : term;
    falsity : term;
    conjunction : term;
    reflection : term;
    law : thm;
    truth_rule : thm;
    falsity_rule : thm;
    conjunction_rule : thm;
  }

  let encode vocabulary : Derivation_registry.bindings =
    { Derivation_registry.terms = [ "truth", vocabulary.truth; "falsity", vocabulary.falsity;
                                    "conjunction", vocabulary.conjunction; "reflection", vocabulary.reflection;
                                    "method", vocabulary.method_ ];
      facts = [ "truth", vocabulary.truth_rule; "falsity", vocabulary.falsity_rule;
                "conjunction", vocabulary.conjunction_rule; "reflection", vocabulary.law ] }

  let decode registration =
    let term = Derivation_registry.term registration and fact = Derivation_registry.fact registration in
    { method_ = term "method"; truth = term "truth"; falsity = term "falsity"; conjunction = term "conjunction";
      reflection = term "reflection"; law = fact "reflection"; truth_rule = fact "truth"; falsity_rule = fact "falsity";
      conjunction_rule = fact "conjunction" }
end

type t = {
  test : term;
  truth : term;
  falsity : term;
  reflection : term;
  law : thm;
  truth_reflects : thm;
  falsity_reflects : thm;
}

(** The test of one registration at [ty]: its method at [ty] applied to the
    dictionary resolved there, and its facts at that type. *)
let at syntax ~scope ty (registration : Derivation_registry.registration) =
  let {Vocabulary.method_; truth; falsity; reflection; law; truth_rule; falsity_rule; _} = Vocabulary.decode registration in
  let dictionary_type, rest = destruct_function_type (type_of method_) in
  let parameter = to_type_variable (fst (destruct_function_type rest)) in
  match Dictionary.resolve syntax ~scope (substitute_types [ ty, parameter ] dictionary_type) with
  | Error _ -> None
  | Ok dictionary ->
      let test = make_application (instantiate [ ty, parameter ] method_, dictionary) in
      let law = match strip_forall (conclusion law) with
        | _ :: x :: _, _ -> Logic.specialise dictionary (instantiate_type_variables [ ty, to_type_variable (type_of x) ] law)
        | _ -> invalid_arg "Literal_equality: the reflection law quantifies no dictionary and values" in
      Some { test; truth; falsity; reflection; law; truth_reflects = truth_rule; falsity_reflects = falsity_rule }

let handler = "structural_equality"

let rec show_type ty =
  let atomic ty =
    if is_type_application ty && snd (destruct_type ty) <> [] then "(" ^ show_type ty ^ ")" else show_type ty in
  if not (is_type_application ty) then destruct_type_variable ty
  else match destruct_type ty with
    | "fun", [ domain; range ] -> atomic domain ^ " → " ^ show_type range
    | name, arguments -> String.concat " " (Ident.basename (Ident.of_string name) :: List.map atomic arguments)

let registrations (syntax : Syntax_context.t) =
  List.filter (fun (registration : Derivation_registry.registration) ->
      registration.handler = handler && Option.is_some registration.type_class)
    (Derivation_registry.registrations syntax.derivations)

let method_ syntax =
  match registrations syntax with
  | registration :: _ -> Some (fst (destruct_constant (Vocabulary.decode registration).Vocabulary.method_))
  | [] -> None

let find (syntax : Syntax_context.t) ?(scope = []) ty =
  let registrations = registrations syntax in
  let shown = show_type ty in
  match List.find_map (at syntax ~scope ty) registrations with
  | Some test -> Ok test
  | None -> (
      match registrations with
      | [] -> Error ("literal patterns at " ^ shown ^ " need decidable equality: import the theory that registers its derivation")
      | registration :: _ ->
          let class_ = Option.fold ~none:"" ~some:Ident.basename registration.type_class in
          Error ("literal patterns at " ^ shown ^ " need an `" ^ class_ ^ "` instance"))
