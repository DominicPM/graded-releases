(** Comprehension containers: a comprehension of a certified type whose
    predicate is invariant under the host's map adopts its operations
    through its representation, becomes a registered container, and can
    then hold a nested datatype; and the refusals. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base, imports = match Library_fixture.load_all (Foundation.create bootstrap)
                              [ "Function.Basic"; "Relation.Basic"; "Data.List.Basic"; "Data.List.Relation"; "Data.List.Container";
                                "Logic.FirstOrder.Signature" ] with
  | base :: imports -> base, imports
  | [] -> assert false

(* Membership, universal predicate and relation lift of application
   packages, through their arguments. *)
let operations = {|theory Example where

open Function.Basic
open Relation.Basic

def application_member : β → Logic.FirstOrder.Signature.application σ β → prop where
  application_member y input = Data.List.Basic.member y (Logic.FirstOrder.Signature.application_arguments input)

def application_all : (β → prop) → Logic.FirstOrder.Signature.application σ β → prop where
  application_all P input = Data.List.Basic.all P (Logic.FirstOrder.Signature.application_arguments input)

def application_related : (β → β → prop) → Logic.FirstOrder.Signature.application σ β →
    Logic.FirstOrder.Signature.application σ β → prop where
  application_related R input other =
    (Logic.FirstOrder.Signature.application_symbol input = Logic.FirstOrder.Signature.application_symbol other
     ∧ Data.List.Relation.related R (Logic.FirstOrder.Signature.application_arguments input)
         (Logic.FirstOrder.Signature.application_arguments other))

|}

let bindings = {|deriving (map, member, every, related) for Logic.FirstOrder.Signature.application where
  map = Logic.FirstOrder.Signature.map_application,
  member = application_member,
  every = application_all,
  related = application_related
using Logic.FirstOrder.Signature.map_application.spec Logic.FirstOrder.Signature.application_symbol.def
  Logic.FirstOrder.Signature.application_arguments.def application_member.def application_all.def
  application_related.def|}

let checked text = check_document ~imports base (operations ^ text)

let refused name expected text = fails_reporting name expected (fun () -> success (checked text))

let interfaces theory = List.length (Container_interface_registry.entries (Theory.environment theory).container_interfaces)

let fact theory name = Option.map (fun (fact : Theory.fact) -> fact.theorems) (Theory.find_fact theory (Ident.of_string name))

let shown theory theorem =
  String.concat " " (List.filter (( <> ) "") (List.map String.trim (String.split_on_char '\n'
    (Printer.string_of_term (Printer.options (Theory.syntax theory)) (Kernel.conclusion theorem)))))

let () =
  run "a comprehension invariant under its host's map is a container" (fun () ->
      let before = interfaces (success (checked "")).theory in
      let theory = (success (checked (bindings ^ {|
by (simp add: Data.List.Basic.length_map)

/// First-order terms over application packages, without a well-formedness
/// hypothesis.
data term φ α = Variable α | Function (Logic.FirstOrder.Signature.application φ (term φ α))

fun rename : (α → β) → term φ α → term φ β where
  rename g (Variable x) = Variable (g x) |
  rename g (Function input) = Function (Logic.FirstOrder.Signature.map_application (rename g) input)
|}))).theory in
      check "the comprehension's container interface is registered" (interfaces theory = before + 1);
      (match fact theory "Example.term.induct" with
       | Some [ induct ] ->
           check_eq "induction assumes the property of every argument" ~show:Fun.id
             ("∀(p : Example.term φ α → prop). (∀(x1 : α). p (Example.Variable x1)) ∧ "
              ^ "(∀(u1 : Logic.FirstOrder.Signature.application φ (Example.term φ α)). Example.application_all p u1 ⇒ "
              ^ "p (Example.Function u1)) ⇒ (∀(d : Example.term φ α). p d)")
             (shown theory induct);
           check "induction is intuitionistic" (closed_constructive induct)
       | _ -> check "the nested datatype is declared" false);
      (match fact theory "Example.rename.simps" with
       | Some (_ :: _ as equations) ->
           check "renaming recurses through the comprehension's map" (List.for_all closed_constructive equations)
       | _ -> check "renaming is defined" false));
  run "refusals" (fun () ->
      refused "a comprehension's request without a proof" "invariant under its host's map" bindings;
      refused "a comprehension's operations requested apart" "ask for all four"
        ({|deriving (map) for Logic.FirstOrder.Signature.application where
  map = Logic.FirstOrder.Signature.map_application
using Logic.FirstOrder.Signature.map_application.spec
by (simp add: Data.List.Basic.length_map)|});
      refused "a proof given for a datatype" "only a comprehension type's derivations take a proof"
        ({|data box α = Box α

deriving (map) for box
by (simp add: Data.List.Basic.length_map)|});
      (* A comprehension's lift is not proved exact, and the refusal of a
         lift through it says so rather than only that it is missing. *)
      refused "a relation lift through a comprehension"
        "which has no relation lift proved exact: the relation lift of a comprehension is not proved exact"
        (bindings ^ {|
by (simp add: Data.List.Basic.length_map)

data term φ α = Variable α | Function (Logic.FirstOrder.Signature.application φ (term φ α))
  deriving (map, related)
|}));
  finish ()
