(** Overlapping pattern equations are completed into disjoint instances, within
    a budget and a stated limit on their number. *)
open Graded
open Check

let enumeration name count = Printf.sprintf "data %s = %s\n" name
    (String.concat " | " (List.init count (fun index -> Printf.sprintf "%s%d" (String.capitalize_ascii name) index)))

let theory = (Library_fixture.load_text (Foundation.create (Bootstrap.create ())) "Completion" (
    "theory Completion where\nopen import Arithmetic.Natural.Basic\nopen import Data.Boolean.Basic\n\n" ^
    "/// Three colours.\ndata colour = Red | Green | Blue\n\n" ^
    "/// A constant of two colours.\ndef paint : colour → colour → bool where paint x y = True\n\n" ^
    "/// A constant of three colours.\ndef tint : colour → colour → colour → bool where tint x y z = True\n\n" ^
    "/// Overlapping in two columns: the second clause meets the first only at one vector.\n" ^
    "lemma paint_overlap:\n  shows (∀y. paint Red y = True) ∧ (∀x. paint x Green = True) ∧ (∀x y. paint x y = True)\nby (simp add: paint.def)\n\n" ^
    "/// Overlapping in three columns.\n" ^
    "lemma tint_overlap:\n  shows (∀y z. tint Red y z = True) ∧ (∀x z. tint x Green z = True) ∧ (∀x y. tint x y Blue = True) ∧ (∀x y z. tint x y z = True)\nby (simp add: tint.def)\n\n" ^
    "/// Disjoint clauses.\n" ^
    "lemma paint_disjoint:\n  shows (∀y. paint Red y = True) ∧ (∀y. paint Green y = True) ∧ (∀y. paint Blue y = True)\nby (simp add: paint.def)\n\n" ^
    "/// A guarded clause that is not an equation.\n" ^
    "lemma paint_guarded:\n  shows (∀x y. paint x y = True) ∧ (∀x y. x = Red ⇒ paint x y = True)\nby (simp add: paint.def)\n\n" ^
    "/// A numeral facing a variable is not split.\n" ^
    "def nonzero : ℕ → bool where nonzero n = True\n\n" ^
    "lemma nonzero_overlap:\n  shows nonzero 0 = True ∧ (∀n. nonzero n = True)\nby (simp add: nonzero.def)\n\n" ^
    String.concat "\n" (List.map (fun count ->
        let name = Printf.sprintf "level%d" count in
        enumeration name count ^
        Printf.sprintf "def pick%d : %s → bool where pick%d x = True\n" count name count ^
        Printf.sprintf "lemma pick%d_overlap:\n  shows pick%d %s0 = True ∧ (∀x. pick%d x = True)\nby (simp add: pick%d.def)\n" count count
          (String.capitalize_ascii name) count count) [10; 20; 40]))).theory

let syntax = Theory.syntax theory
let equations name = (Theory.fact theory (Ident.of_string ("Completion." ^ name))).theorems
let completed ?control ?limit name = Extraction_proof.complete_equations ?control ?limit syntax (equations name)
let refused = function Refusal.Refused _ -> true | _ -> false

let () =
  run "overlapping clauses of several columns become disjoint instances" (fun () ->
      let result = completed "paint_overlap" in
      check_eq "the first clause, then the instances of the second and third that it does not cover" ~show:string_of_int 7 (List.length result);
      check "completion is idempotent: the instances overlap nothing"
        (let again = Extraction_proof.complete_equations syntax result in again == result);
      let result = completed "tint_overlap" in
      (* The instances partition the 27 argument vectors; each of the first three clauses overlaps those before it. *)
      check "three columns complete to more clauses than were stated" (List.length result > 4);
      check "and are disjoint" (let again = Extraction_proof.complete_equations syntax result in again == result));
  run "equations that need no completion are returned as they are" (fun () ->
      let stated = equations "paint_disjoint" in
      check "disjoint clauses" (Extraction_proof.complete_equations syntax stated == stated);
      let stated = equations "paint_guarded" in
      check "a statement that is not an unconditional equation leaves them all unchanged"
        (Extraction_proof.complete_equations syntax stated == stated);
      let stated = equations "nonzero_overlap" in
      check "a numeral facing a variable is not split, so the overlap stays"
        (Extraction_proof.complete_equations syntax stated == stated));
  run "the expansion is bounded" (fun () ->
      (* Twelve instances are split off, five of which an earlier equation covers. *)
      check "more instances than the limit are refused"
        (match completed ~limit:11 "paint_overlap" with _ -> false | exception exn -> refused exn);
      check "exactly the limit is accepted" (List.length (completed ~limit:12 "paint_overlap") = 7);
      check_eq "the default limit" ~show:string_of_int 4096 Pattern_match.expansion_limit;
      check "a step budget stops the work"
        (let control = Search_control.start {Search_control.default with max_steps = 5} in
         match completed ~control "tint_overlap" with _ -> false | exception Search_control.Resource_limit _ -> true));
  run "a catch-all after one clause on a large enumeration costs time linear in its constructors" (fun () ->
      let steps count =
        let control = Search_control.start Search_control.default in
        let result = completed ~control (Printf.sprintf "pick%d_overlap" count) in
        check_eq "one instance for every other constructor" ~show:string_of_int count (List.length result);
        Search_control.used control in
      let ten = steps 10 and twenty = steps 20 and forty = steps 40 in
      check (Printf.sprintf "steps grow linearly (%d, %d, %d)" ten twenty forty)
        (twenty < 3 * ten && forty < 3 * twenty));
  finish ()
