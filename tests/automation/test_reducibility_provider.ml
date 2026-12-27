(** The native provider of the reducibility search, and the kernel's check
    of what it proposes.

    For a small record of the configuration archive, the registration's
    provider was generated for its current search and proposes the
    certificate that the kernel computes by evaluating the search; the
    certificate is checked for the record's claim; and the checker,
    which alone decides a certificate, refuses the proposal once its
    extension table, its steps or a witness is taken away. *)
open Graded
open Check

let problems = {|theory ReducibilityProblems where
open import Combinatorics.Graph.RSST.Record.Basic
open import Combinatorics.Graph.RSST.Reducibility.Tait.Check
open import Combinatorics.Graph.RSST.Reducibility.Tait.Reflection
open import Data.List.Basic

/// Record 0.7322 of the archive, with a ring of six.
def small_record : rsst_configuration_record where
  small_record = mk_rsst_configuration_record
    [48; 46; 55; 51; 50; 50] 10 6 16 0 []
    [mk_rsst_adjacency_row 1 [2; 7; 10; 6]; mk_rsst_adjacency_row 2 [3; 8; 7; 1];
     mk_rsst_adjacency_row 3 [4; 8; 2]; mk_rsst_adjacency_row 4 [5; 9; 8; 3];
     mk_rsst_adjacency_row 5 [6; 10; 9; 4]; mk_rsst_adjacency_row 6 [1; 10; 5];
     mk_rsst_adjacency_row 7 [2; 8; 9; 10; 1]; mk_rsst_adjacency_row 8 [2; 3; 4; 9; 7];
     mk_rsst_adjacency_row 9 [8; 4; 5; 10; 7]; mk_rsst_adjacency_row 10 [9; 5; 6; 1; 7]] []

/// The certificate without its extension table.
fun without_table : list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) →
    list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) where
  without_table (table, steps) = ([], steps)

/// The certificate without its first step.
fun without_first_step : list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) →
    list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) where
  without_first_step (table, steps) = (table, tail steps)

/// The certificate whose steps name no witness.
fun without_witnesses : list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) →
    list (list ℕ) × list (list ℕ × ℕ × list (list ℕ)) where
  without_witnesses (table, steps) = (table, [(word, label, []) | (word, label, witnesses) ← steps])
|}

(* The imports come from the library's checked theory images, so that only
   theories changed since the last run are checked again. *)
let theory = (snd (Library_fixture.load_with (Foundation.create (Bootstrap.create ())) "ReducibilityProblems" problems)).theory

let environment () =
  let control = Search_control.start Search_control.default in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

let constant name = Kernel.make_constant (Theory.signature theory) ("ReducibilityProblems." ^ name, [])
let problem = constant "small_record"
let goal = Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term

let entry = match Reflection_registry.find (Theory.reflections theory)
                    (Ident.of_string "Combinatorics.Graph.RSST.Reducibility.Tait.Reflection.rsst_records") with
  | Some entry -> entry
  | None -> failwith "no registration of the configuration records"

let procedure = Reflection_registry.procedure entry
let search = Reflection_registry.term entry "search"
let claim = {goal with w = Kernel.make_application (Reflective.interpretation procedure, problem)}

let evaluated environment term =
  Syntax.right_side (Kernel.conclusion (Computation.evaluate (Computation.evaluator environment goal []) term))

(* The kernel's decision of a certificate, as the method reaches it. *)
let decided environment certificate =
  match Reflective.reconstruct environment procedure
          {Reflective.problem; certificate; reification = Conversion.reflexive claim.w} claim with
  | theorem -> Ok theorem
  | exception Refusal.Refused {reason; _} -> Error reason

let proposed environment =
  match Native_search.propose ~allowance:Computation.default_limit ~accept:Fun.id environment goal ~search problem with
  | Proposed (certificate, _) -> certificate
  | Unregistered -> failwith "no provider is registered"
  | Unavailable reason | Exhausted reason | Refused reason | Stale reason -> failwith reason

let () =
  Native_providers.install ();
  run "the native provider was generated for the current search" (fun () ->
      check_eq "the provider is current; docs/contributing.md says how to regenerate a stale export"
        ~show:(Option.value ~default:"current") None (Native_search.stale (environment ()) ~search));
  run "the native certificate is the kernel's" (fun () ->
      let environment = environment () in
      check "the certificates agree"
        (Kernel.alpha_equal (proposed environment) (evaluated environment (Kernel.make_application (search, problem)))));
  run "the kernel decides every certificate, whatever proposed it" (fun () ->
      let environment = environment () in
      let certificate = proposed environment in
      (match decided environment certificate with
       | Ok _ -> ()
       | Error reason -> check ("the checker accepts the proposed certificate: " ^ reason) false);
      List.iter (fun change ->
          let changed = evaluated environment (Kernel.make_application (constant change, certificate)) in
          check ("the checker refuses the certificate " ^ change) (Result.is_error (decided environment changed)))
        ["without_table"; "without_first_step"; "without_witnesses"]);
  finish ()
