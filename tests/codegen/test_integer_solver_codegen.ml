(** Generated all-variable integer search and tree replay remain checked-source exact. *)
open Graded_codegen
open Check

let contains text part =
  let rec search index = index + String.length part <= String.length text &&
    (String.sub text index (String.length part) = part || search (index + 1)) in
  search 0

let () =
  (* The library this loads may prove with the export being compared. *)
  Graded.Native_search.tolerate_stale_exports ();
  run "integer search is the current checked OCaml export" (fun () ->
      let generated = Solver_exports.integers () in
      if not (Generation.successful generated) then
        failwith (let recursion = match generated.functional with
          | None -> []
          | Some source -> List.map (fun (constant, problems) ->
              Symbol_reference.name constant ^ ": " ^
              String.concat "; " (List.map Problem.text problems))
              source.recursion_problems in
          String.concat "\n" (recursion @ List.map Problem.text generated.problems));
      let candidate = Option.get generated.candidate in
      Solver_exports.compare_checked_generation ~test:"test_integer_solver_codegen"
        "integers" generated;
      let source = (List.find (fun (artifact : Native.artifact) ->
          artifact.role = Source) candidate.artifacts).contents in
      check "generated recursion charges scoped work"
        (contains source "Solver_control.step");
      check "integer search maps only reached division operations"
        (contains source "floored_quotient_integer" &&
         not (contains source "euclidean_quotient_integer") &&
         not (contains source "euclidean_remainder_integer"));
      Native_client.exact_ocaml
        ~client:{|open Graded
open Algebra.LinearInequalities.Sparse.Certificate
open Algebra.LinearInequalities.Integer.Search.Result
let n = Graded_rational.natural_of_small
let z = Z.of_int
let row terms bound = {form = List.map (fun (variable, coefficient) ->
    n variable, z coefficient) terms; strict = false; bound = z bound}
let limits unary pugh_cases pugh_constraints dark_pairs dark_rows real branch =
  {Algebra.LinearInequalities.Integer.Search.Driver.unary_fuel = n unary; pugh_cases = n pugh_cases;
   pugh_constraints = n pugh_constraints; dark_pair_fuel = n dark_pairs;
   dark_table_rows = n dark_rows; real_fuel = n real;
   branch_elimination_fuel = n branch}
let automatic_limits = limits 0 1 2 0 0 2 2
let automatic_rows = [row [0, 2] 1; row [0, -2] (-1)]
let with_generated ?(ceiling = 20_000) action =
  let calls = ref 0 in
  let step () = incr calls in
  let result = Solver_control.with_charge ~charge:(fun steps -> calls := !calls + steps) (fun () ->
      Graded_rational.with_limits ~max_bits:4096 ~max_intermediate_bits:8193
        ~step action) in
  assert (!calls > 0);
  assert (!calls <= ceiling);
  result
let refuted ?ceiling limits variables rows =
  with_generated ?ceiling (fun () ->
    match search_natural limits (List.map n variables) rows with
    | Refuted tree -> assert (check_tree_natural rows tree); tree
    | Satisfiable _ | GaveUp -> assert false)
let () =
  (match search_natural automatic_limits [n 0] automatic_rows with
   | _ -> assert false
   | exception Invalid_argument _ -> ());
  (* The strict lower bound on y forces a second visit to y <= 2x. *)
  let rows = [row [1, 1; 0, -2] 0; {(row [1, -1] 0) with strict = true}] in
  with_generated (fun () ->
      assert (not (model_natural (n 2) (n 2) rows));
      assert (model_natural (n 3) (n 2) rows);
      assert (not (model_natural (n 8) (n 1) automatic_rows)));
  (* Real-shadow elimination alone refutes x <= 0 and x >= 1. *)
  ignore (refuted (limits 0 0 0 0 0 2 2) [0]
    [row [0, 1] 0; row [0, -1] (-1)]);
  (* The pair budget rules out the full product even after pruning.
     After discarding the weaker first row, substitute x = y and
     replay the certificate against the original row indices. *)
  ignore (refuted (limits 0 0 0 0 0 2 0) [0; 1]
    [row [0, -1] 3; row [0, 1; 1, -1] 0; row [0, -1] (-1);
     row [0, -1; 1, 1] 0; row [0, 1] 0]);
  (* The driver, not the caller, chooses the unary integer split. *)
  ignore (refuted automatic_limits [0] automatic_rows);
  (* With branching disabled, eliminate the pivot in 3x + 5y = 1.
     The two halves of the equation have different source indices. *)
  ignore (refuted ~ceiling:100_000 (limits 0 0 0 0 0 4 0) [0; 1]
    [row [0, 3; 1, 5] 1; row [1, 1] 0;
     row [0, -3; 1, -5] (-1); row [1, -1] 0]);
  (* The all-variable Pugh path chooses its multivariable expression and
     returns a tree whose every leaf replays against the original rows. *)
  let multivariable =
    [row [0, 2; 1, 1] 1; row [0, -2; 1, -1] (-1);
     row [1, 1] 0; row [1, -1] 0] in
  ignore (refuted ~ceiling:150_000 (limits 0 1 4 0 0 0 8) [1; 0] multivariable);
  (* When ordinary Pugh elimination exceeds the branch bound, the checked
     combined grey-plus-dark tree completes the same source refutation. *)
  let dark =
    [row [0, -2; 1, -1] 0; row [0, 2; 1, 1] 1;
     row [0, 2; 1, 1] (-1)] in
  ignore (refuted ~ceiling:50_000 (limits 0 1 3 2 6 0 3) [0] dark);
  (* Every bounded lower family contributes a grey chain to one shared checked
     dark leaf, rather than silently selecting only the first family. *)
  let dark_families =
    [row [0, 2; 1, 1] 1; row [0, -2; 1, -1] (-1);
     row [0, -3; 1, -1] (-1); row [1, 1] 0; row [1, -1] 0] in
  ignore (refuted ~ceiling:300_000 (limits 0 2 5 2 20 0 50) [1; 0] dark_families);
  (* Exhausting a named cap is a checked failure to decide, never a proof. *)
  let capped = [row [0, -1] 0; row [0, 1] 2] in
  match with_generated (fun () ->
      search_natural (limits 1 1 2 0 0 2 2) [n 0] capped) with
  | GaveUp -> ()
  | Refuted _ | Satisfiable _ -> assert false
|} candidate);
  finish ()
