open Libsail
open Ast
open Ast_util

module Questions = Map.Make (struct
  type t = n_constraint * n_constraint list * kind Ast_compare.Bindings.t

  let compare (goal, assumptions, abstract) (other_goal, other_assumptions, other_abstract) =
    let order = Ast_compare.NC.compare goal other_goal in
    if order <> 0 then order else
    let order = List.compare Ast_compare.NC.compare assumptions other_assumptions in
    if order <> 0 then order else
    Ast_compare.Bindings.compare Ast_compare.Kind.compare abstract other_abstract
end)

let answers = ref Questions.empty
let hits = ref 0
let misses = ref 0

let reset () =
  answers := Questions.empty;
  hits := 0;
  misses := 0

let prove position env question =
  (* Keep Sail's detailed diagnostics available when debugging a query. *)
  if !Constraint.opt_smt_verbose then Type_check.prove position env question else
  let open Type_check.Env in
  let (NC_aux (goal, _) as question) =
    constraint_simp (expand_constraint_synonyms env question) in
  match goal with
  | NC_true -> true
  | _ ->
      let assumptions = get_constraints env and abstract = get_abstract_typs env in
      let key = (question, assumptions, abstract) in
      match Questions.find_opt key !answers with
      | Some answer -> incr hits; answer
      | None ->
          incr misses;
          let answer = Type_check.prove_smt ~abstract ~assumptions question in
          answers := Questions.add key answer !answers;
          answer

let report () =
  Progress.report (Printf.sprintf "numeric proofs: %d reused, %d sent to Sail" !hits !misses)
