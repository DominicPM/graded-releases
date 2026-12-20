(** Compact input DAGs cannot bypass a quotation's expanded work bound. *)
open Graded
open Check
open Kernel

let () =
  run "ordinary substituted syntax passes without changing kernel inputs" (fun () ->
      let alpha = make_type_variable "quotation_alpha" in
      let input = make_variable ("quotation_value", alpha) in
      Quotation_bounds.check ~types:[prop_type, to_type_variable alpha] ~step:ignore [input];
      check "preflight never substitutes its source term" (type_equal (type_of input) alpha));
  run "compact shared type expansion is refused before instantiation" (fun () ->
      let leaf = make_type_variable "quotation_leaf" in
      let shared = ref leaf in
      for _ = 1 to 20 do shared := Syntax.make_function_type (!shared, !shared) done;
      let alpha = make_type_variable "quotation_alpha" in
      let root = make_variable ("quotation_value", alpha) in
      let visits = ref 0 in
      check "the expanded bound applies to a compact substituted type"
        (match Quotation_bounds.check ~limits:{Quotation_bounds.default_limits with nodes = 1000}
                 ~types:[!shared, to_type_variable alpha] ~step:(fun () -> incr visits) [root] with
         | () -> false | exception Quotation_bounds.Limit_exceeded _ -> !visits < 1100));
  run "simultaneous replacements do not recursively replace one another" (fun () ->
      let alpha = make_type_variable "quotation_alpha" and beta = make_type_variable "quotation_beta" in
      let root = make_variable ("quotation_value", alpha) in
      let visits = ref 0 in
      Quotation_bounds.check ~types:[beta, to_type_variable alpha; alpha, to_type_variable beta]
        ~step:(fun () -> incr visits) [root];
      check "cyclic substitution keys remain finite simultaneous data" (!visits < 50));
  run "substitution keys and labels have finite admission bounds" (fun () ->
      let alpha = to_type_variable (make_type_variable "quotation_alpha") in
      invalid_with "excess substitution count is rejected before comparing all keys"
        "more than 128 quotation type substitutions"
        (fun () -> Quotation_bounds.check ~types:(List.init 129 (fun _ -> prop_type, alpha)) ~step:ignore []);
      invalid_with "duplicate keys are rejected"
        "duplicate quotation type substitution"
        (fun () -> Quotation_bounds.check ~types:[prop_type, alpha; prop_type, alpha] ~step:ignore []);
      let oversized = make_type_variable (String.make 4096 'x') |> to_type_variable in
      check "an unused key cannot bypass the label bound"
        (match Quotation_bounds.check ~limits:{Quotation_bounds.default_limits with bytes = 128}
                 ~types:[prop_type, oversized] ~step:ignore [] with
         | () -> false | exception Quotation_bounds.Limit_exceeded _ -> true));
  run "cumulative measurements retain only immutable bounded accounting" (fun () ->
      let root = make_variable ("v", make_type_variable "t") in
      let limits = {Quotation_bounds.nodes = 3; depth = 8; bytes = 3} in
      let first = Quotation_bounds.measure ~limits ~step:ignore [root] in
      check "measured syntax reports its actual expanded size" (first.nodes_used = 2 && first.bytes_used = 2);
      check "another increment cannot reset node or byte allowances"
        (match Quotation_bounds.measure ~limits ~initial:first ~step:ignore [root] with
         | _ -> false | exception Quotation_bounds.Limit_exceeded _ -> true);
      check "a failed measurement leaves the original accounting reusable"
        (Quotation_bounds.measure ~limits ~initial:first ~step:ignore [] = first);
      check "smaller receiving depth bounds also constrain prior evidence"
        (match Quotation_bounds.measure ~limits:{limits with depth = 0} ~initial:first ~step:ignore [] with
         | _ -> false | exception Quotation_bounds.Limit_exceeded _ -> true));
  run "caller work and callback faults propagate" (fun () ->
      let root = make_variable ("quotation_value", prop_type) in
      let fault = Failure "quotation caller fault" in
      check "callback failure identity is unchanged"
        (match Quotation_bounds.check ~step:(fun () -> raise fault) [root] with
         | () -> false | exception error -> error == fault);
      check "even an empty optional preflight observes its caller"
        (match Quotation_bounds.check ~step:(fun () -> raise fault) [] with
         | () -> false | exception error -> error == fault);
      check "caller work exhaustion is not local admission failure"
        (match Quotation_bounds.check ~step:(fun () -> raise Work_budget.Exhausted) [root] with
         | () -> false | exception Work_budget.Exhausted -> true));
  finish ()
