[@@@warning "+4"]

open Graded
open Kernel

let charge control ?(types = []) terms =
  let rec walk = function
    | [] -> ()
    | `Type value :: pending ->
        Search_control.step control;
        walk (match value with
            | Type_variable _ -> pending
            | Type_application (_, arguments, _) -> List.map (fun argument -> `Type argument) arguments @ pending)
    | `Term value :: pending ->
        Search_control.step control;
        walk (match value with
            | Variable { var_ty = ty; _ } | Constant (_, ty) -> `Type ty :: pending
            | Application (operator, operand, _) -> `Term operator :: `Term operand :: pending
            | Abstraction (binder, operand, _) -> `Term (var_term binder) :: `Term operand :: pending) in
  walk (List.map (fun ty -> `Type ty) types @ List.map (fun term -> `Term term) terms)

let charge_theorems control theorems =
  charge control (List.concat_map (fun theorem ->
      conclusion theorem :: hypotheses theorem @ Kernel.context theorem) theorems)
