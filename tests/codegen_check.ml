(* Helpers for the tests of the code generator. *)

let chosen = function
  | Ok value -> value
  | Error problems -> failwith (String.concat "\n" (List.map Graded_codegen.Problem.text problems))
