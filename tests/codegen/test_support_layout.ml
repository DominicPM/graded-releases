(** The array and work hook support modules that a generated OCaml unit
    declares are laid out as ocamlformat lays them out, as the corpus gate
    requires of the whole unit, for every combination of the parts an
    export may use and for hook paths short enough to keep each line whole
    and long enough to break them. *)
open Graded_codegen
open Check

let rec subsets = function
  | [] -> [[]]
  | item :: rest -> let others = subsets rest in others @ List.map (List.cons item) others

(* The arrays' step hooks: none, the work hook's own, and a path that breaks
   the lines calling it. *)
let steps = [None; Some "Work_hook.step"; Some "A_rather_long_module_name.With_a_nested_module_too.step"]

let arrays =
  List.concat_map (fun step -> List.concat_map (fun reads -> List.concat_map (fun defaults ->
      let linear = Ocaml_array.implementation ?step ~reads ~defaults Ocaml_array.Linear in
      linear :: List.map (fun owned -> Ocaml_array.implementation ?step ~reads ~defaults ~owned Ocaml_array.Persistent)
        (subsets Ocaml_array.owned_items)) [false; true]) [false; true]) steps
  |> List.mapi (fun index text -> Printf.sprintf "array_%d.ml" index, text)

let interfaces = [
  "persistent.mli", Ocaml_array.interface Ocaml_array.Persistent;
  "linear.mli", Ocaml_array.interface Ocaml_array.Linear]

(* Hooks whose documentation fills differently, whose module path is long,
   and whose own name breaks the line that calls it. *)
let hooks = List.mapi (fun index hook -> Printf.sprintf "hook_%d.ml" index, Ocaml_step.implementation ~hook)
    ["C.step"; "Solver_control.step"; "Budget.Work.tick"; "A_rather_long_module_name.With_a_nested_module_too.step";
     "Control.a_step_function_whose_name_alone_is_too_long_for_the_line_that_calls_it"]

(* Each module is a file of its own, which ends with a newline. *)
let () =
  run "the array and work hook support modules are ocamlformat's fixed points" (fun () ->
      Native_client.formatted (List.map (fun (name, text) -> name, text ^ "\n") (arrays @ interfaces @ hooks)));
  finish ()
