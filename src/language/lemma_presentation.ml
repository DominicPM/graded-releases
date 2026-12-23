[@@@warning "+4"]

(** Lemmas as their authors presented them; see the interface. *)
open Kernel

type t = {
  fixed : term list;
  coherence : term list;
  assumptions : (string * term) list;
  conclusion : term;
  case_names : string list option;
}

let written_assumptions presentation =
  let continuations = Option.fold ~none:0 ~some:List.length presentation.case_names in
  List.filteri (fun index _ -> index < List.length presentation.assumptions - continuations) presentation.assumptions

(* The written assumptions, then the coherence premises, then the
   continuations of an [obtains] statement, which stay last. *)
let premises presentation =
  let written = List.length (written_assumptions presentation) in
  let assumptions = List.map snd presentation.assumptions in
  List.filteri (fun index _ -> index < written) assumptions @ presentation.coherence
  @ List.filteri (fun index _ -> index >= written) assumptions

let implied premises body = List.fold_right (fun premise rest -> Syntax.make_implication (premise, rest)) premises body

let make ?(fixed = []) ?(coherence = []) ?(assumptions = []) ?case_names body =
  (* Collecting through the implication puts a variable first met in an
     assumption before one first met in the conclusion, which is the order
     the reader met them in too. *)
  let presented = { fixed; coherence; assumptions; conclusion = body; case_names } in
  let statement = Statement.make ~fixed (implied (premises presented) body) in
  if List.is_empty fixed && List.is_empty coherence && List.is_empty assumptions then
    (* Nothing was presented, so nothing is fixed: the goal is the closed
       proposition, and the proof introduces its own variables, as a lemma
       that says only what it shows always has. *)
    { presented with conclusion = Statement.conclusion statement }
  else
    (* Naming one variable fixes them all. An assumption may mention a
       variable the author did not list, and quantifying that one inside the
       conclusion alone would not be the statement they wrote. *)
    { presented with fixed = fixed @ statement.parameters }

let proposition presentation =
  Syntax.make_iterated_forall (presentation.fixed, implied (premises presentation) presentation.conclusion)

let assumptions_bundle = "assms"

let assumption_facts assumptions =
  List.filter (fun (label, _) -> not (String.equal label assumptions_bundle)) assumptions
  @ List.map (fun (_, fact) -> assumptions_bundle, fact) assumptions
