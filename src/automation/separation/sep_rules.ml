[@@@warning "+4"]

(** The database of [sep] rules; see the interface. *)

open Kernel

type rule = { theorem : thm; hypothesis : string option; goal : string option }

(* The rules in the order they were added, newest first. *)
type t = rule list

let empty = []

let head atom =
  let operator, _ = Syntax.strip_applications atom in
  if Syntax.is_constant operator then Some (fst (Syntax.destruct_constant operator)) else None

let same a b = alpha_equal (conclusion a.theorem) (conclusion b.theorem)

let refuse message = Refusal.refuse ("sep: " ^ message)

(* Whether a side has an atom other than a variable the rule quantifies,
   applied or not: a side without one meets every atom. *)
let anchored bound atoms =
  List.exists (fun atom ->
      let operator, _ = Syntax.strip_applications atom in
      not (Syntax.term_member operator bound)) atoms

(* The variables a rule quantifies and its final conclusion, under any
   alternation of universals and side conditions, as a locale's rule
   exported over its instances has. *)
let rec strip term =
  match Syntax.strip_forall term with
  | [], body -> (match Syntax.strip_implications body with
      | [], final -> [], final
      | _, rest -> strip rest)
  | bound, body -> let more, final = strip body in bound @ more, final

let rule syntax theorem =
  let bound, final = strip (conclusion theorem) in
  let sides = List.find_map (fun vocabulary ->
      Option.map (fun (left, right) -> Sep_vocabulary.factors vocabulary left, Sep_vocabulary.factors vocabulary right)
        (Sep_vocabulary.entailment vocabulary final)) (Sep_vocabulary.registrations syntax) in
  match sides with
  | None -> refuse "a rule concludes an entailment of a registered separation logic, A ⊢ B, after its side conditions"
  | Some (hypothesis, goal) ->
      if not (anchored bound hypothesis || anchored bound goal) then
        refuse "a rule needs an atom, on one side or the other, that is not a variable it quantifies";
      let first atoms = match atoms with atom :: _ -> head atom | [] -> None in
      { theorem; hypothesis = first hypothesis; goal = first goal }

let add syntax database theorems =
  List.fold_left (fun database theorem ->
      let rule = rule syntax theorem in
      if List.exists (same rule) database then database else rule :: database) database theorems

let delete database theorems =
  List.filter (fun rule -> not (List.exists (fun theorem -> alpha_equal (conclusion theorem) (conclusion rule.theorem)) theorems))
    database

let clear _ = []

let rules database = List.rev database

let size = List.length

let candidates database ~hypothesis ~goal =
  let meets key = function None -> true | Some _ as head -> key = None || key = head in
  List.filter (fun rule -> meets rule.hypothesis hypothesis && meets rule.goal goal) (rules database)

let merge databases =
  List.fold_left (fun merged database ->
      List.fold_left (fun merged rule -> if List.exists (same rule) merged then merged else rule :: merged)
        merged (rules database)) [] databases

let difference left right = if left == right then [] else List.filter (fun rule -> not (List.exists (same rule) right)) left
