(* Discrimination nets answer every pattern that matches, in the patterns'
   order, and a net changed by a pattern added first or by patterns removed
   answers as the net built afresh of the changed list does. *)

open Graded
open Check

(* Terms over a binary [f], a unary [g] and the leaves [a] and [b], free
   variables all; in a pattern, [x] and [y] match anything. *)
let rec random_text state depth =
  match if depth = 0 then Random.State.int state 2 else Random.State.int state 4 with
  | 0 -> if Random.State.bool state then "a" else "b"
  | 1 -> if Random.State.bool state then "a" else "b"
  | 2 -> "(g " ^ random_text state (depth - 1) ^ ")"
  | _ -> "(f " ^ random_text state (depth - 1) ^ " " ^ random_text state (depth - 1) ^ ")"

(* A pattern's subterms are replaced, at random, by a pattern variable. *)
let rec random_pattern state depth =
  if Random.State.int state 4 = 0 then (if Random.State.bool state then "x" else "y")
  else match if depth = 0 then Random.State.int state 2 else Random.State.int state 4 with
    | 0 | 1 -> if Random.State.bool state then "a" else "b"
    | 2 -> "(g " ^ random_pattern state (depth - 1) ^ ")"
    | _ -> "(f " ^ random_pattern state (depth - 1) ^ " " ^ random_pattern state (depth - 1) ^ ")"

let term text = Parser.parse_term Logical_syntax.initial text

let pattern_variable tm = match tm with
  | Kernel.Variable {var_name = "x" | "y"; _} -> true
  | Kernel.Variable _ | Kernel.Constant _ | Kernel.Application _ | Kernel.Abstraction _ -> false

(* Whether [pattern] matches [tm], each pattern variable anything; the net
   does not read whether two occurrences of one variable agree, so neither
   does this. *)
let rec matches pattern tm =
  pattern_variable pattern
  || match Syntax.strip_applications pattern, Syntax.strip_applications tm with
  | (Kernel.Variable {var_name; _}, arguments), (Kernel.Variable {var_name = other; _}, arguments') ->
      String.equal var_name other && List.compare_lengths arguments arguments' = 0
      && List.for_all2 matches arguments arguments'
  | _ -> false
[@@warning "-4"]

let path pattern = Rule_index.path ~star:(fun ~root:_ tm -> pattern_variable tm) pattern

let candidates net tm = Rule_index.candidates ~wild:(fun _ -> false) net tm

let show indices = String.concat " " (List.map string_of_int indices)

let () =
  run "a net answers every matching pattern in the patterns' order" (fun () ->
      let state = random_state [| 20261224; 1 |] in
      for _ = 1 to 200 do
        let patterns = List.init (1 + Random.State.int state 12) (fun index -> index, term (random_pattern state 3)) in
        let net = Rule_index.build (List.map (fun (index, pattern) -> path pattern, index) patterns) in
        let tm = term (random_text state 4) in
        let answered = candidates net tm in
        let matching = List.filter_map (fun (index, pattern) -> if matches pattern tm then Some index else None) patterns in
        check ("every matching pattern is answered: " ^ show matching ^ " within " ^ show answered)
          (List.for_all (fun index -> List.mem index answered) matching);
        check ("the answer keeps the patterns' order: " ^ show answered) (List.sort Int.compare answered = answered)
      done);
  run "a pattern added first, or patterns removed, answer as a net built afresh" (fun () ->
      let state = random_state [| 20261224; 2 |] in
      for _ = 1 to 200 do
        let patterns = List.init (1 + Random.State.int state 12) (fun index -> index, term (random_pattern state 3)) in
        let entries = List.map (fun (index, pattern) -> path pattern, index) patterns in
        let first = term (random_pattern state 3) in
        let gone = List.filter (fun _ -> Random.State.int state 3 = 0) patterns in
        let removed = List.fold_left (fun net (index, pattern) -> Rule_index.remove net (path pattern) (Int.equal index))
            (Rule_index.build entries) gone in
        let kept = List.filter (fun (_, index) -> not (List.mem_assoc index gone)) entries in
        let prepended = Rule_index.prepend (Rule_index.build entries) (path first) (-1) in
        let rebuilt = Rule_index.build ((path first, -1) :: entries) in
        for _ = 1 to 5 do
          let tm = term (random_text state 4) in
          check_eq "a prepended pattern answers first, as in the net built afresh" ~show
            (candidates rebuilt tm) (candidates prepended tm);
          check_eq "removed patterns are no longer answered, and the rest keep their order" ~show
            (candidates (Rule_index.build kept) tm) (candidates removed tm)
        done
      done);
  finish ()
