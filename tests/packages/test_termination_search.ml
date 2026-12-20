(** The call matrix of a definition that is not structurally recursive, and
    the lexicographic orders it admits. *)
open Graded
open Check
open Termination_search

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"] end)
let theory = Theory.import ~name:(Theory_name.of_string "SearchTest") Fixture.theory []
let theory = fst (Theory.apply theory (Command.Open (Ident.of_string "Data.List.Basic")))

(* The matrix of a function, read by the analysis its definition would use. *)
let matrix text =
  snd (Theory.run theory (fun environment ->
      let tuple = Theory.tuple theory in
      let analysis = match Parser.parse_command (Theory.syntax theory) ~scope:(Theory.scope theory) text with
        | Command.Match_function {spec; _} -> Well_founded_definition.analyse_match environment ~tuple spec
        | Command.Function {spec; _} -> Well_founded_definition.analyse environment ~tuple spec
        | _ -> failwith "expected a recursive function" in
      Termination_search.matrix environment ~tuple analysis))

let show_relation = function Less -> "<" | Equal -> "=" | Unknown -> "?"

let show_rows rows = String.concat " / " (List.map (fun row -> String.concat " " (List.map show_relation row)) rows)

let show_selection = function
  | None -> "none"
  | Some positions -> "[" ^ String.concat "; " (List.map string_of_int positions) ^ "]"

(* The matrix has the given rows, and the selection is the given one. *)
let expect name text rows selection =
  let matrix = matrix text in
  check_eq (name ^ ": matrix") ~show:show_rows rows (Array.to_list (Array.map Array.to_list matrix.entries));
  check_eq (name ^ ": selection") ~show:show_selection selection (select matrix);
  matrix

let () =
  run "a call two constructors deep is smaller" (fun () ->
      ignore (expect "course of values"
                "fun fib : nat → list nat where fib Zero = [] | fib (Suc Zero) = [Zero] | \
                 fib (Suc (Suc n)) = fib (Suc n) ++ fib n"
                [[Less]; [Less]] (Some [0])));
  run "a rebuilt argument is unchanged, at each argument in turn" (fun () ->
      ignore (expect "merge"
                "fun merge : list nat → list nat → list nat where merge [] ys = ys | merge xs [] = xs | \
                 merge (x # xs) (y # ys) = merge xs (y # ys) ++ merge (x # xs) ys"
                [[Less; Equal]; [Equal; Less]] (Some [0; 1])));
  run "an as-pattern is unchanged" (fun () ->
      ignore (expect "alias"
                "fun alias : list nat → list nat → list nat where alias [] ys = ys | alias ((x # xs) as whole) [] = whole | \
                 alias ((x # xs) as whole) (y # ys) = alias whole ys ++ alias xs (y # ys)"
                [[Equal; Less]; [Less; Equal]] (Some [0; 1])));
  run "a nested call is unknown where its result is passed" (fun () ->
      let matrix = expect "Ackermann"
          "fun ack : nat → nat → nat where ack Zero n = Suc n | ack (Suc m) Zero = ack m (Suc Zero) | \
           ack (Suc m) (Suc n) = ack m (ack (Suc m) n)"
          [[Less; Unknown]; [Equal; Less]; [Less; Unknown]] (Some [0; 1]) in
      check_eq "an inadmissible position is not chosen" ~show:show_selection None
        (select ~admissible:(fun position -> position <> 0) matrix));
  run "a call on a binder is unknown" (fun () ->
      ignore (expect "binder"
                "fun under : list nat → list (list nat) where under [] = [] | \
                 under (x # xs) = concat (map (λys. under ys) [xs])"
                [[Unknown]] None));
  run "the diagnostic is the call matrix" (fun () ->
      let matrix = expect "swap"
          "fun swap : list nat → list nat → list nat where swap [] ys = ys | swap (x # xs) ys = swap ys xs"
          [[Unknown; Unknown]] None in
      check_eq "the table names the arguments and the calls" ~show:Fun.id
        "          l  ys\n  call 1  ?  ?\n  (< smaller, = unchanged, ? unknown)" (explain matrix));
  finish ()
