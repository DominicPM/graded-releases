[@@@warning "+4"]

(** Redundant parenthesis hints; see the interface. *)

let written (occurrence : Parser.occurrence) = match occurrence.kind with
  | Parentheses _ -> true
  | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _ | Application _
  | Lambda _ | Notated _ | Qualified _ -> false

let attempts = 256

(* The text a pair encloses, its blanks collapsed, where it is short. *)
let enclosed (redundant : Parentheses.redundant) =
  let inner = Source.range redundant.opening.source redundant.opening.stop redundant.closing.start in
  let text = String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) (Source.slice inner)
    |> String.split_on_char ' ' |> List.filter (( <> ) "") |> String.concat " " in
  if text <> "" && String.length text <= 60 then Some text else None

let hint (redundant : Parentheses.redundant) =
  let place = Source.range redundant.opening.source redundant.opening.start redundant.closing.stop in
  let message = match enclosed redundant with
    | Some text -> Printf.sprintf "the parentheses around %s can be removed: it reads the same without them" (Syntax_error.quoted text)
    | None -> "these parentheses can be removed: what they enclose reads the same without them" in
  {(Diagnostic.warning ~code:Diagnostic.Syntax_redundant_parentheses ~phase:Diagnostic.Parsing place message)
   with severity = Diagnostic.Information;
        suggestions = [{title = "Remove the parentheses"; edits = redundant.removal}]}

let hints occurrences =
  let seen = Hashtbl.create 16 in
  let fragments = List.filter_map (fun (occurrence : Parser.occurrence) -> match occurrence.kind with
      | Parentheses find ->
          let key = Source.identity occurrence.range.source, occurrence.range.start, occurrence.range.stop in
          if Hashtbl.mem seen key then None else (Hashtbl.add seen key (); Some find)
      | Variable _ | Constant _ | Type_constructor _ | Type_alias _ | Type_variable _ | Notation _ | Fact _
      | Application _ | Lambda _ | Notated _ | Qualified _ -> None) occurrences in
  (* A reading charges no search, so a hint costs the command nothing it
     could have proved with. *)
  Work_budget.uncharged @@ fun () ->
  let hinted = Hashtbl.create 16 in
  let _, found = List.fold_left (fun (remaining, found) find ->
      if remaining <= 0 then remaining, found
      else
        let redundant, spent = find ~delimited:(fun ~removed:_ -> true) ~budget:remaining in
        let fresh = List.filter (fun (pair : Parentheses.redundant) ->
            let key = Source.identity pair.opening.source, pair.opening.start, pair.closing.stop in
            not (Hashtbl.mem hinted key) && (Hashtbl.add hinted key (); true)) redundant in
        remaining - spent, List.rev_append (List.map hint fresh) found) (attempts, []) fragments in
  List.sort (fun (left : Diagnostic.t) (right : Diagnostic.t) -> compare (left.primary.start, - left.primary.stop)
                (right.primary.start, - right.primary.stop)) found
