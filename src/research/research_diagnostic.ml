[@@@warning "+4"]

(** Diagnostics located in the agent's own text; see the interface. *)
open Graded
module J = Graded_wire.Json

type input = { argument : string; before : string; text : string; after : string }

let agent_text argument text = {argument; before = ""; text; after = ""}

(* Generated text is given no argument, and so never located. *)
let generated text = {argument = ""; before = ""; text; after = ""}

(* The input's source carries, in its URI, the argument and where the
   agent's text lies within it; the URI itself is never shown. *)
let scheme = "research-input:"

let input {argument; before; text; after} =
  Source.make ~uri:(Printf.sprintf "%s%s?%d+%d" scheme argument (String.length before) (String.length text))
    ~version:0 (before ^ text ^ after)

let placed uri =
  if not (String.starts_with ~prefix:scheme uri) then None else
    let rest = String.sub uri (String.length scheme) (String.length uri - String.length scheme) in
    match String.rindex_opt rest '?' with
    | None -> None
    | Some query ->
        let argument = String.sub rest 0 query in
        match String.split_on_char '+' (String.sub rest (query + 1) (String.length rest - query - 1)) with
        | [offset; length] ->
            (match int_of_string_opt offset, int_of_string_opt length with
             | Some offset, Some length -> Some (argument, offset, length)
             | _ -> None)
        | _ -> None

type place = Argument of string | File of string

(* A range relocated into the text it belongs to, if it belongs to the
   agent's text or to a workspace file. *)
let relocate (range : Source.range) =
  let uri = Source.uri range.source in
  match placed uri with
  | Some ("", _, _) -> None
  | Some (argument, offset, length) ->
      let own = Source.make ~uri:"" ~version:0 (String.sub (Source.text range.source) offset length) in
      let clip byte = max 0 (min length (byte - offset)) in
      Some (Argument argument, Source.range own (clip range.start) (clip range.stop))
  | None when String.starts_with ~prefix:"file:" uri -> Some (File uri, range)
  | None -> None

let position (position : Source.position) = J.Object ["line", J.integer position.line; "character", J.integer position.character]

let place_member = function Argument argument -> "argument", J.String argument | File uri -> "uri", J.String uri

let range_json (range : Source.range) =
  J.Object ["start", position (Source.position range.source range.start); "end", position (Source.position range.source range.stop)]

let location range = Option.map (fun (place, range) -> J.Object [place_member place; "range", range_json range]) (relocate range)

let message (diagnostic : Diagnostic.t) =
  let detail = function
    | Diagnostic.Expected_actual {expected; actual} -> Some ("Expected: " ^ expected ^ "\nActual: " ^ actual)
    | Candidates names -> Some ("Candidates: " ^ String.concat ", " (List.map fst names))
    | Explanation text -> Some text
    | Goals _ | Proof_state _ -> None in
  String.concat "\n" (Lsp_json.sentence diagnostic.message :: List.filter_map detail diagnostic.details)

(* A goal in a large development can have thousands of assumptions, which
   would bury the diagnostic they accompany. Those nearest the goal, the last
   introduced, are shown, with how many were left out. *)
let context_limit = 50

let goals (diagnostic : Diagnostic.t) =
  let pairs key values =
    let count = List.length values in
    let omitted = max 0 (count - context_limit) in
    let shown = List.filteri (fun index _ -> index >= omitted) values in
    (match shown with
     | [] -> []
     | values -> [key, J.Array (List.map (fun (name, value) -> J.Array [J.String name; J.String value]) values)])
    @ (if omitted = 0 then [] else ["omitted" ^ String.capitalize_ascii key, J.integer omitted]) in
  List.concat_map (function
      | Diagnostic.Goals goals -> List.map (fun goal -> J.Object ["conclusion", J.String goal]) goals
      | Proof_state goals -> List.map (fun (goal : Diagnostic.goal) ->
          let variables = pairs "variables" goal.variables and assumptions = pairs "assumptions" goal.assumptions in
          J.Object (variables @ assumptions
                    @ (if List.exists (fun (key, _) -> String.starts_with ~prefix:"omitted" key) (variables @ assumptions)
                       then ["inspect", J.String "graded_inspect on the branch lists every variable and assumption of its goals"]
                       else [])
                    @ ["conclusion", J.String goal.conclusion])) goals
      | Expected_actual _ | Candidates _ | Explanation _ -> []) diagnostic.details

(* The checker's suggested fixes. Each edit is located as the diagnostic is,
   and the edits of one fix are grouped by the file or argument they lie in,
   which is named once, so that a fix does not repeat a long file URI at
   every edit. A fix any of whose edits lies outside the agent's text and the
   workspace files is left out. *)
let fixes (diagnostic : Diagnostic.t) =
  List.filter_map (fun (suggestion : Diagnostic.suggestion) ->
      let edits = List.map (fun (edit : Diagnostic.edit) ->
          Option.map (fun (place, range) -> place, J.Object ["range", range_json range; "newText", J.String edit.replacement])
            (relocate edit.range)) suggestion.edits in
      if suggestion.edits = [] || List.exists Option.is_none edits then None
      else
        let edits = List.filter_map Fun.id edits in
        let places = List.fold_left (fun places (place, _) -> if List.mem place places then places else places @ [place]) [] edits in
        Some (J.Object ["title", J.String suggestion.title;
                        "files", J.Array (List.map (fun place ->
                            J.Object [place_member place;
                                      "edits", J.Array (List.filter_map (fun (other, edit) -> if other = place then Some edit else None) edits)])
                            places)]))
    diagnostic.suggestions

(* The first suggested fix of each diagnostic, as one set of edits per file
   or argument, ordered by position. A fix is taken whole or not at all: one
   with an edit overlapping an earlier fix's, or repeating it, is left out
   and counted, so that the set applies in one pass to the text it names and
   never half a fix. A fix with an edit in neither the agent's text nor a
   workspace file is left out without being counted. *)
let combined_fixes (diagnostics : Diagnostic.t list) =
  let fixes = List.filter_map (fun (diagnostic : Diagnostic.t) ->
      match diagnostic.suggestions with
      | [] -> None
      | (suggestion : Diagnostic.suggestion) :: _ ->
          let edits = List.map (fun (edit : Diagnostic.edit) ->
              Option.map (fun (place, range) -> place, (range, edit.replacement)) (relocate edit.range)) suggestion.edits in
          if edits = [] || List.exists Option.is_none edits then None else Some (List.filter_map Fun.id edits)) diagnostics in
  let first_start fix = List.fold_left (fun least (_, ((range : Source.range), _)) -> min least range.start) max_int fix in
  let ordered = List.stable_sort (fun left right -> compare (first_start left) (first_start right)) fixes in
  let overlaps (place, ((range : Source.range), _)) (other, ((taken : Source.range), _)) =
    place = other && range.start < taken.stop && taken.start < range.stop
    || place = other && range.start = taken.start && range.stop = taken.stop in
  let skipped = ref 0 in
  let kept = List.fold_left (fun kept fix ->
      if List.exists (fun edit -> List.exists (overlaps edit) kept) fix then (incr skipped; kept) else kept @ fix) [] ordered in
  let places = List.fold_left (fun places (place, _) -> if List.mem place places then places else places @ [place]) [] kept in
  List.map (fun place ->
      let own = List.filter_map (fun (other, edit) -> if other = place then Some edit else None) kept in
      let own = List.stable_sort (fun ((left : Source.range), _) ((right : Source.range), _) ->
          compare (left.start, left.stop) (right.start, right.stop)) own in
      J.Object [place_member place;
                "edits", J.Array (List.map (fun (range, replacement) ->
                    J.Object ["range", range_json range; "newText", J.String replacement]) own)]) places, !skipped

let render (diagnostic : Diagnostic.t) =
  let optional key = Option.fold ~none:[] ~some:(fun value -> [key, value]) in
  J.Object (["code", J.String (Diagnostic.code_name diagnostic.code); "message", J.String (message diagnostic)]
            @ (if diagnostic.exhausted then ["exhausted", J.Bool true] else [])
            @ optional "location" (location diagnostic.primary)
            @ (match goals diagnostic with [] -> [] | goals -> ["goals", J.Array goals])
            @ (match fixes diagnostic with [] -> [] | fixes -> ["fixes", J.Array fixes])
            @ ["related", J.Array (List.map (fun (item : Diagnostic.related) ->
                J.Object (optional "location" (location item.range) @ ["message", J.String (Lsp_json.sentence item.message)]))
                diagnostic.related)])

let place (diagnostic : Diagnostic.t) =
  Option.map (fun (place, (range : Source.range)) ->
      let start = Source.position range.source range.start in
      Printf.sprintf "%s:%d:%d" (match place with Argument argument -> argument | File uri -> Workspace.display uri)
        (start.line + 1) (start.character + 1)) (relocate diagnostic.primary)

let text (diagnostic : Diagnostic.t) =
  let where = match place diagnostic with None -> "" | Some place -> place ^ ": " in
  where ^ Lsp_json.sentence diagnostic.message

(* A name read as a variable where a hidden constant, type or locale was
   meant leaves a statement more general than intended, whose proof may
   search long before it fails: of everything a check warns about, that
   says first why it is slow. *)
let misreading (diagnostic : Diagnostic.t) = match[@warning "-4"] diagnostic.code with
  | Diagnostic.Term_hidden_constant | Term_locale_name | Type_hidden_type -> true
  | _ -> false

let misreadings_first warnings =
  let misread, others = List.partition misreading warnings in
  misread @ others
