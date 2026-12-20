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

let location range = Option.map (fun (place, (range : Source.range)) ->
    J.Object [(match place with Argument argument -> "argument", J.String argument | File uri -> "uri", J.String uri);
              "range", J.Object ["start", position (Source.position range.source range.start);
                                 "end", position (Source.position range.source range.stop)]]) (relocate range)

let message (diagnostic : Diagnostic.t) =
  let detail = function
    | Diagnostic.Expected_actual {expected; actual} -> Some ("Expected: " ^ expected ^ "\nActual: " ^ actual)
    | Candidates names -> Some ("Candidates: " ^ String.concat ", " (List.map fst names))
    | Explanation text -> Some text
    | Goals _ | Proof_state _ -> None in
  String.concat "\n" (Lsp_json.sentence diagnostic.message :: List.filter_map detail diagnostic.details)

let goals (diagnostic : Diagnostic.t) =
  let pairs key values = match values with
    | [] -> []
    | values -> [key, J.Array (List.map (fun (name, value) -> J.Array [J.String name; J.String value]) values)] in
  List.concat_map (function
      | Diagnostic.Goals goals -> List.map (fun goal -> J.Object ["conclusion", J.String goal]) goals
      | Proof_state goals -> List.map (fun (goal : Diagnostic.goal) ->
          J.Object (pairs "variables" goal.variables @ pairs "assumptions" goal.assumptions
                    @ ["conclusion", J.String goal.conclusion])) goals
      | Expected_actual _ | Candidates _ | Explanation _ -> []) diagnostic.details

(* The checker's suggested fixes, each edit located as the diagnostic is;
   a fix any of whose edits lies outside the agent's text and the workspace
   files is left out. *)
let fixes (diagnostic : Diagnostic.t) =
  List.filter_map (fun (suggestion : Diagnostic.suggestion) ->
      let edits = List.map (fun (edit : Diagnostic.edit) ->
          Option.map (fun place -> J.Object (J.as_object place @ ["newText", J.String edit.replacement]))
            (location edit.range)) suggestion.edits in
      if suggestion.edits = [] || List.exists Option.is_none edits then None
      else Some (J.Object ["title", J.String suggestion.title; "edits", J.Array (List.filter_map Fun.id edits)]))
    diagnostic.suggestions

let render (diagnostic : Diagnostic.t) =
  let optional key = Option.fold ~none:[] ~some:(fun value -> [key, value]) in
  J.Object (["code", J.String (Diagnostic.code_name diagnostic.code); "message", J.String (message diagnostic)]
            @ optional "location" (location diagnostic.primary)
            @ (match goals diagnostic with [] -> [] | goals -> ["goals", J.Array goals])
            @ (match fixes diagnostic with [] -> [] | fixes -> ["fixes", J.Array fixes])
            @ ["related", J.Array (List.map (fun (item : Diagnostic.related) ->
                J.Object (optional "location" (location item.range) @ ["message", J.String (Lsp_json.sentence item.message)]))
                diagnostic.related)])

let text (diagnostic : Diagnostic.t) =
  let where = match relocate diagnostic.primary with
    | None -> ""
    | Some (place, range) ->
        let start = Source.position range.source range.start in
        Printf.sprintf "%s:%d:%d: " (match place with Argument argument -> argument | File uri -> Workspace.display uri)
          (start.line + 1) (start.character + 1) in
  where ^ Lsp_json.sentence diagnostic.message
