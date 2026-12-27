[@@@warning "+4"]

(** Declaration locations; see the interface. *)
open Graded

module Names = Map.Make (String)
module Places = Map.Make (struct
  type t = string * int
  let compare = compare
end)

type theory = {
  name : Theory_name.t;
  results : int;
  summary : Html.t;
}

(* Every value is persistent: a reader takes the state as it stands, while
   one writer at a time declares a theory. *)
type state = {
  commands : (Theory_name.t * int) Documentation.Entities.t;
  places : Documentation.entity list Places.t;
  by_name : theory Names.t;
  duplicates : (Theory_name.t * int) Documentation.Entities.t;
}

type t = { state : state Atomic.t; lock : Mutex.t; published : Theory_name.t -> string option }

(* A notation, attribute or include declaration is not shown, unlike other declarations. *)
let[@warning "-4"] shown (node : Theory_syntax.node) = match node with
  | Declaration ((Notation | Attributes | Include), _) -> false
  | Declaration _ | Lemma _ | Lemmas _ | Locale _ | Interpretation _ | Specification _ | Instance _
  | Quotient _ | Proved_deriving _ | Recursive_function _ | Corecursive_function _ -> true
  | Scope _ | Import _ | Notepad _ | Context _ | Bundle _ | ML _ | Method _ | Macro _ | Heading _ -> false

type role = Definition | Result

(* A notation, attribute or include declaration has no role, unlike other declarations. *)
let[@warning "-4"] role (node : Theory_syntax.node) = match node with
  | Lemma _ -> Some Result
  | Declaration ((Notation | Attributes | Include), _) -> None
  | Declaration _ | Recursive_function _ | Corecursive_function _ | Specification _ | Quotient _ | Proved_deriving _
  | Instance _ -> Some Definition
  | Lemmas _ | Locale _ | Interpretation _ | Scope _ | Import _ | Notepad _ | Context _ | Bundle _ | ML _ | Method _
  | Macro _ | Heading _ -> None

(* The interpretation whose namespace holds a declaration that no command
   reports declaring, and which it therefore transported: an interpreted
   fact, definition, bundle or notation. An interpretation is declared by
   its command, a locale's parent edges by the locale's, under the prefix
   of the copies it makes; the innermost such prefix of the name is the
   interpretation that made the copy. *)
(* A theory or interpretation is not transported; everything else may be. *)
let[@warning "-4"] transporting commands (entity : Documentation.entity) = match entity.kind with
  | Theory | Interpretation -> None
  | _ ->
      let components = Ident.components entity.name in
      let rec find length =
        if length = 0 then None else
        let interpretation = {Documentation.kind = Interpretation;
                              name = Ident.make (List.filteri (fun index _ -> index < length) components)} in
        match Documentation.Entities.find_opt interpretation commands with
        | Some place -> Some (interpretation, place)
        | None -> find (length - 1) in
      find (List.length components - 1)

(* A published site's address, ending in a slash, beneath which its pages lie. *)
let base address = if String.ends_with ~suffix:"/" address then address else address ^ "/"

let create ?(published = fun _ -> None) () =
  {state = Atomic.make {commands = Documentation.Entities.empty; places = Places.empty; by_name = Names.empty;
                        duplicates = Documentation.Entities.empty};
   lock = Mutex.create (); published = (fun theory -> Option.map base (published theory))}

let commands name (checked : Theory_document.Presentation.t) =
  let commands = List.length checked.document.commands and results = List.length checked.results in
  if commands <> results then
    invalid_arg (Printf.sprintf "%s: its %d commands have %d checked results"
                   (Theory_name.to_string name) commands results);
  List.combine checked.document.commands checked.results

let declare index ~summarise name (checked : Theory_document.Presentation.t) =
  let paired = commands name checked in
  (* A bundle or locale command may contain notation declarations without
     reporting each nested declaration itself. Their checked origins still
     identify the exact command that wrote them. Index those origins so a
     library notation is never mistaken for originless logical syntax. Only
     what the theory's own source writes can be its own: that is found, by
     the command containing it, before the index is locked, so that the
     notation a theory merely sees is walked without holding up any other
     theory. A notation an imported theory wrote is indexed with it. *)
  let own = Source.uri checked.document.source in
  let containing (origin : Source.range) =
    let rec find position = function
      | [] -> None
      | (command : Theory_syntax.command) :: rest ->
          if command.range.start <= origin.start && origin.stop <= command.range.stop
          then Some position else find (position + 1) rest in
    if Source.uri origin.source = own then find 0 checked.document.commands else None in
  let written = List.filter_map (fun (notation : Mixfix.t) ->
      Option.map (fun position -> {Documentation.kind = Notation; name = notation.name}, position)
        (Option.bind notation.origin containing)) in
  let written = written (Notation.mixfixes (Theory.syntax checked.theory).notation)
                @ written (Theory.bundle_notations checked.theory) in
  Mutex.protect index.lock (fun () ->
      let state = Atomic.get index.state in
      if not (Names.mem (Theory_name.to_string name) state.by_name) then begin
        let duplicates = ref state.duplicates in
        let place entity position (commands, places) =
          match Documentation.Entities.find_opt entity commands with
          | Some ((earlier, _) as location) ->
              if Theory_name.to_string earlier <> Theory_name.to_string name then
                duplicates := Documentation.Entities.add entity location !duplicates;
              commands, places
          | None ->
              Documentation.Entities.add entity (name, position) commands,
              Places.update (Theory_name.to_string name, position)
                (function None -> Some [entity] | Some entities -> Some (entity :: entities)) places in
        let declared = List.fold_left (fun located (position, (result : Theory_document.Presentation.result)) ->
            List.fold_left (fun located entity -> place entity position located) located result.declared)
            (state.commands, state.places) (List.mapi (fun position (_, result) -> position, result) paired) in
        (* A copy an interpretation made keeps its source's origin, but
           belongs to the interpretation, as everything else it transported
           does. *)
        let commands, places = List.fold_left (fun ((commands, _) as located) (entity, position) ->
            if not (Documentation.Entities.mem entity commands) && Option.is_some (transporting commands entity) then located
            else place entity position located)
            declared written in
        let results = List.length (List.filter (fun (command : Theory_syntax.command) -> role command.node = Some Result)
                                     checked.document.commands) in
        let row = {name; results; summary = Html.empty} in
        Atomic.set index.state {commands; places; by_name = Names.add (Theory_name.to_string name) row state.by_name;
                                duplicates = !duplicates};
        (* A summary links declarations, the theory's own among them, so it
           is written once they have their places. *)
        let summary = Option.fold ~none:Html.empty ~some:(summarise index name)
            (Theory.documentation checked.theory (Documentation.theory_entity name)) in
        let state = Atomic.get index.state in
        Atomic.set index.state {state with by_name = Names.add (Theory_name.to_string name) {row with summary} state.by_name}
      end)

let build ?published ~summarise presentations =
  let index = create ?published () in
  List.iter (fun (name, checked) -> declare index ~summarise name checked) presentations;
  index

let current index = Atomic.get index.state

let page theory = Theory_name.to_string theory ^ ".html"

let source_page theory = "source/" ^ Theory_name.to_string theory ^ ".html"

let source_line (command : Theory_syntax.command) =
  let start = match command.documentation with
    | Some block -> min command.range.start (Documentation.span block).start
    | None -> command.range.start in
  (Source.position command.range.source start).line + 1

let key (entity : Documentation.entity) = Documentation.kind_name entity.kind ^ ":" ^ Ident.to_string entity.name

let command index entity = match Documentation.Entities.find_opt entity (current index).commands with
  | Some place -> Some place
  | None -> Option.map snd (transporting (current index).commands entity)

let interpretation index entity =
  if Documentation.Entities.mem entity (current index).commands then None
  else Option.map fst (transporting (current index).commands entity)

let declared_at index theory position =
  Option.value ~default:[] (Places.find_opt (Theory_name.to_string theory, position) (current index).places)

let indexed index theory = Names.mem (Theory_name.to_string theory) (current index).by_name

(* A theory is its own owner; every other kind is owned by the theory
   whose command declares it. *)
let[@warning "-4"] owner index (entity : Documentation.entity) = match entity.kind with
  | Theory -> Option.bind (Documentation.named_theory entity) (fun theory -> if indexed index theory then Some theory else None)
  | _ -> Option.map fst (Documentation.Entities.find_opt entity (current index).commands)

let declarations index theory =
  let name = Theory_name.to_string theory in
  Places.to_seq_from (name, 0) (current index).places
  |> Seq.take_while (fun ((owner, _), _) -> owner = name)
  |> Seq.concat_map (fun (_, entities) -> List.to_seq entities)
  |> List.of_seq
  |> List.sort Documentation.compare_entity

let published index theory = index.published theory

(* A theory's page, here or on the site that publishes it. *)
let located index theory = Option.value ~default:"" (index.published theory) ^ page theory

(* A theory has its own page; every other kind is an anchor in one. *)
let[@warning "-4"] href index (entity : Documentation.entity) = match entity.kind with
  | Theory -> Option.bind (Documentation.named_theory entity) (fun theory -> if indexed index theory then Some (located index theory) else None)
  | _ -> match Documentation.Entities.find_opt entity (current index).commands with
    | Some (theory, _) -> Some (located index theory ^ "#" ^ Html.fragment (key entity))
    | None -> Option.map (fun (interpretation, (theory, _)) -> located index theory ^ "#" ^ Html.fragment (key interpretation))
                (transporting (current index).commands entity)

let elsewhere href =
  let page = match String.index_opt href '#' with Some hash -> String.sub href 0 hash | None -> href in
  String.contains page '/'

let entity kind name : Documentation.entity option =
  if List.for_all Ident.valid (String.split_on_char '.' name) then Some {kind; name = Ident.of_string name} else None

let type_entity index name =
  Option.map (fun (entity : Documentation.entity) ->
      if Documentation.Entities.mem {entity with kind = Class} (current index).commands then {entity with kind = Class} else entity)
    (entity Type name)

let theories index =
  List.filter (fun (theory : theory) -> Option.is_none (index.published theory.name)) (List.map snd (Names.bindings (current index).by_name))

let theory index name = Names.find_opt (Theory_name.to_string name) (current index).by_name

let entities index = Documentation.Entities.bindings (current index).commands |> List.map (fun (entity, (theory, _)) -> entity, theory)

let duplicate_locations index = Documentation.Entities.bindings (current index).duplicates

(* Declarations rank first; every other kind follows them. *)
let[@warning "-4"] rank (entity : Documentation.entity) = match entity.kind with
  | Locale -> 0 | Class -> 1 | Type -> 2 | Constant -> 3 | Fact -> 4 | _ -> 5

let primary (command : Theory_syntax.command) declared =
  let text = Source.text command.range.source in
  let stop = match String.index_from_opt text command.range.start '\n' with
    | Some newline -> min newline command.range.stop
    | None -> command.range.stop in
  let word character = match character with
    | 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true
    | c -> Char.code c >= 128 in
  let words = ref [] and from = ref command.range.start in
  for index = command.range.start to stop do
    if index = stop || not (word text.[index]) then (
      if index > !from then words := String.sub text !from (index - !from) :: !words;
      from := index + 1)
  done;
  let by_rank = List.stable_sort (fun a b -> compare (rank a) (rank b)) declared in
  match List.find_map (fun word ->
      List.find_opt (fun (entity : Documentation.entity) -> Ident.basename entity.name = word) by_rank)
      (match List.rev !words with _keyword :: rest -> rest | [] -> []) with
  | Some entity -> Some entity
  | None -> match by_rank with entity :: _ -> Some entity | [] -> None

let locale_header (command : Theory_syntax.command) =
  (* Only a locale has a header. *)
  match[@warning "-4"] command.node with
  | Locale _ ->
      let text = Source.text command.range.source in
      let trim stop =
        let stop = ref stop in
        while !stop > command.range.start && String.contains " \t\r\n" text.[!stop - 1] do decr stop done;
        !stop in
      let stop = trim command.range.stop in
      let stop = if stop - 5 > command.range.start && String.sub text (stop - 5) 5 = "where"
                    && String.contains " \t\r\n" text.[stop - 6] then trim (stop - 5) else stop in
      Some (Source.range command.range.source command.range.start stop)
  | _ -> None
