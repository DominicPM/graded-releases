[@@@warning "+4"]

(** Uses of declarations; see the interface. *)
open Graded

type site = Query_result.site = { range : Source.range; introduces : bool }

type document = { source : Source.t; view : Queries.t }

(* A class is a type to the terms that name it, and a rule set a fact to the
   proofs that cite it. *)
let family : Documentation.kind -> Documentation.kind = function
  | Class -> Type
  | Rule_set -> Fact
  | (Theory | Constant | Type | Fact | Notation | Bundle | Locale | Interpretation | Module | Method | Mapping
    | Derivation | Registration | Reflection) as kind -> kind

let same (a : Documentation.entity) (b : Documentation.entity) =
  family a.kind = family b.kind && Ident.equal a.name b.name

(* One component of a name where it is written. *)
type part = { text : string; at : Source.range }

let within (inner : Source.range) (outer : Source.range) = outer.start <= inner.start && inner.stop <= outer.stop

let covers (range : Source.range) offset = range.start <= offset && offset <= range.stop

let last list = List.nth list (List.length list - 1)

let extent parts =
  let first = List.hd parts and last = last parts in
  Source.range first.at.source first.at.start last.at.stop

(* The components of a dotted text written at [start]. *)
let split source start text =
  List.fold_left (fun (start, parts) text ->
      let stop = start + String.length text in
      stop + 1, {text; at = Source.range source start stop} :: parts) (start, []) (String.split_on_char '.' text)
  |> snd |> List.rev

(* The components of a name token, which has several where each before the
   last begins with a capital. *)
let parts (token : Lexer.token) =
  Option.fold ~none:[] ~some:(split token.range.source token.range.start) (Lexer.name_text token.kind)

(* The dotted names among tokens. *)
let names tokens =
  let adjacent (a : Lexer.token) (b : Lexer.token) = a.range.stop = b.range.start in
  let rec continued (previous : Lexer.token) = function
    | dot :: next :: rest when Lexer.spelling dot = "." && adjacent previous dot && adjacent dot next && parts next <> [] ->
        let more, rest = continued next rest in
        parts next @ more, rest
    | rest -> [], rest in
  let rec all = function
    | [] -> []
    | token :: rest -> match parts token with
      | [] -> all rest
      | first -> let more, rest = continued token rest in (first @ more) :: all rest in
  all (Array.to_list tokens)

(* A name written for a declaration spells the end of its canonical name. *)
let spells canonical parts =
  let rec ends canonical written = match canonical, written with
    | _, [] -> true
    | component :: canonical, {text; _} :: written -> String.equal component text && ends canonical written
    | [], _ :: _ -> false in
  ends (List.rev (Ident.components canonical)) (List.rev parts)

(* A place a declaration is named, and the name written there, which is
   [None] where notation wrote it; finding it lexes the place again. *)
type mention = { entity : Documentation.entity; range : Source.range; parts : part list option Lazy.t }

let resolved view = List.map (fun ((entity : Documentation.entity), range) ->
    {entity; range; parts = lazy (List.find_opt (spells entity.name) (names (Queries.tokens range)))}) (Queries.uses view)

(* The name in a documentation link's label, after any kind prefix. *)
let linked (reference : Documentation.reference) entity =
  let label = Source.slice reference.label in
  let length = String.length reference.written in
  let rec find index =
    if index < 0 then None
    else if String.sub label index length = reference.written then Some index
    else find (index - 1) in
  Option.map (fun index ->
      let source = reference.label.source and start = reference.label.start + index in
      {entity; range = Source.range source start (start + length); parts = lazy (Some (split source start reference.written))})
    (find (String.length label - length))

let links view =
  let theory = Queries.theory view in
  let blocks = Option.to_list (Theory.documentation theory (Documentation.theory_entity (Theory.name theory)))
               @ List.concat_map (fun (_, (result : Theory_document.result)) -> List.map snd result.documented)
                 (Queries.commands view) in
  List.concat_map (fun block ->
      List.filter_map (fun (reference : Documentation.reference) -> Option.bind reference.target (linked reference))
        (Documentation.references block)) blocks

let declaring view entity = List.find_opt (fun (_, (result : Theory_document.result)) ->
    List.exists (same entity) result.declared) (Queries.commands view)

(* The keyword a command begins with is no name, though one such as [def] may
   spell a declaration's, as [twice.def]. *)
let after_keyword = function _keyword :: names -> names | [] -> []

let declares document entity = Option.is_some (declaring document.view entity)

(* Whether a command declares something under the name of another of its
   declarations, as [twice.def] beside [twice], which its text need not write. *)
let derived (result : Theory_document.result) (entity : Documentation.entity) =
  let rec extends owner name = match owner, name with
    | [], _ :: _ -> true
    | expected :: owner, component :: name -> String.equal expected component && extends owner name
    | _, [] -> false in
  List.exists (fun (other : Documentation.entity) -> extends (Ident.components other.name) (Ident.components entity.name)) result.declared

(* Where a command introduces a declaration it reports: the first place it
   writes the declaration's own name that checking did not resolve to
   something else, such as a use of another declaration of the name. *)
let introduction view ~mentions ((command : Theory_syntax.command), result) (entity : Documentation.entity) =
  if derived result entity then None else
  let names = after_keyword (names (Queries.tokens command.range)) in
  let is range parts = Source.compare_range (extent parts) range = 0 in
  let elsewhere = List.filter_map (fun mention ->
      if same mention.entity entity || not (within mention.range command.range) then None
      else Option.map extent (Lazy.force mention.parts)) mentions in
  let introduces parts =
    (match parts with [{text; _}] -> text = Ident.basename entity.name | _ -> false)
    && not (List.exists (fun range -> is range parts) elsewhere) in
  let[@warning "-4"] constructor = match entity.kind with
    | Constant ->
        (* A constructor's place is known exactly, since its type may share its name. *)
        List.find_map (fun range -> List.find_opt (is range) names) (Queries.entity_definition view entity)
    | _ -> None in
  Option.map extent (match constructor with Some _ -> constructor | None -> List.find_opt introduces names)

(* Among what a command declares under one name, the type of [data flag]
   rather than a constructor or a fact. *)
let[@warning "-4"] rank (entity : Documentation.entity) = match family entity.kind with
  | Locale -> 0 | Type -> 1 | Constant -> 2 | Fact -> 3 | _ -> 4

let target view (cursor : Queries.cursor) =
  let here range = Option.fold ~none:false ~some:(fun range -> covers range cursor.offset)
      (Queries.current_location_in view cursor.source range) in
  let link () = List.find_map (fun mention -> if here mention.range then Some mention.entity else None) (links view) in
  let introduced () =
    Option.bind (Queries.word_at cursor.text cursor.offset) (fun (word, _) ->
        List.find_map (fun (((command : Theory_syntax.command), (result : Theory_document.result)) as declaration) ->
            if not (here command.range) then None
            else
              let mentions = resolved view in
              List.filter (fun (entity : Documentation.entity) -> Ident.basename entity.name = Ident.basename word) result.declared
              |> List.stable_sort (fun a b -> Int.compare (rank a) (rank b))
              |> List.find_opt (fun entity -> Option.fold ~none:false ~some:here (introduction view ~mentions declaration entity)))
          (Queries.commands view)) in
  match Queries.named view cursor with
  | Some _ as named -> named
  | None -> match link () with Some _ as linked -> linked | None -> introduced ()

let sites view source entity =
  let mentions = resolved view in
  let place introduces range = Option.map (fun range -> ({range; introduces} : site)) (Queries.current_location_in view source range) in
  let used = List.filter_map (fun mention ->
      if same mention.entity entity then place false (Option.fold ~none:mention.range ~some:extent (Lazy.force mention.parts)) else None)
      (mentions @ links view) in
  let introduced = Option.bind (declaring view entity) (fun declaration ->
      Option.bind (introduction view ~mentions declaration entity) (place true)) in
  let compare (a : site) (b : site) = match Source.compare_range a.range b.range with
    | 0 -> Bool.compare b.introduces a.introduces
    | order -> order in
  let rec distinct = function
    | (a : site) :: (b : site) :: rest when Source.compare_range a.range b.range = 0 -> distinct (a :: rest)
    | a :: rest -> a :: distinct rest
    | [] -> [] in
  distinct (List.sort compare (Option.to_list introduced @ used))

(* An origin covers a whole command, which writes the declaration's name or,
   for one derived from another, as [twice.def] is from [twice], that one's. *)
let definition view (entity : Documentation.entity) =
  List.map (fun range ->
      let names = after_keyword (names (Queries.tokens range)) in
      List.find_map (fun component -> List.find_opt (function [{text; _}] -> text = component | _ -> false) names)
        (List.rev (Ident.components entity.name))
      |> Option.fold ~none:range ~some:extent) (Queries.entity_definition view entity)

(* The component of a written name that spells [owner]'s own last component,
   where the name is [owner]'s or a member's, as in [twice.def] of [twice]. *)
let component ~owner (mention : mention) =
  let rec beyond owner name = match owner, name with
    | [], rest -> Some (List.length rest)
    | expected :: owner, component :: name when String.equal expected component -> beyond owner name
    | _ :: _, _ -> None in
  Option.bind (beyond (Ident.components owner.Documentation.name) (Ident.components mention.entity.name)) (fun after ->
      if after = 0 && not (same owner mention.entity) then None
      else Option.bind (Lazy.force mention.parts) (fun parts -> List.nth_opt (List.rev parts) after))

let renamed_at document (cursor : Queries.cursor) =
  match target document.view cursor with
  | None -> Error "Place the cursor on the name of a constant, type or fact to rename it."
  | Some entity ->
      let name = Ident.to_string entity.name in
      let[@warning "-4"] renameable = match family entity.kind with Constant | Type | Fact -> entity.kind <> Rule_set | _ -> false in
      if not renameable then
        Error (Printf.sprintf "%s is a %s. Only constants, types and facts can be renamed." name (Documentation.kind_name entity.kind))
      else
        let last_part (site : site) =
          Source.range site.range.source (site.range.stop - String.length (Ident.basename entity.name)) site.range.stop in
        match List.find_opt (fun (site : site) -> covers site.range cursor.offset) (sites document.view document.source entity) with
        | Some site when String.ends_with ~suffix:(Ident.basename entity.name) (Source.slice site.range) -> Ok (entity, last_part site)
        | Some _ | None -> Error (Printf.sprintf "%s is not written here by its name." name)

let capitalised text = text <> "" && text.[0] >= 'A' && text.[0] <= 'Z'

let check_name old replacement =
  if not (Ident.valid replacement) then Error (Printf.sprintf "“%s” is not a name: it must be one identifier." replacement)
  else if Keywords.is_reserved replacement || Keywords.is_term_keyword replacement then
    Error (Printf.sprintf "“%s” is a reserved word." replacement)
  else if capitalised old <> capitalised replacement then
    Error (Printf.sprintf "“%s” and “%s” must both begin with a capital, or neither, since a capital begins a namespace." old replacement)
  else Ok ()

(* Whether a text may contain a word. Every byte outside ASCII bounds a
   word, so that one after a symbol is never missed. *)
let mentions_word text word =
  let continues = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' | '\'' -> true | _ -> false in
  let length = String.length word and size = String.length text in
  let rec from index =
    match String.index_from_opt text index word.[0] with
    | Some found when found + length <= size ->
        (String.sub text found length = word
         && (found = 0 || not (continues text.[found - 1]))
         && (found + length = size || not (continues text.[found + length])))
        || from (found + 1)
    | Some _ | None -> false in
  from 0

(* The names packages made from the old one for the documents' commands,
   as a class's [rep_order], which renaming changes with it. *)
let generated ~owner old document =
  List.concat_map (fun ((command : Theory_syntax.command), (result : Theory_document.result)) ->
      let suspects = List.filter_map (fun (entity : Documentation.entity) ->
          let base = Ident.basename entity.name in
          if base <> old && Text.contains base old
             && Option.is_none (component ~owner {entity; range = command.range; parts = lazy (Some [{text = base; at = command.range}])})
          then Some base else None) result.declared in
      if suspects = [] then []
      else
        let written = List.concat (names (Queries.tokens command.range)) in
        List.filter (fun base -> not (List.exists (fun part -> part.text = base) written)) suspects)
    (Queries.commands document.view)

let ( let* ) = Result.bind

let refuse range format = Printf.ksprintf (fun message -> Error (Printf.sprintf "%s: %s" (Lsp_json.cite range) message)) format

(* The edits of one document, once every place that writes the old name is
   accounted for. *)
let document_edits ~owner ~declaration ~forbidden old replacement document =
  let mentions = resolved document.view in
  let introduced = Option.bind (declaring document.view owner) (fun declaration ->
      introduction document.view ~mentions declaration owner) in
  let edited = Option.to_list introduced
               @ List.filter_map (fun mention -> Option.map (fun part -> part.at) (component ~owner mention)) (mentions @ links document.view)
               |> List.sort_uniq Source.compare_range in
  (* A copy keeps the name of the locale's fact it was made from, wherever
     that is, so any copy of the name may be one of this declaration. *)
  let copies_declaration (entity : Documentation.entity) =
    Theory.transported (Queries.theory document.view) entity
    || List.exists (fun (origin : Source.range) ->
        Source.uri origin.source = Source.uri declaration.Source.source && within origin declaration)
      (Queries.entity_definition document.view entity) in
  let check_part part =
    let is range = Source.compare_range range part.at = 0 in
    if List.mem part.text forbidden then
      refuse part.at "“%s” is written here, and the rename would change what it means." part.text
    else if part.text <> old || List.exists is edited then Ok ()
    else match List.find_opt (fun mention -> List.exists (fun part -> is part.at) (Option.value ~default:[] (Lazy.force mention.parts))) mentions with
      | Some {entity; _} when not (copies_declaration entity) -> Ok ()
      | Some {entity; _} -> refuse part.at "%s may come from the declaration being renamed, and would change with it." (Ident.to_string entity.name)
      | None when List.exists is (Queries.variable_occurrences document.view) -> Ok ()
      | None -> refuse part.at "“%s” is written where checking records no occurrence, so it cannot be renamed safely." old in
  let check (token : Lexer.token) =
    let embedded text = if mentions_word text old then
        refuse token.range "this text may name “%s”, which a rename would not change." old else Ok () in
    match[@warning "-4"] token.kind with
    | Name _ -> List.fold_left (fun checked part -> Result.bind checked (fun () -> check_part part)) (Ok ()) (parts token)
    | ML_block range -> embedded (Source.slice range)
    | String text -> embedded text
    | _ -> Ok () in
  let* () = Array.fold_left (fun checked token -> Result.bind checked (fun () -> check token)) (Ok ())
      (Queries.tokens (Source.whole document.source)) in
  Ok (List.map (fun (range : Source.range) ->
      {Diagnostic.range = Source.range document.source range.start range.stop; replacement}) edited)

let rename ~documents ~closed owner replacement =
  let old = Ident.basename owner.Documentation.name in
  let* () = check_name old replacement in
  if replacement = old then Ok []
  else
    let* declaration = match List.find_map (fun document -> declaring document.view owner) documents with
      | Some (command, result) when not (List.exists (fun (entity : Documentation.entity) ->
          Ident.equal entity.name owner.name && not (same entity owner)) result.Theory_document.declared)
          && not (derived result owner) -> Ok command.Theory_syntax.range
      | Some (_, result) when derived result owner ->
          Error (Printf.sprintf "%s is derived from another declaration, whose name it follows. Rename that one." (Ident.to_string owner.name))
      | Some _ -> Error (Printf.sprintf "%s names several declarations of one command, so it cannot be renamed." (Ident.to_string owner.name))
      | None -> Error (Printf.sprintf "Open the theory that declares %s to rename it." (Ident.to_string owner.name)) in
    let forbidden = replacement :: List.sort_uniq String.compare (List.concat_map (generated ~owner old) documents) in
    let unknown = List.filter (fun (_, source) -> List.exists (mentions_word (Source.text source)) (old :: forbidden)) closed in
    let* () = match unknown with
      | [] -> Ok ()
      | (first, _) :: rest ->
          Error (Printf.sprintf "%s%s may name “%s” or “%s” and %s not open, so what they name is not known. Open %s, wait for the check and rename again."
                   (Theory_name.to_string first)
                   (match List.length rest with 0 -> "" | 1 -> " and 1 other theory" | count -> Printf.sprintf " and %d other theories" count)
                   old replacement (if rest = [] then "is" else "are") (if rest = [] then "it" else "them")) in
    List.fold_left (fun edits document ->
        let* edits = edits in
        let* more = document_edits ~owner ~declaration ~forbidden old replacement document in
        Ok (edits @ more)) (Ok []) documents
