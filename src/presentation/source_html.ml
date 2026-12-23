[@@@warning "+4"]

(** Highlighted, linked text; see the interface. *)
open Graded
module Features = Graded_editor.Source_features

type link = { start : int; stop : int; expansion : string option; entity : Documentation.entity }

type t = {
  text : string;
  tokens : Lexer.token array;
  classes : Features.token_type option array;
  links : (int, link) Hashtbl.t;  (** By the index of the token each begins at. *)
}

let tokens prepared = prepared.tokens

(* Claim links shortest first, so that a name inside a captured term keeps
   its own link; a span two declarations claim stays unlinked. *)
let resolve text (tokens : Lexer.token array) links =
  let starts = Hashtbl.create (Array.length tokens) and stops = Hashtbl.create (Array.length tokens) in
  Array.iteri (fun index (token : Lexer.token) ->
      Hashtbl.replace starts token.range.start index; Hashtbl.replace stops token.range.stop ()) tokens;
  let aligned link = Hashtbl.mem starts link.start && Hashtbl.mem stops link.stop && link.start < link.stop in
  let by_span = Hashtbl.create 64 in
  List.iter (fun link -> if aligned link then
      let span = (link.start, link.stop) in
      let entities = Option.value ~default:[] (Hashtbl.find_opt by_span span) in
      if not (List.mem (link.entity, link.expansion) entities) then Hashtbl.replace by_span span ((link.entity, link.expansion) :: entities)) links;
  let candidates = Hashtbl.fold (fun (start, stop) entities found -> match entities with
      | [(entity, expansion)] -> {start; stop; entity; expansion} :: found
      | _ -> found) by_span []
    |> List.sort (fun a b -> compare (a.stop - a.start, a.start) (b.stop - b.start, b.start)) in
  let claimed = Bytes.make (String.length text) '\000' in
  let accepted = Hashtbl.create 64 in
  List.iter (fun link ->
      let free = ref true in
      for offset = link.start to link.stop - 1 do if Bytes.get claimed offset <> '\000' then free := false done;
      if !free then (
        Bytes.fill claimed link.start (link.stop - link.start) '\001';
        Hashtbl.replace accepted (Hashtbl.find starts link.start) link)) candidates;
  accepted

let prepare text classified links =
  let tokens = Array.map fst classified in
  {text; tokens; classes = Array.map snd classified; links = resolve text tokens links}

(* The first token at or after a byte offset. *)
let token_at (tokens : Lexer.token array) offset =
  let low = ref 0 and high = ref (Array.length tokens) in
  while !low < !high do
    let middle = (!low + !high) / 2 in
    if tokens.(middle).range.start < offset then low := middle + 1 else high := middle
  done;
  !low

(* A type constructor's occurrence spans the type it heads, such as
   [(list α)]; the link is its name, dots and all. *)
let type_name (tokens : Lexer.token array) (range : Source.range) =
  let index = ref (token_at tokens range.start) in
  while !index < Array.length tokens && tokens.(!index).range.stop <= range.stop
        && (match[@warning "-4"] tokens.(!index).kind with Name _ -> false | _ -> true) do incr index done;
  if !index >= Array.length tokens || tokens.(!index).range.stop > range.stop then None
  else
    let last = ref !index in
    let touching a b = tokens.(a).Lexer.range.stop = tokens.(b).Lexer.range.start in
    while !last + 2 < Array.length tokens && Lexer.spelling tokens.(!last + 1) = "." && touching !last (!last + 1)
          && touching (!last + 1) (!last + 2) && (match[@warning "-4"] tokens.(!last + 2).kind with Name _ -> true | _ -> false) do
      last := !last + 2
    done;
    Some (tokens.(!index).range.start, tokens.(!last).range.stop)

let occurrence_links ?(alias_expansion = fun _ _ -> None) ~type_entity tokens occurrences =
  List.filter_map (fun (occurrence : Parser.occurrence) ->
      let whole entity = Option.map (fun entity -> {start = occurrence.range.start; stop = occurrence.range.stop; entity; expansion=None}) entity in
      match occurrence.kind with
      | Constant name -> whole (Entity_index.entity Constant name)
      | Notation name -> whole (Entity_index.entity Notation name)
      | Fact name -> whole (Entity_index.entity Fact name)
      | Type_alias (name, arguments) ->
          Option.bind (type_entity name) (fun entity ->
              Option.map (fun (start, stop) -> {start; stop; entity; expansion=Option.bind arguments (alias_expansion name)})
                (type_name tokens occurrence.range))
      | Type_constructor name ->
          Option.bind (type_entity name) (fun entity ->
              Option.map (fun (start, stop) -> {start; stop; entity; expansion=None}) (type_name tokens occurrence.range))
      | Variable _ | Type_variable _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None) occurrences

let display ?alias_expansion ~type_entity ~constructor (text, occurrences) =
  let source = Source.make ~uri:"display" ~version:0 text in
  (* A display the printer produced reads as tokens; one that does not is a
     defect to publish nothing for, not text to leave unhighlighted. *)
  let tokens = try Lexer.scan (Source.whole source) with Lexer.Error diagnostic ->
    Publication_error.fail (Printf.sprintf "a displayed statement does not lex (%s): %s"
                              (Diagnostic.to_string diagnostic) (Syntax_error.quoted text)) in
  let classes = Array.make (Array.length tokens) None in
  (* The innermost occurrence classifies the tokens it covers. *)
  let by_width = List.sort (fun (a : Parser.occurrence) (b : Parser.occurrence) ->
      compare (a.range.stop - a.range.start) (b.range.stop - b.range.start)) occurrences in
  List.iter (fun (occurrence : Parser.occurrence) ->
      let kind : Features.token_type option = match occurrence.kind with
        | Variable _ -> Some Variable
        | Type_variable _ | Type_constructor _ | Type_alias _ -> Some Type
        | Constant name -> Some (if constructor name then Enum_member else Function)
        | Notation _ -> Some Operator
        | Fact _ | Application _ | Lambda _ | Notated _ | Qualified _ | Parentheses _ -> None in
      (* The tokens it covers begin at or after its start, found by binary
         search, and before its stop. An occurrence that classes nothing, as
         an application spanning the display does, covers none of them. *)
      if Option.is_some kind then begin
        let index = ref (token_at tokens occurrence.range.start) in
        while !index < Array.length tokens && tokens.(!index).range.start < occurrence.range.stop do
          if classes.(!index) = None && tokens.(!index).range.stop <= occurrence.range.stop then classes.(!index) <- kind;
          incr index
        done
      end) by_width;
  Array.iteri (fun index (token : Lexer.token) -> if classes.(index) = None then
      (* Only a literal is classed by its token kind. *)
      classes.(index) <- (match[@warning "-4"] token.kind with
          | String _ | Character _ -> Some Features.String
          | Name name when List.mem name Keywords.reserved -> Some Keyword
          | _ -> None)) tokens;
  prepare text (Array.mapi (fun index token -> token, classes.(index)) tokens) (occurrence_links ?alias_expansion ~type_entity tokens occurrences)

(* The span of each class, with short names: a rendered library has
   millions of tokens. *)
let comment = Html.markup "<span class=\"c\">"

let opening : Features.token_type -> Html.t = function
  | Keyword | Decorator -> Html.markup "<span class=\"k\">"
  | Type -> Html.markup "<span class=\"t\">"
  | Variable -> Html.markup "<span class=\"v\">"
  | String -> Html.markup "<span class=\"s\">"
  | Comment -> comment
  | Function -> Html.markup "<span class=\"f\">"
  | Enum_member -> Html.markup "<span class=\"e\">"
  | Operator -> Html.markup "<span class=\"o\">"

let closing = Html.markup "</span>"

let first_token prepared offset = token_at prepared.tokens offset

let add buffer prepared (linker : Documentation_html.linker) first last =
  let gap start stop =
    if start < stop then begin
      let blank = ref true in
      for offset = start to stop - 1 do
        match prepared.text.[offset] with ' ' | '\t' | '\n' | '\r' | '\012' -> () | _ -> blank := false
      done;
      if !blank then Html.add_text buffer prepared.text start (stop - start)
      else begin
        Html.add buffer comment;
        Html.add_text buffer prepared.text start (stop - start);
        Html.add buffer closing
      end
    end in
  (* The open link's closing tag and the offset where its text ends; a
     literal the lexer splits, such as [++], is coloured as its first token. *)
  let open_link = ref None and link_class = ref None in
  let close_link () = Option.iter (fun (closing, _) -> Html.add buffer closing) !open_link; open_link := None in
  let cursor = ref first in
  (* A token that began before [first], such as documentation running over
     several lines, is shown from [first] in its own class. *)
  let index = ref (first_token prepared first) in
  if !index > 0 && prepared.tokens.(!index - 1).Lexer.range.stop > first then decr index;
  while !index < Array.length prepared.tokens && prepared.tokens.(!index).Lexer.range.start < last do
    let token = prepared.tokens.(!index) in
    let from = max first token.range.start in
    let stop = min last token.range.stop in
    (* Text between a link's tokens belongs inside the link. *)
    if !open_link = None then gap !cursor from
    else Html.add_text buffer prepared.text !cursor (from - !cursor);
    (match Hashtbl.find_opt prepared.links !index with
     | Some link when !open_link = None ->
         link_class := prepared.classes.(!index);
         let opening, closing = Documentation_html.link_tags ?expansion:link.expansion linker link.entity in
         Html.add buffer opening;
         open_link := Some (closing, link.stop)
     | _ -> ());
    let class_ = match prepared.classes.(!index), !open_link with
      | None, Some _ -> !link_class
      | class_, _ -> class_ in
    let spelled opening =
      Html.add buffer opening;
      Html.add_text buffer prepared.text from (stop - from);
      Html.add buffer closing in
    (* Documentation is styled whatever its class. *)
    (match[@warning "-4"] class_, token.kind with
     | _, Documentation _ -> spelled comment
     | Some kind, _ -> spelled (opening kind)
     | None, _ -> Html.add_text buffer prepared.text from (stop - from));
    cursor := stop;
    (* Close the link once its last token is written. *)
    (match !open_link with
     | Some (_, ends) when ends <= stop || stop >= last -> close_link ()
     | _ -> ());
    incr index
  done;
  close_link ();
  gap !cursor last

let render prepared linker first last =
  let buffer = Html.buffer (2 * (last - first) + 64) in
  add buffer prepared linker first last;
  Html.contents buffer

let all prepared linker = render prepared linker 0 (String.length prepared.text)

let line_spans prepared =
  let text = prepared.text in
  let length = String.length text in
  let rec split start found =
    if start >= length then List.rev found else
    let stop = match String.index_from_opt text start '\n' with Some newline -> newline | None -> length in
    let shown = if stop > start && text.[stop - 1] = '\r' then stop - 1 else stop in
    let found = (start, shown) :: found in
    if stop >= length then List.rev found else split (stop + 1) found in
  Array.of_list (split 0 [])
