[@@@warning "+4"]

(** Escaping; see the interface. *)

let escaped ~quotes = function
  | '&' -> Some "&amp;"
  | '<' -> Some "&lt;"
  | '>' -> Some "&gt;"
  | '"' when quotes -> Some "&quot;"
  | '\'' when quotes -> Some "&#39;"
  | _ -> None

(* Runs that need no escape are copied whole. *)
let add_escaped ~quotes buffer text position length =
  let stop = position + length in
  let run = ref position in
  for index = position to stop - 1 do
    match escaped ~quotes (String.unsafe_get text index) with
    | Some entity ->
        Buffer.add_substring buffer text !run (index - !run);
        Buffer.add_string buffer entity;
        run := index + 1
    | None -> ()
  done;
  Buffer.add_substring buffer text !run (stop - !run)

(* Most text needs no escape, and is returned as it is. *)
let escape ~quotes text =
  if not (String.exists (fun character -> Option.is_some (escaped ~quotes character)) text) then text
  else begin
    let buffer = Buffer.create (String.length text + 16) in
    add_escaped ~quotes buffer text 0 (String.length text);
    Buffer.contents buffer
  end

type t = string

let empty = ""

let text = escape ~quotes:false

let attribute = escape ~quotes:true

let markup literal = string_of_format literal

let int = string_of_int

let ( ++ ) = ( ^ )

let concat ?(separator = empty) = String.concat separator

let name what value =
  let valid = String.length value > 0 && (match value.[0] with 'a'..'z' -> true | _ -> false)
              && String.for_all (function 'a'..'z' | '0'..'9' | '-' -> true | _ -> false) value in
  if not valid then invalid_arg (Printf.sprintf "Html: invalid %s %S" what value)

let start buffer ~attributes element =
  name "element name" element;
  Buffer.add_char buffer '<';
  Buffer.add_string buffer element;
  List.iter (fun (key, value) ->
      name "attribute name" key;
      Buffer.add_char buffer ' ';
      Buffer.add_string buffer key;
      Buffer.add_string buffer "=\"";
      add_escaped ~quotes:true buffer value 0 (String.length value);
      Buffer.add_char buffer '"') attributes;
  Buffer.add_char buffer '>'

let element ?(attributes = []) element content =
  let buffer = Buffer.create (String.length content + 64) in
  start buffer ~attributes element;
  Buffer.add_string buffer content;
  Buffer.add_string buffer "</";
  Buffer.add_string buffer element;
  Buffer.add_char buffer '>';
  Buffer.contents buffer

let void ?(attributes = []) element =
  let buffer = Buffer.create 64 in
  start buffer ~attributes element;
  Buffer.contents buffer

let reindent ?(at_line_start = false) ?(indentation = 0) ~column html =
  if column = 0 && indentation = 0 then html
  else begin
    let buffer = Buffer.create (String.length html + indentation) in
    Buffer.add_string buffer (String.make indentation ' ');
    let skip = ref (if at_line_start then column else 0) in
    String.iter (fun character ->
        if character = ' ' && !skip > 0 then decr skip
        else begin
          Buffer.add_char buffer character;
          skip := if character = '\n' then column else 0
        end) html;
    Buffer.contents buffer
  end

(* A tag begins at the offset or ends before it: entities and escaped text
   hold neither angle bracket. *)
let at_tag what length byte offset =
  if not (offset = 0 || offset = length
          || (offset > 0 && offset < length && (byte offset = '<' || byte (offset - 1) = '>')))
  then invalid_arg ("Html." ^ what ^ ": not at a tag")

let cut html offset =
  let length = String.length html in
  at_tag "cut" length (String.get html) offset;
  String.sub html 0 offset, String.sub html offset (length - offset)

let find html literal = Graded.Text.find html (string_of_format literal)

let trusted html = html

let is_empty html = html = ""

let to_string html = html

type buffer = Buffer.t

let buffer = Buffer.create

let add = Buffer.add_string

let add_text buffer text position length =
  if position < 0 || length < 0 || position > String.length text - length then invalid_arg "Html.add_text";
  add_escaped ~quotes:false buffer text position length

let contents = Buffer.contents

let length = Buffer.length

let contents_inserting buffer offset html =
  let length = Buffer.length buffer and inserted = String.length html in
  at_tag "contents_inserting" length (Buffer.nth buffer) offset;
  let bytes = Bytes.create (length + inserted) in
  Buffer.blit buffer 0 bytes 0 offset;
  Bytes.blit_string html 0 bytes offset inserted;
  Buffer.blit buffer offset bytes (offset + inserted) (length - offset);
  Bytes.unsafe_to_string bytes

let fragment text =
  let buffer = Buffer.create (String.length text) in
  String.iter (fun character -> match character with
      | 'A'..'Z' | 'a'..'z' | '0'..'9' | '-' | '.' | '_' | '~' -> Buffer.add_char buffer character
      | _ -> Buffer.add_string buffer (Printf.sprintf "%%%02X" (Char.code character))) text;
  Buffer.contents buffer

let entities = ["&lt;", '<'; "&gt;", '>'; "&quot;", '"'; "&#39;", '\''; "&amp;", '&']

let unescape text =
  let buffer = Buffer.create (String.length text) in
  let length = String.length text in
  let rec go index =
    if index < length then
      if text.[index] = '&' then
        match List.find_opt (fun (entity, _) -> index + String.length entity <= length
                                                && String.sub text index (String.length entity) = entity) entities with
        | Some (entity, character) -> Buffer.add_char buffer character; go (index + String.length entity)
        | None -> Buffer.add_char buffer '&'; go (index + 1)
      else (Buffer.add_char buffer text.[index]; go (index + 1)) in
  go 0;
  Buffer.contents buffer
