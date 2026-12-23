[@@@warning "+4"]

(** Strict JSON parsing and encoding with explicit input and recursion limits. *)
type t =
  | Null
  | Bool of bool
  | Number of string
  | String of string
  | Array of t list
  | Object of (string * t) list

type error = { offset : int; message : string }

exception Error of error

exception Schema of { path : string list; message : string }

exception Unencodable of string

let unencodable message = raise (Unencodable message)

let reject offset message = raise (Error {offset; message})

module Names = Set.Make (String)

let validate_utf8 text =
  Option.iter (fun offset -> reject offset "invalid UTF-8") (Graded_core.Text.invalid_offset text)

let digit = function '0' .. '9' -> true | _ -> false

let number_end text start =
  let length = String.length text and pos = ref start in
  let at char = !pos < length && text.[!pos] = char in
  let digits () =
    let first = !pos in
    while !pos < length && digit text.[!pos] do incr pos done;
    if !pos = first then reject !pos "expected decimal digits" in
  if at '-' then incr pos;
  if at '0' then incr pos else digits ();
  if at '.' then (incr pos; digits ());
  if at 'e' || at 'E' then (
    incr pos;
    if at '+' || at '-' then incr pos;
    digits ());
  !pos

(* Read one JSON text, checking all of it as strictly, but building only
   what [build] asks for: each value [build depth name] answers [false] for,
   given its depth and, for an object's member, its name, is checked and
   then dropped as [Null], with everything inside it. *)
let read ~max_bytes ~max_depth ~max_nodes ~build text =
  let length = String.length text in
  if length > max_bytes then reject 0 "JSON byte limit exceeded";
  validate_utf8 text;
  let pos = ref 0 and nodes = ref 0 in
  let whitespace () =
    while !pos < length && List.mem text.[!pos] [' '; '\t'; '\r'; '\n'] do incr pos done in
  let expect char =
    if !pos >= length || text.[!pos] <> char then
      reject !pos (Printf.sprintf "expected %C" char);
    incr pos in
  let hex () =
    if !pos + 4 > length then reject !pos "incomplete Unicode escape";
    let value = ref 0 in
    for _ = 1 to 4 do
      let digit = match text.[!pos] with
        | '0' .. '9' as c -> Char.code c - Char.code '0'
        | 'a' .. 'f' as c -> Char.code c - Char.code 'a' + 10
        | 'A' .. 'F' as c -> Char.code c - Char.code 'A' + 10
        | _ -> reject !pos "invalid Unicode escape" in
      value := (!value lsl 4) lor digit;
      incr pos
    done;
    !value in
  let string ~kept =
    expect '"';
    let output = Buffer.create (if kept then 32 else 0) in
    let add_char c = if kept then Buffer.add_char output c in
    let rec characters () =
      if !pos = length then reject !pos "unterminated string";
      let c = text.[!pos] in
      incr pos;
      match c with
      | '"' -> Buffer.contents output
      | '\\' ->
          if !pos = length then reject !pos "incomplete string escape";
          let escaped = text.[!pos] in
          incr pos;
          (match escaped with
           | '"' | '\\' | '/' -> add_char escaped
           | 'b' -> add_char '\b'
           | 'f' -> add_char '\012'
           | 'n' -> add_char '\n'
           | 'r' -> add_char '\r'
           | 't' -> add_char '\t'
           | 'u' ->
               let first = hex () in
               let code =
                 if first >= 0xD800 && first <= 0xDBFF then (
                   expect '\\'; expect 'u';
                   let second = hex () in
                   if second < 0xDC00 || second > 0xDFFF then
                     reject (!pos - 4) "expected low surrogate";
                   0x10000 + ((first - 0xD800) lsl 10) + second - 0xDC00)
                 else if first >= 0xDC00 && first <= 0xDFFF then
                   reject (!pos - 4) "unpaired low surrogate"
                 else first in
               if kept then Buffer.add_utf_8_uchar output (Uchar.of_int code)
           | _ -> reject (!pos - 1) "unknown string escape");
          characters ()
      | c when Char.code c < 0x20 -> reject (!pos - 1) "unescaped control character"
      | c -> add_char c; characters () in
    characters () in
  let literal spelling value =
    let size = String.length spelling in
    if !pos + size > length || String.sub text !pos size <> spelling then
      reject !pos ("expected " ^ spelling);
    pos := !pos + size;
    value in
  let rec value ~kept depth =
    if depth > max_depth then reject !pos "JSON nesting limit exceeded";
    incr nodes;
    if !nodes > max_nodes then reject !pos "JSON node limit exceeded";
    whitespace ();
    if !pos = length then reject !pos "expected JSON value";
    match text.[!pos] with
    | '"' -> let text = string ~kept in if kept then String text else Null
    | 'n' -> literal "null" Null
    | 't' -> literal "true" (Bool true)
    | 'f' -> literal "false" (Bool false)
    | '[' ->
        incr pos;
        whitespace ();
        if !pos < length && text.[!pos] = ']' then (incr pos; Array [])
        else
          let rec elements acc =
            let element = value ~kept:(kept && build (depth + 1) None) (depth + 1) in
            let acc = if kept then element :: acc else acc in
            whitespace ();
            if !pos < length && text.[!pos] = ']' then (
              incr pos; if kept then Array (List.rev acc) else Null)
            else (expect ','; elements acc) in
          elements []
    | '{' ->
        incr pos;
        whitespace ();
        if !pos < length && text.[!pos] = '}' then (incr pos; Object [])
        else
          let rec members seen acc =
            whitespace ();
            let offset = !pos in
            let name = string ~kept:true in
            if Names.mem name seen then reject offset ("duplicate object member " ^ name);
            whitespace (); expect ':';
            let item_kept = kept && build (depth + 1) (Some name) in
            let item = value ~kept:item_kept (depth + 1) in
            let acc = if item_kept then (name, item) :: acc else acc in
            whitespace ();
            if !pos < length && text.[!pos] = '}' then (
              incr pos; if kept then Object (List.rev acc) else Null)
            else (expect ','; members (Names.add name seen) acc) in
          members Names.empty []
    | '-' | '0' .. '9' ->
        let start = !pos in
        pos := number_end text start;
        if kept then Number (String.sub text start (!pos - start)) else Null
    | _ -> reject !pos "expected JSON value" in
  let result = value ~kept:(build 0 None) 0 in
  whitespace ();
  if !pos <> length then reject !pos "unexpected input after JSON value";
  result

let parse ?(max_bytes = 1_048_576) ?(max_depth = 128) ?(max_nodes = 100_000) text =
  read ~max_bytes ~max_depth ~max_nodes ~build:(fun _ _ -> true) text

let members ?(max_bytes = 1_048_576) ?(max_depth = 128) ?(max_nodes = 100_000) names text =
  let build depth name = match depth, name with
    | 0, _ -> true
    | 1, Some name -> List.mem name names
    | 1, None -> false
    | _ -> true in
  match read ~max_bytes ~max_depth ~max_nodes ~build text with
  | Object members -> members
  | Null | Bool _ | Number _ | String _ | Array _ -> []

let write_encoded ?output ~max_bytes ~max_depth json =
  let bytes = ref 0 in
  let add_substring text start length =
    if length > max_bytes - !bytes then unencodable "JSON byte limit exceeded";
    bytes := !bytes + length;
    Option.iter (fun output -> Buffer.add_substring output text start length) output in
  let add text = add_substring text 0 (String.length text) in
  let escape = function
    | '"' -> Some "\\\""
    | '\\' -> Some "\\\\"
    | '\n' -> Some "\\n"
    | '\r' -> Some "\\r"
    | '\t' -> Some "\\t"
    | c when Char.code c < 0x20 -> Some (Printf.sprintf "\\u%04x" (Char.code c))
    | _ -> None in
  (* Unescaped runs are copied whole; only escapes allocate. *)
  let string text =
    (try validate_utf8 text with Error {message; _} -> unencodable message);
    add "\"";
    let length = String.length text in
    let rec copy start index =
      if index = length then add_substring text start (index - start)
      else match escape text.[index] with
        | None -> copy start (index + 1)
        | Some escaped ->
            add_substring text start (index - start);
            add escaped;
            copy (index + 1) (index + 1) in
    copy 0 0;
    add "\"" in
  let rec write depth = function
    | _ when depth > max_depth -> unencodable "JSON nesting limit exceeded"
    | Null -> add "null"
    | Bool true -> add "true"
    | Bool false -> add "false"
    | Number text ->
        let valid = text <> "" && (try number_end text 0 = String.length text with Error _ -> false) in
        if not valid then unencodable ("invalid JSON number " ^ text);
        add text
    | String text -> string text
    | Array values ->
        add "[";
        List.iteri (fun i value -> if i > 0 then add ","; write (depth + 1) value) values;
        add "]"
    | Object members ->
        add "{";
        ignore (List.fold_left (fun seen (name, value) ->
            if Names.mem name seen then unencodable ("duplicate object member " ^ name);
            if not (Names.is_empty seen) then add ",";
            string name; add ":"; write (depth + 1) value;
            Names.add name seen) Names.empty members);
        add "}" in
  write 0 json;
  !bytes

let encoded_size ?(max_bytes = 1_048_576) ?(max_depth = 128) json =
  write_encoded ~max_bytes ~max_depth json

let retained_bytes ?(poll = fun () -> ()) ?(max_depth = 128) ~max_bytes json =
  if max_bytes < 0 || max_depth < 0 then invalid_arg "JSON storage limits must be nonnegative";
  let word_bytes = Sys.word_size / 8 in
  let bytes = ref 0 in
  let add size =
    if size > max_bytes - !bytes then unencodable "JSON retained storage limit exceeded";
    bytes := !bytes + size in
  let words count = add (count * word_bytes) in
  let string text = words (2 + String.length text / word_bytes) in
  let rec visit depth value =
    poll ();
    if depth > max_depth then unencodable "JSON nesting limit exceeded";
    match value with
    | Null -> ()
    | Bool _ -> words 2
    | Number text | String text -> words 2; string text
    | Array values ->
        words 2;
        List.iter (fun value -> words 3; visit (depth + 1) value) values
    | Object members ->
        words 2;
        List.iter (fun (name, value) -> words 6; string name; visit (depth + 1) value) members in
  visit 0 json;
  !bytes

let encode ?(max_bytes = 1_048_576) ?(max_depth = 128) json =
  let output = Buffer.create 256 in
  ignore (write_encoded ~output ~max_bytes ~max_depth json);
  Buffer.contents output

let integer number = Number (string_of_int number)

let schema message = raise (Schema {path = []; message})

let within segment decode =
  try decode () with Schema {path; message} -> raise (Schema {path = segment :: path; message})

let path_to_string path =
  String.concat "" (List.mapi (fun index segment ->
      if index = 0 || String.starts_with ~prefix:"[" segment then segment else "." ^ segment) path)

let schema_message path message = if path = [] then message else path_to_string path ^ ": " ^ message

let as_integer = function
  | Number spelling ->
      (match int_of_string_opt spelling with
       | Some number when spelling = string_of_int number -> number
       | _ -> schema "expected an integer in canonical decimal spelling within the native range")
  | Null | Bool _ | String _ | Array _ | Object _ -> schema "expected an integer"

let as_string = function
  | String text -> text
  | Null | Bool _ | Number _ | Array _ | Object _ -> schema "expected a string"

let as_array = function
  | Array values -> values
  | Null | Bool _ | Number _ | String _ | Object _ -> schema "expected an array"

let as_object = function
  | Object members -> members
  | Null | Bool _ | Number _ | String _ | Array _ -> schema "expected an object"

let member_opt name json =
  match List.filter (fun (key, _) -> key = name) (as_object json) with
  | [(_, value)] -> Some value
  | [] -> None
  | _ -> schema ("duplicate object member " ^ name)

let member name json =
  match member_opt name json with Some value -> value | None -> schema ("missing object member " ^ name)

let field name decode json = within name (fun () -> decode (member name json))

let elements decode json = List.mapi (fun index value -> within (Printf.sprintf "[%d]" index) (fun () -> decode value)) (as_array json)
