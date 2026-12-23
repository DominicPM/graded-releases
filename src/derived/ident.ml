(** Checked hierarchical names, shared by syntax and declaration packages.
    Names come from sources, so an invalid one is rejected input: every check
    raises [Refusal.Refused]. *)
type t = string * string list

[@@@warning "+4"]

let upper c = c >= 'A' && c <= 'Z'

let letter c = upper c || (c >= 'a' && c <= 'z') || c = '_'

let subscript text index =
  index + 2 < String.length text && text.[index] = '\xE2' && text.[index + 1] = '\x82'
  && text.[index + 2] >= '\x80' && text.[index + 2] <= '\x89'

(* The general-purpose blocks of combining marks: diacritical marks, their
   extension and supplement, marks for symbols, and half marks. *)
let combining code =
  (code >= 0x300 && code <= 0x36F) || (code >= 0x1AB0 && code <= 0x1AFF) || (code >= 0x1DC0 && code <= 0x1DFF)
  || (code >= 0x20D0 && code <= 0x20FF) || (code >= 0xFE20 && code <= 0xFE2F)

let mark text index =
  if index >= String.length text || Char.code text.[index] < 0x80 then 0
  else
    let decoded = String.get_utf_8_uchar text index in
    if Uchar.utf_decode_is_valid decoded && combining (Uchar.to_int (Uchar.utf_decode_uchar decoded))
    then Uchar.utf_decode_length decoded else 0

let continues text first =
  let rec from index =
    index >= String.length text ||
    (let c = text.[index] in
     if letter c || (c >= '0' && c <= '9') || c = '\'' then from (index + 1)
     else if subscript text index then from (index + 3)
     else match mark text index with 0 -> false | length -> from (index + length)) in
  from first

let valid s = s <> "" && letter s.[0] && continues s 1

let word s = s <> "" && mark s 0 = 0 && continues s 0

let of_components parts = match parts with
  | first :: rest when List.for_all valid parts -> Some (first, rest)
  | [] | _ :: _ -> None

let components (first, rest) = first :: rest

let make parts = match of_components parts with
  | Some t -> t
  | None ->
      Refusal.refuse (Printf.sprintf "\u{201C}%s\u{201D} is not a name: each dot-separated component begins with a letter or _ \
                              and continues with letters, digits, subscript digits, _, ' or combining marks" (String.concat "." parts))

let of_string s = make (String.split_on_char '.' s)

let of_string_opt s = of_components (String.split_on_char '.' s)

let equal (first, rest) (other_first, other_rest) = String.equal first other_first && List.equal String.equal rest other_rest

let compare (first, rest) (other_first, other_rest) = match String.compare first other_first with
  | 0 -> List.compare String.compare rest other_rest
  | order -> order

let to_string t = String.concat "." (components t)

(* The spelling read a character at a time: a component's characters, then
   the dot before the next component. *)
let compare_spelling left right =
  let next text index rest =
    if index < String.length text then Some (text.[index], text, index + 1, rest)
    else match rest with
      | [] -> None
      | following :: rest -> Some ('.', following, 0, rest) in
  let rec walk left right = match left, right with
    | None, None -> 0
    | None, Some _ -> -1
    | Some _, None -> 1
    | Some (a, left_text, left_index, left_rest), Some (b, right_text, right_index, right_rest) ->
        if a <> b then Char.compare a b
        else walk (next left_text left_index left_rest) (next right_text right_index right_rest) in
  let start (first, rest) = next first 0 rest in
  walk (start left) (start right)

let basename (first, rest) =
  let rec last name = function [] -> name | following :: rest -> last following rest in
  last first rest

let short_spelling s =
  match of_string_opt s with
  | Some t -> basename t
  | None -> s

let namespace_refusal_of parts =
  if List.for_all (fun s -> upper s.[0]) parts then None
  else Some (Printf.sprintf "%s is not a namespace: each component of a namespace begins with an uppercase letter"
               (String.concat "." parts))

let namespace_refusal t = namespace_refusal_of (components t)

let namespace t =
  match namespace_refusal t with
  | Some reason -> Refusal.refuse reason
  | None -> t

let block_namespace t =
  match List.rev (components t) with
  | [] -> t
  | _ :: enclosing ->
      Option.iter Refusal.refuse (namespace_refusal_of (List.rev enclosing));
      t

let qualify prefix (first, rest) = let prefix_first, prefix_rest = namespace prefix in
  prefix_first, prefix_rest @ first :: rest

let qualified prefix (first, rest) =
  match namespace_refusal prefix with
  | Some reason -> Error reason
  | None -> let prefix_first, prefix_rest = prefix in Ok (prefix_first, prefix_rest @ first :: rest)

let sibling name spelling =
  let rec enclosing = function [] | [_] -> [] | part :: rest -> part :: enclosing rest in
  make (enclosing (components name) @ [spelling])
