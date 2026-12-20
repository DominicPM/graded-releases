type binding = { text : string; template : string list option; owners : string list }

let bindings : (string, binding) Hashtbl.t = Hashtbl.create 128

let slot = "·"

let contains ~sub text =
  let n = String.length text and k = String.length sub in
  let rec go from = from + k <= n && (String.sub text from k = sub || go (from + 1)) in
  go 0

(* The pieces of a text between its argument slots, one more than the
   slots. *)
let pieces text =
  let n = String.length text and k = String.length slot in
  let rec go start from found =
    if from + k > n then List.rev (String.sub text start (n - start) :: found)
    else if String.sub text from k = slot then go (from + k) (from + k) (String.sub text start (from - start) :: found)
    else go start (from + 1) found in
  go 0 0 []

let delimiter_character c =
  not (c = ' ' || c = '\t' || c = '\n' || c = '_' || c = '\''
       || (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9'))

(* A delimiter token: a run of symbol characters, with no space, letter,
   digit, underscore or prime that could join it to an argument. *)
let delimiter piece = piece <> "" && String.for_all delimiter_character piece

(* The pieces of a notation template, checked to be atomic: an opening and
   a closing delimiter token that enclose the whole notation, with text
   between adjacent slots. Any other notation is refused rather than given
   a guessed precedence. *)
let parse_template ~where role text =
  let refuse reason =
    failwith (Printf.sprintf "%s: the role %s has the notation template %s, %s" where role text reason) in
  match pieces text with
  | [] | [_] -> None
  | opening :: rest as all ->
      let closing = List.nth rest (List.length rest - 1) in
      let between = List.filteri (fun index _ -> index > 0 && index < List.length all - 1) all in
      if not (delimiter opening && delimiter closing) then
        refuse "which does not begin and end with a delimiter token, as |·| does; the translator does not \
                guess the precedence of any other notation, so bind the role to a name";
      if List.mem "" between then refuse "in which two argument slots are adjacent";
      if List.exists (fun piece -> contains ~sub:opening piece || contains ~sub:closing piece) between then
        refuse "whose delimiters recur between its slots, so that they do not enclose it";
      Some all

let load path =
  let channel = open_in path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read number =
      match input_line channel with
      | line ->
          (match String.split_on_char '\t' line with
           | role :: text :: rest when role <> "" && role.[0] <> '#' && text <> "" ->
               let owners =
                 match rest with
                 | theories :: _ -> List.filter (( <> ) "") (String.split_on_char ',' theories)
                 | [] -> [] in
               let template = parse_template ~where:(Printf.sprintf "%s:%d" path number) role text in
               Hashtbl.replace bindings role { text; template; owners }
           | _ -> ());
          read (number + 1)
      | exception End_of_file -> () in
    read 1)

let loaded () = Hashtbl.length bindings > 0

let binding role =
  match Hashtbl.find_opt bindings role with
  | Some binding -> binding
  | None -> failwith (Printf.sprintf "the library binding table has no role %s" role)

let text role = (binding role).text

let template role = (binding role).template

let name role =
  match binding role with
  | { template = Some _; text; _ } ->
      failwith (Printf.sprintf "the role %s is written with the notation template %s, which has no name" role text)
  | { text; _ } -> text

let has role = Hashtbl.mem bindings role

let owners role = (binding role).owners

let import_requirements owners =
  let module Theories = Map.Make (String) in
  let prefix = "qualified " in
  let add imports owner =
    let qualified = String.starts_with ~prefix owner in
    let name = if qualified then
      String.sub owner (String.length prefix) (String.length owner - String.length prefix)
      else owner in
    Theories.update name (fun existing ->
      Some ((not qualified) || Option.value ~default:false existing)) imports in
  List.fold_left add Theories.empty owners |> Theories.bindings

let render_imports_with aliases imports =
  List.map (fun (name, opened) ->
      let alias = match List.assoc_opt name aliases with None -> "" | Some alias -> " as " ^ alias in
      (if opened then "open import " else "import ") ^ name ^ alias) imports
  |> String.concat "\n"

let render_imports owners = render_imports_with [] (import_requirements owners)

(* Walk the dotted names of generated Graded code, skipping prose and
   literal strings. The caller has already chosen the possible aliases. *)
let fold_names body f initial =
  let length = String.length body in
  let starts i part =
    let size = String.length part in
    i + size <= length && String.sub body i size = part in
  let name_char = function
    | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '\'' | '.' -> true
    | _ -> false in
  let rec end_name i = if i < length && name_char body.[i] then end_name (i + 1) else i in
  let rec end_line i =
    if i >= length || body.[i] = '\n' || body.[i] = '\r' then i else end_line (i + 1) in
  let rec end_string i =
    if i >= length then i else match body.[i] with
    | '"' -> i + 1
    | '\\' -> end_string (i + 2)
    | _ -> end_string (i + 1) in
  let rec end_comment depth i =
    if i >= length then i
    else if starts i "/*" then end_comment (depth + 1) (i + 2)
    else if starts i "*/" then if depth = 1 then i + 2 else end_comment (depth - 1) (i + 2)
    else end_comment depth (i + 1) in
  let rec visit i acc =
    if i >= length then acc
    else if starts i "//" then visit (end_line (i + 2)) acc
    else if starts i "/*" then visit (end_comment 1 (i + 2)) acc
    else if body.[i] = '"' then visit (end_string (i + 1)) acc
    else if name_char body.[i] then
      let stop = end_name (i + 1) in
      visit stop (f acc (String.sub body i (stop - i)) i)
    else visit (i + 1) acc in
  visit 0 initial

let render_body ~aliases owners body =
  let imports = import_requirements owners in
  let aliases = List.filter (fun (name, _) -> List.mem_assoc name imports) aliases in
  if aliases = [] then render_imports_with [] imports, body
  else
    let prefixes = List.map (fun (name, alias) -> (name, name ^ ".", alias)) aliases in
    let active = Hashtbl.create 8 and names = Hashtbl.create 8 in
    let replace = fold_names body (fun edits token offset ->
      let stem = match String.index_opt token '.' with None -> token | Some dot -> String.sub token 0 dot in
      if List.exists (fun (_, _, alias) -> stem = alias) prefixes then Hashtbl.replace names stem ();
      match List.find_opt (fun (_, prefix, _) -> String.starts_with ~prefix token) prefixes with
      | Some (owner, prefix, alias) when String.length token > String.length prefix ->
          let used = Option.value ~default:0 (Hashtbl.find_opt active owner) in
          Hashtbl.replace active owner (used + 1);
          (owner, alias, offset, String.length owner) :: edits
      | _ -> edits) [] in
    let aliases = List.filter (fun (name, alias) ->
        Option.value ~default:0 (Hashtbl.find_opt active name) >= 3 && not (Hashtbl.mem names alias)) aliases in
    if aliases = [] then render_imports_with [] imports, body
    else
      let text = Buffer.create (String.length body) in
      let stop = List.fold_left (fun from (name, alias, offset, length) ->
          if not (List.mem_assoc name aliases) then from
          else (
            Buffer.add_substring text body from (offset - from);
            Buffer.add_string text alias;
            offset + length)) 0 (List.rev replace) in
      Buffer.add_substring text body stop (String.length body - stop);
      render_imports_with aliases imports, Buffer.contents text

let names () = List.sort_uniq compare (Hashtbl.fold (fun role binding found ->
  if String.starts_with ~prefix:"sail external " role || Option.is_some binding.template then found
  else binding.text :: found) bindings [])
