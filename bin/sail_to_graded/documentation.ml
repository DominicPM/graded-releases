let entries : (string, string) Hashtbl.t = Hashtbl.create 4096

let load path =
  let channel = open_in path in
  Fun.protect ~finally:(fun () -> close_in channel) (fun () ->
    let rec read () =
      match input_line channel with
      | line ->
          (match String.index_opt line '\t' with
           | Some i when i > 0 && line.[0] <> '#' ->
               Hashtbl.replace entries (String.sub line 0 i) (String.sub line (i + 1) (String.length line - i - 1))
           | _ -> ());
          read ()
      | exception End_of_file -> () in
    read ())

let find name = Hashtbl.find_opt entries name

let docstring ?(indent = 0) text =
  let prefix = String.make indent ' ' ^ "/// " in
  let limit = 80 - String.length prefix in
  let words = List.filter (( <> ) "") (String.split_on_char ' ' text) in
  let lines, last =
    List.fold_left (fun (lines, current) word ->
      if current = "" then (lines, word)
      else if Graded.length current + 1 + Graded.length word > limit then (current :: lines, word)
      else (lines, current ^ " " ^ word)) ([], "") words in
  String.concat "" (List.rev_map (fun line -> prefix ^ line ^ "\n") (last :: lines))

let allow = "#[allow(missing_documentation)]"

let documented name = Hashtbl.mem entries name

let undocumented ?(indent = 0) () = String.make indent ' ' ^ allow ^ "\n"

let member ?indent name =
  match find name with
  | Some text -> docstring ?indent text
  | None -> ""

let block ?indent ?detail name =
  match find name with
  | Some text -> docstring ?indent (match detail with Some d -> text ^ " " ^ d | None -> text)
  | None -> undocumented ?indent ()
