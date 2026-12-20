(* UpperCamelCase names of Menhir's ground nonterminals. *)

let load path =
  let names = Hashtbl.create 16 and constructors = Hashtbl.create 16 in
  List.map
    (fun (line, columns) ->
      match columns with
      | [ name; constructor ] ->
          if not (Token_table.upper_camel constructor) then
            Tsv.fail path line (Printf.sprintf "%s is not an UpperCamelCase name" constructor);
          if Hashtbl.mem names name then Tsv.fail path line (Printf.sprintf "the nonterminal %s is listed twice" name);
          if Hashtbl.mem constructors constructor then
            Tsv.fail path line (Printf.sprintf "the constructor %s is used twice" constructor);
          Hashtbl.replace names name ();
          Hashtbl.replace constructors constructor ();
          (name, constructor)
      | _ -> Tsv.fail path line "expected two tab-separated columns")
    (Tsv.rows path)

let capitalised word = String.capitalize_ascii (String.lowercase_ascii word)

(* The identifiers of a Menhir name, in order: [option(preceded(EQUAL,expr))]
   has the identifiers option, preceded, EQUAL and expr. *)
let identifiers name =
  String.split_on_char ' ' (String.map (fun c -> match c with '(' | ')' | ',' | '\'' -> ' ' | c -> c) name)
  |> List.filter (( <> ) "")

let anonymous_prefix = "__anonymous_"

let identifier ~token word =
  match token word with
  | Some constructor -> constructor
  | None ->
      if String.starts_with ~prefix:anonymous_prefix word then
        "Anonymous" ^ String.sub word (String.length anonymous_prefix) (String.length word - String.length anonymous_prefix)
      else String.concat "" (List.map capitalised (List.filter (( <> ) "") (String.split_on_char '_' word)))

let nonterminals (model : Model.t) ~token ~table =
  let names =
    Array.map
      (fun (n : Model.nonterminal) ->
        match List.assoc_opt n.nonterminal_name table with
        | Some constructor -> constructor
        | None ->
            let base = String.concat "" (List.map (identifier ~token) (identifiers n.nonterminal_name)) in
            if n.start then base ^ "Start" else base)
      model.nonterminals
  in
  let problems = ref [] in
  List.iter
    (fun (name, _) ->
      if not (Array.exists (fun (n : Model.nonterminal) -> n.nonterminal_name = name) model.nonterminals) then
        problems := Printf.sprintf "the nonterminal table names %s, which is not a nonterminal of the grammar" name :: !problems)
    table;
  let seen = Hashtbl.create 512 in
  Array.iter
    (fun (t : Model.terminal) -> Option.iter (fun c -> Hashtbl.replace seen c ("the terminal " ^ t.terminal_name)) (token t.terminal_name))
    model.terminals;
  Array.iteri
    (fun i name ->
      let source = "the nonterminal " ^ model.nonterminals.(i).nonterminal_name in
      match Hashtbl.find_opt seen name with
      | Some other -> problems := Printf.sprintf "%s and %s are both named %s" other source name :: !problems
      | None -> Hashtbl.replace seen name source)
    names;
  if !problems <> [] then failwith (String.concat "\n" (List.rev !problems));
  names
