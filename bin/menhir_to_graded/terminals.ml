(* The grammar's terminals, paired with their rows of the token table. *)

type terminal = { index : int; row : Token_table.row; alias : string option; payload : string option; token : bool }

type t = terminal list

let make (model : Model.t) (table : Token_table.row list) =
  let named = List.filter (fun (_, (t : Model.terminal)) -> t.terminal_kind <> Model.End) (List.mapi (fun i t -> (i, t)) (Array.to_list model.terminals)) in
  List.iter
    (fun (_, (t : Model.terminal)) ->
      if not (List.exists (fun (row : Token_table.row) -> row.token = t.terminal_name) table) then
        failwith (Printf.sprintf "the terminal %s is not in the token table" t.terminal_name))
    named;
  List.map
    (fun (row : Token_table.row) ->
      match List.find_opt (fun (_, (t : Model.terminal)) -> t.terminal_name = row.token) named with
      | Some (index, t) -> { index; row; alias = t.alias; payload = t.payload; token = t.terminal_kind = Model.Regular }
      | None -> failwith (Printf.sprintf "the token table names %s, which is not a terminal of the grammar" row.token))
    table

let constructor terminals index =
  match List.find_opt (fun t -> t.index = index) terminals with
  | Some t -> t.row.constructor
  | None -> failwith (Printf.sprintf "the terminal %d is Menhir's end of the input, which has no constructor" index)

let constructor_of_name terminals name =
  Option.map (fun t -> t.row.constructor) (List.find_opt (fun t -> t.row.token = name) terminals)

let keyword alias = String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || c = '_') alias

let summary t =
  match t.row.description, t.alias with
  | Some sentence, _ -> sentence
  | None, Some alias when t.payload = None && alias <> "" ->
      if keyword alias then Printf.sprintf "The keyword %s." (Documentation.code alias)
      else Printf.sprintf "The symbol %s." (Documentation.code alias)
  | None, _ -> failwith (Printf.sprintf "the terminal %s needs a sentence in the token table" t.row.token)
