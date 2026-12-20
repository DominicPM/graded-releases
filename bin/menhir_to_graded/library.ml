(* The library table. *)

type t = { roles : (string, string * string list) Hashtbl.t; mutable needed : string list; mutable played : string list }

let load paths =
  let roles = Hashtbl.create 32 in
  List.iter
    (fun path ->
      List.iter
        (fun (line, columns) ->
          let role, name, owners =
            match columns with
            | [ role; name ] -> (role, name, [])
            | [ role; name; owners ] -> (role, name, if owners = "" then [] else String.split_on_char ',' owners)
            | _ -> Tsv.fail path line "expected two or three tab-separated columns"
          in
          if name = "" then Tsv.fail path line (Printf.sprintf "the role %s has no Graded name" role);
          if Hashtbl.mem roles role then Tsv.fail path line (Printf.sprintf "the role %s is given twice" role);
          Hashtbl.replace roles role (name, owners))
        (Tsv.rows path))
    paths;
  { roles; needed = []; played = [] }

let use table role =
  match Hashtbl.find_opt table.roles role with
  | Some (name, owners) ->
      if not (List.mem role table.played) then table.played <- role :: table.played;
      List.iter (fun owner -> if not (List.mem owner table.needed) then table.needed <- table.needed @ [ owner ]) owners;
      name
  | None -> failwith (Printf.sprintf "the library table has no row for the role %s" role)

let slot = "·"

let apply table role arguments =
  let template = use table role in
  (* The template's pieces between its slots: [from] begins the current piece
     and [at] is the next position to test for a slot. *)
  let n = String.length template and width = String.length slot in
  let rec split from at acc =
    if at + width > n then List.rev (String.sub template from (n - from) :: acc)
    else if String.sub template at width = slot then split (at + width) (at + width) (String.sub template from (at - from) :: acc)
    else split from (at + 1) acc
  in
  let pieces = split 0 0 [] in
  if List.length pieces <> List.length arguments + 1 then
    failwith
      (Printf.sprintf "the template %s of the role %s takes %d arguments, not %d" template role (List.length pieces - 1)
         (List.length arguments));
  match pieces with
  | first :: rest -> List.fold_left2 (fun text argument piece -> text ^ argument ^ piece) first arguments rest
  | [] -> assert false

let owners table = table.needed

let used table role = List.mem role table.played

let reset table =
  table.needed <- [];
  table.played <- []
