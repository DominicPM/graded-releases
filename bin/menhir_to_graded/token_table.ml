(* The token table. *)

type row = { token : string; constructor : string; description : string option }

let upper_camel name =
  name <> ""
  && name.[0] >= 'A'
  && name.[0] <= 'Z'
  && String.for_all (fun c -> (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9')) name

let load path =
  let tokens = Hashtbl.create 256 and constructors = Hashtbl.create 256 in
  List.map
    (fun (line, columns) ->
      let row =
        match columns with
        | [ token; constructor ] -> { token; constructor; description = None }
        | [ token; constructor; description ] ->
            { token; constructor; description = (if description = "" then None else Some description) }
        | _ -> Tsv.fail path line "expected two or three tab-separated columns"
      in
      if not (upper_camel row.constructor) then
        Tsv.fail path line (Printf.sprintf "%s is not an UpperCamelCase name" row.constructor);
      if Hashtbl.mem tokens row.token then Tsv.fail path line (Printf.sprintf "the token %s is listed twice" row.token);
      if Hashtbl.mem constructors row.constructor then
        Tsv.fail path line (Printf.sprintf "the constructor %s is used twice" row.constructor);
      Hashtbl.replace tokens row.token ();
      Hashtbl.replace constructors row.constructor ();
      row)
    (Tsv.rows path)
