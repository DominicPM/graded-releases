(* The type table, and a reader of the OCaml type expressions that %token
   declarations use: named types, postfix type constructors, parenthesised
   argument lists and products. *)

type row = { ocaml : string; arity : int; graded : string option; owners : string list }

let load path =
  let seen = Hashtbl.create 16 in
  List.map
    (fun (line, columns) ->
      let columns = match columns with [ ocaml; arity; graded ] -> [ ocaml; arity; graded; "" ] | _ -> columns in
      let row =
        match columns with
        | [ ocaml; arity; graded; owners ] ->
            let arity =
              match int_of_string_opt arity with
              | Some n when n >= 0 -> n
              | _ -> Tsv.fail path line (Printf.sprintf "%s is not a number of type parameters" arity)
            in
            let owners = if owners = "" then [] else String.split_on_char ',' owners in
            let graded =
              match graded with
              | "" -> Tsv.fail path line "the Graded type is empty; write - to erase the type"
              | "-" -> None
              | graded -> Some graded
            in
            if graded = None && owners <> [] then Tsv.fail path line "an erased type has no owner";
            { ocaml; arity; graded; owners }
        | _ -> Tsv.fail path line "expected three or four tab-separated columns"
      in
      if row.graded = None && row.arity > 0 then Tsv.fail path line "only a type without parameters may be erased";
      if String.contains row.ocaml '/' && row.arity > 0 then Tsv.fail path line "a component of a token's value has no parameters";
      if Hashtbl.mem seen row.ocaml then Tsv.fail path line (Printf.sprintf "the type %s is listed twice" row.ocaml);
      Hashtbl.replace seen row.ocaml ();
      row)
    (Tsv.rows path)

(* OCaml type expressions. *)
type ocaml_type = Named of string * ocaml_type list | Product of ocaml_type list

type lexeme = Name of string | Star | Open | Close | Comma

let lex text =
  let n = String.length text in
  let name_char c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c = '_' || c = '.' || c = '\'' in
  let rec go i acc =
    if i >= n then List.rev acc
    else
      match text.[i] with
      | ' ' | '\t' | '\n' -> go (i + 1) acc
      | '*' -> go (i + 1) (Star :: acc)
      | '(' -> go (i + 1) (Open :: acc)
      | ')' -> go (i + 1) (Close :: acc)
      | ',' -> go (i + 1) (Comma :: acc)
      | c when name_char c ->
          let j = ref i in
          while !j < n && name_char text.[!j] do incr j done;
          go !j (Name (String.sub text i (!j - i)) :: acc)
      | c -> failwith (Printf.sprintf "cannot read the OCaml type %s: unexpected %C" text c)
  in
  go 0 []

let parse text =
  let error () = failwith (Printf.sprintf "cannot read the OCaml type %s" text) in
  (* type := application ('*' application)* *)
  let rec product lexemes =
    let first, rest = application lexemes in
    let rec more acc = function
      | Star :: rest ->
          let next, rest = application rest in
          more (next :: acc) rest
      | rest -> (List.rev acc, rest)
    in
    match more [ first ] rest with [ single ], rest -> (single, rest) | components, rest -> (Product components, rest)
  (* application := atom name*  where atom := name | '(' type (',' type)* ')' *)
  and application lexemes =
    let arguments, rest =
      match lexemes with
      | Name name :: rest -> ([ Named (name, []) ], rest)
      | Open :: rest ->
          let rec items acc lexemes =
            let item, rest = product lexemes in
            match rest with Comma :: rest -> items (item :: acc) rest | Close :: rest -> (List.rev (item :: acc), rest) | _ -> error ()
          in
          items [] rest
      | _ -> error ()
    in
    let rec postfix arguments = function
      | Name name :: rest -> postfix [ Named (name, arguments) ] rest
      | rest -> (arguments, rest)
    in
    match postfix arguments rest with [ single ], rest -> (single, rest) | _ -> error ()
  in
  match product (lex text) with result, [] -> result | _ -> error ()

let component_key token index = Printf.sprintf "%s/%d" token index

let arguments table tokens =
  let owners = ref [] in
  let need row = List.iter (fun owner -> if not (List.mem owner !owners) then owners := !owners @ [ owner ]) row.owners in
  let used = Hashtbl.create 16 in
  let lookup name =
    match List.find_opt (fun row -> row.ocaml = name) table with
    | Some row -> row
    | None -> failwith (Printf.sprintf "the OCaml type %s is not in the type table" name)
  in
  let constructor (token, payload) =
    let rec graded ~top = function
      | Product _ -> failwith (Printf.sprintf "the value of %s, of type %s, has a product inside another type" token payload)
      | Named (name, arguments) -> (
          let row = lookup name in
          if List.length arguments <> row.arity then
            failwith (Printf.sprintf "the OCaml type %s takes %d parameters in the type table" name row.arity);
          match row.graded with
          | None ->
              if top then None
              else failwith (Printf.sprintf "the erased type %s is inside another type in the value of %s" name token)
          | Some head ->
              need row;
              let argument t =
                match graded ~top:false t with
                | Some text -> if String.contains text ' ' then "(" ^ text ^ ")" else text
                | None -> assert false
              in
              Some (String.concat " " (head :: List.map argument arguments)))
    in
    let component index t =
      let key = component_key token (index + 1) in
      match List.find_opt (fun row -> row.ocaml = key) table with
      | Some row ->
          Hashtbl.replace used key ();
          need row;
          row.graded
      | None -> graded ~top:true t
    in
    let components = match parse payload with Product components -> components | single -> [ single ] in
    (token, List.filter_map Fun.id (List.mapi component components))
  in
  let constructors = List.map constructor tokens in
  List.iter
    (fun row ->
      if String.contains row.ocaml '/' && not (Hashtbl.mem used row.ocaml) then
        failwith (Printf.sprintf "the type table's row %s names no component of a token's value" row.ocaml))
    table;
  (constructors, !owners)
