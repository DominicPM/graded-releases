[@@@warning "+4"]

(** Encoding and decoding share the same variant table and payload schemas. *)
type 'a t = { encode : 'a -> Json.t; decode : Json.t -> 'a }

type 'a case = Case : {
    tag : string;
    payload : 'b t;
    inject : 'b -> 'a;
    project : 'a -> 'b option;
  } -> 'a case

let reject message = raise (Json.Schema {path = []; message})

let string = { encode = (fun text -> Json.String text); decode = Json.as_string }

let integer = { encode = Json.integer; decode = Json.as_integer }

let bounded ~minimum ~maximum = {
  encode = Json.integer;
  decode = (fun value ->
    let number = Json.as_integer value in
    if number < minimum || number > maximum then
      reject (Printf.sprintf "expected an integer from %d to %d" minimum maximum);
    number);
}

let boolean = {
  encode = (fun value -> Json.Bool value);
  decode = (function
    | Json.Bool value -> value
    | Json.Null | Number _ | String _ | Array _ | Object _ -> reject "expected a boolean");
}

let json = { encode = Fun.id; decode = Fun.id }

let enumeration choices =
  let names = List.map fst choices in
  if List.length names <> List.length (List.sort_uniq String.compare names) then
    invalid_arg "codec: duplicate enumeration name";
  let listed = String.concat ", " names in
  {
    encode = (fun value -> match List.find_opt (fun (_, choice) -> choice = value) choices with
      | Some (name, _) -> Json.String name
      | None -> invalid_arg "codec: value outside its enumeration");
    decode = (fun value -> match List.assoc_opt (Json.as_string value) choices with
      | Some choice -> choice
      | None -> reject ("expected one of " ^ listed));
  }

let list codec = {
  encode = (fun values -> Json.Array (List.map codec.encode values));
  decode = Json.elements codec.decode;
}

let pair left right = {
  encode = (fun (a, b) -> Json.Array [left.encode a; right.encode b]);
  decode = (function
    | Json.Array [a; b] -> Json.within "[0]" (fun () -> left.decode a), Json.within "[1]" (fun () -> right.decode b)
    | Json.Null | Bool _ | Number _ | String _ | Object _ | Array ([] | [_] | _ :: _ :: _ :: _) -> reject "expected a pair");
}

let triple first second third = {
  encode = (fun (a, b, c) -> Json.Array [first.encode a; second.encode b; third.encode c]);
  decode = (function
    | Json.Array [a; b; c] ->
        Json.within "[0]" (fun () -> first.decode a), Json.within "[1]" (fun () -> second.decode b),
        Json.within "[2]" (fun () -> third.decode c)
    | Json.Null | Bool _ | Number _ | String _ | Object _ | Array ([] | [_] | [_; _] | _ :: _ :: _ :: _ :: _) ->
        reject "expected a triple");
}

let map forward backward codec = {
  encode = (fun value -> codec.encode (backward value));
  decode = (fun json -> forward (codec.decode json));
}

let optional name codec value =
  Option.map (fun member -> Json.within name (fun () -> codec.decode member)) (Json.member_opt name value)

let member name codec value = match optional name codec value with
  | Some decoded -> decoded
  | None -> raise (Json.Schema {path = [name]; message = "required, but absent"})

let defaulted name codec ~default value = Option.value ~default (optional name codec value)

let case tag payload inject project = Case {tag; payload; inject; project}

let variant cases =
  let tags = List.map (fun (Case case) -> case.tag) cases in
  if List.length tags <> List.length (List.sort_uniq String.compare tags) then
    invalid_arg "codec: duplicate variant tag";
  let encode value =
    let rec select = function
      | [] -> invalid_arg "codec: value has no matching variant"
      | Case case :: rest ->
          match case.project value with
          | None -> select rest
          | Some payload -> Json.Array [Json.String case.tag; case.payload.encode payload] in
    select cases in
  let decode = function
    | Json.Array [Json.String tag; payload] ->
        let rec select = function
          | [] -> reject ("unknown variant tag " ^ tag)
          | Case case :: rest ->
              if case.tag = tag then case.inject (Json.within "[1]" (fun () -> case.payload.decode payload)) else select rest in
        select cases
    | Json.Null | Bool _ | Number _ | String _ | Object _ | Array ([] | [_] | _ :: _ :: _ :: _)
    | Array [(Null | Bool _ | Number _ | Array _ | Object _); _] -> reject "expected a tagged variant" in
  {encode; decode}
