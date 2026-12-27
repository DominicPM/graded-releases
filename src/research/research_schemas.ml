[@@@warning "+4"]

(** A research tool's parameters; see the interface. *)
module J = Graded_wire.Json
module Codec = Graded_wire.Codec

type 'a field = { name : string; codec : 'a Codec.t; schema : J.t }

let name field = field.name

let make ?description name codec members =
  let described = Option.fold ~none:[] ~some:(fun text -> ["description", J.String text]) description in
  {name; codec; schema = J.Object (members @ described)}

let text ?description name = make ?description name Codec.string ["type", J.String "string"]
let integer ?description name = make ?description name Codec.integer ["type", J.String "integer"]
let bounded ?description ~minimum ~maximum name =
  make ?description name (Codec.bounded ~minimum ~maximum)
    ["type", J.String "integer"; "minimum", J.integer minimum; "maximum", J.integer maximum]
let flag ?description name = make ?description name Codec.boolean ["type", J.String "boolean"]
let choice ?description name choices =
  make ?description name (Codec.enumeration choices)
    ["type", J.String "string"; "enum", J.Array (List.map (fun (name, _) -> J.String name) choices)]
let texts ?description name =
  make ?description name (Codec.list Codec.string) ["type", J.String "array"; "items", J.Object ["type", J.String "string"]]
let field ?description name schema codec = make ?description name codec (J.as_object schema)
let structured ?description name schema = field ?description name schema Codec.json

let required field arguments = Codec.member field.name field.codec arguments
let optional field arguments = Codec.optional field.name field.codec arguments
let defaulted field ~default arguments = Codec.defaulted field.name field.codec ~default arguments
let present field arguments = Option.is_some (J.member_opt field.name arguments)

type property = string * J.t

let property field = field.name, field.schema

let strings names = J.Array (List.map (fun name -> J.String name) names)

(* Each pair of a group, in the order the group lists them. *)
let rec pairs = function
  | [] -> []
  | first :: rest -> List.map (fun second -> [first; second]) rest @ pairs rest

let object_schema ?(required = []) ?(dependent = []) ?(exclusive = []) properties =
  J.Object (["type", J.String "object"; "properties", J.Object properties;
             "required", strings required; "additionalProperties", J.Bool false]
            @ (if dependent = [] then []
               else ["dependentRequired", J.Object (List.map (fun (name, names) -> name, strings names) dependent)])
            @ match List.concat_map pairs exclusive with
            | [] -> []
            | conflicts -> ["not", J.Object ["anyOf", J.Array (List.map (fun pair -> J.Object ["required", strings pair]) conflicts)]])

(* An argument of the type and among the names its schema states. *)
let conforms name schema value =
  J.within name (fun () ->
      let expected = J.field "type" J.as_string schema in
      (* Any other combination is a type error. *)
      (match[@warning "-4"] expected, value with
       | "string", J.String _ | "boolean", J.Bool _ | "object", J.Object _ | "array", J.Array _ -> ()
       | "integer", _ -> ignore (J.as_integer value)
       | _ -> Codec.reject ("expected a JSON " ^ expected));
      (* Only a string outside the enumeration is refused. *)
      match[@warning "-4"] J.member_opt "enum" schema, value with
      | Some names, J.String given when not (List.mem (J.String given) (J.as_array names)) ->
          Codec.reject ("expected one of " ^ String.concat ", " (List.map J.as_string (J.as_array names)))
      | _ -> ())

(* An unknown argument's refusal names the nearest accepted spellings and
   every accepted name, so that a caller who guessed a name finds the right
   one at once. *)
let unknown accepted name =
  let suggestion = match Graded.Text.nearest name accepted with
    | [] -> ""
    | nearest -> "; did you mean " ^ String.concat " or " nearest ^ "?" in
  "unknown argument" ^ suggestion ^ " Accepted: " ^ String.concat ", " (List.sort String.compare accepted)

let check schema arguments =
  let properties = J.field "properties" J.as_object schema in
  let names = Option.fold ~none:[] ~some:(fun names -> List.map J.as_string (J.as_array names))
      (J.member_opt "required" schema) in
  let dependent = Option.fold ~none:[] ~some:(fun dependent ->
      List.map (fun (name, names) -> name, List.map J.as_string (J.as_array names)) (J.as_object dependent))
      (J.member_opt "dependentRequired" schema) in
  List.iter (fun (name, value) ->
      match List.assoc_opt name properties with
      | None -> raise (J.Schema {path = [name]; message = unknown (List.map fst properties) name})
      | Some schema -> conforms name schema value) (J.as_object arguments);
  let absent name = Option.is_none (J.member_opt name arguments) in
  (* Arguments that conflict are refused before any that are missing: the
     conflict says which to drop, and what each would require then is moot. *)
  let conflicts = Option.fold ~none:[] ~some:(fun forbidden ->
      Option.fold ~none:[] ~some:(fun members -> List.map (fun member -> List.map J.as_string (J.field "required" J.as_array member))
                                    (J.as_array members)) (J.member_opt "anyOf" forbidden)) (J.member_opt "not" schema) in
  List.iter (fun names ->
      if names <> [] && List.for_all (fun name -> not (absent name)) names then
        raise (J.Schema {path = [List.nth names (List.length names - 1)];
                         message = "supply one of " ^ String.concat " or " names ^ ", not both"})) conflicts;
  List.iter (fun name -> if absent name then raise (J.Schema {path = [name]; message = "required, but absent"})) names;
  List.iter (fun (given, names) ->
      if not (absent given) then
        List.iter (fun name ->
            if absent name then raise (J.Schema {path = [name]; message = "required with " ^ given ^ ", but absent"}))
          names)
    dependent
