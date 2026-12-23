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

let object_schema ?(required = []) ?(dependent = []) properties =
  J.Object (["type", J.String "object"; "properties", J.Object properties;
             "required", J.Array (List.map (fun name -> J.String name) required); "additionalProperties", J.Bool false]
            @ if dependent = [] then []
              else ["dependentRequired", J.Object (List.map (fun (name, names) ->
                  name, J.Array (List.map (fun name -> J.String name) names)) dependent)])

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

let check properties required arguments =
  List.iter (fun (name, value) ->
      match List.assoc_opt name properties with
      | None -> Tool_failure.invalid_argument ("unknown argument: " ^ name)
      | Some schema -> conforms name schema value) (J.as_object arguments);
  List.iter (fun name ->
      if Option.is_none (J.member_opt name arguments) then
        raise (J.Schema {path = [name]; message = "required, but absent"})) required
