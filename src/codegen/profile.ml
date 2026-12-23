[@@@warning "+4"]

open Graded
module J = Graded_wire.Json
type implementation = {name : string; constant : string; equations : string list; source : Source.range}
type symbol = {constant : string; name : string option; file : string option;
               modules : string list option; visibility : Layout.visibility option;
               parameters : string list option; source : Source.range; selector_source : Source.range}
type operation = {source_name : string; path : string list; kind : Mapping.operation_kind; role : Mapping.role;
                  contract : string; source : Source.range; selector_source : Source.range}
type representation = {source_name : string; path : string list; codecs : Mapping.codecs option;
                       numerals : Mapping.numerals option; contract : string; source : Source.range}
type quotient_operation = {source_name : string; quotient_type : string; law : string option; source : Source.range}
type mapping_selection = {package : string; source : Source.range}
type datatype_field = {name : string; visibility : Layout.visibility; projection : string option}
type datatype_form = Variant | Record of datatype_field list | Tuple
type datatype = {source_name : string; name : string option; file : string option;
                 modules : string list option; visibility : Layout.visibility option;
                 generic : bool; constructors : (string * string) list; form : datatype_form; source : Source.range}
type target = {name : string; profile : string; file : string option; options : (string * J.t) list;
               implementations : string list; symbols : symbol list; operations : operation list;
               representations : representation list; mappings : mapping_selection list;
               quotients : quotient_operation list; natural : Natural_model.t option; datatypes : datatype list}
type t = {theories : string list; roots : string list; world : World.t; targets : target list;
          implementations : implementation list; max_symbols : int; max_steps : int; partial : bool; text : string}
type kind = Word of string | Quoted of string | Left | Right | Dot | Equal | Comma | Newline | End
type token = {kind : kind; first : int; last : int}
exception Refused of Problem.t

let parse source =
  let text = Source.text source in
  let fail first last message = raise (Refused (Problem.make ~primary:(Source.range source first last) Problem.Profile message)) in
  try
    if String.length text > 1_048_576 then fail 0 0 "profile exceeds 1 MiB";
    String.iteri (fun index c ->
        if (Char.code c < 32 && c <> '\t' && c <> '\n' && c <> '\r') || c = '\127' then
          fail index (index + 1) "TOML does not allow this control character";
        if c = '\r' && (index + 1 = String.length text || text.[index + 1] <> '\n') then
          fail index (index + 1) "TOML line endings must be LF or CRLF") text;
    let position = ref 0 and tokens = ref [] in
    let add first kind = tokens := {kind; first; last = !position} :: !tokens in
    let length = String.length text in
    while !position < length do
      let first = !position in
      let single kind = incr position; add first kind in
      match text.[!position] with
      | ' ' | '\t' | '\r' -> incr position
      | '\n' -> single Newline
      | '#' -> while !position < length && text.[!position] <> '\n' do incr position done
      | '[' -> single Left | ']' -> single Right | '.' -> single Dot | '=' -> single Equal | ',' -> single Comma
      | ('"' | '\'' as quote) ->
          incr position;
          let closed = ref false in
          while !position < length && not !closed do
            match text.[!position] with
            | '\n' | '\r' -> fail first !position "multiline strings are not supported in export profiles"
            | '\\' when quote = '"' ->
                if !position + 1 < length && text.[!position + 1] = '/' then
                  fail !position (!position + 2) "TOML strings do not allow a slash escape";
                if !position + 5 < length && text.[!position + 1] = 'u' then begin
                  let digits = String.sub text (!position + 2) 4 in
                  match int_of_string_opt ("0x" ^ digits) with
                  | Some code when code >= 0xd800 && code <= 0xdfff ->
                      fail !position (!position + 6) "TOML Unicode escapes must denote scalar values, not surrogates"
                  | _ -> ()
                end;
                position := !position + 2;
                if !position > length then fail first length "unterminated string escape"
            | c when c = quote -> incr position; closed := true
            | _ -> incr position
          done;
          if not !closed then fail first length "unterminated string";
          let contents =
            if quote = '\'' then String.sub text (first + 1) (!position - first - 2)
            else try J.as_string (J.parse (String.sub text first (!position - first)))
              with J.Error _ -> fail first !position "invalid basic string (use JSON-compatible TOML escapes)" in
          add first (Quoted contents)
      | ('a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' | '+') ->
          incr position;
          while !position < length && (match text.[!position] with
              'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '-' | '+' -> true | _ -> false) do incr position done;
          add first (Word (String.sub text first (!position - first)))
      | _ -> fail first (first + Uchar.utf_decode_length (String.get_utf_8_uchar text first)) "unsupported TOML character"
    done;
    let tokens = Array.of_list (List.rev ({kind = End; first = length; last = length} :: !tokens)) in
    let cursor = ref 0 in
    let token () = tokens.(!cursor) in
    let advance () = let item = token () in incr cursor; item in
    let expected message = let item = token () in fail item.first item.last message in
    let accept kind = if (token ()).kind = kind then (incr cursor; true) else false in
    let require kind message = if not (accept kind) then expected message in
    let rec newlines () = if accept Newline then newlines () in
    (* A key must be a bare or quoted word. *)
    let key () = let item = advance () in match[@warning "-4"] item.kind with
      | Word key when not (String.contains key '+') -> key, Source.range source item.first item.last
      | Quoted key -> key, Source.range source item.first item.last
      | _ -> decr cursor; expected "expected a bare or quoted key" in
    let path () = let first, origin = key () in
      let rec rest names origins = if accept Dot then let name, origin = key () in rest (name :: names) (origin :: origins)
        else List.rev names, List.rev origins in rest [first] [origin] in
    let rec value depth =
      if depth > 8 then expected "profile arrays are nested too deeply";
      (* A value must be quoted. *)
      match[@warning "-4"] (advance ()).kind with
      | Quoted text -> J.String text
      | Word "true" -> J.Bool true | Word "false" -> J.Bool false
      | Word text ->
          let first = if String.starts_with ~prefix:"-" text || String.starts_with ~prefix:"+" text then 1 else 0 in
          let digits = String.sub text first (String.length text - first) in
          let plain = not (String.equal digits "")
            && String.for_all (function '0' .. '9' -> true | _ -> false) digits
            && (String.length digits = 1 || digits.[0] <> '0') in
          (match if plain then int_of_string_opt text else None with
           | Some number -> J.integer number | None -> decr cursor; expected "expected a string, Boolean, integer or array")
      | Left ->
          newlines ();
          let rec items reversed =
            if accept Right then J.Array (List.rev reversed) else
            let item = value (depth + 1) in
            newlines ();
            if accept Comma then (newlines (); items (item :: reversed))
            else (require Right "expected ',' or ']' in array"; J.Array (List.rev (item :: reversed))) in
          items []
      | _ -> decr cursor; expected "expected a profile value" in
    let section = ref [] and section_origins = ref [] and tables = ref [] and bindings = ref [] in
    let table_index = Hashtbl.create 32 and binding_index = Hashtbl.create 128
    and selector_index = Hashtbl.create 32 in
    let mapping_values = ref [] and default_mappings = ref [] in
    let remember_selector names origins = match names with
      | "targets" :: target :: (("operations" | "oracles" | "symbols") as category) :: selector :: _ ->
          let key = ["targets"; target; category; selector] in
          if not (Hashtbl.mem selector_index key) then (
            let origin = Internal_error.nth origins 3 in
            Hashtbl.add selector_index key origin)
      | _ -> () in
    let finish_line () = if not (accept Newline) && (token ()).kind <> End then expected "expected end of line" in
    newlines ();
    while (token ()).kind <> End do
      let start = (token ()).first in
      if accept Left then begin
        let name, origins = path () in
        require Right "expected ']' after table name";
        if Hashtbl.mem table_index name then fail start (token ()).first "duplicate profile table";
        Hashtbl.add table_index name ();
        (match name with ["targets"; _] | ["targets"; _; ("options" | "natural")] | ["implementations"; _]
          | ["targets"; _; ("symbols" | "operations" | "oracles" | "types" | "quotients" | "datatypes"); _] -> ()
         | _ -> fail start (token ()).first "expected a target, target options, natural model, symbol, operation, oracle, quotient, type, datatype or implementation table");
        tables := name :: !tables; section := name; section_origins := origins;
        remember_selector name origins;
        finish_line ()
      end else begin
        let written, origins = path () in
        let name = !section @ written in
        remember_selector name (!section_origins @ origins);
        require Equal "expected '=' after key";
        let first_value = !cursor in
        let contents = value 0 in
        (match name with ["mappings"] | ["targets"; _; "mappings"] ->
           let selected = List.init (!cursor - first_value) (fun index -> tokens.(first_value + index))
               (* Only a quoted package is one. *)
               |> List.filter_map (fun token -> match[@warning "-4"] token.kind with
                   | Quoted package -> Some {package; source = Source.range source token.first token.last}
                   | _ -> None) in
           (match name with
            | ["mappings"] -> default_mappings := selected
            | ["targets"; target; "mappings"] -> mapping_values := (target, selected) :: !mapping_values
            | _ -> Internal_error.violated "a mapping list is named at the top level or under a target")
         | _ -> ());
        if Hashtbl.mem binding_index name then fail start (token ()).first "duplicate profile key";
        let binding = name, contents, Source.range source start (token ()).first in
        Hashtbl.add binding_index name binding;
        bindings := binding :: !bindings;
        finish_line ()
      end;
      newlines ()
    done;
    let bindings = List.rev !bindings in
    let lookup name = Hashtbl.find_opt binding_index name in
    let decode name decode fallback = match lookup name with
      | None -> fallback ()
      | Some (_, value, range) ->
          (try decode value with J.Schema {message; _} -> fail range.start range.stop message) in
    let missing name () = fail 0 0 ("missing " ^ String.concat "." name) in
    let strings value = J.elements J.as_string value in
    let version = decode ["version"] J.as_integer (missing ["version"]) in
    if version <> 1 then fail 0 0 "only profile version 1 is supported";
    let theories = decode ["theories"] strings (missing ["theories"]) in
    let roots = decode ["roots"] strings (missing ["roots"]) in
    if List.is_empty theories || List.is_empty roots then fail 0 0 "theories and roots must be nonempty";
    let default_mapping_names = decode ["mappings"] strings (fun () -> []) in
    if not (List.equal String.equal default_mapping_names (List.map (fun selection -> selection.package) !default_mappings)) then
      fail 0 0 "default mapping selections must be an array of package names";
    let world = decode ["world"] J.as_string (fun () -> "I") in
    let world = match World_name.of_name world with Some world -> world | None -> fail 0 0 "unknown Graded world" in
    let max_symbols = decode ["max_symbols"] J.as_integer (fun () -> 100_000) in
    if max_symbols < 1 || max_symbols > 1_000_000 then fail 0 0 "max_symbols must be between 1 and 1000000";
    let max_steps = decode ["max_steps"] J.as_integer (fun () -> Search_control.default.max_steps) in
    if max_steps < 1 then fail 0 0 "max_steps must be positive";
    let partial = decode ["partial"] (function[@warning "-4"] J.Bool value -> value
        | _ -> raise (J.Schema {path = []; message = "expected a Boolean"})) (fun () -> false) in
    List.iter (fun (key, _, (range : Source.range)) -> match key with
      | ["version" | "theories" | "roots" | "world" | "max_symbols" | "max_steps" | "mappings" | "partial"]
      | ["targets"; _; ("profile" | "file" | "implementations" | "mappings")] | ["targets"; _; "options"; _]
      | ["targets"; _; "natural"; ("type" | "literal" | "small_literal" | "successor" | "add" | "subtract" | "multiply" | "equal" | "compare" | "divrem" | "predecessor" | "low_bits" | "index" | "of_index" | "slot" | "decimal" | "is_small" | "to_small" | "representation" | "contract")]
      | ["targets"; _; "symbols"; _; ("name" | "file" | "modules" | "visibility" | "parameters")]
      | ["targets"; _; "operations"; _; ("path" | "kind" | "contract")]
      | ["targets"; _; "oracles"; _; ("path" | "contract")]
      | ["targets"; _; "quotients"; _; ("type" | "law")]
      | ["targets"; _; "types"; _; ("path" | "to_native" | "from_native" | "constant_safe" | "decimal" | "of_decimal" | "contract")]
      | ["targets"; _; "datatypes"; _; ("name" | "file" | "modules" | "visibility" | "generic" | "constructors"
          | "form" | "fields")]
      | ["implementations"; _; ("constant" | "equations")] -> ()
      | _ -> fail range.start range.stop ("unknown profile key " ^ String.concat "." key)) bindings;
    let names = (List.filter_map (function ["targets"; name] | ["targets"; name; ("options" | "natural")]
        | ["targets"; name; ("symbols" | "operations" | "oracles" | "quotients" | "types" | "datatypes"); _] -> Some name | _ -> None) !tables
        @ List.filter_map (fun (key, _, _) -> match key with "targets" :: name :: _ -> Some name | _ -> None) bindings)
        |> List.sort_uniq String.compare in
    if List.is_empty names then fail 0 0 "at least one target table is required";
    let implementation_names = (List.filter_map (function ["implementations"; name] -> Some name | _ -> None) !tables
        @ List.filter_map (fun (key, _, _) -> match key with ["implementations"; name; _] -> Some name | _ -> None) bindings)
        |> List.sort_uniq String.compare in
    let implementations = List.map (fun name ->
        let constant = decode ["implementations"; name; "constant"] J.as_string (missing ["implementations"; name; "constant"]) in
        let equations = decode ["implementations"; name; "equations"] strings (missing ["implementations"; name; "equations"]) in
        let source = match lookup ["implementations"; name; "equations"] with Some (_, _, source) -> source | None -> Internal_error.violated "an implementation's equations have a source position" in
        if List.is_empty equations then fail source.start source.stop "a named implementation needs code-equation facts";
        {name; constant; equations; source}) implementation_names in
    let targets = List.map (fun name ->
        let profile = decode ["targets"; name; "profile"] J.as_string (missing ["targets"; name; "profile"]) in
        let file = decode ["targets"; name; "file"] (fun value -> Some (J.as_string value)) (fun () -> None) in
        let options = List.filter_map (fun (key, value, _) -> match key with
            | ["targets"; target; "options"; key] when String.equal target name -> Some (key, value)
            | _ -> None) bindings in
        let implementations = decode ["targets"; name; "implementations"] strings (fun () -> []) in
        List.iter (fun implementation ->
            if not (List.mem implementation implementation_names) then
              let _, _, range = Internal_error.expected "lookup" (lookup ["targets"; name; "implementations"]) in
              fail range.start range.stop ("unknown named implementation " ^ implementation)) implementations;
        let symbol_names = (List.filter_map (function ["targets"; target; "symbols"; constant] when target = name -> Some constant | _ -> None) !tables
          @ List.filter_map (fun (key, _, _) -> match key with ["targets"; target; "symbols"; constant; _] when target = name -> Some constant | _ -> None) bindings)
          |> List.sort_uniq String.compare in
        let symbols = List.map (fun constant ->
            let key field = ["targets"; name; "symbols"; constant; field] in
            let optional field convert = decode (key field) (fun value -> Some (convert value)) (fun () -> None) in
            let source = match List.find_opt (fun (key, _, _) -> match key with
                | ["targets"; target; "symbols"; symbol; _] -> target = name && symbol = constant | _ -> false) bindings with
              | Some (_, _, source) -> source | None -> Source.range source 0 0 in
            let visibility = optional "visibility" J.as_string in
            let visibility = Option.map (function "public" -> Layout.Public | "private" -> Private | "crate" -> Crate
              | _ -> fail source.start source.stop "visibility must be public, private or crate") visibility in
            let selector_source = Option.value ~default:source
                (Hashtbl.find_opt selector_index ["targets"; name; "symbols"; constant]) in
            {constant; source; selector_source; visibility; name = optional "name" J.as_string; file = optional "file" J.as_string;
             modules = optional "modules" strings; parameters = optional "parameters" strings}) symbol_names in
        let mapping_names category = (List.filter_map (function ["targets"; target; kind; source] when target = name && kind = category -> Some source | _ -> None) !tables
          @ List.filter_map (fun (key, _, _) -> match key with ["targets"; target; kind; source; _] when target = name && kind = category -> Some source | _ -> None) bindings)
          |> List.sort_uniq String.compare in
        let field category source field = ["targets"; name; category; source; field] in
        let required category source attr convert = let key = field category source attr in decode key convert (missing key) in
        let contract category source =
          let statement = required category source "contract" J.as_string in
          let _, _, range = Internal_error.expected "lookup" (lookup (field category source "contract")) in
          if String.trim statement = "" then fail range.start range.stop "native mappings need an explicit nonempty external contract";
          statement, range in
        let operations = List.map (fun source_name ->
            let path = required "operations" source_name "path" strings in
            let contract, source = contract "operations" source_name in
            let kind = decode (field "operations" source_name "kind") J.as_string (fun () -> "function") in
            let kind = match kind with "function" -> Mapping.Function | "constant" -> Constant
              | _ -> fail source.start source.stop "native operation kind must be function or constant" in
            let selector_source = Option.value ~default:source
                (Hashtbl.find_opt selector_index ["targets"; name; "operations"; source_name]) in
            {source_name; path; kind; role = Mapping.Implementation; contract; source; selector_source}) (mapping_names "operations") in
        let oracles = List.map (fun source_name ->
            let path = required "oracles" source_name "path" strings in
            let contract, source = contract "oracles" source_name in
            let selector_source = Option.value ~default:source
                (Hashtbl.find_opt selector_index ["targets"; name; "oracles"; source_name]) in
            {source_name; path; kind = Mapping.Function; role = Mapping.Oracle; contract; source; selector_source})
            (mapping_names "oracles") in
        let operations = operations @ oracles in
        let representations = List.map (fun source_name ->
            let path = required "types" source_name "path" strings in
            let contract, source = contract "types" source_name in
            let given attribute = Option.is_some (lookup (field "types" source_name attribute)) in
            let codecs = if not (List.exists given ["to_native"; "from_native"; "constant_safe"]) then None else begin
              if not (given "to_native" && given "from_native") then
                fail source.start source.stop "a carrier gives both codecs to_native and from_native, or neither of them and no constant_safe";
              let[@warning "-4"] boolean = function J.Bool value -> value | _ -> raise (J.Schema {path = []; message = "expected a Boolean"}) in
              Some {Mapping.to_native = required "types" source_name "to_native" strings;
                    from_native = required "types" source_name "from_native" strings;
                    constant_safe = decode (field "types" source_name "constant_safe") boolean (fun () -> false)}
            end in
            let numerals = match given "decimal", given "of_decimal" with
              | false, false -> None
              | true, true -> Some {Mapping.decimal = required "types" source_name "decimal" strings;
                                    of_decimal = required "types" source_name "of_decimal" strings}
              | _ -> fail source.start source.stop "a carrier gives both numeral conversions decimal and of_decimal, or neither" in
            {source_name; path; codecs; numerals; contract; source}) (mapping_names "types") in
        let quotients = List.map (fun source_name ->
            let quotient_type = required "quotients" source_name "type" J.as_string in
            let law = decode (field "quotients" source_name "law") (fun value -> Some (J.as_string value)) (fun () -> None) in
            let _, _, source = Internal_error.expected "lookup" (lookup (field "quotients" source_name (if Option.is_some law then "law" else "type"))) in
            {source_name; quotient_type; law; source}) (mapping_names "quotients") in
        let natural = if not (List.mem ["targets"; name; "natural"] !tables ||
            List.exists (fun (key, _, _) -> match key with
              | ["targets"; target; "natural"; _] -> target = name | _ -> false) bindings) then None else
          let key field = ["targets"; name; "natural"; field] in
          let contract = decode (key "contract") J.as_string (missing (key "contract")) in
          let _, _, source = Internal_error.expected "lookup" (lookup (key "contract")) in
          let target_type = decode (key "type") strings (missing (key "type")) in
          let fields = ["literal", Natural_model.Literal; "small_literal", Small_literal; "successor", Successor; "add", Add;
            "subtract", Subtract; "multiply", Multiply; "equal", Equal; "compare", Compare;
            "divrem", Divide_remainder; "predecessor", Predecessor; "low_bits", Low_bits;
            "index", Index; "of_index", Of_index; "slot", Slot; "decimal", Decimal;
            "is_small", Is_small; "to_small", To_small] in
          let operations = List.filter_map (fun (name, role) ->
              Option.map (fun (_, value, _) -> role, strings value) (lookup (key name))) fields in
          let representation = match lookup (key "representation") with
            | None -> Natural_model.External
            | Some (_, value, range) -> (match J.as_string value with
                | "external" -> Natural_model.External
                | "hybrid" -> Hybrid
                | _ | exception J.Schema _ -> fail range.start range.stop "natural representation must be external or hybrid") in
          Some {Natural_model.target_type; operations; representation;
                contract = {Mapping.label = name ^ "/natural"; statement = contract; source = Some source}} in
        let datatypes = List.map (fun source_name ->
            let key attr = field "datatypes" source_name attr in
            let optional attr convert = decode (key attr) (fun value -> Some (convert value)) (fun () -> None) in
            let source = match List.find_opt (fun (key, _, _) -> match key with
                | ["targets"; target; "datatypes"; source; _] -> target = name && source = source_name | _ -> false) bindings with
              | Some (_, _, source) -> source | None -> Source.range source 0 0 in
            let field_visibility = function "public" -> Layout.Public | "private" -> Private | "crate" -> Crate
              | _ -> fail source.start source.stop "visibility must be public, private or crate" in
            let visibility = Option.map field_visibility (optional "visibility" J.as_string) in
            let pair value = match strings value with [source; target] -> source, target
              | _ -> raise (J.Schema {path = []; message = "constructor renaming must be a two-string array"}) in
            let constructors = decode (key "constructors") (J.elements pair) (fun () -> []) in
            let fields = optional "fields" (J.elements (fun value -> match strings value with
                | [name; visibility] -> {name; visibility = field_visibility visibility; projection = None}
                | [name; visibility; projection] -> {name; visibility = field_visibility visibility; projection = Some projection}
                | _ -> raise (J.Schema {path = []; message = "record field must be [name, visibility] or [name, visibility, source projection]"}))) in
            let form = match decode (key "form") J.as_string (fun () -> "variant"), fields with
              | "variant", None -> Variant
              | "tuple", None -> Tuple
              | "record", Some fields -> Record fields
              | ("variant" | "tuple"), Some _ -> fail source.start source.stop "only a record datatype form has fields"
              | "record", None -> fail source.start source.stop "a record datatype form lists its fields"
              | _ -> fail source.start source.stop "datatype form must be variant, record or tuple" in
            if form <> Variant && constructors <> [] then
              fail source.start source.stop "constructor renamings require the variant form";
            {source_name; name = optional "name" J.as_string; file = optional "file" J.as_string;
             modules = optional "modules" strings; visibility;
             generic = decode (key "generic") (function[@warning "-4"] J.Bool value -> value
                 | _ -> raise (J.Schema {path = []; message = "expected a Boolean"})) (fun () -> false);
             constructors; form; source}) (mapping_names "datatypes") in
        let mapping_names = decode ["targets"; name; "mappings"] strings (fun () -> default_mapping_names) in
        let mappings = Option.value ~default:!default_mappings (List.assoc_opt name !mapping_values) in
        if not (List.equal String.equal mapping_names (List.map (fun selection -> selection.package) mappings)) then
          fail 0 0 "mapping selections must be an array of package names";
        {name; profile; file; options; implementations; symbols; operations; representations; mappings; quotients; natural; datatypes}) names in
    Ok {theories; roots; world; targets; implementations; max_symbols; max_steps; partial; text = Source.text source}
  with Refused problem -> Error [problem]

let read ~uri channel =
  (* Detect an oversize file before making a Source, including when the extra
     byte cuts a UTF-8 sequence. The bound also applies to nonseekable inputs. *)
  let bytes = Bytes.create 1_048_577 in
  let rec input offset =
    if offset = Bytes.length bytes then offset else
    match In_channel.input channel bytes offset (Bytes.length bytes - offset) with
    | 0 -> offset | count -> input (offset + count) in
  let length = input 0 in
  let text = Bytes.sub_string bytes 0 length in
  let error message = Error [Problem.make Problem.Profile message] in
  if length > 1_048_576 then error "profile exceeds 1 MiB"
  else if not (String.is_valid_utf_8 text) then error "profile is not valid UTF-8"
  else parse (Source.make ~uri ~version:0 text)

let implementation_selection theory profile (target : target) =
  let bundles = List.map (fun name ->
      let implementation = List.find (fun (implementation : implementation) ->
          String.equal implementation.name name) profile.implementations in
      Equation_bundle.of_facts ~source:implementation.source ~name theory ~constant:implementation.constant
        ~facts:implementation.equations) target.implementations in
  match List.concat_map (function Ok _ -> [] | Error problems -> problems) bundles with
  | [] -> Equation_bundle.select (List.filter_map Result.to_option bundles)
  | problems -> Error problems
