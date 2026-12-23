[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir

type lowering = {
  control : Search_control.t;
  input : Functional_native.input;
  natural : Natural_model.t option;
  native_natural : simple_type -> bool;
  unsigned : simple_type -> bool;
  carrier : simple_type -> simple_type option;
  codata : simple_type -> bool;
  opaque_quotient : simple_type -> bool;
  datatype_layout : Datatype_layout.t;
  native_type : simple_type -> ty;
  variable_scope : unit -> unit;
  constructor_form : term -> constructor_form option;
  array_representation : Ocaml_array.representation;
  value : term -> Layout.destination option;
  root_values : string list;
  thunks : Names.t;
  qualified : Layout.destination -> string;
}

(* The parameter types of a function type, and its final result. *)
let rec function_type control source =
  Search_control.step control;
  match source with
  | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
      let arguments, result = function_type control result in argument :: arguments, result
  | Type_application _ | Type_variable _ -> [], source

let refuse_numerals mappings =
  List.iter (fun (representation : Mapping.representation) -> if Option.is_some representation.numerals then
      raise (Refused [Problem.make ?primary:representation.contract.source Problem.MappingUnused
          (representation.contract.label ^ ": numeral conversions serve only term codecs; select the OCaml option term_codec")]))
    (Mapping.representations mappings)

let plan lowering =
  (* A codec's name never shadows a generated value the functor names,
     which only a value at the root could be. *)
  let taken = ref (List.fold_left (fun names name -> Names.add name names)
      (Names.of_list ("arrow" :: "arrow_whole" :: "whole" :: "dictionaries" :: "unsupported" :: "construct" :: "roots" :: "arguments" :: "ty" :: "term" :: "value" :: "decimal" :: "refuse"
                      :: Ocaml_backend.reserved)) lowering.root_values) in
  (* Nor does it take the form of a parameter, a field or an argument
     of the functor's own code: such a name gains a prefix. A name
     already taken is qualified by the enclosing modules, innermost
     first, that differ from it, and only then numbered. *)
  let fresh ?(modules = []) base =
    let base = if Ocaml_backend.policy.identifier base then base else "codec" in
    let base = if List.exists (fun prefix -> String.starts_with ~prefix base) ["codec_"; "field_"; "argument_"; "dictionary_"]
      then "of_" ^ base else base in
    let qualifiers = List.filter (fun name -> name <> base) (List.rev_map Layout.snake_case modules) in
    let candidates = base :: snd (List.fold_left (fun (prefix, found) qualifier ->
        let name = qualifier ^ "_" ^ prefix in name, found @ [name]) (base, []) qualifiers) in
    let free name = Ocaml_backend.policy.identifier name && not (Names.mem name !taken) in
    let rec pick index = let name = base ^ "_" ^ string_of_int index in
      if free name then name else pick (index + 1) in
    let name = match List.find_opt free candidates with Some name -> name | None -> pick 1 in
    taken := Names.add name !taken;
    name in
  let numerals = ref [] and planned = ref [] in
  let numeral source native base ~decimal ~of_decimal =
    let reference (numeral : codec_numeral) =
      if numeral.numeral_thunk then "(" ^ numeral.numeral_name ^ " ())" else numeral.numeral_name in
    match List.find_opt (fun (numeral : codec_numeral) -> type_equal numeral.numeral_source source) !numerals with
    | Some numeral -> reference numeral
    | None ->
        let numeral = {numeral_name = fresh base; numeral_native = native; numeral_source = source; decimal; of_decimal;
                       numeral_thunk = not (lowering.native_natural source)} in
        numerals := !numerals @ [numeral];
        reference numeral in
  let rec codec_of parameters source =
    Search_control.step lowering.control;
    let unsupported reason = Codec_unsupported (source, reason) in
    match source with
    | Type_variable name -> (match List.assoc_opt name parameters with
        | Some argument -> Codec_parameter argument
        | None -> unsupported "it is a type variable that no root fixes")
    | Type_application (symbol, [domain; range], _) when symbol_equal symbol Syntax.function_symbol ->
        Codec_function (codec_of parameters domain, codec_of parameters range, None)
    | _ when lowering.unsigned source -> unsupported "it is an unsigned word view"
    | _ when Option.is_some (lowering.carrier source) -> unsupported "it is a subtype, held as its carrier"
    | _ when type_equal source prop_type -> unsupported "it is the type of propositions"
    | _ when lowering.codata source -> unsupported "it is codata"
    | _ when lowering.native_natural source ->
        (match Option.bind lowering.natural (fun model -> Natural_model.path model Literal),
               Option.bind lowering.natural (fun model -> Natural_model.path model Decimal) with
         | Some of_decimal, Some decimal -> Codec_named (numeral source (lowering.native_type source) "natural" ~decimal ~of_decimal)
         | _ -> unsupported "the natural model supplies no literal and decimal")
    | Type_application (symbol, _, _) when lowering.opaque_quotient source || Option.is_some (Mapping.representation lowering.input.mappings source) ->
        (match Mapping.representation lowering.input.mappings source with
         | Some {numerals = Some {decimal; of_decimal}; target; _} ->
             Codec_named (numeral source (External_type target) (Layout.snake_case (Internal_error.head (List.rev (String.split_on_char '.' symbol.name)))) ~decimal ~of_decimal)
         | _ -> unsupported "its mapping gives no decimal and of_decimal")
    | Type_application (_, arguments, _) ->
        match Datatype_layout.find lowering.datatype_layout source with
        | None -> unsupported "it has no OCaml representation"
        | Some group ->
            let name = datatype group in
            Codec_datatype (name, match group.binding.scheme with
              | Some _ -> List.map (codec_of parameters) arguments
              | None -> [])
  and datatype (group : Datatype_layout.group) =
    match List.find_opt (fun (planned : codec_datatype) -> type_equal planned.source group.ty) !planned with
    | Some planned -> planned.codec_name
    | None ->
        let codec_name = fresh ~modules:group.binding.destination.modules
            (Layout.snake_case group.binding.destination.name) in
        lowering.variable_scope ();
        let native = lowering.native_type group.ty in
        let codec_parameters = match group.binding.scheme, group.ty, native with
          | Some _, Type_application (_, arguments, _), Named (_, natives) ->
              List.map2 (fun argument native -> match argument, native with
                  | Type_variable source, Variable name -> source, "codec_" ^ name
                  | (Type_variable _ | Type_application _), (Variable _ | Named _ | Arrow _ | External_type _ | Unsigned _) ->
                      refuse Problem.FunctionalRepresentation "datatype declaration parameters must be type variables")
                arguments natives
          | (None | Some _), (Type_variable _ | Type_application _), (Variable _ | Named _ | Arrow _ | External_type _ | Unsigned _) ->
              [] in
        let shape = Codec_cases [] in
        let exposed = group.binding.destination.visibility = Layout.Public in
        planned := !planned @ [{codec_name; native; source = group.ty; codec_parameters; shape; exposed}];
        let first = Internal_error.head group.instances in
        let shape = match group.binding.representation, group.constructors with
          | Some (Native_array _), [(constructor, _, _)] ->
              (match constructor.fields with
               | [list] -> Codec_array {constructor = Symbol_reference.name constructor.constant;
                                        list = list, codec_of codec_parameters list;
                                        of_list = Ocaml_array.path lowering.array_representation "of_list";
                                        to_list = Ocaml_array.path lowering.array_representation "to_list"}
               | _ -> refuse Problem.FunctionalRepresentation "an OCaml native array wraps one list")
          | (None | Some (Variant | Record _ | Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _)), _ ->
              Codec_cases (List.mapi (fun index ((constructor : Functional_ir.constructor), _, _) ->
              let actual = match List.nth_opt first.constructors index with
                | Some actual -> actual.Functional_ir.constant
                | None -> refuse Problem.FunctionalRepresentation "a datatype instance lacks a declared constructor" in
              let form = match lowering.constructor_form actual with
                | Some form -> form
                | None -> refuse Problem.FunctionalConstructor "a datatype constructor has no OCaml form" in
              {constructor = Symbol_reference.name constructor.constant; form;
               fields = List.map (fun field -> field, codec_of codec_parameters field) constructor.fields})
              group.constructors) in
        planned := List.map (fun (codec : codec_datatype) ->
            if codec.codec_name = codec_name then {codec with shape} else codec) !planned;
        codec_name in
  (* A root at a type with variables has no single instance to call. *)
  let rec closed = function
    | Type_variable _ -> false
    | Type_application (_, arguments, _) -> List.for_all closed arguments in
  (* An argument may be a root of the export applied to arguments, as
     a distance function is a table read by a root, or a tour one root
     computes for another to improve: such a term is computed natively,
     its arguments read once, rather than through the kernel. The roots
     read so are those that, after leading arguments, take the
     argument's domains, if it is a function, to its range. A
     function inside data, as the distance function of a problem
     tuple is, is read so through the codec of the datatype's
     parameter. A type's reader is named before its roots are
     planned, so a root whose arguments include its own result type
     reads them by it. *)
  let wholes = ref [] in
  let rec mentions_function = function
    | Type_application (symbol, [_; _], _) when symbol_equal symbol Syntax.function_symbol -> true
    | Type_application (_, arguments, _) -> List.exists mentions_function arguments
    | Type_variable _ -> false in
  let rec readable = function
    | Codec_unsupported _ -> false
    | Codec_function (domain, range, _) -> readable domain && readable range
    | Codec_whole (_, codec) -> readable codec
    | Codec_datatype (_, arguments) -> List.for_all readable arguments
    | Codec_parameter _ | Codec_named _ -> true in
  let rec whole source =
    match List.find_opt (fun (planned, _) -> type_equal planned source) !wholes with
    | Some _ -> Some source
    | None -> wholes := !wholes @ [source, []]; plan_whole source
  and plan_whole source =
    let domains, range = function_type lowering.control source in
    let partials = List.concat_map (fun root ->
        match lowering.value root with
        | None -> []
        | Some destination when closed (type_of root) ->
            let _, dictionaries = Syntax.strip_applications root in
            let names = List.filter_map (fun dictionary -> match Syntax.strip_applications dictionary with
                | Constant (symbol, _), _ -> Some symbol.name
                | (Variable _ | Application _ | Abstraction _), _ -> None) dictionaries in
            let arguments, result = function_type lowering.control (type_of root) in
            let count = List.length arguments - List.length domains in
            if List.length names <> List.length dictionaries || count < 0 || not (type_equal result range) then []
            else
              let given = List.filteri (fun index _ -> index < count) arguments in
              let rest = List.filteri (fun index _ -> index >= count) arguments in
              if not (List.for_all2 type_equal rest domains) then []
              else
                let given = List.map argument given in
                if not (List.for_all readable given) then []
                else [{partial_root = Symbol_reference.name root; dictionaries = names; given;
                       partial_value = lowering.qualified destination; partial_thunk = Names.mem (lowering.qualified destination) lowering.thunks}]
        | Some _ -> []) lowering.input.source.roots in
    wholes := List.map (fun (planned, found) -> planned, if type_equal planned source then partials else found) !wholes;
    if partials = [] then None else Some source
  and argument source =
    let computed codec = match whole source with Some name -> Codec_whole (name, codec) | None -> codec in
    let codec = codec_of [] source in
    if not (closed source) then codec else
      match codec, source with
      | Codec_function (domain, range, None), (Type_variable _ | Type_application _) ->
          Codec_function (domain, range, whole source)
      | Codec_datatype (name, codecs), Type_application (_, arguments, _)
        when List.length codecs = List.length arguments && List.exists mentions_function arguments ->
          computed (Codec_datatype (name, List.map2 (fun argument_type codec ->
              if mentions_function argument_type then argument argument_type else codec) arguments codecs))
      | (Codec_parameter _ | Codec_named _ | Codec_function _ | Codec_whole _ | Codec_datatype _ | Codec_unsupported _),
        (Type_variable _ | Type_application _) -> computed codec in
  let codec_roots = List.filter_map (fun root ->
      Search_control.step lowering.control;
      match lowering.value root with
      | None -> None
      | Some destination ->
          match function_type lowering.control (type_of root) with
          | [], _ -> None
          | _ when not (closed (type_of root)) -> None
          | arguments, result ->
              Some {root_name = Symbol_reference.name root;
                    digest = Native_search.digest (Theory.constant_equations lowering.input.source.theory) root;
                    equations = Native_search.equation_digests (Theory.constant_equations lowering.input.source.theory) root;
                    value = lowering.qualified destination; thunk = Names.mem (lowering.qualified destination) lowering.thunks;
                    arguments = List.map argument arguments; result = codec_of [] result}) lowering.input.source.roots in
  let wholes = List.filter_map (fun (whole_source, partials) ->
      if partials = [] then None else Some {whole_name = fresh "reading"; whole_source; partials}) !wholes in
  {numerals = !numerals; codec_datatypes = !planned; codec_roots; wholes}
