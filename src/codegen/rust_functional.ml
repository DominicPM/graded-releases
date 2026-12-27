[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Rust_ir
type program = Rust_ir.program
type settings = Rust_backend.settings
let policy = {Rust_backend.policy with default_name = (fun constant -> Layout.snake_case (Layout.basename constant))}
let default_file = Rust_backend.default_file
let camel = Rust_backend.camel
let datatype_name components = camel (String.concat "_" components)
let constructor_name constant = camel (Layout.basename constant)
let polymorphic_datatypes _ = true
let separate_type_namespace _ = false
let scoped_constructors _ = true
let named_codata_cells _ = true
let documentation_destination = Rust_backend.documentation_destination
let comment lines = String.concat "" (List.map (fun line -> "// " ^ line ^ "\n") lines)
let build = Rust_backend.build
let runtime_directories = Rust_backend.runtime_directories
let mapping_support ~control _ entry =
  Native_lowering.mapping_support ~backend:"rust" ~language:"Rust" ~control entry
    ~unsigned:(fun view -> Result.map ignore
                  (Rust_word.storage_request (Mapping_unsigned.entry view) (Mapping_unsigned.target view)))

let lower ?control ?(on_event = fun _ -> ()) (settings : settings) (input : Functional_native.input) =
  Native_lowering.run ?control ~on_event ~support:(mapping_support settings) input @@ fun context ->
    let control = Native_lowering.control context in
    let native_natural = native_natural context in
    let program = Rust_program.create context in
    let natural_path = Rust_program.natural_path in
    let unsigned = Rust_program.unsigned program in
    let unsigned_problem source message = Rust_program.unsigned_problem program source message in
    Rust_program.check_representations program;
    Rust_program.check_operations program;
    let parameter_bindings = match Functional_native.parameter_bindings ~control ~policy input with
      | Ok bindings -> List.fold_left (fun found (constant, names) -> Terms.add constant names found) Terms.empty bindings
      | Error problems -> raise (Refused problems) in
    if List.is_empty input.values then refuse Problem.FunctionalLayout "functional output needs an explicitly placed declaration";
    let {Rust_program.values; updaters; clones; equated; _} = Rust_program.tables program in
    let location = Rust_program.location program and unique = Rust_program.unique program in
    List.iter (fun (binding : Layout.binding) ->
        location binding.destination; unique binding.destination;
        if Terms.mem binding.constant !values then refuse Problem.FunctionalLayout "a functional declaration has multiple placements";
        values := Terms.add binding.constant binding.destination !values) input.values;
    List.iter (fun (operation : Mapping.operation) -> match operation.target with
        | "crate" :: path when Option.fold ~none:false ~some:(fun (destination : Layout.destination) ->
            Rust_program.located program ~file:destination.file path)
            (Terms.find_opt operation.source !values) ->
            raise (Refused [Problem.make ?primary:operation.contract.source Problem.MappingNamespace
              (operation.contract.label ^ ": external Rust operation path " ^ String.concat "::" operation.target ^
               " names a generated declaration; select a distinct external implementation")])
        | _ -> ()) (Mapping.operations input.mappings);
    let datatype_layout = datatype_layout context in
    let datatype_groups = Datatype_layout.groups datatype_layout in
    let runtime = runtime context in
    let runtime_order = runtime_order runtime in
    let runtime_group = runtime_group runtime in
    let mapped_representations = Mapping.representations input.mappings in
    let opaque_quotient = opaque_quotient context in
    if not (List.is_empty mapped_representations) then begin
      let fail representation message = raise (Refused [Problem.make ?primary:representation.Mapping.contract.source
          Problem.FunctionalMappingRepresentation (representation.contract.label ^ ": " ^ message)]) in
      (* A type variable needs no conversion: a generic item passes such a
         value on without inspecting it, whatever type its caller chose. *)
      let rec scalar ty = Search_control.step control; match[@warning "-4"] ty, Datatype_layout.find datatype_layout ty with
        | Type_variable _, _ -> true
        | _, Some group -> (match group.binding.representation with
            | Some (Native_boolean _) -> true
            (* A native tuple of scalars crosses a boundary as its components do. *)
            | Some Tuple -> (match List.find_opt (fun (datatype : Functional_ir.datatype) ->
                  type_equal datatype.ty ty) group.instances with
                | Some {constructors = [constructor]; _} -> List.for_all scalar constructor.fields
                | _ -> false)
            | _ -> false)
        | _, None -> opaque_quotient ty || native_natural ty in
      let private_value source = List.exists (fun (binding : Layout.binding) ->
          term_equal binding.constant source && binding.destination.visibility = Layout.Private) input.values in
      List.iter (fun (representation : Mapping.representation) ->
          Search_control.step control;
          if not (List.exists (fun (datatype : Functional_ir.datatype) ->
              Search_control.step control; type_equal datatype.ty representation.source_type) input.source.datatypes)
             && not (opaque_quotient representation.source_type) then
            fail representation "representation mapping does not name a recovered datatype";
          if Option.is_none representation.codecs && not (opaque_quotient representation.source_type) then
            fail representation "only an opaque quotient carrier is its own representation; give to_native and from_native")
        mapped_representations;
      (* A carrier with codecs is converted where a boundary sees it whole;
         one inside a composite or callable component would cross unconverted.
         A codec-free quotient carrier is its own representation, so it may
         sit anywhere, and an opaque quotient's values inside a private item
         never leave generated code. *)
      let rec converted ty = Search_control.step control;
        match Mapping.representation input.mappings ty with
        | Some ({codecs = Some _; _} as representation) -> Some (ty, representation)
        | _ -> match ty with
          | Type_application (_, arguments, _) -> List.find_map converted arguments
          | Type_variable _ -> None in
      let inside ~private_item owner whole component = Option.iter (fun (carrier, representation) ->
          if not (private_item && opaque_quotient carrier) then fail representation
              (owner ^ " carries " ^ Symbol_reference.type_text carrier ^ " inside " ^ Symbol_reference.type_text whole ^
               "; a carrier with codecs converts only as a whole parameter or result, so composite and callable boundaries need an explicit model"))
          (converted component) in
      let signature ~private_item owner source =
        let arguments, result = function_type (type_of source) in
        List.iter (fun ty -> if not (scalar ty) then inside ~private_item owner ty ty) (result :: arguments) in
      (* Only emitted items have native boundaries: a datatype or helper that
         only a quotient operation's proof uses is never written. *)
      List.iter (fun (group : Datatype_layout.group) ->
          if runtime_group group && not (scalar group.ty) then
            List.iter (fun (datatype : Functional_ir.datatype) ->
                List.iter (fun (constructor : Functional_ir.constructor) ->
                    List.iter (inside ~private_item:(group.binding.destination.visibility = Layout.Private)
                        ("datatype " ^ Symbol_reference.type_text datatype.ty) datatype.ty) constructor.fields)
                  datatype.constructors) group.instances) datatype_groups;
      (* Full contracts remain validated; only actual native calls need this
         boundary check. An external operation receives no generated
         datatype, so its whole signature is scalar. *)
      List.iter (fun (operation : Mapping.operation) -> if runtime_operation runtime operation.source then begin
          signature ~private_item:false ("external operation " ^ Symbol_reference.name operation.source) operation.source;
          let arguments, result = function_type (type_of operation.source) in
          if not (List.for_all scalar (result :: arguments)) then
            fail (Internal_error.head mapped_representations)
              ("external operation " ^ Symbol_reference.name operation.source ^
               " has a composite signature; external operations with composite signatures need an explicit conversion model")
        end) (Mapping.operations input.mappings);
      List.iter (fun (definition : Functional_program.definition) ->
          signature ~private_item:(private_value definition.code.source)
            ("definition " ^ Symbol_reference.name definition.code.source) definition.code.source) runtime_order
    end;
    let representation = Rust_program.representation program in
    List.iter (fun (group : Datatype_layout.group) ->
        location group.binding.destination; unique group.binding.destination) datatype_groups;
    List.iter (fun (binding : Functional_native.codata_binding) -> List.iter (fun destination ->
        location destination; unique destination) (binding.destination :: binding.layer :: Option.to_list binding.cell))
      input.codata;
    let destinations = List.map (fun (binding : Layout.binding) -> binding.destination) input.values @
      List.map (fun (group : Datatype_layout.group) -> group.binding.destination) datatype_groups in
    List.iter (fun (destination : Layout.destination) ->
        let rec modules prefix = function
          | [] -> ()
          | name :: rest ->
              Search_control.step control;
              let prefix = prefix @ [name] in
              if Rust_program.located program ~file:destination.file prefix then
                refuse Problem.FunctionalName "a Rust module path collides with a placed item";
              modules prefix rest in
        modules [] destination.modules) destinations;
    (* A predicate whose proposition is erased is named at each crate root
       that uses it, by a name no item or module takes. *)
    let predicate =
      let rec fresh index = Search_control.step control;
        let name = if index = 0 then "Predicate" else "Predicate" ^ string_of_int index in
        if Names.mem name (Rust_program.occupied program) || Names.mem name (Rust_program.modules program) then fresh (index + 1)
        else name in
      fresh 0 in
    (* The module defining the links of recursive fields is likewise named
       at each crate root that declares a recursive datatype. *)
    let link =
      let rec fresh index = Search_control.step control;
        let name = if index = 0 then "link" else "link" ^ string_of_int index in
        if Names.mem name (Rust_program.occupied program) || Names.mem name (Rust_program.modules program) || name = predicate
        then fresh (index + 1) else name in
      fresh 0 in
    let enter = Rust_program.enter program and qualified = Rust_program.qualified program in
    let path = Rust_program.path in
    let definitions = List.fold_left (fun found (definition : Functional_program.definition) ->
        Terms.add definition.code.source definition found) Terms.empty input.source.order in
    Terms.iter (fun constant _ -> if not (Terms.mem constant definitions) then
        refuse Problem.FunctionalLayout "placement does not name a recovered functional definition") !values;
    Terms.iter (fun constant _ -> if not (Terms.mem constant !values) then
        refuse Problem.FunctionalLayout "a recovered functional helper has no placement") definitions;
    List.iter (fun root -> if not (Terms.mem root definitions) then
        refuse Problem.FunctionalRoot "constructor roots need an explicit function wrapper in this functional backend") input.source.roots;
    (* Native options are written with the prelude's [Option], [None] and [Some]. *)
    if List.exists (fun (group : Datatype_layout.group) -> match[@warning "-4"] group.binding.representation with
        | Some (Native_option _) -> true | _ -> false) datatype_groups then
      List.iter (fun (destination : Layout.destination) ->
          if List.mem destination.name ["Option"; "None"; "Some"] then
            refuse Problem.FunctionalName ("Rust declaration " ^ path destination ^
              " would shadow the native option; rename the declaration"))
        (List.map (fun (group : Datatype_layout.group) -> group.binding.destination) datatype_groups @
         List.map snd (Terms.bindings !values));
    let forms = Rust_constructors.create program in
    let constructors = Rust_constructors.table forms in
    let eliminations = Rust_eliminations.create context constructors in
    let selector_index = Rust_eliminations.selector_index eliminations
    and eliminator = Rust_eliminations.eliminator eliminations in
    let types = Rust_types.create program in
    let graph = Rust_types.graph types in
    let boxed = Rust_types.boxed types in
    Rust_program.parameter_scope program;
    let parameter_scope () = Rust_program.parameter_scope program and parameter = Rust_program.parameter program in
    let ty = Rust_types.ty program in
    Rust_exposure.check {context; unsigned = (fun source -> Types.mem source unsigned); representation;
                         values = Terms.bindings !values};
    let datatypes = Rust_datatype.declarations {
        context; unsigned = (fun source -> Types.mem source unsigned); runtime_group; graph; boxed;
        parameter_scope; parameter; enter; ty; qualified} in
    Rust_constructors.record_phantoms forms datatypes;
    (* The unsigned identities table holds only checked unary identities
       already visited in the dependency order. Eliminating their calls keeps
       the public entry mask unique, while retaining every requested helper
       declaration and its docs. It is not an unfolding policy for arbitrary
       source functions. *)
    let unsigned_operations = Rust_unsigned.create ~control ~natural_path input in
    let expression = Rust_expression.lower program types forms eliminations unsigned_operations in
    let lower = Rust_item.lower program types forms eliminations ~forbid_clones:settings.forbid_clones
        ~parameter_bindings ~expression in
    let definitions = Rust_order.lower_all program ~lower:(independently context lower) runtime_order in
    refused context;
    (* A private selector whose every call became a field read, an
       eliminator whose every call became a match, or a record update
       whose every call became a construction, is no longer needed. *)
    let selectors = List.filter_map (fun (definition : Functional_program.definition) ->
        match Terms.find_opt definition.code.source !values with
        | Some destination when Option.is_some (selector_index definition.code.source)
                                || Option.is_some (eliminator definition.code.source)
                                || Terms.mem definition.code.source !updaters -> Some destination
        | _ -> None) runtime_order in
    let rec named found value = match value with
      | Call (name, _) | Reference name -> List.fold_left named (name :: found) (children value)
      | (Local _ | Callback _ | Owned_callback _ | Borrow _ | Dereference _ | Boolean _ | Decimal_string _
        | Integer_literal _ | Negate _ | Conjoin _ | Disjoin _ | Equal _ | Conditional _ | Convert _
        | Normalize_unsigned _ | Word _ | Clone _ | Construct _ | List_cons _ | List_empty | List_match _
        | Project _ | Observation _ | Invoke _ | Invoke_value _ | Box _ | Shared_callable _ | Closure _ | Let _
        | Match _ | Vector _) as value -> List.fold_left named found (children value) in
    let referenced = List.fold_left (fun found (definition : definition) ->
        List.fold_left named found (definition.body :: List.map snd definition.conversions)) [] definitions in
    let definitions = List.filter (fun (definition : definition) ->
        let written = path definition.destination in
        not (definition.destination.visibility <> Layout.Public
             && List.exists (fun (selector : Layout.destination) -> selector = definition.destination) selectors
             && not (List.exists (fun name -> name = written || String.ends_with ~suffix:("::" ^ written) name
                                                || String.ends_with ~suffix:("::" ^ definition.destination.name) name
                                                || name = definition.destination.name) referenced))) definitions in
    Types.iter (fun source (_, entry) ->
        Search_control.step control;
        if not (Rust_program.used_unsigned program source || Mapping.instance input.mappings source) then
          let view = Internal_error.expected "Mapping_unsigned.project" (Mapping_unsigned.project entry) in
          unsigned_problem source ("selected unsigned view " ^ Ident.to_string (Mapping_unsigned.entry view).name ^
            " for Rust is not used by a recovered scalar boundary; remove the unused selection or select a declaration with that exact source type")) unsigned;
    let unsigned_documents = Types.bindings unsigned |> List.filter (fun (source, _) -> Rust_program.used_unsigned program source)
      |> List.concat_map (fun (source, (_, packed)) ->
        Search_control.step control;
        let package = Mapping_unsigned.entry (Internal_error.expected "Mapping_unsigned.project" (Mapping_unsigned.project packed)) in
        let contexts = input.source.theory :: input.source.contexts in
        let document admits entity = List.find_map (fun context ->
            Search_control.step control;
            if admits context then Option.map Doc_ir.of_documentation (Theory.documentation context entity) else None) contexts in
        let type_document = match source with
          | Type_variable _ -> None
          | Type_application (symbol, _, _) -> Option.map (fun doc -> "Source type " ^ symbol.name, doc)
              (document (fun context -> Signature.admits_type (Theory.signature context) source)
                 {Documentation.kind = Type; name = Ident.of_string symbol.name}) in
        let package_document = document (fun context ->
            match Option.bind (Target_mapping_registry.find (Theory.environment context).target_mappings package.name)
                Native_unsigned_package.project with
            | Some original ->
                Search_control.step control;
                original.name = package.name && type_equal original.source_type source &&
                term_equal original.encode package.encode && term_equal original.decode package.decode &&
                Syntax.compare_thm original.certificate.theorem package.certificate.theorem = 0
            | None -> false)
            {Documentation.kind = Mapping; name = package.name} in
        List.filter_map Fun.id [type_document;
          Option.map (fun doc -> "Source mapping " ^ Ident.to_string package.name, doc) package_document]) in
    let seen_documents = ref Names.empty in
    let unsigned_documents = List.filter (fun (label, _) ->
        Search_control.step control;
        if Names.mem label !seen_documents then false else
          (seen_documents := Names.add label !seen_documents; true)) unsigned_documents in
    (* Each source constructor's name and its target spelling; a tuple or a
       deque has no constructor to name. *)
    let constructor_links = Terms.bindings constructors |> List.filter_map (fun (constant, (destination, variant, _, _)) ->
        let path = (documentation_destination destination).name in
        Option.map (fun name -> Symbol_reference.name constant, name) (match variant with
          | Boolean_literal value -> Some (string_of_bool value)
          | Option_constructor present -> Some (if present then "Some" else "None")
          | Named_constructor variant -> Some (path ^ Option.fold ~none:"" ~some:(fun name -> "::" ^ name) variant)
          | Record_constructor _ -> Some path
          | Tuple_constructor | List_constructor _ | Array_constructor -> None)) in
    let {Rust_aliases.field_aliases; field_names; aliases} =
      Rust_aliases.name ~control ~reserved:[predicate; link] datatypes definitions in
    let datatypes = List.map (fun (datatype : datatype) ->
        if List.mem datatype.destination !equated then {datatype with equated = true} else datatype) datatypes in
    {datatypes; definitions; unsigned_documents; clones = List.rev !clones; arithmetic = Rust_unsigned.arithmetic unsigned_operations; conversions = Rust_unsigned.conversions unsigned_operations; constructor_links;
        predicate; link; aliases;
        field_aliases; field_names; source = input}

let serialize = Rust_serialize.serialize
