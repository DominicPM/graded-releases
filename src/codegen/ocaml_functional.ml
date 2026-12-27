[@@@warning "+4"]

open Graded
open Kernel
open Native_lowering
open Ocaml_ir
open Ocaml_rewrite
type settings = Ocaml_backend.settings
type program = Ocaml_ir.program
let policy = Ocaml_backend.policy
let default_file = Ocaml_backend.default_file
let datatype_name components = Layout.snake_case (String.concat "_" components)
let constructor_name constant = String.capitalize_ascii (Layout.basename constant)
let polymorphic_datatypes _ = true
let separate_type_namespace _ = true
let scoped_constructors _ = false
let named_codata_cells _ = false
let documentation_destination = Ocaml_backend.documentation_destination
let comment lines = "(* " ^ String.concat "\n   " lines ^ " *)\n"
let build = Ocaml_backend.build
let runtime_directories = Ocaml_backend.runtime_directories
let mapping_support ~control _ entry =
  Native_lowering.mapping_support ~backend:"ocaml" ~language:"OCaml" ~control entry
    ~unsigned:(fun view -> Result.map ignore
                  (Ocaml_word.storage_request (Mapping_unsigned.entry view) (Mapping_unsigned.target view)))

let lower ?control ?(on_event = fun _ -> ()) (settings : settings) (input : Functional_native.input) =
  Native_lowering.run ?control ~on_event ~support:(mapping_support ()) input @@ fun context ->
    let control = Native_lowering.control context in
    let variables = Type_parameters.names ~control in
    let blaming constant work = blaming context constant work in
    let within group work = within context group work in
    let carrier = carrier context in
    (* A hybrid model's operations are those of the inline support module,
       which calls the model's own. *)
    let hybrid = Option.bind (natural context) (fun (model : Natural_model.t) ->
        if model.representation = Hybrid then Some model else None) in
    let natural = Option.map (fun (model : Natural_model.t) ->
        if model.representation = Hybrid then Ocaml_natural.route model else model) (natural context) in
    let native_natural = native_natural context in
    let views = Ocaml_views.create context in
    let unsigned = Ocaml_views.unsigned views and unsigned_in = Ocaml_views.unsigned_in views in
    let unsigned_refusal = Ocaml_views.refusal in
    let conversions = Mapping.representations input.mappings in
    let parameter_bindings = match Functional_native.parameter_bindings ~control ~separate_type_namespace:true ~policy input with
      | Ok bindings ->
          List.iter (fun (_, names) -> List.iter (fun (_, name) ->
              if List.mem name Ocaml_backend.stdlib_values then
                refuse Problem.LayoutParameters
                  ("explicit parameter name " ^ name ^ " would capture the standard-library value of that name")) names) bindings;
          List.fold_left (fun found (constant, names) -> Terms.add constant names found) Terms.empty bindings
      | Error problems -> raise (Refused problems) in
    if List.is_empty input.values then refuse Problem.FunctionalLayout "functional output needs an explicitly placed declaration";
    let datatype_layout = datatype_layout context in
    let datatype_groups = Datatype_layout.groups datatype_layout in
    let runtime = runtime context in
    let runtime_order = runtime_order runtime in
    let runtime_group = runtime_group runtime in
    (* A call of a shared instance names its generic definition's item. *)
    let shared_instances = Functional_program.shared_instances ~control input.source in
    let shared_generic = List.fold_left (fun found (instance, generic) -> Terms.add instance generic found)
        Terms.empty shared_instances in
    let shared constant = Option.value ~default:constant (Terms.find_opt constant shared_generic) in
    List.iter (fun (group : Datatype_layout.group) -> List.iter (fun ((constructor : Functional_ir.constructor), _, _) ->
        Option.iter (fun binding -> unsigned_refusal binding
            "OCaml unsigned views currently require scalar boundaries; represented datatype fields need a separate normalization model")
          (List.find_map unsigned_in constructor.fields)) group.constructors) datatype_groups;
    let rec function_type source =
      Search_control.step control;
      match source with
      | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
          let arguments, result = function_type result in argument :: arguments, result
      | (Type_variable _ | Type_application _) as result -> [], result in
    let native_boolean source = match Datatype_layout.find datatype_layout source with
      | Some group -> (match[@warning "-4"] group.binding.representation with Some (Native_boolean _) -> true | _ -> false)
      | None -> false in
    let opaque_quotient = opaque_quotient context and codata = codata context in
    let native_codata = native_codata context in
    let native_scalar source = native_boolean source || opaque_quotient source || native_natural source in
    List.iter (fun (conversion : Mapping.representation) ->
        Search_control.step control;
        let fail code message = raise (Refused [Problem.make ?primary:conversion.contract.source code
            (conversion.contract.label ^ ": " ^ message)]) in
        if Option.is_none (Datatype_layout.find datatype_layout conversion.source_type)
           && not (opaque_quotient conversion.source_type) then
          fail Problem.MappingUnused "representation does not name a recovered datatype";
        if not (native_scalar conversion.source_type) then
          fail Problem.FunctionalMappingRepresentation "external conversions require a selected native Boolean layout";
        if Option.is_none conversion.codecs && not (opaque_quotient conversion.source_type) then
          fail Problem.FunctionalMappingRepresentation
            "only an opaque quotient carrier is its own representation; give to_native and from_native") conversions;
    (* A carrier with codecs is converted where a boundary sees it whole; one
       inside a composite or callable component would cross unconverted. A
       codec-free quotient carrier is its own representation, so it may sit
       anywhere, and an opaque quotient's values inside a private item never
       leave generated code. Only emitted items have native boundaries. *)
    let converted = Ocaml_types.converted context in
    let inside ~private_item owner whole component = Option.iter (fun (carrier, (conversion : Mapping.representation)) ->
        if not (private_item && opaque_quotient carrier) then
          raise (Refused [Problem.make ?primary:conversion.contract.source Problem.FunctionalMappingRepresentation
              (conversion.contract.label ^ ": " ^ owner ^ " carries " ^ Symbol_reference.type_text carrier ^ " inside " ^
               Symbol_reference.type_text whole ^
               "; a carrier with codecs converts only as a whole parameter or result, so composite and callable boundaries need separate conversion models")]))
        (converted component) in
    let signature ~private_item owner source =
      let arguments, result = function_type (type_of source) in
      List.iter (fun source -> if not (native_scalar source) then inside ~private_item owner source source) (result :: arguments) in
    let private_value source = List.exists (fun (binding : Layout.binding) ->
        term_equal binding.constant source && binding.destination.visibility = Layout.Private) input.values in
    List.iter (fun (group : Datatype_layout.group) ->
        if runtime_group group && not (native_boolean group.ty) then
          List.iter (fun (datatype : Functional_ir.datatype) ->
              List.iter (fun (constructor : Functional_ir.constructor) ->
                  List.iter (inside ~private_item:(group.binding.destination.visibility = Layout.Private)
                      ("datatype " ^ Symbol_reference.type_text datatype.ty) datatype.ty) constructor.fields)
                datatype.constructors) group.instances) datatype_groups;
    (* The complete selection was validated above. An admission-only
       operation has no native call boundary to convert. A carrier with
       codecs may cross an external call only whole; any other value crosses
       in its generated representation, as the OCaml compiler checks against
       the external code's type, so a composite argument or result, such as
       a native list of a codec-free quotient's values, needs no conversion
       model. An operation at the boundary of a represented carrier, whose
       signature holds one, converts nothing else, so its other values must
       be ones external code compiled apart from the generated module can
       name: a native scalar, a type variable, a function, or a transparent
       presentation (native tuple, option, list or array) of such values. A
       generated variant or record, a generated lazy codata type or a unary
       natural is then refused here rather than left to fail in the OCaml
       compiler, except where the operation's declared type has a type
       variable, which external code takes polymorphically, as an oracle
       [route : ℕ → α → α] passes its answer on. Any other operation's values
       are checked by the OCaml compiler alone, as [Fun.id] may implement an
       identity on a generated variant. *)
    let rec crossing seen source =
      Search_control.step control;
      List.exists (type_equal source) seen || native_scalar source ||
      match unsigned source, carrier source with
      | Some _, _ -> true
      | None, Some host -> crossing seen host
      | None, None ->
      if type_equal source prop_type then true
      else if Option.is_some (native_codata source) then false
      else match source with
        | Type_variable _ -> true
        | Type_application (symbol, [argument; result], _) when symbol_equal symbol Syntax.function_symbol ->
            crossing seen argument && crossing seen result
        | Type_application _ -> match Datatype_layout.find datatype_layout source with
          | None -> true
          | Some {binding = {representation = (Some (Variant | Record _) | None); _}; _} -> false
          | Some {binding = {representation = Some (Tuple | Native_boolean _ | Native_option _ | Native_list _ | Native_array _); _};
                  instances; _} ->
              match List.find_opt (fun (datatype : Functional_ir.datatype) -> type_equal datatype.ty source) instances with
              | Some datatype -> List.for_all (fun (constructor : Functional_ir.constructor) ->
                  List.for_all (crossing (source :: seen)) constructor.fields) datatype.constructors
              | None -> false in
    (* A value crosses at a position of the declared type: anything at a
       type variable, and otherwise as its instance does, through functions
       and the entries of a native option, list or array position by
       position. *)
    let rec crossing_at declared source =
      Search_control.step control;
      match declared, source with
      | Type_variable _, _ -> true
      | Type_application (arrow, [declared_argument; declared_result], _), Type_application (other, [argument; result], _)
        when symbol_equal arrow Syntax.function_symbol && symbol_equal other Syntax.function_symbol ->
          crossing_at declared_argument argument && crossing_at declared_result result
      | Type_application (_, [declared_entry], _), Type_application (_, [entry], _) ->
          (match Datatype_layout.find datatype_layout source with
           | Some {binding = {representation = Some (Native_option _ | Native_list _ | Native_array _); _}; _} ->
               crossing_at declared_entry entry
           | Some {binding = {representation = Some (Variant | Record _ | Tuple | Native_boolean _) | None; _}; _}
           | None -> crossing [] source)
      | Type_application _, _ -> crossing [] source in
    let signature_of = Theory.signature input.source.theory in
    let rec represented source = List.exists (fun (conversion : Mapping.representation) ->
        type_equal conversion.source_type source) conversions || match source with
      | Type_application (_, arguments, _) -> List.exists represented arguments
      | Type_variable _ -> false in
    List.iter (fun (operation : Mapping.operation) -> if runtime_operation runtime operation.source then begin
        let owner = "external operation " ^ Symbol_reference.name operation.source in
        signature ~private_item:false owner operation.source;
        let arguments, result = function_type (type_of operation.source) in
        (* The declared type after any dictionaries the source applies. *)
        let applied = List.length (snd (Syntax.strip_applications operation.source)) in
        let declared = Option.map (fun ty -> function_type ty) (Option.map (fun generic ->
            let rec drop count ty = if count = 0 then ty else drop (count - 1) (snd (Syntax.destruct_function_type ty)) in
            drop applied generic) (constant_type_opt signature_of (Symbol_reference.name operation.source))) in
        let positions = match declared with
          | Some (declared_arguments, declared_result)
            when List.compare_lengths declared_arguments arguments = 0 ->
              List.combine (declared_result :: declared_arguments) (result :: arguments)
          | Some _ | None -> List.map (fun ty -> ty, ty) (result :: arguments) in
        Option.iter (fun (_, ty) -> raise (Refused [Problem.make ?primary:operation.contract.source
            Problem.FunctionalMappingRepresentation
            (operation.contract.label ^ ": " ^ owner ^ " takes or returns " ^ Symbol_reference.type_text ty ^
             ", which holds a generated OCaml datatype that external code cannot name; present it natively or map a scalar operation")]))
          (if List.exists represented (result :: arguments) then
             List.find_opt (fun (declared, ty) -> not (crossing_at declared ty)) positions else None)
      end) (Mapping.operations input.mappings);
    List.iter (fun (definition : Functional_program.definition) ->
        signature ~private_item:(private_value definition.code.source)
          ("definition " ^ Symbol_reference.name definition.code.source) definition.code.source) runtime_order;
    (* Generated definitions cannot execute their bodies before all their
       parameters have been supplied: the recovered ones and the body's
       leading source lambdas, which become further target parameters. A
       body may open with more target lambdas still, such as a partial
       constructor's, so this is a lower bound. *)
    let generated_arities = List.fold_left (fun found (definition : Functional_program.definition) ->
        let rec arity count (body : Functional_ir.expression) = match body.node with
          | Lambda (_, body) -> arity (count + 1) body
          | Local _ | Global _ | Apply _ | Match _ | Operation _ | Represent _ | Restrict _ | Let _ | Observe _
          | Measure _ | Present _ | Construct _ | Erased _ -> count in
        Terms.add definition.code.source (arity (List.length definition.code.parameters) definition.code.body) found)
        Terms.empty runtime_order in
    let generated_arities = List.fold_left (fun found (instance, generic) -> match Terms.find_opt generic found with
        | Some arity -> Terms.add instance arity found | None -> found) generated_arities shared_instances in
    let program = Ocaml_program.create context runtime in
    let multiple = Ocaml_program.multiple program in
    let qualified = Ocaml_program.qualified program and module_scope = Ocaml_program.module_scope program in
    Ocaml_program.check_paths program ~models:(Option.to_list natural @ Option.to_list hybrid);
    let value_names = Ocaml_program.place_items program ~shared_instances in
    let definitions = List.fold_left (fun found (definition : Functional_program.definition) ->
        Terms.add definition.code.source definition found) Terms.empty input.source.order in
    Terms.iter (fun constant _ ->
        if not (Terms.mem constant definitions) then refuse Problem.FunctionalLayout "placement does not name a recovered functional definition") value_names;
    Terms.iter (fun constant _ ->
        if not (Terms.mem constant value_names) then refuse Problem.FunctionalLayout "a recovered functional helper has no placement") definitions;
    List.iter (fun root -> if not (Terms.mem root definitions) then
        refuse Problem.FunctionalRoot "constructor roots need an explicit function wrapper in this functional backend") input.source.roots;
    let forms = Ocaml_constructors.create program in
    let constructors = Ocaml_constructors.table forms in
    let eliminations = Ocaml_eliminations.create context forms in
    let eliminator = Ocaml_eliminations.eliminator eliminations in
    let array_plan = Ocaml_arrays.create context eliminations ~persistent:settings.persistent_arrays ~natural ~runtime_order in
    let native_array = Ocaml_arrays.native_array context and native_arrays = Ocaml_arrays.native array_plan in
    let ownership = Ocaml_arrays.ownership array_plan and copies = Ocaml_arrays.copies array_plan in
    let in_place = Ocaml_arrays.in_place array_plan and owning = Ocaml_arrays.owning array_plan in
    let array_representation = Ocaml_arrays.representation array_plan in
    let reads = Ocaml_arrays.reads array_plan in
    Ocaml_linear.check ~control input.source runtime_order ownership settings.linear_roots;
    let linear_root constant =
      not in_place && List.mem (Symbol_reference.name constant) settings.linear_roots &&
      List.exists (term_equal constant) input.source.roots in
    let renewed constant = Ocaml_arrays.renewed array_plan constant ||
      (settings.linear_roots <> [] && Option.fold ~none:false ~some:(fun analysis ->
         Functional_ownership.holds analysis (type_of constant)) ownership) in
    let types = Ocaml_types.create program views ~natural in
    let variable_scope () = Ocaml_types.variable_scope types and variable = Ocaml_types.variable types in
    let representation = Ocaml_types.representation types in
    let access = Ocaml_types.access types and check_types = Ocaml_types.check_types types in
    List.iter (fun (group : Datatype_layout.group) -> within group (fun () ->
        check_types group.binding.destination (List.concat_map (fun ((constructor : Functional_ir.constructor), _, _) ->
            constructor.fields) group.constructors))) datatype_groups;
    Terms.iter (fun constant (definition : Functional_program.definition) -> blaming constant @@ fun () ->
        let caller = Terms.find constant value_names in
        check_types caller [type_of constant];
        List.iter (fun dependency ->
            match Terms.find_opt dependency value_names with
            | Some target -> access caller target
            | None -> Option.iter (access caller) (Ocaml_constructors.location forms dependency)) definition.code.globals) definitions;
    let ty = Ocaml_types.ty types and native_constructor = Ocaml_types.native_constructor types in
    Ocaml_exposure.check {context; unsigned = (fun source -> Option.is_some (unsigned source)); representation;
                          values = List.filter (fun (constant, _) -> not (Terms.mem constant shared_generic))
                                     (Terms.bindings value_names)};
    let datatypes = Ocaml_datatype.declarations {context; runtime_group; variable_scope; variable; ty; qualified} in
    let unsigned_operations = Ocaml_unsigned.create ~control input in
    let evaluation = {Ocaml_evaluation.context; runtime_order; conversions = conversions <> [];
                      hooks = Option.is_some settings.step; ordered_arrays = in_place || owning;
                      constructors = constructors; shared; generated_arities; values = value_names; qualified} in
    let order_free = Ocaml_evaluation.order_free evaluation in
    let hooked = Ocaml_evaluation.hooked evaluation in
    let hooked_constant constant = Terms.mem constant hooked || Terms.mem (shared constant) hooked in
    (* Computed constants that can reach a work hook, polymorphic ones and,
       in place, those holding arrays become unit thunks after lowering.
       Keep their source evaluation positions before that rewrite introduces
       calls; a function value is merely bound, never applied here. *)
    let deferred_constants =
      Terms.fold (fun constant arity names ->
          Search_control.step control;
          match arity, Terms.find_opt constant value_names with
          | 0, Some destination when hooked_constant constant || renewed constant || variables (type_of constant) <> [] ->
              Names.add (qualified destination) names
          | _ -> names) generated_arities Names.empty in
    let definitions = List.filter_map (independently context
        (Ocaml_item.lower program types views forms eliminations array_plan unsigned_operations
           ~values:value_names ~order_free ~parameter_bindings ~deferred_constants)) runtime_order in
    refused context;
    (* OCaml generalises the type of a definition only when its body is a
       syntactic value, so a nullary definition of a polymorphic type that
       computes its value, such as the empty persistent array, would take
       the type of its first use. Such a definition takes the unit value
       instead, and every reference supplies it. A body that refers to one
       computes in turn. A monitored export also defers the monomorphic
       computations that can charge its work hook, so module initialisation
       cannot start work before the caller installs its request control;
       one that cannot, such as a literal, is an ordinary value. An export
       updating arrays in place defers each computed value holding one, so
       that every use updates its own arrays. *)
    let hooked_names = Terms.fold (fun constant _ names -> match Terms.find_opt constant value_names with
        | Some destination when Terms.mem constant hooked || renewed constant -> Names.add (qualified destination) names
        | _ -> names) generated_arities Names.empty in
    let rec polymorphic = function
      | Variable _ -> true
      | Named (_, arguments) -> List.exists polymorphic arguments
      | Arrow (domain, range) -> polymorphic domain || polymorphic range
      | External_type _ | Unsigned _ -> false in
    let rec value thunks = function
      | Global name -> not (Names.mem name thunks)
      | Local _ | Decimal_string _ | Integer_literal _ | External_value _ | Lambda _ -> true
      | Construct (_, fields) -> List.for_all (value thunks) fields
      | Delay layer -> value thunks layer
      | Let_tuple (_, bound, body) -> value thunks bound && value thunks body
      | Apply _ | External_call _ | Project _ | Force _ | Conditional _ | Negate _ | Conjoin _ | Disjoin _
      | Equal _ | Unsigned_input _ | Word _ | Match _ -> false in
    let rec thunked definitions found =
      let found' = List.fold_left (fun found (definition : definition) ->
          if definition.parameters = [] && not definition.recursive
             && (polymorphic definition.signature || Names.mem (qualified definition.destination) hooked_names)
             && not (value found definition.body) then Names.add (qualified definition.destination) found
          else found) found definitions in
      if Names.equal found' found then found else thunked definitions found' in
    (* Optimizing a computed function constant into a syntactic value must
       not remove its unit thunk from the public ABI, or move its monitored
       entry outside the caller's request. Preserve that classification from
       before helper reduction, then propagate it through optimized aliases. *)
    let original_thunks = thunked definitions Names.empty in
    let division = Option.bind hybrid Ocaml_natural.division in
    let arrays = if native_arrays then Some array_representation else None in
    let definitions, readers = inline_direct_helpers ~control ~multiple
        ~linear_roots:(settings.linear_roots <> []) ?reads ?division ?arrays definitions in
    (* Inlining can leave a private selector or option reader with no
       callers, and an eliminator has none once each of its calls is a
       match. Do not emit such helpers: a hidden module binding would fail
       warning 32. Keep selected roots and public or first-class selectors
       unchanged. *)
    let referenced = ref Names.empty in
    let rec references value =
      Search_control.step control;
      match value with
      | Global name -> referenced := Names.add name !referenced
      | Local _ | External_value _ | Unsigned_input _ | Decimal_string _ | Integer_literal _ -> ()
      | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> references a; references b
      | Negate value | Project (value, _, _) | Force (value, _, _) | Delay value
      | Lambda (_, value) -> references value
      | Conditional (condition, yes, no) -> references condition; references yes; references no
      | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) ->
          List.iter references arguments
      | Let_tuple (_, value, body) -> references value; references body
      | Match (value, branches) -> references value;
          List.iter (fun (_, _, body) -> references body) branches in
    List.iter (fun (definition : definition) -> references definition.body) definitions;
    let runtime_order, definitions = List.combine runtime_order definitions
      |> List.filter (fun ((source : Functional_program.definition), (definition : definition)) ->
          definition.destination.visibility <> Layout.Private
          || Names.mem (qualified definition.destination) !referenced
          || List.exists (term_equal source.code.source) input.source.roots
          || (Option.is_none (case_template ~control definition) && not (unary_identity ~control definition)
              && not (Names.mem (qualified definition.destination) readers)
              && Option.is_none (eliminator source.code.source)))
      |> List.split in
    (* The array module provides the fused read's test and entry only when
       an emitted definition makes such a read: an unused binding of the
       module would fail warning 32. *)
    let rec tests within value =
      Search_control.step control;
      match value with
      | External_call (path, _) when path = within -> true
      | Local _ | Global _ | External_value _ | Unsigned_input _ | Decimal_string _ | Integer_literal _ -> false
      | Apply (a, b) | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> tests within a || tests within b
      | Negate value | Project (value, _, _) | Force (value, _, _) | Delay value
      | Lambda (_, value) -> tests within value
      | Conditional (condition, yes, no) -> tests within condition || tests within yes || tests within no
      | External_call (_, arguments) | Construct (_, arguments) | Word (_, arguments) ->
          List.exists (tests within) arguments
      | Let_tuple (_, value, body) -> tests within value || tests within body
      | Match (value, branches) -> tests within value || List.exists (fun (_, _, body) -> tests within body) branches in
    let reads, defaults = match reads with
      | Some (_, within, _, entry_or) ->
          List.exists (fun (definition : definition) -> tests within definition.body) definitions,
          List.exists (fun (definition : definition) -> tests entry_or definition.body) definitions
      | None -> false, false in
    let thunks = thunked definitions original_thunks in
    let definitions = if Names.is_empty thunks then definitions else
      let rec supply = function
        | Global name when Names.mem name thunks -> Apply (Global name, Construct (Tuple_constructor, []))
        | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | External_value _ | Unsigned_input _) as atom -> atom
        | Apply (f, x) -> Apply (supply f, supply x)
        | External_call (path, values) -> External_call (path, List.map supply values)
        | Lambda (name, body) -> Lambda (name, supply body)
        | Construct (form, values) -> Construct (form, List.map supply values)
        | Let_tuple (names, bound, body) -> Let_tuple (names, supply bound, supply body)
        | Project (record, field, annotation) -> Project (supply record, field, annotation)
        | Force (codata, field, annotation) -> Force (supply codata, field, annotation)
        | Delay layer -> Delay (supply layer)
        | Conditional (condition, yes, no) -> Conditional (supply condition, supply yes, supply no)
        | Negate value -> Negate (supply value)
        | Conjoin (left, right) -> Conjoin (supply left, supply right)
        | Disjoin (left, right) -> Disjoin (supply left, supply right)
        | Equal (equality, left, right) -> Equal (equality, supply left, supply right)
        | Word (operation, values) -> Word (operation, List.map supply values)
        | Match (scrutinee, branches) ->
            Match (supply scrutinee, List.map (fun (form, fields, body) -> form, fields, supply body) branches) in
      List.map (fun (definition : definition) ->
          let definition = {definition with body = supply definition.body} in
          if Names.mem (qualified definition.destination) thunks then
            {definition with parameters = [unit_parameter];
                             signature = Arrow (External_type ["Stdlib"; "Unit"; "t"], definition.signature)}
          else definition) definitions in
    let definitions = List.map (fun (definition : definition) ->
        {definition with body = strict_fields ~control ~parameters:definition.parameters
                                  (hoist_closures ~control ~parameters:definition.parameters definition.body)})
        definitions in
    (* The [Term_codec] functor: a codec for each type the roots' arguments
       and results reach, and each root with arguments, called on terms.
       Numeral conversions serve only these codecs. *)
    let codecs = if not settings.term_codec then (Ocaml_term_codec.refuse_numerals input.mappings; None)
      else Some (Ocaml_term_codec.plan {
          control; input; natural; native_natural; unsigned = Ocaml_views.selected views; carrier;
          codata = (fun source -> Option.is_some (native_codata source) || Option.is_some (codata source));
          opaque_quotient; datatype_layout; native_type = ty; variable_scope;
          constructor_form = (fun constant -> Option.map (fun (template, _) -> native_constructor template)
                                 (Terms.find_opt constant constructors));
          array_representation; value = (fun constant -> Terms.find_opt constant value_names);
          root_values = Terms.fold (fun _ (destination : Layout.destination) names ->
              if destination.modules = [] then destination.name :: names else names) value_names [];
          thunks; qualified}) in
    let unsigned_bindings = Ocaml_views.used views ~instance:(Mapping.instance input.mappings) in
    let type_indices = ref Native_names.empty and value_indices = ref Native_names.empty in
    List.iteri (fun index (group : datatype list) ->
        let modules = module_scope (Internal_error.head group).destination in
        if List.exists (fun (datatype : datatype) -> module_scope datatype.destination <> modules) group then
          refuse Problem.FunctionalLayoutRecursiveTypes
            "mutually recursive OCaml datatypes must be placed in the same compilation unit and module";
        List.iter (fun (datatype : datatype) ->
            type_indices := Native_names.add (qualified datatype.destination) index !type_indices;
            if (match datatype.form with Boolean_alias | Tuple_alias | Record_type _ -> false
                | Variant | Option_alias | List_alias | Array_alias _ | Lazy_alias _ -> true) then List.iter (fun (name, _, _) ->
                value_indices := Native_names.add (qualified {datatype.destination with name}) index !value_indices)
              datatype.constructors) group) datatypes;
    let offset = List.length datatypes in
    let entries = definitions in
    let roots = List.fold_left2 (fun names (source : Functional_program.definition) (definition : definition) ->
        if linear_root source.code.source then Names.add (qualified definition.destination) names else names)
        Names.empty runtime_order entries in
    let definitions, threaded = Ocaml_linear.thread ~control ~qualified ~roots definitions in
    (* The owned array operations the definitions use. *)
    let owned_used = if not owning then [] else List.filter (fun item ->
        List.exists (fun (definition : definition) -> tests (Ocaml_array.path array_representation item) definition.body)
          definitions) Ocaml_array.owned_items in
    (* While a root's call owns arrays, a root taking arguments computes its
       body as one call: its entry, under the root's name and documentation,
       runs [owning] on the body, which another name keeps, and the
       program's own calls of the root, made within a call, call the body. *)
    let bodies = if owned_used = [] then [] else
      let taken = Hashtbl.create 256 in
      Terms.iter (fun _ (destination : Layout.destination) ->
          Hashtbl.replace taken (destination.file, destination.modules, destination.name) ()) value_names;
      List.concat (List.mapi (fun index ((source : Functional_program.definition), (definition : definition)) ->
          let exposed = definition.destination.visibility <> Layout.Private &&
            Names.mem (qualified definition.destination) threaded in
          if definition.parameters = [] || not (exposed || List.exists (term_equal source.code.source) input.source.roots) then []
          else
            let destination = definition.destination in
            let free name = not (Hashtbl.mem taken (destination.file, destination.modules, name)) in
            let rec pick count = let name = Layout.numbered (destination.name ^ "_body") count in
              if free name then name else pick (count + 1) in
            let name = pick 0 in
            Hashtbl.replace taken (destination.file, destination.modules, name) ();
            [index, {destination with name; visibility = Layout.Private}]) (List.combine runtime_order definitions)) in
    let renamed = List.fold_left (fun found (index, body) ->
        Native_names.add (qualified (Internal_error.nth definitions index).destination) (qualified body) found) Native_names.empty bodies in
    let rec redirect = function
      | Global name when Native_names.mem name renamed -> Global (Native_names.find name renamed)
      | (Local _ | Global _ | Decimal_string _ | Integer_literal _ | Apply _ | External_call _ | External_value _
        | Lambda _ | Construct _ | Let_tuple _ | Project _ | Force _ | Delay _ | Conditional _ | Negate _
        | Conjoin _ | Disjoin _ | Equal _ | Unsigned_input _ | Word _ | Match _) as value -> map_children redirect value in
    let owning_path = Ocaml_array.path array_representation "owning" in
    let root_entries = List.mapi (fun position (index, (body : Layout.destination)) ->
        let (definition : definition) = Internal_error.nth entries index in
        let name = qualified definition.destination in
        let target = Global (qualified body) in
        let target = if Names.mem name threaded then
            Apply (target, Construct (Boolean_literal (Names.mem name roots), [])) else target in
        let call = List.fold_left (fun f name -> Apply (f, Local name)) target definition.parameters in
        index, (List.length definitions + position,
                {definition with body = External_call (owning_path, [Lambda (unit_parameter, call)]); recursive = false})) bodies in
    let definitions = List.mapi (fun index (definition : definition) ->
        let definition = if Native_names.is_empty renamed then definition else {definition with body = redirect definition.body} in
        match List.assoc_opt index bodies with
        | Some body -> {definition with name = body.name; destination = body; documentation = None}
        | None -> definition) definitions in
    let owned_used = if root_entries = [] then owned_used else owned_used @ ["owning"] in
    (* The functions of a call cycle admitted together are one group of
       definitions, placed where the first of them is. *)
    let cycle (definition : Functional_program.definition) = match definition.recursion with
      | Some receipt when List.compare_length_with (Functional_recursion.group receipt) 1 > 0 ->
          Some (Functional_recursion.group receipt)
      | _ -> None in
    let groups = ref [] in
    List.iteri (fun index source ->
        let key = cycle source in
        match Option.bind key (fun cycle -> List.find_opt (fun (other, _) ->
            Option.equal (List.equal term_equal) other (Some cycle)) !groups) with
        | Some (_, members) -> members := !members @ [index]
        | None -> groups := (key, ref [index]) :: !groups) runtime_order;
    let groups = List.rev_map (fun (_, members) -> !members) !groups in
    (* Each root's entry follows the group of its body. *)
    let groups = List.concat_map (fun members -> members :: List.filter_map (fun index ->
        Option.map (fun (entry, _) -> [entry]) (List.assoc_opt index root_entries)) members) groups in
    let definitions = Array.of_list (definitions @ List.map (fun (_, (_, entry)) -> entry) root_entries) in
    let placed = Array.make (Array.length definitions) 0 in
    List.iteri (fun group members -> List.iter (fun index -> placed.(index) <- offset + group) members) groups;
    Array.iteri (fun index (definition : definition) ->
        value_indices := Native_names.add (qualified definition.destination) placed.(index) !value_indices) definitions;
    let rec type_dependencies native =
      Search_control.step control;
      match native with
      | Variable _ | External_type _ | Unsigned _ -> []
      | Arrow (a, b) -> type_dependencies a @ type_dependencies b
      | Named (name, arguments) -> Native_names.find name !type_indices :: List.concat_map type_dependencies arguments in
    let rec expression_dependencies native =
      Search_control.step control;
      match native with
      | Local _ | Unsigned_input _ -> []
      | External_value _ | Decimal_string _ | Integer_literal _ -> []
      | External_call (_, arguments) | Word (_, arguments) -> List.concat_map expression_dependencies arguments
      | Global name -> [Native_names.find name !value_indices]
      | Apply (f, x) -> expression_dependencies f @ expression_dependencies x
      | Conjoin (a, b) | Disjoin (a, b) | Equal (_, a, b) -> expression_dependencies a @ expression_dependencies b
      | Negate value | Delay value -> expression_dependencies value
      | Conditional (condition, yes, no) -> expression_dependencies condition @ expression_dependencies yes @ expression_dependencies no
      | Lambda (_, body) -> expression_dependencies body
      | Project (value, _, annotation) | Force (value, _, annotation) -> expression_dependencies value @ type_dependencies annotation
      | Let_tuple (_, value, body) -> expression_dependencies value @ expression_dependencies body
      | Construct (form, fields) -> constructor_dependencies form @ List.concat_map expression_dependencies fields
      | Match (scrutinee, branches) -> expression_dependencies scrutinee @
          List.concat_map (fun (form, _, body) -> constructor_dependencies form @ expression_dependencies body) branches
    and constructor_dependencies = function
      | Named_constructor name -> [Native_names.find name !value_indices]
      | Boolean_literal _ -> []
      | Record_constructor (_, annotation) -> type_dependencies annotation
      | Tuple_constructor | Option_constructor _ | List_constructor _ -> [] in
    let items = List.map (fun group ->
        let first : datatype = Internal_error.head group in
        {Ocaml_scope.modules = module_scope first.destination; name = qualified first.destination;
         dependencies = List.concat_map (fun (datatype : datatype) -> List.concat_map (fun (_, fields, _) ->
             List.concat_map type_dependencies fields) datatype.constructors) group; value = Datatypes group}) datatypes @
      List.map (fun members ->
          let members = List.map (fun index -> definitions.(index)) members in
          let first : definition = Internal_error.head members in
          if List.exists (fun (definition : definition) -> module_scope definition.destination <> module_scope first.destination) members then
            refuse Problem.FunctionalLayoutRecursiveFunctions
              "OCaml functions that call one another must be placed in the same compilation unit and module";
          {Ocaml_scope.modules = module_scope first.destination; name = qualified first.destination;
           dependencies = List.concat_map (fun (definition : definition) ->
               type_dependencies definition.signature @ expression_dependencies definition.body) members;
           value = Definitions members}) groups in
    let declarations = match Ocaml_scope.order ~control ~split:(not multiple) items with
      | Ok declarations -> declarations
      | Error {problem; closing} ->
          (* Name the definitions that close the cycle, so that a partial
             export sets aside only the roots that reach them. *)
          let runtime_order = Array.of_list runtime_order in
          List.iter (fun index -> if index >= offset then
              List.iter (fun member ->
                  on_event {Functional_native.constant = runtime_order.(member).code.source; state = Failed;
                            problems = [problem]; cause = None}) (Internal_error.nth groups (index - offset))) closing;
          raise (Refused [problem]) in
    let units = if multiple then List.map (function
        | Ocaml_scope.Module (name, declarations) -> {file = Ocaml_program.unit_file program name; prefix = [name]; declarations}
        | Declaration _ | Part _ -> Internal_error.violated "a multi-unit program places only modules at its top level") declarations
      else [{file = Internal_error.head (Ocaml_program.files program); prefix = []; declarations}] in
    (* Each source constructor's name and its target spelling; a tuple or a
       record has no constructor to name. *)
    let constructor_links = Terms.bindings constructors |> List.filter_map (fun (constant, (form, _)) ->
        Option.map (fun name -> Symbol_reference.name constant, name) (match form with
          | Boolean_template value -> Some (string_of_bool value)
          | Option_template present -> Some (if present then "Some" else "None")
          | List_template cons -> Some (if cons then "::" else "[]")
          | Named_template _ -> Option.map (fun destination -> (documentation_destination destination).name)
              (Ocaml_constructors.location forms constant)
          | Record_template _ | Tuple_template | Array_template -> None)) in
    let arrays = List.exists (fun (datatype : datatype) -> match datatype.form with Array_alias _ -> true
        | Variant | Boolean_alias | Tuple_alias | Option_alias | List_alias | Record_type _ | Lazy_alias _ -> false)
        (List.concat datatypes) in
    if arrays && multiple then
      refuse Problem.FunctionalRepresentation "OCaml native arrays need a single generated compilation unit";
    (* Where a value holding an array is used again or shared rather than
       handed on once, so that its array cannot be updated in place. *)
    let clones = List.map (fun (copy : Functional_ownership.copy) ->
        let item = match Terms.find_opt copy.constant value_names with
          | Some destination -> qualified destination
          | None -> Symbol_reference.name copy.constant in
        let ty = Option.value ~default:copy.ty (carrier copy.ty) in
        let kind = if native_array ty then "array" else match[@warning "-4"] ty, Datatype_layout.find datatype_layout ty with
          | _, Some {binding = {representation = Some (Record _); _}; _} -> "record"
          | _, Some {binding = {representation = Some (Native_list _); _}; _} -> "list"
          | Type_application (symbol, [_; _], _), _ when symbol_equal symbol Syntax.function_symbol -> "closure"
          | _ -> "datatype" in
        (* Each site keeps an array from being updated in place. *)
        {Native.item; value = copy.value; kind; array = true}, Functional_ownership.text copy) copies in
    if settings.forbid_clones && clones <> [] then
      raise (Refused (List.map (fun (_, text) -> Problem.make Problem.OwnershipClone
                                   (text ^ ", and the target forbids copies")) clones));
    let clones = List.map fst clones in
    (* Each copy site, with why it copies, and each root keeping the arrays
       persistent. *)
    let obstacles = if not arrays || in_place then []
      else if settings.persistent_arrays then ["the target's option arrays is \"persistent\""]
      else List.map Functional_ownership.text copies @ Option.fold ~none:[] ~some:Functional_ownership.obstacles ownership in
    (* The classes of those arrays that no copy site holds. *)
    let owned = if not arrays || in_place then [] else Option.fold ~none:[] ~some:Functional_ownership.owned ownership in
    if Option.is_some codecs && multiple then
      refuse Problem.FunctionalLayout "OCaml term codecs need a single generated compilation unit";
    {units; multiple; arrays; in_place; owned_used; reads; defaults; hybrid; obstacles; owned; codecs; datatypes; unsigned = unsigned_bindings; arithmetic = Ocaml_unsigned.arithmetic unsigned_operations; conversions = Ocaml_unsigned.conversions unsigned_operations;
        constructor_links; clones; source = input}

let serialize = Ocaml_serialize.serialize
