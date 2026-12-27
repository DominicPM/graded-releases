[@@@warning "+4"]

open Graded
open Kernel
module Types = Map.Make (struct type t = simple_type let compare = type_compare end)
module Symbols = Map.Make (struct type t = type_constructor symbol let compare = symbol_compare end)
module Names = Set.Make (String)
module Terms = Set.Make (struct type t = term let compare = term_compare end)
module Term_map = Map.Make (struct type t = term let compare = term_compare end)
exception Refused of Problem.t list
let resolve ?control ?(contexts = []) ?(polymorphic_datatypes = false) ?(separate_type_namespace = false)
    ?(scoped_constructors = false) ?(named_codata_cells = false)
    ~(policy : Layout.policy) ~default_file ~datatype_name ~constructor_name theory (target : Profile.target) source =
  let control = Search_control.resolve control in
  let projections = lazy (Source_normalisation.create ~control ~world:source.Functional_program.world
      ~contexts:source.contexts source.theory) in
  (* The selected presentation of each actual type, revalidated once. *)
  let presentations = ref Types.empty in
  let presentation ty =
    match Types.find_opt ty !presentations with
    | Some found -> found
    | None ->
        let found = match Mapping_presentation.find (Functional_program.mapping_context ~control source)
            source.Functional_program.mappings ty with
          | Ok found -> found
          | Error problems -> raise (Refused problems) in
        presentations := Types.add ty found !presentations;
        found in
  (* An array presentation covers a wrapping datatype that no datatype
     presentation does, its constructor converting from the wrapped list. *)
  let arrays = ref Types.empty in
  let array ty =
    match Types.find_opt ty !arrays with
    | Some found -> found
    | None ->
        let found = match Mapping_array.find (Functional_program.mapping_context ~control source)
            source.Functional_program.mappings ty with
          | Ok found -> found
          | Error problems -> raise (Refused problems) in
        arrays := Types.add ty found !arrays;
        found in
  let presented ty = match presentation ty with
    | Some presented -> Some (match presented with
      | Native_datatype_package.Boolean {falsity; truth; _} ->
          Functional_native.Native_boolean {false_constructor = falsity; true_constructor = truth}
      | Option {none; some} -> Native_option {none_constructor = none; some_constructor = some}
      | List {nil; cons} -> Native_list {nil_constructor = nil; cons_constructor = cons}
      | Tuple _ -> Tuple)
    | None -> Option.map (fun (instance : Mapping_array.instance) ->
        Functional_native.Native_array {constructor = instance.wrap}) (array ty) in
  let fail ?primary code message = raise (Refused [Problem.make ?primary code message]) in
  (* Without a configured form, a type keeps its selected presentation as the
     target's own Boolean, option or tuple, and a declared structure whose
     every field has a checked projection receipt becomes a record named by
     its selectors. Both are lawful layouts of the actual constructors and
     grant no proof authority. The declaring keyword chooses only
     presentation. Selector names that are not valid, distinct, unreserved
     target identifiers keep the variant default. *)
  let structure ty = match ty with
    | Type_application (symbol, _, _) ->
        let entity = {Documentation.kind = Type; name = Ident.of_string symbol.name} in
        List.exists (fun context -> Search_control.step control;
            Theory.keyword context entity = Some "structure") (theory :: contexts)
    | Type_variable _ -> false in
  let structural_default (datatype : Functional_ir.datatype) visibility =
    match datatype.constructors with
    | [constructor] when constructor.fields <> [] ->
        if not (structure datatype.ty) then None
        else (match Source_normalisation.constructor_projections (Lazy.force projections) constructor.constant with
          | Error problems -> raise (Refused problems)
          | Ok None -> None
          | Ok (Some selected) ->
              let names = List.map (fun (selector, _) -> Layout.basename selector) selected in
              if List.for_all (fun name -> policy.identifier name && not (List.mem name policy.reserved)) names
                 && List.length (List.sort_uniq String.compare names) = List.length names
              then Some (Functional_native.Record (List.map2 (fun name (_, receipt) ->
                  {Functional_native.name; visibility; projection = Some receipt}) names selected))
              else None)
    | _ -> None in
  let find_documentation admits entity =
    List.find_map (fun context ->
        Search_control.step control;
        if admits (Theory.signature context) then Theory.documentation context entity else None)
      (theory :: contexts) |> Option.map Doc_ir.of_documentation in
  Search_control.observe control @@ fun () -> try
    (match Mapping_configuration.pending ~control target with [] -> () | problems -> raise (Refused problems));
    let constants = List.map (fun (definition : Functional_program.definition) -> definition.code.source) source.Functional_program.order in
    (* Placement is decided by the exported theories alone: those declaring
       the roots. Theories supplying mappings, presentations or extraction
       support never count, so adding one to a profile moves no root. With a
       single exported theory its definitions sit at the root; every other
       definition is placed by default in a module named after its declaring
       theory, as [data::list::basic] or [Data.List.Basic], so that
       same-named definitions of different theories never collide. A spelling
       the target reserves takes a trailing underscore. *)
    let declaring (definition : Functional_program.definition) =
      Theory.name (Option.value ~default:theory definition.symbol.context) in
    let exported = List.filter_map (fun (definition : Functional_program.definition) ->
        if List.exists (term_equal definition.code.source) source.roots
        then Some (Theory_name.to_string (declaring definition)) else None) source.order
      |> List.sort_uniq String.compare in
    let spell_module part =
      let name = policy.module_name part in
      if policy.module_identifier name && not (List.mem name policy.reserved) then name else name ^ "_" in
    let theory_modules = List.fold_left (fun found (definition : Functional_program.definition) ->
        let name = declaring definition in
        if exported = [Theory_name.to_string name] then found else
        Term_map.add definition.code.source (List.map spell_module (Theory_name.components name)) found)
        Term_map.empty source.Functional_program.order in
    let default_modules constant = Term_map.find_opt constant theory_modules in
    (* A helper placed in a theory module may be called from another one, so
       it is visible throughout the generated crate where the target has that
       visibility. *)
    let default_visibility constant =
      if List.exists (term_equal constant) source.roots then Layout.Public
      else if policy.crate_visibility && Option.is_some (default_modules constant) then Crate
      else Private in
    let configured = List.fold_left (fun configured (spec : Profile.datatype) ->
        Search_control.step control;
        let ty = try Parser.parse_type (Theory.syntax theory) ~scope:(Theory.scope theory) spec.source_name with Refusal.Refused {reason = message; _} ->
          fail ~primary:spec.source Problem.FunctionalType message in
        if Types.mem ty configured then fail ~primary:spec.source Problem.FunctionalLayout "datatype placement repeats the same source type instance";
        if not (List.exists (fun (datatype : Functional_ir.datatype) -> type_equal ty datatype.ty) source.datatypes) then
          fail ~primary:spec.source Problem.FunctionalLayout ("datatype placement does not name a used type instance: " ^ spec.source_name);
        Types.add ty spec configured) Types.empty target.datatypes in
    let parameters = ref [] and placements = ref [] in
    let rules = List.concat_map (fun (spec : Profile.symbol) ->
        Search_control.step control;
        let selector = match Constant_selector.resolve ~control ~source_code:Problem.Layout
            ~instance_code:Problem.LayoutInstance ~source:spec.selector_source theory spec.constant with
          | Ok selector -> selector | Error problems -> raise (Refused problems) in
        let selected = List.filter (fun constant ->
            Search_control.step control; Constant_selector.matches selector constant) constants in
        if selected = [] then fail ~primary:spec.selector_source Problem.Layout
            ("layout selector does not name a recovered functional definition instance: " ^ spec.constant);
        placements := selected :: !placements;
        List.map (fun constant ->
            Search_control.step control;
            Option.iter (fun names -> parameters := {Functional_native.constant; names; source = Some spec.source} :: !parameters) spec.parameters;
            {Layout.constant; name = spec.name; file = spec.file;
             modules = (match spec.modules with Some _ -> spec.modules | None -> default_modules constant);
             visibility = Some (Option.value ~default:(default_visibility constant) spec.visibility); source = Some spec.source}) selected) target.symbols in
    let rules = rules @ List.filter_map (fun constant ->
        if List.exists (fun (rule : Layout.rule) -> term_equal rule.constant constant) rules then None else
        Some {Layout.constant; name = None; file = None; modules = default_modules constant; source = None;
          visibility = Some (default_visibility constant)}) constants in
    let nullary = List.fold_left (fun found (definition : Functional_program.definition) ->
        Search_control.step control;
        if definition.code.parameters = [] then Terms.add definition.code.source found else found)
        Terms.empty source.order in
    let explicit_names = List.fold_left (fun found (rule : Layout.rule) ->
        if Option.is_some rule.name then Terms.add rule.constant found else found) Terms.empty rules in
    (* A naming-only policy must not force semantic defaults when its two
       spellings already agree, notably for explicit structural OCaml layouts. *)
    let native_constant constant =
      if not (Terms.mem constant nullary) || Terms.mem constant explicit_names
          || policy.constant_name constant = policy.default_name constant then false else
      let ty = type_of constant in
      not (Types.mem ty configured)
      && Option.fold ~none:false ~some:Native_datatype_package.is_boolean (presentation ty) in
    (* A helper specialised at closed dictionaries is named after its helper
       and the types its dictionaries are instances at, such as [double_12]
       for [double] at [word 12]; a numeral type is its numeral. A helper
       specialised at a named function, as a locale's operation is by an
       interpretation, is named after that function, such as [apply_flip]. *)
    let options = Printer.options (Theory.syntax theory) in
    let rec type_text ty =
      let printed = Printer.string_of_type_in options (Theory.scope theory) ty in
      if printed <> "" && String.for_all (function '0' .. '9' -> true | _ -> false) printed then printed
      else match ty with
        | Type_variable name -> Layout.snake_case name
        | Type_application (symbol, arguments, _) ->
            String.concat "_" (Layout.snake_case (Ident.basename (Ident.of_string symbol.name))
                               :: List.map type_text arguments) in
    let instance constant = match snd (Syntax.strip_applications constant) with
      | [] -> None
      | dictionaries ->
          let types = List.concat_map (fun dictionary ->
              (* A dictionary is a constant of class type or a variable. *)
              match[@warning "-4"] dictionary, type_of dictionary with
              | Constant _, Type_application (symbol, _, _) when symbol_equal symbol Syntax.function_symbol ->
                  [Layout.snake_case (Layout.basename dictionary)]
              | _, Type_application (_, arguments, _) -> List.map type_text arguments
              | _, Type_variable _ -> []) dictionaries in
          (* Repeated dictionaries for one carrier convey no extra information
             in the name. Keep mixed tuples intact to distinguish their order. *)
          let types = match types with
            | first :: rest when List.for_all (String.equal first) rest -> [first]
            | _ -> types in
          Some (String.concat "_" types) in
    let policy = {policy with Layout.default_name = (fun constant ->
        let name = if native_constant constant then policy.constant_name constant else policy.default_name constant in
        match instance constant with
        | None | Some "" -> name
        | Some suffix -> name ^ "_" ^ (if native_constant constant then String.uppercase_ascii suffix else suffix))} in
    match Layout.allocate ~control ~policy ~default_file ~rules constants with Error problems -> Error problems | Ok values ->
    let location file modules name = String.concat "\000" (file :: modules @ [name]) in
    let used = ref (if separate_type_namespace then Names.empty else List.fold_left (fun used (binding : Layout.binding) ->
        let destination = binding.destination in
        Names.add (location destination.file destination.modules destination.name) used) Names.empty values) in
    (* Reserve explicit type names before allocating any defaults. *)
    Types.iter (fun _ (spec : Profile.datatype) -> Option.iter (fun name ->
        let key = location (Option.value ~default:default_file spec.file) (Option.value ~default:[] spec.modules) name in
        if Names.mem key !used then fail ~primary:spec.source Problem.FunctionalName ("explicit functional item name collides: " ^ name);
        used := Names.add key !used) spec.name) configured;
    let allocate ~file ~modules hint =
      let hint = if policy.identifier hint && not (List.mem hint policy.reserved) then hint else hint ^ "_type" in
      let rec fresh index = Search_control.step control;
        let name = Layout.numbered hint index in
        let key = location file modules name in
        if Names.mem key !used then fresh (index + 1) else (used := Names.add key !used; name) in fresh 0 in
    let specialized, generic = Types.fold (fun ty (spec : Profile.datatype) (specialized, generic) ->
        match ty with
        | Type_variable _ -> Internal_error.violated "a datatype specialisation is keyed by a type variable"
        | Type_application (symbol, _, _) ->
            if spec.generic then begin
              if not polymorphic_datatypes then fail ~primary:spec.source Problem.FunctionalRepresentation
                  "the selected backend profile does not support generic datatype representations";
              if Symbols.mem symbol specialized || Symbols.mem symbol generic then
                fail ~primary:spec.source Problem.FunctionalLayout
                  "one datatype declaration cannot have multiple generic layouts or mix generic and instance layouts";
              specialized, Symbols.add symbol spec generic
            end else begin
              if Symbols.mem symbol generic then fail ~primary:spec.source Problem.FunctionalLayout
                  "one datatype declaration cannot mix generic and instance layouts";
              Symbols.add symbol () specialized, generic
            end) configured (Symbols.empty, Symbols.empty) in
    (* A declaration internal to a package's construction, such as the
       resumption datatype of one corecursive definition, that the program
       uses at one instance only, an argument of which is a compound type
       over type variables, is declared at that instance: its parameters are
       then the instance's own type variables, and its fields are written as
       that instance has them, so that its uses name it by those variables
       alone. Any other declaration is an interface a client names, as the
       product of two lists is still a product, and keeps its declared
       parameters whatever the roots exported; so does an internal one used
       at closed arguments or at type variables. Each
       type variable must stay in the instance's fields, under functions,
       declarations of the program and codata alone: a type presented
       otherwise, such as a word read as its natural value, may drop it. *)
    let program_types = List.map (fun (datatype : Functional_ir.datatype) -> datatype.ty) source.datatypes
      @ List.map (fun (instance : Functional_ir.codata) -> instance.ty) source.codata in
    let rec kept = function
      | Type_variable _ -> true
      | Type_application (symbol, arguments, _) as ty ->
          type_variables ty = []
          || (symbol_compare symbol Syntax.function_symbol = 0 || List.exists (type_equal ty) program_types)
             && List.for_all kept arguments in
    let instances = List.fold_left (fun found (datatype : Functional_ir.datatype) ->
        match datatype.ty with
        | Type_application (symbol, _, _) ->
            Symbols.update symbol (fun tys -> Some (datatype.ty :: Option.value ~default:[] tys)) found
        | Type_variable _ -> found) Symbols.empty source.datatypes in
    (* Only one internal type of this form is a single. *)
    let single symbol = Generated_name.is_internal symbol.name && match[@warning "-4"] Symbols.find_opt symbol instances with
      | Some [Type_application (_, arguments, _) as ty] ->
          List.exists (function
              | Type_application _ as argument -> type_variables argument <> []
              | Type_variable _ -> false) arguments
          && List.for_all kept arguments && presented ty = None
      | _ -> false in
    let generic_names = ref Symbols.empty in
    let spec_of (datatype : Functional_ir.datatype) = match datatype.ty with
      | Type_application (symbol, _, _) -> (match Symbols.find_opt symbol generic with
          | Some spec -> Some spec | None -> Types.find_opt datatype.ty configured)
      | Type_variable _ -> None in
    let override spec field fallback = Option.fold ~none:fallback ~some:(fun spec -> Option.value ~default:fallback (field spec)) spec in
    let constructor_names spec (datatype : Functional_ir.datatype) =
      let renamings = Option.fold ~none:[] ~some:(fun (spec : Profile.datatype) -> spec.constructors) spec in
      List.map (fun (constructor : Functional_ir.constructor) ->
          let canonical = fst (Syntax.destruct_constant constructor.constant) in
          let matching = List.filter (fun (source, _) -> source = canonical || source = Layout.basename constructor.constant) renamings in
          match matching with [] -> constructor_name constructor.constant | [_, target] -> target
          | _ -> fail ?primary:(Option.map (fun (spec : Profile.datatype) -> spec.source) spec)
              Problem.FunctionalConstructor ("constructor has multiple renamings: " ^ canonical)) datatype.constructors in
    let datatypes = List.sort (fun (a : Functional_ir.datatype) b -> type_compare a.ty b.ty) source.datatypes in
    let source_name = function
      | Type_application (symbol, _, _) -> List.rev (Ident.components (Ident.of_string symbol.name))
      | Type_variable _ -> ["parameter"] in
    let plain_name ty = datatype_name [Internal_error.head (source_name ty)] in
    (* Where a target's constructors and record labels share one namespace,
       as OCaml's do, two declarations placed together with a constructor or
       label in common would capture one another's constructors or labels.
       Each such declaration without an explicit module placement is instead
       placed in the module named after its source namespace, as a
       definition of another theory is, so that its constructors and labels
       are written qualified there. Two others
       placed together with one type name, such as the operations records of
       two classes of one theory, are named after their namespaces too. *)
    let clashing, renamed =
      let placed = List.filter_map (fun (datatype : Functional_ir.datatype) ->
          Search_control.step control;
          (* Only an unpresented type application is renamed here. *)
          match[@warning "-4"] datatype.ty, presented datatype.ty with
          | Type_application (symbol, _, _), None ->
              let spec = spec_of datatype in
              (* A record's field labels share a module's namespace as
                 constructors do, so two records with a common label clash;
                 a record laid out explicitly keeps its place, its labels
                 disambiguated by annotations. *)
              let labels = match spec with
                | Some {form = Variant; _} -> constructor_names spec datatype
                | Some {form = Record _ | Tuple; _} -> []
                | None -> (match structural_default datatype
                    (override spec (fun (spec : Profile.datatype) -> spec.visibility) Layout.Public) with
                   | None -> constructor_names spec datatype
                   | Some (Functional_native.Record fields) ->
                       List.map (fun (field : Functional_native.datatype_field) -> field.name) fields
                   | Some _ -> []) in
              let constructors = if scoped_constructors then [] else labels in
              let name = match Option.bind spec (fun (spec : Profile.datatype) -> spec.name) with
                | Some _ -> None | None -> Some (plain_name datatype.ty) in
              Some (symbol, spec, override spec (fun (spec : Profile.datatype) -> spec.file) default_file,
                    override spec (fun (spec : Profile.datatype) -> spec.modules) [], name, constructors)
          | _ -> None) datatypes in
      let together symbol file modules (other, _, other_file, other_modules, _, _) =
        symbol_compare symbol other <> 0 && String.equal file other_file && other_modules = modules in
      List.fold_left (fun (moved, renamed) (symbol, (spec : Profile.datatype option), file, modules, name, names) ->
          Search_control.step control;
          let movable = Option.is_none (Option.bind spec (fun (spec : Profile.datatype) -> spec.modules)) in
          let clashes test = List.exists (fun other -> together symbol file modules other && test other) placed in
          if movable && clashes (fun (_, _, _, _, _, other_names) -> List.exists (fun name -> List.mem name other_names) names)
          then Symbols.add symbol () moved, renamed
          else if Option.is_some name && clashes (fun (_, _, _, _, other_name, _) -> name = other_name)
          then moved, Symbols.add symbol () renamed
          else moved, renamed) (Symbols.empty, Symbols.empty) placed in
    (* Only a renamed type has a qualified hint. *)
    let[@warning "-4"] hint ty = match ty, source_name ty with
      | Type_application (symbol, _, _), name :: namespace :: _ when Symbols.mem symbol renamed ->
          datatype_name [namespace; name]
      | _ -> plain_name ty in
    (* A declaration left beside the modules that refers to one placed in a
       module would need that module, which needs it in turn whenever the
       module's definitions use it: no OCaml layout orders the two. Such a
       declaration, a codata type's included, is placed in its own source
       namespace module too, until none is left referring into a module. *)
    let clashing =
      if Symbols.is_empty clashing then clashing else
      let rec mentions found = function
        | Type_variable _ -> false
        | Type_application (symbol, arguments, _) -> Symbols.mem symbol found || List.exists (mentions found) arguments in
      let declared = List.map (fun (datatype : Functional_ir.datatype) ->
          datatype.ty, Option.bind (spec_of datatype) (fun (spec : Profile.datatype) -> spec.modules),
          List.concat_map (fun (constructor : Functional_ir.constructor) -> constructor.fields) datatype.constructors) datatypes
        @ List.map (fun (instance : Functional_ir.codata) -> instance.declaration.ty, None,
          List.concat_map (fun (observation : Source_codata.observation) -> observation.indices @ [observation.result])
            instance.declaration.observations) source.codata in
      let rec close found =
        let next = List.fold_left (fun found (ty, modules, fields) ->
            Search_control.step control;
            (* Only a type application outside any module is collected. *)
            match[@warning "-4"] ty with
            | Type_application (symbol, _, _) when not (Symbols.mem symbol found) && Option.is_none modules
                && List.exists (mentions found) fields -> Symbols.add symbol () found
            | _ -> found) found declared in
        if Symbols.cardinal next = Symbols.cardinal found then found else close next in
      close clashing in
    (* Only a clashing type has namespace modules. *)
    let[@warning "-4"] namespace_modules = function
      | Type_application (symbol, _, _) when Symbols.mem symbol clashing ->
          (match List.rev (Ident.components (Ident.of_string symbol.name)) with
           | _ :: (_ :: _ as namespace) -> List.map spell_module (List.rev namespace)
           | _ -> [])
      | _ -> [] in
    let datatypes = datatypes
      |> List.map (fun (datatype : Functional_ir.datatype) ->
          Search_control.step control;
          let spec = spec_of datatype in
          let override field fallback = override spec field fallback in
          (* Only a polymorphic datatype has a scheme. *)
          let[@warning "-4"] scheme = match datatype.ty with
            | Type_application (symbol, _, _) when polymorphic_datatypes && not (Symbols.mem symbol specialized)
                && (Symbols.mem symbol generic || not (single symbol)) -> Some datatype.declaration.ty
            | _ -> None in
          let file = override (fun (spec : Profile.datatype) -> spec.file) default_file
          and modules = override (fun (spec : Profile.datatype) -> spec.modules) (namespace_modules datatype.ty) in
          (* A given name wins; otherwise one is allocated. *)
          let[@warning "-4"] name = match Option.bind spec (fun (spec : Profile.datatype) -> spec.name), scheme with
            | Some name, _ -> name
            | None, Some (Type_application (symbol, _, _)) ->
                (match Symbols.find_opt symbol !generic_names with Some name -> name
                 | None -> let name = allocate ~file ~modules (hint datatype.ty) in
                     generic_names := Symbols.add symbol name !generic_names; name)
            | None, _ -> allocate ~file ~modules (hint datatype.ty) in
          let destination = {Layout.name; file; modules;
            visibility = override (fun (spec : Profile.datatype) -> spec.visibility) Layout.Public} in
          let renamings = Option.fold ~none:[] ~some:(fun (spec : Profile.datatype) -> spec.constructors) spec in
          let constructors = List.map2 (fun (constructor : Functional_ir.constructor) name -> constructor.constant, name)
              datatype.constructors (constructor_names spec datatype) in
          List.iter (fun (written, _) ->
              if not (List.exists (fun (constructor : Functional_ir.constructor) ->
                  written = fst (Syntax.destruct_constant constructor.constant) || written = Layout.basename constructor.constant) datatype.constructors) then
                fail ?primary:(Option.map (fun (spec : Profile.datatype) -> spec.source) spec) Problem.FunctionalConstructor
                  ("renaming does not name an actual constructor of the selected type instance: " ^ written)) renamings;
          (* Documentation belongs to the declaration, and is found where the
             declaration is admitted: an instance at types no one theory
             declares together, as LRAT steps holding congruence proofs, has
             the same documentation as every other instance of its
             declaration. *)
          let documentation = match datatype.declaration.ty with Type_application (symbol, _, _) ->
              find_documentation (fun signature -> Signature.admits_type signature datatype.declaration.ty)
                {Documentation.kind = Type; name = Ident.of_string symbol.name}
            | Type_variable _ -> None in
          let constructor_documentation = List.filter_map (fun ((constructor : Functional_ir.constructor), (declared : Functional_ir.constructor)) ->
              let canonical = fst (Syntax.destruct_constant declared.constant) in
              Option.map (fun doc -> constructor.constant, doc)
                (find_documentation (fun signature -> Signature.admits_term signature declared.constant)
                  {Documentation.kind = Constant; name = Ident.of_string canonical}))
              (List.combine datatype.constructors datatype.declaration.constructors) in
          let representation = match spec with
            | None -> (match presented datatype.ty with
                | Some _ as presented -> presented
                | None -> structural_default datatype destination.visibility)
            | Some spec -> Some (match spec.form with
              | Variant -> Functional_native.Variant
              | Tuple -> Tuple
              | Record fields -> Record (List.mapi (fun index (field : Profile.datatype_field) ->
                  let projection = Option.map (fun written ->
                      let field_type = match datatype.constructors with
                        | [constructor] -> (match List.nth_opt constructor.fields index with Some ty -> ty
                            | None -> fail ~primary:spec.source Problem.FunctionalProjection "record projection names an absent constructor slot")
                        | _ -> fail ~primary:spec.source Problem.FunctionalProjection "record projections need exactly one actual constructor" in
                      let selector = match Constant_selector.resolve ~control ~source_code:Problem.FunctionalProjection
                          ~instance_code:Problem.FunctionalProjection ~source:spec.source theory written with
                        | Ok selector -> selector | Error problems -> raise (Refused problems) in
                      let constant = Constant_selector.constant selector in
                      let expected = Syntax.make_function_type (datatype.ty, field_type) in
                      let constant = try instantiate (Syntax.type_match (type_of constant) expected []) constant with Refusal.Refused {reason = message; _} ->
                        fail ~primary:spec.source Problem.FunctionalProjection message in
                      if not (type_equal (type_of constant) expected && Constant_selector.matches selector constant) then
                        fail ~primary:spec.source Problem.FunctionalProjection "field projection has a different actual receiver or result type";
                      match Source_normalisation.default_projection (Lazy.force projections) constant with
                      | Ok (Some receipt) -> receipt
                      | Ok None -> fail ~primary:spec.source Problem.FunctionalProjection "field selector lacks complete checked constructor-projection equations"
                      | Error problems -> raise (Refused (List.map (fun (problem : Problem.t) ->
                          {problem with primary = (match problem.primary with None -> Some spec.source | some -> some)}) problems))) field.projection in
                  {Functional_native.name = field.name; visibility = field.visibility; projection}) fields)) in
          {Functional_native.source = datatype.ty; scheme; destination; representation;
           layout_source = Option.map (fun (spec : Profile.datatype) -> spec.source) spec;
           constructors; constructor_documentation; documentation}) in
    (* Each codata declaration without an external observation contract is
       one generic lazy type, with a layer type holding its observations. *)
    let external_codata ty = Option.is_some (Option.bind (Mapping.representation_entry source.mappings ty) Codata_external.project) in
    let codata = List.fold_left (fun found (instance : Functional_ir.codata) ->
        let declaration = instance.declaration in
        if external_codata instance.ty || List.exists (fun (ty, _) -> type_equal ty declaration.ty) found then found
        else (declaration.ty, declaration.observations) :: found) [] source.codata |> List.rev
      |> List.map (fun (ty, (observations : Source_codata.observation list)) ->
          Search_control.step control;
          let modules = namespace_modules ty in
          let name = allocate ~file:default_file ~modules (plain_name ty) in
          let layer = allocate ~file:default_file ~modules
              (name ^ if String.capitalize_ascii name = name then "Layer" else "_layer") in
          let cell = if named_codata_cells then Some (allocate ~file:default_file ~modules
              (name ^ if String.capitalize_ascii name = name then "Cell" else "_cell")) else None in
          let fields = List.map (fun (observation : Source_codata.observation) ->
              if policy.identifier observation.name && not (List.mem observation.name policy.reserved) then observation.name
              else observation.name ^ "_field") observations in
          let destination name = {Layout.name; file = default_file; modules; visibility = Layout.Public} in
          let documentation = match ty with
            | Type_application (symbol, _, _) -> find_documentation (fun signature -> Signature.admits_type signature ty)
                {Documentation.kind = Type; name = Ident.of_string symbol.name}
            | Type_variable _ -> None in
          {Functional_native.source = ty; destination = destination name; layer = destination layer; fields;
           cell = Option.map destination cell; documentation}) in
    (* An instance placed apart from its generic definition keeps its own
       item, which alone carries the requested name and parameters. *)
    let source = Functional_program.with_placements (List.rev !placements) source in
    Ok {Functional_native.source; values; datatypes; codata; parameters = List.rev !parameters; mappings = source.mappings}
  with Refused problems -> Error problems
