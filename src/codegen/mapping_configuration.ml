[@@@warning "+4"]

open Graded
open Kernel
let resolve ?control ?(base = Mapping.empty) ?(world = World.intuitionistic) ?backend ?capacity theory (target : Profile.target) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let signature = Theory.signature theory in
  let errors = ref [] in
  let resolve ~source ~exists written =
    try match Namespace.resolve (Theory.scope theory) ~exists (Ident.of_string written) with
      | Some name -> Some (Ident.to_string name)
      | None -> errors := Problem.make ~primary:source Problem.MappingSource
          ("unknown or inaccessible mapping source " ^ written ^ Theory.hidden_note theory (Ident.of_string written)) :: !errors; None
    with Refusal.Refused {reason = message; _} -> errors := Problem.make ~primary:source Problem.MappingSource message :: !errors; None in
  let outcome = function Ok item -> Some item | Error problems -> errors := problems @ !errors; None in
  let families = ref [] and natural_selected = ref false in
  let packages = List.filter_map (fun (selection : Profile.mapping_selection) ->
      Search_control.step control;
      let catalog = (Theory.environment theory).target_mappings in
      Option.bind (resolve ~source:selection.source ~exists:(fun name ->
          Option.is_some (Target_mapping_registry.find catalog (Ident.of_string name))) selection.package) (fun name ->
          let package = Internal_error.expected "Target_mapping_registry.find" (Target_mapping_registry.find catalog (Ident.of_string name)) in
          let declaration = (Target_mapping_package.description package).origin in
          let refuse code message =
            errors := Problem.make ~primary:selection.source
                ~related:(Option.to_list (Option.map (fun source -> source, "source mapping package declared here") declaration))
                code message :: !errors; None in
          match backend with
          | None -> refuse Problem.MappingBackend "source mapping packages require an actual compatibility-profile backend"
          | Some backend ->
              try
                Target_mapping_package.admit ~control ~bound:(world) signature package;
                match Native_datatype_package.project package with
                | Some entry ->
                    (match Native_datatype_package.target entry ~backend with
                     | Some target -> Some (Mapping_presentation.pack ~selection:selection.source entry target)
                     | None -> refuse Problem.MappingBackend ("presentation has no target for backend " ^ backend))
                | None ->
                match Native_natural_package.project package with
                | Some entry ->
                    (match Native_natural_package.target entry ~backend with
                     | Some native_target ->
                        natural_selected := true;
                        Some (Mapping_natural.pack ~selection:selection.source ?model:target.natural entry native_target)
                     | None -> refuse Problem.MappingBackend ("natural presentation has no target for backend " ^ backend))
                | None ->
                match Native_array_package.project package with
                | Some entry ->
                    (match Native_array_package.target entry ~backend with
                     | Some target -> Some (Mapping_array.pack ~selection:selection.source entry target)
                     | None -> refuse Problem.MappingBackend ("array presentation has no target for backend " ^ backend))
                | None ->
                match Native_unsigned_package.project package, Native_unsigned_package.project_family package with
                | Some entry, _ ->
                    (match Native_mapping_registry.select ~control ?capacity ~bound:(world) signature ~backend [entry] with
                     | [entry, request] -> Some (Mapping_unsigned.pack ~selection:selection.source entry request)
                     | _ -> refuse Problem.MappingBackend "source package does not select one target storage request")
                | None, Some family ->
                    if List.exists (fun (request : Native_mapping_registry.request) -> request.backend = backend)
                        (Native_mapping_registry.family_requests family) then begin
                      families := Mapping_unsigned.pack_family ~selection:selection.source ?capacity ~backend family :: !families;
                      None
                    end else refuse Problem.MappingBackend
                        ("view family has no storage request for backend " ^ backend)
                | None, None -> refuse Problem.MappingProvider "this source package has no registered target-mapping adapter"
              with Refusal.Refused {reason = message; _} -> refuse Problem.MappingEvidence message)) target.mappings in
  let operation_constant (operation : Profile.operation) =
    Option.map Constant_selector.constant (outcome (Constant_selector.resolve ~control
        ~source_code:Problem.MappingSource ~instance_code:Problem.MappingInstance
        ~source:operation.selector_source theory operation.source_name)) in
  let operations = List.filter_map (fun (operation : Profile.operation) ->
      Option.bind (operation_constant operation) (fun constant ->
          let oracle = operation.role = Mapping.Oracle in
          if oracle && not (Mapping.oracle_declared theory constant) then begin
            errors := Problem.make ~primary:operation.selector_source Problem.MappingOracle
                ("an oracle mapping replaces only a constant declared with [oracle], and "
                 ^ operation.source_name ^ " is not one") :: !errors; None
          end else
          outcome (Mapping.external_operation ~role:operation.role signature ~source:constant ~target:operation.path ~kind:operation.kind
              ~contract:{label = target.name ^ (if oracle then "/oracle/" else "/operation/") ^ operation.source_name;
                         statement = operation.contract; source = Some operation.source}))) target.operations in
  let representations = List.filter_map (fun (representation : Profile.representation) ->
      Search_control.step control;
      Option.bind (resolve ~source:representation.source ~exists:(fun name -> Option.is_some (type_arity_opt signature name))
          representation.source_name) (fun name ->
          if type_arity signature name <> 0 then begin
            errors := Problem.make ~primary:representation.source Problem.MappingInstance
              "profile type names require a nullary source type; use the typed API for instantiated representations" :: !errors; None
          end else
            let source_type = make_type signature (name, []) in
            (* An opaque quotient's generated code holds its target type, so
               it is written without codecs; codecs on it are for a real
               conversion, never the identity. Any other carrier converts. *)
            let quotient = Option.is_some (Source_quotient.find theory source_type) in
            let identity path = List.mem path [["core"; "convert"; "identity"]; ["Fun"; "id"]; ["Stdlib"; "Fun"; "id"]] in
            let refuse message =
              errors := Problem.make ~primary:representation.source Problem.MappingCodecs message :: !errors; None in
            match representation.codecs with
            | None when not quotient -> refuse "only a quotient carrier is its own representation; give to_native and from_native"
            | Some codecs when quotient && identity codecs.to_native && identity codecs.from_native ->
                refuse "a quotient carrier with identity codecs is its own representation: omit to_native and from_native"
            | codecs -> outcome (Mapping.external_representation signature ~source_type
                ~target:representation.path ?codecs ?numerals:representation.numerals ~contract:{label = target.name ^ "/type/" ^ representation.source_name;
                  statement = representation.contract; source = Some representation.source}))) target.representations in
  (match target.natural with
   | Some model when not !natural_selected ->
       errors := Problem.make ?primary:model.contract.source Problem.MappingNaturalModel
           "a natural target model requires a selected checked natural presentation" :: !errors
   | _ -> ());
  Option.iter (fun model -> ignore (outcome (Natural_model.validate model))) target.natural;
  if List.is_empty !errors then match Mapping.make ~operations ~representations with
    | Error problems -> Error problems
    | Ok resolved -> Result.bind (Mapping.make_entries ~control packages) (fun packages ->
        Result.bind (Mapping.make_families (List.rev !families)) (fun families ->
            Mapping.merge ~control [base;packages;families;resolved]))
  else Error (List.rev !errors)

let pending ?control (target : Profile.target) =
  let control = Search_control.resolve control in
  Search_control.step control;
  let pending, source = match target.mappings, target.operations, target.representations, target.quotients, target.natural with
    | selection :: _, _, _, _, _ -> true, Some selection.Profile.source
    | [], operation :: _, _, _, _ -> true, Some operation.Profile.selector_source
    | [], [], representation :: _, _, _ -> true, Some representation.Profile.source
    | [], [], [], quotient :: _, _ -> true, Some quotient.Profile.source
    | [], [], [], [], Some model -> true, model.Natural_model.contract.source
    | [], [], [], [], None -> false, None in
  if pending then [Problem.make ?primary:source Problem.MappingConfiguration
      "assemble the target mapping configuration before source planning or native layout"] else []

let assemble ?control ?base ?world ?backend ?capacity theory (target : Profile.target) =
  Result.map (fun mappings -> mappings, {target with operations = []; representations = []; mappings = []; natural = None})
    (resolve ?control ?base ?world ?backend ?capacity theory target)
