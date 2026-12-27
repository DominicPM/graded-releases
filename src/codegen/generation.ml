[@@@warning "+4"]

open Graded
open Kernel
module J = Graded_wire.Json
module Terms = Map.Make (struct type t = term let compare = term_compare end)
type state = Source_certified | Serialized | Failed | Blocked
type event = {constant : term; parent : term option; state : state; problems : Problem.t list}
type root = {constant : term; state : state; problems : Problem.t list}
type t = {plan : Plan.t; bindings : Layout.binding list; roots : root list;
          candidate : Native.candidate option; mappings : Mapping.t; functional : Functional_program.t option;
          native_states : Functional_native.event list; problems : Problem.t list}
let state_name = function Source_certified -> "source-certified"
  | Serialized -> "serialized" | Failed -> "failed" | Blocked -> "blocked"
let event_json (event : event) = J.Object ["kind", J.String "generation";
  "symbol", Plan.reference event.constant; "state", J.String (state_name event.state);
  "parent", Option.fold ~none:J.Null ~some:Plan.reference event.parent;
  "problems", J.Array (List.map Problem.json event.problems)]
let successful result = List.is_empty result.problems && Option.is_some result.candidate
  && List.for_all (fun root -> root.state = Serialized) result.roots
let generate ~control ~world ~memo ~jobs ~configuration ~on_event ~on_functional_event ~on_native_event ~on_diagnostics ~on_phase
    ~registry ~(target : Profile.target) theory plan =
  let native_states = ref Terms.empty and mappings = plan.Plan.mappings in
  let selection = Plan.functional_selection plan in
  on_phase (Printf.sprintf "recovering the functional program of %d planned symbols from their certified source equations"
              (List.length plan.Plan.symbols));
  let source = Functional_program.build ~control ~world ?memo ?jobs ~on_event:on_functional_event theory selection in
  let constants = List.map (fun (item : Functional_program.item) -> item.symbol.constant) source.items @ source.constructors @
    List.concat_map (fun (datatype : Functional_ir.datatype) ->
        List.map (fun (constructor : Functional_ir.constructor) -> constructor.constant) datatype.constructors) source.datatypes
    |> List.sort_uniq term_compare in
  let emit_native (event : Functional_native.event) =
    native_states := Terms.add event.constant event !native_states;
    on_native_event event in
  let items = List.fold_left (fun items (item : Functional_program.item) ->
      if Terms.mem item.symbol.constant items then items else Terms.add item.symbol.constant item items)
      Terms.empty source.items in
  let roots = List.map (fun constant ->
      let item = Terms.find_opt constant items in
      let state, problems = match item with
        (* Any other state is still blocked. *)
        | Some item -> (match[@warning "-4"] item.state with Functional_program.Source_certified -> Source_certified, []
            | Failed -> Failed, item.problems | _ -> Blocked, item.problems)
        | None -> Failed, [Problem.make Problem.FunctionalRoot "selected root is absent from recovered functional program"] in
      {constant; state; problems}) plan.Plan.roots in
  let emit (root : root) = on_event {constant = root.constant; parent = None; state = root.state; problems = root.problems} in
  List.iter emit roots;
  let finish bindings candidate problems =
    if problems <> [] then on_diagnostics problems;
    if Option.is_none candidate then List.iter (fun constant ->
        let failed = match Terms.find_opt constant !native_states with
          | Some event -> event.state = Functional_native.Failed | None -> false in
        if not failed then
          emit_native {Functional_native.constant; state = Blocked;
            problems = [Problem.make Problem.NativeBlocked
                "native generation is blocked; see the complete generation failure diagnostics"];
            cause = Some Generation_failure}) constants;
    let roots = List.map (fun root -> if root.state <> Source_certified then root else
        let state = if Option.is_some candidate && problems = [] then Serialized else Blocked in
        let root = {root with state; problems} in emit root; root) roots in
    {plan; roots; bindings; candidate; mappings; functional = Some source;
     native_states = List.map snd (Terms.bindings !native_states); problems} in
  let failed problems = finish [] None problems in
  let pending_mappings = Mapping_configuration.pending ~control target in
  if target.profile <> plan.profile.id then failed [Problem.make Problem.Profile "generation target differs from the dependency plan profile"]
  else if pending_mappings <> [] then failed pending_mappings
  else if not (Functional_program.successful source) then failed source.problems
  else match on_phase "validating that every recovered definition executes under its recursion evidence";
    Functional_program.validate_execution ~control source with
  | Error problems -> failed problems
  | Ok () -> match Backend.find registry plan.profile.backend with
  | None -> failed [Problem.make Problem.Backend "functional backend is not registered"]
  | Some (module B) -> match B.settings ~profile:plan.profile target.options with
  | Error problems -> failed problems
  | Ok settings -> match B.generator with
  | None -> failed [Problem.make Problem.Backend "this backend has no typed native generator"]
  | Some (module N) ->
      on_phase "configuring the native program: placements, names and datatype layouts";
      match Functional_configuration.resolve ~control ~contexts:plan.contexts ~polymorphic_datatypes:(N.polymorphic_datatypes settings) ~policy:N.policy
          ~default_file:(Option.value target.file ~default:N.default_file)
          ~separate_type_namespace:(N.separate_type_namespace settings) ~scoped_constructors:(N.scoped_constructors settings)
          ~named_codata_cells:(N.named_codata_cells settings)
          ~datatype_name:N.datatype_name ~constructor_name:N.constructor_name theory target source with
      | Error problems -> failed problems
      | Ok input ->
          (* The configured program's placements decide which items run. *)
          let runtime_definitions = Functional_program.runtime_order ~control input.source in
          let runtime_constants = List.map (fun (definition : Functional_program.definition) -> definition.code.source) runtime_definitions @
            List.concat_map (fun (definition : Functional_program.definition) ->
                List.concat_map (fun (datatype : Functional_ir.datatype) ->
                    List.map (fun (constructor : Functional_ir.constructor) -> constructor.constant) datatype.constructors)
                  definition.code.datatypes) runtime_definitions @ input.source.roots
            |> List.sort_uniq term_compare in
          (* Only a constant is linked, to the first value or datatype of
             its name; each is indexed once, not searched per reference. *)
          let first_by_name name destination entries =
            let index = Hashtbl.create 64 in
            List.iter (fun entry -> Option.iter (fun key -> if not (Hashtbl.mem index key) then
                Hashtbl.add index key (destination entry)) (name entry)) entries;
            index in
          let values = first_by_name (fun (binding : Layout.binding) -> Some (Symbol_reference.name binding.constant))
              (fun (binding : Layout.binding) -> binding.destination) input.values in
          let types = first_by_name (fun (binding : Functional_native.datatype_binding) -> match binding.source with
              | Type_application (symbol, _, _) -> Some symbol.name
              | Type_variable _ -> None) (fun (binding : Functional_native.datatype_binding) -> binding.destination) input.datatypes in
          let[@warning "-4"] linker (entity : Documentation.entity) =
            let lookup index = Option.map N.documentation_destination (Hashtbl.find_opt index (Ident.to_string entity.name)) in
            match entity.kind with
            | Constant -> lookup values
            | Type -> lookup types
            | _ -> None in
          let failed = ref Terms.empty in
          let emit (event : Functional_native.event) =
            if event.state = Failed then failed := Terms.add event.constant () !failed;
            emit_native event in
          let state state problems = List.iter (fun constant -> if not (Terms.mem constant !failed) then
              emit {Functional_native.constant; state; problems; cause = None}) runtime_constants in
          on_phase "checking that the backend supports every consumed type mapping";
          match Mapping_consumption.require_supported ~control
              ~support:(fun ~control entry -> N.mapping_support ~control settings entry) input.mappings with
          | Error problems -> finish input.values None problems
          | Ok () -> on_phase (Printf.sprintf "lowering %d runtime definitions to native code" (List.length runtime_definitions));
            match N.lower ~control ~on_event:emit settings input with
          | Error problems -> finish input.values None problems
          | Ok program -> on_phase "serializing the native program";
            match N.serialize ~control ~on_event:emit settings ~linker program with
          | Error problems -> finish input.values None problems
          | Ok candidate ->
              (* Every source file opens with its provenance and the warning
                 that it is generated and uncertified. *)
              match Option.map (fun _ -> Source_semantics.digest ?configuration theory plan) plan.inputs with
              | exception Refusal.Refused {reason = message; _} ->
                  finish input.values None [Problem.make Problem.ProvenanceContext
                      ("the definitions and laws the export implements cannot be digested: " ^ message)]
              | digest ->
              let header = N.comment (Native_assumptions.header ~world ~digest) in
              let artifacts = List.map (fun (artifact : Native.artifact) -> match artifact.role with
                  | Source | Interface -> {artifact with contents = header ^ "\n" ^ artifact.contents}
                  | Documentation -> artifact) candidate.artifacts in
              state Serialized []; finish input.values (Some {candidate with artifacts}) []
(* An exhausted budget ends generation with a diagnosis naming the plan's
   roots, each blocked by it; cancellation and every other control exception
   still propagate. *)
let build ?control ?(world = World.intuitionistic) ?memo ?jobs ?configuration ?(on_event = fun _ -> ())
    ?(on_functional_event = fun _ -> ()) ?(on_native_event = fun _ -> ()) ?(on_diagnostics = fun _ -> ())
    ?(on_phase = fun _ -> ()) ~registry ~target theory plan =
  let control = Search_control.resolve control in
  try generate ~control ~world ~memo ~jobs ~configuration ~on_event ~on_functional_event ~on_native_event ~on_diagnostics ~on_phase
        ~registry ~target theory plan
  with exn when Option.is_some (Control_exception.exhaustion exn) ->
    let problem = Problem.resource_limit ~roots:(List.map Symbol_reference.name plan.Plan.roots) exn in
    let roots = List.map (fun constant -> {constant; state = Blocked; problems = [problem]}) plan.Plan.roots in
    List.iter (fun (root : root) -> on_event {constant = root.constant; parent = None; state = root.state; problems = root.problems}) roots;
    on_diagnostics [problem];
    {plan; roots; bindings = []; candidate = None; mappings = plan.Plan.mappings; functional = None;
     native_states = []; problems = [problem]}
let diagnostics_json problems = J.Object ["kind", J.String "generation-diagnostics";
  "scope", J.String "generation"; "problems", J.Array (List.map Problem.json problems)]
(* The foundational axioms a theorem's certificate rests on, which its
   grade alone does not name. *)
let axioms theorem = J.Array (List.map (fun name -> J.String name) (Kernel.axiom_dependencies theorem))

let json result =
  let source_certified (root : root) =
    Option.fold ~none:false ~some:(fun source -> List.exists (fun (item : Functional_program.item) ->
      term_equal root.constant item.symbol.constant && item.state = Functional_program.Source_certified) source.Functional_program.items) result.functional in
  J.Object ["schema", J.integer 1; "successful", J.Bool (successful result); "certified", J.Bool false;
    "sourceCertified", J.Bool (not (List.is_empty result.roots) && List.for_all source_certified result.roots && List.is_empty (Plan.problems result.plan));
    "nativeModelChecked", J.Bool false; "serializedBytesChecked", J.Bool false;
    "plan", Plan.json result.plan;
    "mappings", Mapping.json result.mappings;
    "nativeStates", J.Array (List.map Functional_native.event_json result.native_states);
    "problems", J.Array (List.map Problem.json result.problems);
    "roots", J.Array (List.map (fun root -> J.Object ["symbol", Plan.reference root.constant;
      "state", J.String (state_name root.state); "sourceCertified", J.Bool (source_certified root);
      "problems", J.Array (List.map Problem.json root.problems)]) result.roots);
    "functional", Option.fold ~none:J.Null ~some:(fun source -> J.Object [
      "requestedWorld", J.String (World_name.name source.Functional_program.world);
      "items", J.Array (List.map (fun (item : Functional_program.item) -> J.Object ["symbol", Plan.reference item.symbol.constant;
        "state", J.String (Functional_program.state_name item.state);
        "sourceCertified", J.Bool (item.state = Functional_program.Source_certified);
        "correspondenceWorld", Option.fold ~none:J.Null ~some:(fun definition ->
          J.String (World_name.name (Kernel.grade definition.Functional_program.code.correspondence))) item.definition;
        "correspondenceAxioms", Option.fold ~none:J.Null ~some:(fun definition ->
          axioms definition.Functional_program.code.correspondence) item.definition;
        "caseRecoveries", J.Array (List.map Functional_lower.case_event_json item.case_events);
        "recursion", Option.fold ~none:J.Null ~some:(fun definition ->
          Option.fold ~none:J.Null ~some:(fun receipt -> J.Object [
            "state", J.String "source-call-model-certified";
            "induction", (if Option.is_some (Functional_recursion.functional_induction receipt)
              then J.String "checked-functional-candidate" else J.String "datatype-structural");
            "inductionFact", Option.fold ~none:J.Null ~some:(fun _ ->
              J.String (Symbol_reference.name (Functional_recursion.source receipt) ^ ".induct"))
              (Functional_recursion.functional_induction receipt);
            "world", J.String (World_name.name (Kernel.grade (Functional_recursion.correctness receipt)));
            "axioms", axioms (Functional_recursion.correctness receipt)])
            definition.Functional_program.recursion) item.definition;
        "problems", J.Array (List.map Problem.json item.problems)]) source.Functional_program.items);
      "requiresRecursion", J.Array (List.map Plan.reference source.requires_recursion);
      "recursionProblems", J.Array (List.map (fun (constant, problems) -> J.Object [
        "symbol", Plan.reference constant;
        "problems", J.Array (List.map Problem.json problems)]) source.recursion_problems)]) result.functional;
    "bindings", J.Array (List.map (fun (binding : Layout.binding) -> J.Object ["symbol", Plan.reference binding.constant;
      "file", J.String binding.destination.file; "modules", J.Array (List.map (fun name -> J.String name) binding.destination.modules);
      "name", J.String binding.destination.name; "visibility", J.String (Layout.visibility_name binding.destination.visibility)]) result.bindings);
    "candidate", Option.fold ~none:J.Null ~some:(fun candidate -> J.Object [
      "artifacts", J.Array (List.map (fun (artifact : Native.artifact) -> J.Object ["path", J.String artifact.path;
        "role", J.String (Native.role_name artifact.role); "bytes", J.integer (String.length artifact.contents)]) candidate.Native.artifacts);
      "notices", J.Array (List.map (fun text -> J.String text) candidate.notices);
      "clones", J.Array (List.map Native.clone_json candidate.clones);
      "externalAssumptions", J.Array (List.map (fun text -> J.String text) candidate.assumptions)]) result.candidate]
