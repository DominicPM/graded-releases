[@@@warning "+4"]

let declare ?control theory (spec : Reflection_spec.t) =
  let request = Search_control.resolve control in
  Callback_guard.protect (fun () -> Search_control.poll request) @@ fun poll ->
  Callback_guard.protect (fun (event : Search_control.event) -> Search_control.report request ~engine:event.engine event.message) @@ fun report ->
  let control = Search_control.worker request ~cancelled:(fun () -> poll (); false)
      ~trace:(if Search_control.has_trace request then Some report else None) in
  let reject range code message =
    raise (Diagnostic.Rejected (Diagnostic.error ~code ~phase:Diagnostic.Declaration range message)) in
  if Option.is_some (Theory.target theory) then
    reject spec.origin Diagnostic.Reflection_context "register a reflection interface in a theory context, outside a locale";
  let located range =
    Search_control.step control;
    if range.Source.source != spec.origin.source || range.start < spec.origin.start
       || range.stop > spec.origin.stop || range.start > range.stop then
      reject spec.origin Diagnostic.Reflection_source "a reflection field must come from this declaration's source range" in
  let term (value, range) = located range; value in
  let evidence role (name, range) =
    located range;
    let facts = try (Theory.fact theory name).theorems with Failure message | Kernel.Refused message | Refusal.Refused message ->
      reject range Diagnostic.Reflection_fact message in
    match facts with
    | [theorem] -> theorem
    | _ -> reject range Diagnostic.Reflection_fact_arity ("reflection evidence " ^ role ^ " must name exactly one theorem") in
  let checker = term spec.checker
  and interpretation = term spec.interpretation
  and soundness = evidence "soundness" spec.soundness in
  let terms = List.map (fun (binding : Reflection_spec.binding) ->
      binding.role, term (binding.value, binding.range)) spec.terms
  and facts = List.map (fun (binding : Reflection_spec.evidence) ->
      binding.role, evidence binding.role (binding.name, binding.range)) spec.facts in
  let count = ref 0 and equations = ref [] in
  List.iter (fun (name, range) ->
      located range;
      let collection = try (Theory.fact theory name).theorems with Failure message | Kernel.Refused message | Refusal.Refused message ->
        reject range Diagnostic.Reflection_fact message in
      if collection = [] then reject range Diagnostic.Reflection_equations "an equation reference must name a nonempty fact collection";
      List.iter (fun theorem -> Search_control.step control; incr count;
          if !count > 128 then reject range Diagnostic.Reflection_equations "a reflection interface carries at most 128 computation equations";
          equations := theorem :: !equations) collection) spec.equations;
  let equations = List.rev !equations in
  try
    let soundness = Search_control.observe control (fun () ->
        Reflective.instantiate_soundness ~checker ~interpretation soundness) in
    (* The checker exports the own equations of every constant it reaches,
       read as the registration theory reads them, so that a caller computes
       it by importing the registration alone. *)
    let definitions = Search_control.observe control (fun () ->
        Reflective.checker_definitions ~definitions:(Theory.constant_equations theory) checker) in
    (* A search may consult an oracle for a hint, but what is checked and
       what is concluded must not mention one, even through a definition:
       an export may replace an oracle by code that disagrees with it. *)
    let code = (Theory.environment theory).Environment.code in
    let oracle symbol = match Code_registry.find code symbol with Some entry -> entry.oracle | None -> false in
    List.iter (fun (role, value) ->
        let reached = Search_control.observe control (fun () ->
            Reflective.checker_definitions ~definitions:(Theory.constant_equations theory) value) in
        match Reflective.find_constant oracle (value :: List.concat_map (fun (_, theorems) ->
            List.concat_map (fun theorem -> Kernel.conclusion theorem :: Kernel.hypotheses theorem) theorems) reached) with
        | Some symbol ->
            reject spec.origin Diagnostic.Reflection_oracle
              (Printf.sprintf "the %s reaches the oracle %s, which an export may replace by code that disagrees with it; consult an oracle only in a search"
                 role symbol.Kernel.name)
        | None -> ())
      ["checker", checker; "interpretation", interpretation; "soundness theorem", Kernel.conclusion soundness];
    Reflection_registry.entry ~control ~equations ~definitions (Theory.signature theory) ~name:spec.name ~handler:spec.handler
      ~carrier:spec.carrier ~checker ~interpretation ~soundness ~terms ~facts ~origin:spec.origin ()
  with Failure message | Kernel.Refused message | Refusal.Refused message -> reject spec.origin Diagnostic.Reflection_interface message
