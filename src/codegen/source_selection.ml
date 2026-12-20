[@@@warning "+4"]

open Graded
open Kernel
type t = {control : Search_control.t; world : World.t; implementations : Equation_bundle.selection;
          theory : Theory.t; contexts : Theory.t list; named : (string, Theory.t list) Hashtbl.t}
type receipt = {constant : term; equations : thm list;
                implementation : (string * Equation_bundle.origin) option;
                origin : Equation_bundle.origin; context : Theory.t option;
                dictionary_classes : Ident.t list; presentation : Ident.t option;
                instance : term option}
type declaring = Theory of Theory.t | Foundation | Unretained
(* Only a constant is registered here. *)
let[@warning "-4"] declares context constant = match constant with
  | Constant (symbol, _) ->
      (match make_constant (Theory.signature context) (symbol.name, []) with
       | Constant (declared, _) -> symbol_equal declared symbol
       | _ -> false
       | exception (Kernel.Refused _ | Refusal.Refused _) -> false)
  | _ -> false
let create ?control ?(world = World.intuitionistic) ?(implementations = Equation_bundle.empty) ~contexts theory =
  let contexts = theory :: contexts in
  let named = Hashtbl.create (List.length contexts) in
  List.iter (fun context ->
      let name = Theory_name.to_string (Theory.name context) in
      Hashtbl.replace named name (context :: Option.value ~default:[] (Hashtbl.find_opt named name))) contexts;
  {control = Search_control.resolve control; world; implementations; theory; contexts; named}
(* Only a constant is registered here. *)
let[@warning "-4"] declaring selection constant = match constant with
  | Constant (symbol, _) ->
      let rec parent name = match String.rindex_opt name '.' with
        | None -> None
        | Some last ->
            let name = String.sub name 0 last in
            Search_control.step selection.control;
            match List.find_opt (fun context -> declares context constant)
                (Option.value ~default:[] (Hashtbl.find_opt selection.named name)) with
            | Some context -> Some context
            | None -> parent name in
      (match parent symbol.name with
       | Some context -> Theory context
       | None ->
           if List.for_all (fun context -> Search_control.step selection.control; declares context constant)
               selection.contexts then Foundation else Unretained)
  | _ -> Unretained
exception Refused of Problem.t
let resolve selection constant =
  let signature = Theory.signature selection.theory and bound = selection.world in
  let refuse code message = raise (Refused (Problem.make code message)) in
  Search_control.observe selection.control @@ fun () -> try
    (* A selection must be a constant in the signature. *)
    let[@warning "-4"] symbol = match constant with
      | Constant (symbol, _) when Signature.admits_term signature constant -> symbol
      | _ -> refuse Problem.SelectionSource "original source selection requires an actual constant in this signature" in
    if not (World.leq (term_support constant) bound) then
      refuse Problem.SelectionGrade "source constant exceeds the selected world";
    let context = match declaring selection constant with
      | Theory context -> Some context
      | Foundation -> None
      | Unretained -> refuse Problem.SelectionContext "source selection has no retained declaring context" in
    let declaring_theory = Option.value ~default:selection.theory context in
    let declared = Code_registry.find (Theory.environment declaring_theory).code symbol in
    let dictionary_classes = Option.fold ~none:[]
        ~some:(fun entry -> entry.Code_registry.presentation.context) declared in
    let chosen = match Equation_bundle.resolve signature selection.implementations constant with
      | Error problems -> Error problems
      | Ok (Some chosen) -> Ok (chosen.equations, Some (chosen.bundle, chosen.origin), chosen.origin)
      | Ok None -> match declared with
          | None -> refuse Problem.SelectionMissing "source constant has no selected executable equations"
          | Some entry ->
              Code_registry.validate signature entry;
              let substitution = Syntax.type_match entry.presentation.signature (type_of constant) [] in
              let equations = [instantiate_type_variables substitution entry.equations] in
              (* A datatype's distinctness rules, derived where first cited,
                 are no constant's equations, so they are not derived here. *)
              let source = List.find_map (fun (fact : Theory.fact) ->
                  Search_control.step selection.control;
                  if List.exists (fun theorem -> Syntax.compare_thm theorem entry.equations = 0) fact.theorems
                  then List.nth_opt fact.origins 0 else None) (Theory.facts ~distinctness:false declaring_theory) in
              Ok (equations, None, {Equation_bundle.label = "default source equations for " ^ symbol.name; source}) in
    Result.bind chosen (fun (equations, implementation, origin) ->
        List.iter (fun theorem ->
            Search_control.step selection.control;
            if not (Signature.admits signature theorem && List.is_empty (hypotheses theorem) && List.is_empty (Kernel.context theorem)) then
              refuse Problem.SelectionEvidence "original selected equations are not closed in the current signature";
            if not (World.leq (grade theorem) bound) then
              refuse Problem.SelectionGrade "original selected equations exceed the selected world") equations;
        Ok {constant; equations; implementation; origin; context; dictionary_classes; presentation = None;
            instance = None})
  with Refused problem -> Error [problem]
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.Selection message]
let presentation selection constant =
  let signature = Theory.signature selection.theory and bound = selection.world in
  match declaring selection constant with
  | Unretained -> []
  | Foundation -> []
  | Theory context ->
      (* A distinctness rule equates two constructions and presents no
         constant, so a datatype's rules are not derived to list them. *)
      List.concat_map (fun (fact : Theory.fact) ->
          List.filter_map (fun theorem ->
              Search_control.step selection.control;
              if Signature.admits signature theorem && List.is_empty (hypotheses theorem)
                 && List.is_empty (Kernel.context theorem) && World.leq (grade theorem) bound
              then Some (fact, theorem) else None) fact.theorems) (Theory.facts ~distinctness:false context)
let presented selection constant (fact : Theory.fact) theorem =
  match resolve selection constant with
  | Ok _ -> Error [Problem.make Problem.SelectionPresentation
      "a constant with selected executable equations is presented by them"]
  | Error _ ->
      (* Only a theory declaring the fact is a presentation. *)
      match declaring selection constant with
      | Theory context when List.exists (fun ((candidate : Theory.fact), known) -> Ident.to_string candidate.name = Ident.to_string fact.name && Syntax.compare_thm known theorem = 0)
            (presentation selection constant) ->
          let source = List.find_map (fun (index, known) ->
              if Syntax.compare_thm known theorem = 0 then List.nth_opt fact.origins index else None)
              (List.mapi (fun index known -> index, known) fact.theorems) in
          let name = Option.fold ~none:"" ~some:fst (Syntax.as_constant constant) in
          let dictionary_classes = match Code_registry.find (Theory.environment context).code
              (Syntax.symbol_of_constant constant) with
            | Some entry -> entry.Code_registry.presentation.context | None -> [] in
          Ok {constant; equations = [theorem]; implementation = None;
              origin = {Equation_bundle.label = "presentation of " ^ name ^ " by " ^ Ident.to_string fact.name; source};
              context = Some context; dictionary_classes; presentation = Some fact.name; instance = None}
      | Theory _ | Foundation | Unretained -> Error [Problem.make Problem.SelectionPresentation "the presentation is not a checked fact of the declaring theory"]
let instance_code selection call =
  let helper, _ = Syntax.strip_applications call in
  match Syntax.as_constant helper with
  | None -> None
  | Some _ ->
      List.find_map (fun (instance : Code_registry.instance) ->
          Search_control.step selection.control;
          if term_equal instance.call call then Some instance.instance_equations else None)
        (Code_registry.instances (Theory.environment selection.theory).code (Syntax.symbol_of_constant helper))
let instance_coded selection call =
  let signature = Theory.signature selection.theory and bound = selection.world in
  let helper, _ = Syntax.strip_applications call in
  let refuse code message = Error [Problem.make code message] in
  match instance_code selection call with
  | None -> refuse Problem.SelectionMissing "no instance code equations present the constant at these dictionaries"
  | Some theorem ->
      if not (Signature.admits signature theorem && List.is_empty (hypotheses theorem)
              && List.is_empty (Kernel.context theorem)) then
        refuse Problem.SelectionEvidence "instance code equations are not closed in the current signature"
      else if not (World.leq (grade theorem) bound && World.leq (term_support call) bound) then
        refuse Problem.SelectionGrade "instance code equations exceed the selected world"
      else
        (* The fact that registered the equations names their source. *)
        let source = List.find_map (fun context ->
            List.find_map (fun (fact : Theory.fact) ->
                Search_control.step selection.control;
                List.find_map (fun (index, known) ->
                    if Syntax.compare_thm known theorem = 0 then List.nth_opt fact.origins index else None)
                  (List.mapi (fun index known -> index, known) fact.theorems))
              (Theory.facts ~distinctness:false context)) selection.contexts in
        let name = Option.fold ~none:"" ~some:fst (Syntax.as_constant helper) in
        Ok {constant = helper; equations = [theorem]; implementation = None;
            origin = {Equation_bundle.label = "instance code equations of " ^ name; source};
            context = Some selection.theory; dictionary_classes = []; presentation = None; instance = Some call}
let validate selection receipt =
  match receipt.instance with
  | Some call ->
      (match instance_code selection call with
       | Some theorem when List.exists (fun known -> Syntax.compare_thm known theorem = 0) receipt.equations -> Ok ()
       | Some _ | None -> Error [Problem.make Problem.SelectionReceipt "the selected instance code equations have changed"])
  | None ->
  match receipt.presentation with
  | Some name ->
      let current = List.find_opt (fun ((fact : Theory.fact), theorem) ->
          Ident.to_string fact.name = Ident.to_string name && List.exists (fun known -> Syntax.compare_thm known theorem = 0) receipt.equations)
          (presentation selection receipt.constant) in
      (match current with
       | Some (fact, theorem) -> Result.bind (presented selection receipt.constant fact theorem) (fun _ -> Ok ())
       | None -> Error [Problem.make Problem.SelectionReceipt "the selected presentation is no longer a checked fact"])
  | None ->
  Result.bind (resolve selection receipt.constant) (fun current ->
      let origin_equal (first : Equation_bundle.origin) (second : Equation_bundle.origin) =
        first.label = second.label && match first.source, second.source with
        | None, None -> true | Some first, Some second -> Source.compare_range first second = 0 | _ -> false in
      let choice_equal = match receipt.implementation, current.implementation with
        | None, None -> true
        | Some (first, origin), Some (second, other) -> first = second && origin_equal origin other
        | _ -> false in
      if choice_equal && origin_equal receipt.origin current.origin
         && Option.equal (==) receipt.context current.context
         && List.equal (fun first second -> Syntax.compare_thm first second = 0) receipt.equations current.equations
         && receipt.dictionary_classes = current.dictionary_classes then Ok () else
        Error [Problem.make Problem.SelectionReceipt "original selected equations or implementation choice have changed"])
