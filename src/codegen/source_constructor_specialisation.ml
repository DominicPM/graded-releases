[@@@warning "+4"]

open Graded
open Kernel
open Syntax
module Protected_types = Set.Make (struct type t = simple_type let compare = type_compare end)
module Protected_terms = Set.Make (struct type t = term let compare = term_compare end)

type t = {control : Search_control.t; signature : signature; bound : World.t;
          source : Source_selection.t; normalisation : Source_normalisation.t;
          mappings : Mapping.t; mapping_context : Mapping_entry.context; datatypes : Datatype_registry.state}
type branch = {constructor : term; fields : term list; equation : thm}
type receipt = {original : Source_selection.receipt; eta : Source_normalisation.receipt option;
                cases : thm; branches : branch list; entry : Equation_bundle.entry}
let create ?control ?(world = World.intuitionistic) ?implementations ~mappings ~contexts theory =
  let control = Search_control.resolve control and signature = Theory.signature theory in
  let bound = world in
  let source = Source_selection.create ~control ~world ?implementations ~contexts theory in
  let mapping_context = Mapping_entry.context ~control ~world ~original_selection:source theory in
  (match Mapping.validate mapping_context mappings with Ok () -> ()
   | Error problems -> Refusal.refuse (String.concat "\n" (List.map Problem.text problems)));
  {control; signature; bound; mappings; mapping_context; source;
   normalisation = Source_normalisation.create ~control ~world ~contexts theory;
   datatypes = Environment.datatypes (Environment.create (Theory.environment theory))}
exception Unsupported
let ( let* ) = Result.bind
let same_equations = List.equal (fun first second -> compare_thm first second = 0)
let same_origin (first : Equation_bundle.origin) (second : Equation_bundle.origin) =
  first.label = second.label && Option.equal (fun first second -> Source.compare_range first second = 0) first.source second.source
let specialise catalog ?eta constant =
  Search_control.observe catalog.control @@ fun () ->
  let* () = Mapping.validate catalog.mapping_context catalog.mappings in
  let* original = Source_selection.resolve catalog.source constant in
  if Option.is_some original.implementation || original.dictionary_classes <> [] then Ok None else
  try
    let visit () = Search_control.step catalog.control in
    let protected_types = List.fold_left (fun found ty -> visit (); Protected_types.add ty found)
        Protected_types.empty (Mapping.source_protected_types ~control:catalog.control catalog.mappings)
    and protected_terms = List.fold_left (fun found term -> visit (); Protected_terms.add term found)
        Protected_terms.empty (Mapping.protected_terms catalog.mappings) in
    let rec inspect_type ty =
      visit ();
      if Protected_types.mem ty protected_types then raise Unsupported;
      match ty with
      | Type_variable _ -> ()
      | Type_application (_, arguments, _) -> List.iter inspect_type arguments in
    let rec first_order ty =
      visit ();
      match ty with
      | Type_application (symbol, _, _) when symbol_equal symbol function_symbol -> raise Unsupported
      | Type_application (_, arguments, _) -> List.iter first_order arguments
      | Type_variable _ -> () in
    let rec inspect term =
      visit (); inspect_type (type_of term);
      if Protected_terms.mem term protected_terms then raise Unsupported;
      match term with
      | Application (operator, operand, _) -> inspect operator; inspect operand
      | Abstraction (_, body, _) -> inspect body
      | Constant _ | Variable _ -> () in
    let input, output = destruct_function_type (type_of constant) in
    first_order input; first_order output;
    List.iter (fun theorem -> inspect (conclusion theorem)) original.equations;
    visit ();
    let datatype = match Datatype.at_type catalog.datatypes input with
      | Some instance
        when type_equal instance.ty input && Signature.admits catalog.signature instance.cases
             && List.is_empty (hypotheses instance.cases) && List.is_empty (context instance.cases)
             && World.leq (grade instance.cases) catalog.bound
             && List.for_all (fun (constructor : Datatype.constructor) -> visit ();
                  Signature.admits_term catalog.signature constructor.constant
                  && World.leq (term_support constructor.constant) catalog.bound) instance.constructors -> instance
      | _ -> raise Unsupported in
    let* raw = Equation_bundle.entry catalog.signature ~constant ~equations:original.equations ~origin:original.origin in
    let* bridge = match raw.equations with
      | [theorem] when is_equation (conclusion theorem) ->
          let* expected = Source_normalisation.eta_expand_alias catalog.normalisation raw in
          (match eta, expected with
           | None, expected -> Ok expected
           | Some supplied, Some expected ->
               let* () = Source_normalisation.validate_selection catalog.normalisation ~constant
                   ~equations:(Source_normalisation.entry expected).equations ~implementation:None supplied in
               (match Source_normalisation.original supplied with
                | Some source when term_equal source.constant constant
                    && same_origin source.origin original.origin
                    && same_equations source.equations raw.equations
                    && same_equations (Source_normalisation.entry supplied).equations
                         (Source_normalisation.entry expected).equations -> Ok (Some supplied)
                | _ -> Error [Problem.make Problem.ConstructorEta "eta receipt is not derived from the exact original selection"])
           | Some _, None -> Error [Problem.make Problem.ConstructorEta "original selection has no admitted alias eta bridge"])
      | _ -> if Option.is_none eta then Ok None else
          Error [Problem.make Problem.ConstructorEta "eta receipt does not match a point-free original selection"] in
    let equations = Option.fold ~none:raw.equations
        ~some:(fun bridge -> (Source_normalisation.entry bridge).equations) bridge in
    let theorem = match equations with [theorem] -> theorem | _ -> raise Unsupported in
    let variables, equation = Logic.specialise_all_variables [] theorem in
    let variable = match variables with [variable] -> variable | _ -> raise Unsupported in
    let left, _ = destruct_equation (conclusion equation) in
    if not (term_equal left (make_application (constant, variable)) && type_equal (type_of variable) input)
    then raise Unsupported;
    let branches = List.map (fun (constructor : Datatype.constructor) ->
        visit ();
        let fields = List.mapi (fun index argument ->
            visit ();
            let ty = Datatype.argument_type datatype.ty argument in
            first_order ty; inspect_type ty;
            make_variable ("constructor_field" ^ string_of_int index, ty)) constructor.arguments in
        let value = List.fold_left (fun operator operand -> visit (); make_application (operator, operand)) constructor.constant fields in
        let branch = Logic.specialise value theorem |> Logic.generalise_list fields in
        inspect (conclusion branch);
        {constructor = constructor.constant; fields; equation = branch}) datatype.constructors in
    let* entry = Equation_bundle.entry catalog.signature ~constant
        ~equations:(List.map (fun branch -> branch.equation) branches) ~origin:original.origin in
    Ok (Some {original; eta = bridge; cases = datatype.cases; branches; entry})
  with Unsupported -> Ok None
     | Kernel.Refused message | Refusal.Refused message -> Error [Problem.make Problem.ConstructorProof message]
let validate catalog receipt =
  let* () = Source_selection.validate catalog.source receipt.original in
  let* current = specialise catalog ?eta:receipt.eta receipt.original.constant in
  match current with
  | Some current when compare_thm receipt.cases current.cases = 0
      && same_equations receipt.entry.equations current.entry.equations -> Ok ()
  | _ -> Error [Problem.make Problem.ConstructorReceipt
      "constructor receipt does not match the current source, datatype, world or protected representation selection"]

let json ?control receipt =
  let control = Search_control.resolve control in
  let module J = Graded_wire.Json in
  Search_control.observe control @@ fun () ->
  let nodes = ref 0 and bytes = ref 0 in
  let visit depth =
    Search_control.step control; incr nodes;
    if depth > 128 || !nodes > 100_000 then
      raise (Search_control.Resource_limit "constructor diagnostic exceeds 100000 visits or depth 128") in
  let string text =
    bytes := !bytes + String.length text;
    if !bytes > 1_048_576 then raise (Search_control.Resource_limit "constructor diagnostic string data exceeds 1 MiB");
    J.String text in
  let rec checked depth value =
    visit depth;
    (* Only a string is rewritten. *)
    match[@warning "-4"] value with
    | J.String text -> string text
    | J.Array values -> J.Array (List.map (checked (depth + 1)) values)
    | J.Object fields -> J.Object (List.map (fun (name, value) ->
        ignore (string name); name, checked (depth + 1) value) fields)
    | value -> value in
  let rec inspect_type depth ty =
    visit depth;
    match ty with Type_variable _ -> ()
    | Type_application (_, arguments, _) -> List.iter (inspect_type (depth + 1)) arguments in
  let reference constant =
    inspect_type 0 (type_of constant); checked 0 (Symbol_reference.json constant) in
  let world theorem = visit 0; string (World_name.name (grade theorem)) in
  let origin (origin : Equation_bundle.origin) = checked 0 (J.Object [
      "label", J.String origin.label;
      "location", Option.fold ~none:J.Null ~some:Problem.location_json origin.source]) in
  let branches = List.map (fun branch ->
      visit 0;
      let fields = List.map (fun field -> inspect_type 0 (type_of field);
          string (Symbol_reference.type_text (type_of field))) branch.fields in
      J.Object ["constructor", reference branch.constructor; "fieldTypes", J.Array fields;
                "world", world branch.equation]) receipt.branches in
  let diagnostic = J.Object ["kind", J.String "constructor-instantiation";
    "evidenceScope", J.String "source-equations";
    "executionCertified", J.Bool false; "nativeCertified", J.Bool false; "byteCertified", J.Bool false;
    "source", reference receipt.original.constant;
    "originalSelection", J.Object ["origin", origin receipt.original.origin;
      "retainedTheory", Option.fold ~none:J.Null ~some:(fun context -> string (Theory_name.to_string (Theory.name context)))
        receipt.original.context;
      "equationWorlds", J.Array (List.map world receipt.original.equations)];
    "eta", Option.fold ~none:J.Null ~some:(fun eta -> checked 0 (Source_normalisation.json eta)) receipt.eta;
    "coverageWorld", world receipt.cases; "branches", J.Array branches] in
  bytes := 0;
  checked 0 diagnostic
