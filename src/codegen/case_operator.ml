[@@@warning "+4"]

open Graded
open Kernel
open Syntax

type branch = {constructor : term; fields : simple_type list; contraction : thm}
type t = {operator : term; equations : thm list; input : simple_type;
          result : simple_type; branches : branch list; exhaustion : thm;
          coverage : Source_constructor_coverage.t; datatype_evidence : thm list;
          distinctness : Constructor_distinctness.t option}
let operator receipt = receipt.operator
let equations receipt = receipt.equations
let branches receipt = receipt.branches
let exhaustion receipt = receipt.exhaustion
let datatype_evidence receipt = receipt.datatype_evidence
let distinctness receipt = receipt.distinctness
exception Refused of Problem.t

let certify ?control ?(world = World.intuitionistic) ?context ?syntax theory
    ~input ~result (selection : Equation_bundle.entry) =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  let refuse code message = raise (Refused (Problem.make ?primary:selection.origin.source code message)) in
  try
    let signature = Theory.signature theory and bound = world in
    let visit () = Search_control.step control in
    Retained_size.charge control (List.map conclusion selection.equations);
    (match Equation_bundle.entry signature ~constant:selection.constant
        ~equations:selection.equations ~origin:selection.origin with
     | Ok _ -> () | Error problems -> raise (Refused (Internal_error.head problems)));
    let evidence theorem =
      Search_control.step control;
      if not (Signature.admits signature theorem) then
        refuse Problem.CaseSignature "case evidence belongs to another signature";
      if not (List.is_empty (hypotheses theorem) && List.is_empty (Kernel.context theorem)) then
        refuse Problem.CaseOpen "case evidence has hypotheses or variable context";
      if not (World.leq (grade theorem) bound) then
        refuse Problem.Grade "case evidence exceeds the requested world" in
    List.iter evidence selection.equations;
    if not (World.leq (term_support selection.constant) bound) then
      refuse Problem.Grade "the selected case operator exceeds the requested world";
    let symbol = Syntax.symbol_of_constant selection.constant in
    let declaring = Option.value ~default:theory context in
    let syntax = Option.value ~default:(Theory.syntax declaring) syntax in
    let syntax = {syntax with Syntax_context.signature = signature} in
    let registry = Code_registry.find (Theory.environment declaring).code symbol in
    let registry = match registry with Some entry -> Some entry
      | None -> Code_registry.find (Theory.environment theory).code symbol in
    (match registry with
     | Some entry -> Code_registry.validate signature entry
     | None -> refuse Problem.CaseRegistry "the actual case operator has no registered executable presentation");
    let candidates = Notation.mixfixes syntax.notation |> List.filter_map (fun item ->
        match Mixfix.case_constructors item with
        | Some (name, constructors) when name = symbol.name -> Some constructors
        | _ -> None) |> List.sort_uniq compare in
    let names = match candidates with
      | [names] when not (List.is_empty names) -> names
      | _ -> refuse Problem.CaseInterface "the actual operator needs one complete declared case interface" in
    let named = make_constant_at_type signature (symbol.name, type_of selection.constant) in
    if not (term_equal named selection.constant) then
      refuse Problem.CaseIdentity "the declared case interface names a different nominal operator";
    let datatype = Datatype_registry.datatype_of_constructor syntax.datatypes
        (Ident.of_string (Internal_error.head names)) in
    let renaming = rename_type_variables_apart
        ~avoid:(List.concat_map type_variables [input; result; type_of selection.constant])
        (type_variables datatype.ty) in
    let matching = type_match (substitute_types renaming datatype.ty) input [] in
    let substitution = List.map (fun (fresh, original) -> substitute_types matching fresh, original) renaming in
    let constructors = List.map (fun name ->
        let constructor = match List.find_opt (fun (item : Datatype_registry.constructor) ->
            Ident.to_string item.name = name) datatype.constructors with
          | Some constructor -> constructor
          | None -> refuse Problem.CaseInterface "the case interface mixes different constructor declarations" in
        let constant = instantiate substitution constructor.constant in
        if not (Signature.admits_term signature constant) then
          refuse Problem.CaseSignature "a case constructor belongs to another signature";
        let fields = List.map (function Datatype.Rec -> input
            | Field ty -> substitute_types substitution ty
            | Nested _ as argument -> substitute_types substitution (Datatype.argument_type datatype.ty argument))
            constructor.arguments in
        constant, fields) names in
    let identities = List.map fst constructors in
    if List.length identities <> List.length datatype.constructors
       || List.length (List.sort_uniq term_compare identities) <> List.length identities then
      refuse Problem.CaseCoverage "the declared case interface must cover every constructor exactly once";
    let arrows inputs result = List.fold_right (fun input result -> make_function_type (input, result)) inputs result in
    let handlers = List.map (fun (_, fields) -> arrows fields result) constructors in
    if not (type_equal (type_of selection.constant) (arrows (handlers @ [input]) result)) then
      refuse Problem.CaseType "the selected operator does not have the complete typed case signature";
    let exhaustion = instantiate_type_variables substitution datatype.cases in
    let stated, distinctness = match Datatype_registry.distinctness datatype with
      | Derived basis -> [], Some basis
      | Stated rules -> rules, None in
    let datatype_evidence = exhaustion :: List.map (instantiate_type_variables substitution)
        (stated @ datatype.injective) in
    List.iter evidence datatype_evidence;
    Option.iter (fun basis -> List.iter evidence (Constructor_distinctness.premises basis)) distinctness;
    let coverage = match Source_constructor_coverage.make ~control ~world theory ~source_type:input
        ~constructors:identities ~exhaustion with
      | Ok coverage -> coverage
      | Error problems -> raise (Refused (Internal_error.head problems)) in
    (* Restore every quantifier when splitting a group: dropping a vacuous
       binder could otherwise lose an empty-type obligation. *)
    let rec split theorem =
      visit ();
      if is_forall (conclusion theorem) then
        let variables, body = Logic.specialise_all_variables [] theorem in
        List.map (Logic.generalise_list variables) (split body)
      else if is_conjunction (conclusion theorem) then
        split (Logic.left_conjunct theorem) @ split (Logic.right_conjunct theorem)
      else [theorem] in
    let rules = List.concat_map split selection.equations in
    if List.length rules <> List.length constructors then
      refuse Problem.CaseCoverage "selected case equations must contain exactly one rule per constructor";
    let covered = ref [] in
    List.iter (fun rule ->
        visit ();
        let quantified = rule in
        let variables, rule = Logic.specialise_all_variables [] rule in
        let left, right = destruct_equation (conclusion rule) in
        let head, arguments = strip_applications left in
        let count = List.length handlers in
        if not (term_equal head selection.constant) || List.length arguments <> count + 1 then
          refuse Problem.CaseShape "selected case rules must fully apply the actual operator";
        let handler_variables = List.filteri (fun index _ -> index < count) arguments in
        let constructor, fields = strip_applications (Internal_error.nth arguments count) in
        let index = match List.find_index (fun (expected, _) -> term_equal expected constructor) constructors with
          | Some index -> index
          | None -> refuse Problem.CaseShape "selected case rules require a declared constructor pattern" in
        let expected_fields = snd (Internal_error.nth constructors index) in
        let all = handler_variables @ fields in
        if List.length fields <> List.length expected_fields
           || not (List.for_all is_variable all)
           || List.length (List.sort_uniq term_compare all) <> List.length all
           || List.length variables <> List.length all
           || not (List.for_all (fun variable -> List.exists (term_equal variable) all) variables)
           || not (term_equal right (make_applications (Internal_error.nth handler_variables index, fields))) then
          refuse Problem.CaseShape "selected case rules need distinct handlers and fields with the exact corresponding handler body";
        if List.exists (fun (covered, _) -> covered = index) !covered then
          refuse Problem.CaseCoverage "selected case equations overlap at a constructor";
        covered := (index, (quantified, variables, all)) :: !covered) rules;
    let branches = List.mapi (fun index (constructor, fields) ->
        let avoid = ref [] in
        let fresh name ty =
          let value = Extraction_proof.apart !avoid name ty in
          avoid := value :: !avoid; value in
        let arguments = List.mapi (fun index ty -> fresh ("handler" ^ string_of_int index) ty) handlers in
        let values = List.mapi (fun index ty -> fresh ("field" ^ string_of_int index) ty) fields in
        let statement = make_iterated_forall (arguments @ values,
            make_equation (make_applications (selection.constant,
                arguments @ [make_applications (constructor, values)]),
              make_applications (Internal_error.nth arguments index, values))) in
        (* The rule at the fresh handlers and fields, quantified again over
           the handlers and then the fields, is this constructor's
           contraction itself. *)
        let rule, variables, all = List.assoc index !covered in
        let at variable = match List.find_index (term_equal variable) all with
          | Some position -> Internal_error.nth (arguments @ values) position
          | None -> refuse Problem.CaseShape "a selected case rule quantifies a variable it does not apply" in
        let contraction = Logic.generalise_list (arguments @ values)
            (Logic.specialise_list (List.map at variables) rule) in
        if not (alpha_equal (conclusion contraction) statement) then
          refuse Problem.CaseShape "a selected case rule does not state its constructor's contraction";
        evidence contraction;
        {constructor; fields; contraction}) constructors in
    Ok {operator = selection.constant; equations = selection.equations; input; result; branches; exhaustion;
        coverage; datatype_evidence; distinctness}
  with Refused problem -> Error [problem]
     | Refusal.Refused {reason = message; _} -> Error [Problem.make ?primary:selection.origin.source Problem.CaseProof message]

let validate ?control ?(world = World.intuitionistic) ?context ?syntax theory
    (selection : Equation_bundle.entry) receipt =
  let control = Search_control.resolve control in
  Search_control.observe control @@ fun () ->
  Search_control.poll control;
  if not (term_equal selection.constant receipt.operator
          && List.equal (fun first last -> compare_thm first last = 0) selection.equations receipt.equations) then
    Error [Problem.make Problem.CaseBinding "case receipt belongs to another actual selected operator or equation list"]
  else match certify ~control ~world ?context ?syntax theory
      ~input:receipt.input ~result:receipt.result selection with
    | Error problems -> Error problems
    | Ok current ->
        let signature = Theory.signature theory and bound = world in
        let valid first last = term_equal first.constructor last.constructor
            && List.equal type_equal first.fields last.fields
            && Signature.admits signature first.contraction
            && List.is_empty (hypotheses first.contraction) && List.is_empty (Kernel.context first.contraction)
            && World.leq (grade first.contraction) bound
            && alpha_equal (conclusion first.contraction) (conclusion last.contraction) in
        let exhaustion = Signature.admits signature receipt.exhaustion
            && List.is_empty (hypotheses receipt.exhaustion) && List.is_empty (Kernel.context receipt.exhaustion)
            && World.leq (grade receipt.exhaustion) bound
            && alpha_equal (conclusion receipt.exhaustion) (conclusion current.exhaustion) in
        let datatype = List.equal (fun first last ->
            Signature.admits signature first && List.is_empty (hypotheses first)
            && List.is_empty (Kernel.context first) && World.leq (grade first) bound
            && alpha_equal (conclusion first) (conclusion last))
            receipt.datatype_evidence current.datatype_evidence
          && Option.equal (fun (first : Constructor_distinctness.t) (last : Constructor_distinctness.t) ->
              term_equal first.index last.index
              && List.equal (fun first last -> compare_thm first last = 0)
                   (Constructor_distinctness.premises first) (Constructor_distinctness.premises last))
            receipt.distinctness current.distinctness in
        if exhaustion && datatype && Result.is_ok (Source_constructor_coverage.validate ~control ~world theory receipt.coverage)
           && List.equal valid receipt.branches current.branches then Ok ()
        else Error [Problem.make Problem.CaseBinding "case receipt does not bind the current typed constructor contractions"]
