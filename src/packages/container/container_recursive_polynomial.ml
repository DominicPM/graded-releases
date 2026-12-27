[@@@warning "+4"]

open Kernel
open Syntax

type shape = {
  source : Datatype.t;
  parameter : simple_type;
  datatype : Datatype.t;
  fields : Container.t option list list;
  constant : term;
  equations : thm list;
}

type positions = {
  shape : shape;
  datatype : Datatype.t;
  unused : term;
  branches : term list list;
}

type prepared = {
  positions : positions;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : thm list;
}

type relator = { constant : term; equations : thm list; fields : term option list list }

let admissibility (prepared : prepared) =
  let goal,_ = Container.obligations prepared.obligations in
  let positions = prepared.positions and c = prepared.presentation in
  let source = positions.shape.source in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = Conversion.then_conversion Conversion.beta_normalise_conversion
      (Conversion.then_conversion (Rewrite.rewrite_conversion rules) Conversion.beta_normalise_conversion) in
  let rec source_value term =
    let head,arguments = strip_applications term in
    if term_equal head c.contents && arguments <> [] then Some (Internal_error.head arguments)
    else if is_application term then let f,x = destruct_application term in
      match source_value f with Some _ as found -> found | None -> source_value x
    else if is_abstraction term then source_value (snd (destruct_abstraction term)) else None in
  let finish (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let value = Internal_error.expected "the source value" (source_value goal.w) in
    let constructor,arguments = strip_applications value in
    let i = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
        source.constructors |> Internal_error.expected "the constructor's position" in
    let position = List.find (fun variable -> type_equal (type_of variable) positions.datatype.ty) (free_variables goal.w) in
    let branch,indices = strip_applications (right_side (conclusion (Rewrite.rewrite_conversion assumptions position))) in
    let selected = List.find_index (term_equal branch) (Internal_error.nth positions.branches i) in
    let certificate = match selected,indices with
      | Some j,[index] ->
          let argument = Internal_error.nth arguments j in
          Some (match Internal_error.nth (Internal_error.nth positions.shape.fields i) j with
            | Some (field : Container.t) -> Logic.specialise_list [argument;index] field.admissibility
            | None ->
                let expected = Container.admissible c (make_application (c.shape,argument)) (make_application (c.contents,argument)) in
                let induction = List.find (fun theorem -> alpha_equal (conclusion theorem) expected) assumptions in
                Logic.specialise index induction)
      | _ -> None in
    Tactics.(rewrite_tac assumptions >> conv_tac normalize >> match certificate with
      | Some certificate -> accept_tac (Conversion.conversion_rule normalize certificate)
      | None -> Iprover.iprover ~depth:1 []) goal in
  let split (goal : Tactics.goal) =
    let position = List.find (fun variable -> type_equal (type_of variable) positions.datatype.ty) (free_variables goal.w) in
    Tactics.strip_assume_tac (Logic.specialise position positions.datatype.cases) goal in
  let facts = source.induct :: positions.datatype.cases :: rules @
      List.concat_map (List.filter_map (Option.map (fun (field : Container.t) -> field.admissibility))) positions.shape.fields in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) facts in
  Tactics.prove ~bound goal Tactics.(Datatype.induction_tactic source >> repeat conj_tac >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >> split >> finish)

let separating (prepared : prepared) =
  let open Conversion in
  let open Logic in
  let c = prepared.presentation and positions = prepared.positions in
  let source = positions.shape.source in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let premise left right = make_conjunction (make_equation (make_application (c.shape,left),make_application (c.shape,right)),
      make_equation (make_application (c.contents,left),make_application (c.contents,right))) in
  let goal = make_iterated_forall ([left;right],make_implication (premise left right,make_equation (left,right))) in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  let normalize_graph = then_conversion normalize Matching.eta_conversion in
  let by_normal = Conversion_proof.by_conversion normalize_graph in
  let cases (goal : Tactics.goal) = Tactics.strip_assume_tac (specialise (snd (destruct_equation goal.w)) source.cases) goal in
  let finish (goal : Tactics.goal) =
    let assumptions = List.map snd goal.asl in
    let aliases = List.filter (fun theorem -> match as_equation (conclusion theorem) with
      | Some (left,_) -> type_equal (type_of left) c.value_type | None -> false) assumptions in
    let assumptions = List.map (Rewrite.pure_rewrite_rule aliases) assumptions in
    let left,right = destruct_equation (right_side (conclusion (Rewrite.pure_rewrite_conversion aliases goal.w))) in
    let constructor,lefts = strip_applications left and other,rights = strip_applications right in
    let shape_equal = List.find (fun theorem -> alpha_equal (conclusion theorem)
        (make_equation (make_application (c.shape,left),make_application (c.shape,right)))) assumptions in
    let shape_equal = conversion_rule (binary_operands_conversion normalize) shape_equal in
    let equal = if not (term_equal constructor other) then
      contradiction (make_equation (left,right)) (Rewrite.rewrite_rule (Datatype.distinct positions.shape.datatype) shape_equal)
    else
      let i = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant) source.constructors |> Internal_error.expected "the constructor's position" in
      let shapes = if lefts = [] then [] else
        let injective = List.find_map (fun theorem -> try Some (Rewrite.part_match left_side theorem (conclusion shape_equal))
          with Refusal.Refused _ -> None) positions.shape.datatype.injective |> Internal_error.expected "the constructor's position" in
        conjuncts (equality_modus_ponens injective shape_equal) in
      let kinds = Internal_error.nth positions.shape.fields i in
      let count = List.length (List.filter Option.is_some kinds) in
      let ordinary = ref (List.take count shapes) and recursive = ref (List.drop count shapes) in
      let shapes = List.map (fun field ->
        let remaining = if Option.is_some field then ordinary else recursive in
        let equality = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; equality) kinds in
      let contents_equal = List.find (fun theorem -> alpha_equal (conclusion theorem)
          (make_equation (make_application (c.contents,left),make_application (c.contents,right)))) assumptions in
      let fields = List.mapi (fun j field ->
        let l = Internal_error.nth lefts j and r = Internal_error.nth rights j in
        let domain = match field with None -> c.position_type | Some (field : Container.t) -> field.presentation.position_type in
        let p = variant (free_variables (conclusion contents_equal)) (make_variable ("index",domain)) in
        let x = variant (p :: free_variables (conclusion contents_equal)) (make_variable ("entry",c.parameter)) in
        let branch = make_application (Internal_error.nth (Internal_error.nth positions.branches i) j,p) in
        let point = conversion_rule (binary_operands_conversion normalize) (apply_to_theorem (apply_to_theorem contents_equal branch) x) in
        let graphs = conversion_rule (binary_operands_conversion Matching.eta_conversion) (abstraction_congruence p (abstraction_congruence x point)) in
        let separation = match field with
          | Some (field : Container.t) -> specialise_list [l;r] (Container.separating field)
          | None -> List.find_map (fun theorem -> try
              let theorem = specialise r theorem in
              let _,conclusion = destruct_implication (conclusion theorem) in
              if alpha_equal conclusion (make_equation (l,r)) then Some theorem else None with Refusal.Refused _ -> None) assumptions |> Internal_error.expected "the matching fact" in
        let expected,_ = destruct_implication (conclusion separation) in
        modus_ponens separation (by_normal expected (conj (Internal_error.nth shapes j) graphs))) (Internal_error.nth positions.shape.fields i) in
      List.fold_left application_congruence (reflexive constructor) fields in
    Tactics.(rewrite_tac aliases >> accept_tac equal) goal in
  let facts = source.induct :: source.cases :: rules @ Datatype.distinct positions.shape.datatype @ positions.shape.datatype.injective @
      List.concat_map (List.filter_map (Option.map (fun (field : Container.t) -> Container.separating field))) positions.shape.fields in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) facts in
  Tactics.prove ~bound goal Tactics.(Datatype.induction_tactic source >> repeat conj_tac >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >> cases >> finish)

let component_admissibility (prepared : prepared) =
  let open Conversion in
  let open Logic in
  let positions = prepared.positions and c = prepared.presentation in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let shapes = List.mapi (fun j -> function
      | Datatype.Field ty -> make_variable ("shape_" ^ string_of_int j,ty)
      | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
      | Rec -> make_variable ("shape_" ^ string_of_int j,c.shape_type)) constructor.arguments in
    let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
    let condition = Container.admissible c (make_applications (constructor.constant,shapes)) graph in
    let supplied = assumption condition in
    List.mapi (fun j field ->
      let component = match field with None -> c | Some (field : Container.t) -> field.presentation in
      let injection = Internal_error.nth (Internal_error.nth positions.branches i) j in
      let restricted = Container_graph.reindex injection graph in
      let expected = Container.admissible component (Internal_error.nth shapes j) restricted in
      let p = make_variable ("position",component.position_type) in
      let proof = generalise p (specialise (make_application (injection,p)) supplied) in
      let proof = equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize proof) in
      generalise_list (shapes @ [graph]) (discharge condition proof)) (Internal_error.nth positions.shape.fields i)) positions.shape.datatype.constructors

let component_contents (prepared : prepared) =
  let positions = prepared.positions and c = prepared.presentation in
  Container_constructor.contents c ~source:positions.shape.source
    ~components:(List.map (List.map (function None -> c | Some (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~equations:prepared.equations ~position_rules:(Datatype.distinct positions.datatype @ positions.datatype.injective)

let constructor_realisation_with (prepared : prepared) admissibility =
  let positions = prepared.positions and c = prepared.presentation in
  Container_constructor.realisation c ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components:(List.map (List.map (function None -> c | Some (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~shape_equations:positions.shape.equations ~equations:prepared.equations ~admissibility

let constructor_realisation prepared = constructor_realisation_with prepared (admissibility prepared)

let constructor_existence_with (prepared : prepared) ~realisations ~restrictions =
  Container_constructor.existence prepared.presentation ~realisations ~components:prepared.positions.shape.fields ~restrictions

let constructor_existence prepared = constructor_existence_with prepared
  ~realisations:(constructor_realisation prepared) ~restrictions:(component_admissibility prepared)

let existence_with (prepared : prepared) ~restrictions constructors =
  let children = List.map2 (fun fields proofs -> List.filter_map (fun (field,proof) ->
    if Option.is_none field then Some proof else None) (List.combine fields proofs)) prepared.positions.shape.fields restrictions in
  Container_constructor.inductive_existence prepared.presentation ~shapes:prepared.positions.shape.datatype ~constructors ~children

let existence prepared =
  let restrictions = component_admissibility prepared in
  let constructors = constructor_existence_with prepared ~realisations:(constructor_realisation prepared) ~restrictions in
  existence_with prepared ~restrictions constructors

let certify signature (prepared : prepared) =
  let admissibility = admissibility prepared in
  let restrictions = component_admissibility prepared in
  let realisations = constructor_realisation_with prepared admissibility in
  let constructors = constructor_existence_with prepared ~realisations ~restrictions in
  let existence = existence_with prepared ~restrictions constructors and separating = separating prepared in
  let representation = Container.representation_from_existence prepared.presentation ~existence ~separating in
  Container.certify signature prepared.obligations admissibility representation

let constructor_related ?target (prepared : prepared) =
  let positions = prepared.positions and c = prepared.presentation in
  Container_constructor.related ?target c ~source:positions.shape.source ~shapes:positions.shape.datatype ~positions:positions.datatype
    ~components:(List.map (List.map (function None -> c | Some (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~equations:prepared.equations ~shape_equations:positions.shape.equations

let constructor_reflects ?target (prepared : prepared) =
  let positions = prepared.positions and c = prepared.presentation in
  Container_constructor.reflects ?target c ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components:(List.map (List.map (function None -> c | Some (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~contents:(component_contents prepared) ~shape_equations:positions.shape.equations

let constructor_relation_equations ?target (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.relation_equations ?target prepared.presentation ~source:positions.shape.source
    ~shapes:positions.shape.datatype ~related:(constructor_related ?target prepared)
    ~reflects:(constructor_reflects ?target prepared) ~shape_equations:positions.shape.equations

let relation_preserves signature (prepared : prepared) (relator : relator) ~fields =
  let open Conversion in
  let open Logic in
  let c = prepared.presentation and components = prepared.positions.shape.fields in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let admitted theorem = context theorem = [] && hypotheses theorem = [] && Signature.admits signature theorem in
  if not (Signature.admits_term signature relator.constant &&
      List.for_all admitted (prepared.positions.shape.source.induct :: relator.equations @ prepared.equations)) then
    invalid_arg "recursive polynomial: the relation belongs to another signature";
  let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
  if not (type_equal (type_of relator.constant) (make_function_type (relation_type,make_function_type (c.value_type,make_function_type (c.value_type,prop_type))))) ||
      List.length relator.fields <> List.length components ||
      not (List.for_all2 (fun lifts components -> List.length lifts = List.length components) relator.fields components) ||
      List.length fields <> List.length components ||
      not (List.for_all2 (fun proofs components -> List.length proofs = List.length components) fields components) then
    invalid_arg "recursive polynomial: relation proofs must follow constructor and argument order";
  let relation = make_variable ("R",relation_type) in
  let fields = List.mapi (fun i proofs -> List.mapi (fun j proof ->
    match Internal_error.nth (Internal_error.nth components i) j,Internal_error.nth (Internal_error.nth relator.fields i) j,proof with
    | None,None,None -> None
    | Some (field : Container.t),Some lifting,Some proof ->
        let left = make_variable ("left",field.presentation.value_type) and right = make_variable ("right",field.presentation.value_type) in
        let expected = make_iterated_forall ([relation;left;right],make_implication (
          make_applications (lifting,[relation;left;right]),Container.related field.presentation relation left right)) in
        if not (admitted proof) then invalid_arg "recursive polynomial: field relation proofs must be closed and in the current signature";
        Some (try by_normal expected proof with Refusal.Refused _ ->
          invalid_arg "recursive polynomial: a field relation proof has the wrong conclusion")
    | _ -> invalid_arg "recursive polynomial: only ordinary fields need supplied relation proofs") proofs) fields in
  let semantic = constructor_related prepared and source = prepared.positions.shape.source in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let implication left relation right = make_implication (make_applications (relator.constant,[relation;left;right]),
      Container.related c relation left right) in
  let predicate = make_abstraction (left,make_iterated_forall ([relation;right],implication left relation right)) in
  let induction = beta_rule (specialise predicate source.induct) in
  let premises,_ = destruct_implication (conclusion induction) in
  let cases = conj_parts (List.length source.constructors) (assumption premises) in
  let laws = List.mapi (fun i case ->
    let kinds = Internal_error.nth components i in
    let rec strip count body = if count = 0 then [],body else
      let variable,body = destruct_forall body in
      let variables,body = strip (count - 1) body in variable :: variables,body in
    let variables,body = strip (List.length kinds) (conclusion case) in
    let recursive = List.length (List.filter Option.is_none kinds) in
    let hypotheses,target = if recursive = 0 then None,body else
      let hypotheses,target = destruct_implication body in Some hypotheses,target in
    let quantified,_ = strip_forall target in
    let relation = Internal_error.nth quantified 0 and right = Internal_error.nth quantified 1 in
    let public,_ = destruct_implication (snd (strip_forall target)) in
    let _,applied = strip_applications public in
    let left = Internal_error.nth applied 1 in
    let _,arguments = strip_applications left in
    let equation = Rewrite.part_match left_side (Internal_error.nth relator.equations i) public in
    let hypotheses = Option.map (fun hypotheses -> hypotheses,conj_parts recursive (assumption hypotheses)) hypotheses in
    let remaining = ref (match hypotheses with None -> [] | Some (_,proofs) -> proofs) in
    let fields = List.mapi (fun j -> function
      | Some proof -> (fun other -> specialise_list [relation;Internal_error.nth arguments j;other] proof)
      | None -> let proof = Internal_error.head !remaining in remaining := Internal_error.tail !remaining;
          (fun other -> specialise_list [relation;other] proof)) (Internal_error.nth fields i) in
    let semantic others = specialise_list (relation :: arguments @ others) (Internal_error.nth semantic i) in
    let law = Container_constructor.relation_case c ~relation ~left ~right ~equation ~semantic ~fields in
    let law = generalise_list quantified law in
    let law = match hypotheses with None -> law | Some (hypotheses,_) -> discharge hypotheses law in
    by_normal (conclusion case) (generalise_list variables law)) cases in
  let proof = modus_ponens induction (list_conj laws) in
  generalise_list [relation;left;right] (specialise_list [left;relation;right] proof)

let mapping_equations signature (prepared : prepared) ~container ~mapping ~fields =
  let container = Container.certify signature prepared.obligations container.Container.admissibility container.representation in
  let positions = prepared.positions in
  if List.length fields <> List.length positions.shape.fields ||
      not (List.for_all2 (fun fields components -> List.length fields = List.length components) fields positions.shape.fields) then
    invalid_arg "recursive polynomial: field maps must follow constructor and argument order";
  let components = List.map (List.map (function None -> container | Some field -> field)) positions.shape.fields in
  let fields = List.map2 (List.map2 (fun component mapping_ -> match component,mapping_ with
    | None,None -> mapping | Some _,Some mapping -> mapping
    | _ -> invalid_arg "recursive polynomial: only ordinary fields need supplied maps")) positions.shape.fields fields in
  Container_constructor.mapping_equations signature ~container ~mapping ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components ~fields ~branches:positions.branches ~shape_equations:positions.shape.equations
    ~realisations:(constructor_realisation prepared) ~projections:(component_contents prepared)

module Make (D : Datatype.Package) = struct
  let relator environment ~name (prepared : prepared) ~fields = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment and c = prepared.presentation in
    let components = prepared.positions.shape.fields in
    if List.length fields <> List.length components ||
        not (List.for_all2 (fun fields components -> List.length fields = List.length components) fields components) then
      invalid_arg "recursive polynomial: relations must follow constructor and argument order";
    let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
    List.iter2 (List.iter2 (fun component lifting -> match component,lifting with
      | None,None -> ()
      | Some (field : Container.t),Some lifting ->
          let value = field.presentation.value_type in
          if not (free_variables lifting = [] && Signature.admits_term signature lifting && type_equal (type_of lifting)
            (make_function_type (relation_type,make_function_type (value,make_function_type (value,prop_type))))) then
            invalid_arg "recursive polynomial: a field relation has the wrong type or signature"
      | _ -> invalid_arg "recursive polynomial: only ordinary fields need supplied relation lifts")) components fields;
    let relation = make_variable ("R",relation_type) and right = make_variable ("right",c.value_type) in
    let result_type = make_function_type (c.value_type,prop_type) in
    let source = prepared.positions.shape.source in
    let cases = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = List.mapi (fun j -> function
        | Datatype.Field ty -> make_variable ("argument_" ^ string_of_int j,ty)
        | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
        | Rec -> make_variable ("child_" ^ string_of_int j,c.value_type)) constructor.arguments in
      let results = List.filter_map (fun (j,kind) -> match kind with
        | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
        | Datatype.Rec -> Some (make_variable ("related_" ^ string_of_int j,result_type)) | Field _ -> None)
          (List.mapi (fun j kind -> j,kind) constructor.arguments) in
      let others = List.mapi (fun j argument -> make_variable ("other_" ^ string_of_int j,type_of argument)) arguments in
      let remaining = ref results in
      let constraints = List.mapi (fun j -> function
        | Some lifting -> make_applications (lifting,[relation;Internal_error.nth arguments j;Internal_error.nth others j])
        | None -> let related = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; make_application (related,Internal_error.nth others j)) (Internal_error.nth fields i) in
      let candidate = make_applications (constructor.constant,others) in
      let body = make_iterated_exists (others,make_conjunctions (make_equation (right,candidate) :: constraints)) in
      make_abstractions (arguments @ results,make_abstraction (right,body))) source.constructors in
    let constant,equations = Datatype_fold.define environment ~name ~parameters:[relation] source ~result_type ~cases in
    let equations = Logic.conj_parts (List.length source.constructors) (Logic.specialise relation equations) in
    let equations = List.map (fun theorem ->
      let arguments,theorem = Logic.specialise_all_variables [relation;right] theorem in
      Logic.generalise_list (relation :: arguments @ [right]) (Conversion.beta_rule (Conversion.apply_to_theorem theorem right))) equations in
    {constant;equations;fields})

  let shape environment ~name ~parameter (source : Datatype.t) ~fields = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    if not (is_type_variable parameter) then invalid_arg "recursive polynomial: the live parameter must be a type variable";
    let admitted theorem = context theorem = [] && hypotheses theorem = [] && Signature.admits signature theorem in
    if not (List.for_all admitted (source.cases :: source.induct :: source.recursion :: Datatype.distinct source @ source.injective)) then
      invalid_arg "recursive polynomial: the source datatype belongs to another signature";
    if List.length fields <> List.length source.constructors ||
        not (List.for_all2 (fun fields (constructor : Datatype.constructor) -> List.length fields = List.length constructor.arguments)
          fields source.constructors) then
      invalid_arg "recursive polynomial: fields must follow constructor and argument order";
    let fields = List.map (List.map (Option.map (fun (field : Container.t) ->
      let obligations = Container.prepare signature field.presentation in
      Container.certify signature obligations field.admissibility field.representation))) fields in
      List.iter2 (fun (constructor : Datatype.constructor) fields -> List.iter2 (fun argument field -> match argument,field with
      | Datatype.Nested _,_ -> invalid_arg "container: a nested datatype is not a container"
      | Datatype.Rec,None -> ()
      | Field ty,Some (field : Container.t) ->
          if not (type_equal field.presentation.parameter parameter && type_equal field.presentation.value_type ty) then
            invalid_arg "recursive polynomial: a field has the wrong carrier or live parameter";
          if not (admitted field.admissibility && admitted field.representation) then
            invalid_arg "recursive polynomial: a field belongs to another signature"
      | (Field _,None | Rec,Some _) -> invalid_arg "recursive polynomial: recursive arguments need no field container") constructor.arguments fields)
      source.constructors fields;
    let generated role = Generated_name.internal role name in
    let parameters = List.mapi (fun i -> List.mapi (fun j -> Option.map (fun _ ->
      make_type_variable ("field_" ^ string_of_int i ^ "_" ^ string_of_int j)))) fields in
    let schema = Internal_error.head (D.define_types environment {
      Datatype_spec.parameters=List.map destruct_type_variable (List.concat_map (List.filter_map Fun.id) parameters);
      sorts=[{name=generated "shape_type";
        constructors=List.mapi (fun i parameters -> {
        Datatype_spec.name=generated ("shape_" ^ string_of_int i);
        arguments=List.map (function None -> Datatype_spec.Rec 0 | Some ty -> Datatype_spec.Field ty) parameters}) parameters}]}) in
    let substitutions = List.concat (List.map2 (fun fields parameters -> List.filter_map (function
      | Some (field : Container.t),Some parameter -> Some (field.presentation.shape_type,to_type_variable parameter)
      | None,None -> None | _ -> assert false) (List.combine fields parameters)) fields parameters) in
    let datatype = Datatype.instantiate substitutions schema in
    let cases = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = List.mapi (fun j -> function
        | Datatype.Field ty -> make_variable ("argument_" ^ string_of_int j,ty)
        | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
        | Rec -> make_variable ("child_" ^ string_of_int j,source.ty)) constructor.arguments in
      let recursive_results = List.filter_map (fun (j,argument) -> match argument with
        | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
        | Datatype.Rec -> Some (make_variable ("shape_" ^ string_of_int j,datatype.ty))
        | Field _ -> None) (List.mapi (fun j argument -> j,argument) constructor.arguments) in
      let remaining = ref recursive_results in
      let values = List.map2 (fun field argument -> match field with
        | Some (field : Container.t) -> make_application (field.presentation.shape,argument)
        | None -> let result = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; result)
          (Internal_error.nth fields i) arguments in
      make_abstractions (arguments @ recursive_results,make_applications ((Internal_error.nth datatype.constructors i).constant,values))) source.constructors in
    let constant,equations = Datatype_fold.define environment ~name:(generated "shape") source ~result_type:datatype.ty ~cases in
    {source;parameter;datatype;fields;constant;equations=Logic.conj_parts (List.length source.constructors) equations})
  let positions environment ~name (shape : shape) = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    if not (Signature.admits_term signature shape.constant && List.for_all (Signature.admits signature) shape.equations) then
      invalid_arg "recursive polynomial: the shape belongs to another signature";
    let generated role = Generated_name.internal role name in
    let parameters = List.concat_map (List.concat_map (function
      | None -> [] | Some (field : Container.t) -> type_variables field.presentation.position_type)) shape.fields
        |> List.sort_uniq type_compare in
    let constructors = List.concat (List.mapi (fun i fields -> List.mapi (fun j field -> {
      Datatype_spec.name=generated ("position_" ^ string_of_int i ^ "_" ^ string_of_int j);
      arguments=[match field with None -> Datatype_spec.Rec 0 | Some (field : Container.t) -> Field field.presentation.position_type]}) fields) shape.fields) in
    let datatype = Internal_error.head (D.define_types environment {
      Datatype_spec.parameters=List.map destruct_type_variable parameters;
      sorts=[{name=generated "positions";
        constructors={name=generated "unused";arguments=[]} :: constructors}]}) in
    let remaining = ref (Internal_error.tail datatype.constructors) in
    let branches = List.map (List.map (fun _ -> match !remaining with
      | constructor :: rest -> remaining := rest; constructor.Datatype.constant
      | [] -> assert false)) shape.fields in
    {shape;datatype;unused=(Internal_error.head datatype.constructors).constant;branches})

  let prepare environment ~name (positions : positions) = Environment.transaction environment (fun () ->
    let shape = positions.shape in
    let generated role = Generated_name.internal role name in
    let position = make_variable ("position",positions.datatype.ty) and entry = make_variable ("entry",shape.parameter) in
    let define contents (datatype : Datatype.t) =
      let trailing = if contents then [position;entry] else [position] in
      let result_type = List.fold_right (fun variable range -> make_function_type (type_of variable,range)) trailing prop_type in
      let cases = List.mapi (fun i (constructor : Datatype.constructor) ->
        let arguments = List.mapi (fun j -> function
          | Datatype.Field ty -> make_variable ("argument_" ^ string_of_int j,ty)
          | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
          | Rec -> make_variable ("child_" ^ string_of_int j,datatype.ty)) constructor.arguments in
        let results = List.filter_map (fun (j,argument) -> match argument with
          | Datatype.Nested _ -> Internal_error.violated "a recursive polynomial's shape has a nested argument"
          | Datatype.Rec -> Some (make_variable ("result_" ^ string_of_int j,result_type))
          | Field _ -> None) (List.mapi (fun j argument -> j,argument) constructor.arguments) in
        let remaining = ref results in
        let terms = List.mapi (fun j field ->
          let domain = match field with None -> positions.datatype.ty
            | Some (field : Container.t) -> field.presentation.position_type in
          let index = make_variable ("index_" ^ string_of_int j,domain) in
          let graph = match field with
            | Some (field : Container.t) -> make_application ((if contents then field.presentation.contents else field.presentation.enabled),Internal_error.nth arguments j)
            | None -> let graph = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; graph in
          let observed = make_application (graph,index) in
          let observed = if contents then make_application (observed,entry) else observed in
          let branch = make_application (Internal_error.nth (Internal_error.nth positions.branches i) j,index) in
          make_exists (index,make_conjunction (make_equation (position,branch),observed))) (Internal_error.nth shape.fields i) in
        let body = match terms with [] -> falsity_term | _ -> make_disjunctions terms in
        make_abstractions (arguments @ results,make_abstractions (trailing,body))) datatype.constructors in
      let constant,equations = Datatype_fold.define environment ~name:(generated (if contents then "contents" else "enabled"))
          datatype ~result_type ~cases in
      constant,Logic.conj_parts (List.length datatype.constructors) equations in
    let contents,content_equations = define true shape.source in
    let enabled,enabled_equations = define false shape.datatype in
    let presentation : Container.presentation = {
      parameter=shape.parameter;value_type=shape.source.ty;shape_type=shape.datatype.ty;position_type=positions.datatype.ty;
      shape=shape.constant;contents;enabled} in
    let obligations = Container.prepare (Environment.signature environment) presentation in
    {positions;presentation;obligations;equations=shape.equations @ content_equations @ enabled_equations})

end
