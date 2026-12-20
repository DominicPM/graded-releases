[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type shape = {
  source : Datatype.t;
  parameter : simple_type;
  datatype : Datatype.t;
  fields : Container.t list list;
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

type relator = { constant : term; equations : thm list; fields : term list list }

let admissibility (prepared : prepared) =
  let goal,_ = Container.obligations prepared.obligations in
  let value,body = destruct_forall goal in
  let position,_ = destruct_forall body in
  let positions = prepared.positions and shape = prepared.positions.shape in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  let facts = positions.datatype.cases :: shape.source.cases :: rules @
      List.concat_map (List.map (fun (field : Container.t) -> field.admissibility)) shape.fields in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) facts in
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >>
    strip_assume_tac (specialise value shape.source.cases) >> strip_assume_tac (specialise position positions.datatype.cases) >>
    assum_list (fun assumptions ->
      let selected = right_side (conclusion (Rewrite.rewrite_conversion assumptions value)) in
      let constructor,arguments = strip_applications selected in
      let i = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
          shape.source.constructors |> Internal_error.expected "the constructor's position" in
      let selected = right_side (conclusion (Rewrite.rewrite_conversion assumptions position)) in
      let constructor,indices = strip_applications selected in
      let field = List.find_index (term_equal constructor) (Internal_error.nth positions.branches i) in
      let certificate = match field,indices with
        | Some j,[index] -> Some (specialise_list [Internal_error.nth arguments j;index] (Internal_error.nth (Internal_error.nth shape.fields i) j).admissibility)
        | _ -> None in
      rewrite_tac assumptions >> conv_tac normalize >>
      match certificate with
      | Some certificate -> accept_tac (conversion_rule normalize certificate)
      | None -> Iprover.iprover ~depth:1 []))

let separating (prepared : prepared) =
  let c = prepared.presentation and positions = prepared.positions in
  let shape = positions.shape in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  let normalize_graph = then_conversion normalize Matching.eta_conversion in
  let by_normal = Conversion_proof.by_conversion normalize_graph in
  let premise left right = make_conjunction (make_equation (make_application (c.shape,left),make_application (c.shape,right)),
      make_equation (make_application (c.contents,left),make_application (c.contents,right))) in
  let arguments prefix (constructor : Datatype.constructor) = List.mapi (fun i -> function
    | Datatype.Field ty -> make_variable (prefix ^ string_of_int i,ty) | Rec | Nested _ -> assert false) constructor.arguments in
  let laws = List.mapi (fun i (left_constructor : Datatype.constructor) ->
    List.mapi (fun j (right_constructor : Datatype.constructor) ->
      let lefts = arguments "left_" left_constructor and rights = arguments "right_" right_constructor in
      let left = make_applications (left_constructor.constant,lefts) and right = make_applications (right_constructor.constant,rights) in
      let hypothesis = premise left right in
      let shape_equal,contents_equal = conjunct_pair (assumption hypothesis) in
      let shape_equal = conversion_rule (binary_operands_conversion (Rewrite.rewrite_conversion shape.equations)) shape_equal in
      let equal = if i <> j then
        contradiction (make_equation (left,right)) (Rewrite.rewrite_rule (Datatype.distinct shape.datatype) shape_equal)
      else
        let shapes = if lefts = [] then [] else
          let injective = List.find_map (fun theorem ->
            try Some (Rewrite.part_match left_side theorem (conclusion shape_equal)) with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None) shape.datatype.injective |> Internal_error.expected "the matching fact" in
          conjuncts (equality_modus_ponens injective shape_equal) in
        let fields = List.mapi (fun k (field : Container.t) ->
          let p = make_variable ("position",field.presentation.position_type) and x = make_variable ("entry",c.parameter) in
          let index = make_application (Internal_error.nth (Internal_error.nth positions.branches i) k,p) in
          let point = conversion_rule (binary_operands_conversion normalize) (apply_to_theorem (apply_to_theorem contents_equal index) x) in
          let graphs = conversion_rule (binary_operands_conversion Matching.eta_conversion) (abstraction_congruence p (abstraction_congruence x point)) in
          let separate = specialise_list [Internal_error.nth lefts k;Internal_error.nth rights k] (Container.separating field) in
          let expected,_ = destruct_implication (conclusion separate) in
          modus_ponens separate (by_normal expected (conj (Internal_error.nth shapes k) graphs))) (Internal_error.nth shape.fields i) in
        List.fold_left application_congruence (reflexive left_constructor.constant) fields in
      generalise_list (lefts @ rights) (discharge hypothesis equal)) shape.source.constructors) shape.source.constructors in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let goal = make_iterated_forall ([left;right],make_implication (premise left right,make_equation (left,right))) in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal)
      (shape.source.cases :: List.concat laws) in
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >> strip_assume_tac (specialise left shape.source.cases) >>
    strip_assume_tac (specialise right shape.source.cases) >> assum_list (fun assumptions ->
      let selected value = strip_applications (right_side (conclusion (Rewrite.rewrite_conversion assumptions value))) in
      let l,lefts = selected left and r,rights = selected right in
      let index constructor = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
          shape.source.constructors |> Internal_error.expected "the constructor's position" in
      let law = specialise_list (lefts @ rights) (Internal_error.nth (Internal_error.nth laws (index l)) (index r)) in
      rewrite_tac assumptions >> accept_tac law))

let field_admissibility (prepared : prepared) =
  let positions = prepared.positions and c = prepared.presentation in
  let rules = prepared.equations @ Datatype.distinct positions.datatype @ positions.datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let shapes = List.mapi (fun j -> function Datatype.Field ty -> make_variable ("shape_" ^ string_of_int j,ty)
      | Rec | Nested _ -> assert false) constructor.arguments in
    let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
    let condition = Container.admissible c (make_applications (constructor.constant,shapes)) graph in
    let supplied = assumption condition in
    List.mapi (fun j (field : Container.t) ->
      let injection = Internal_error.nth (Internal_error.nth positions.branches i) j in
      let graph_at_field = Container_graph.reindex injection graph in
      let expected = Container.admissible field.presentation (Internal_error.nth shapes j) graph_at_field in
      let p = make_variable ("position",field.presentation.position_type) in
      let proof = generalise p (specialise (make_application (injection,p)) supplied) in
      let proof = equality_modus_ponens (sym (normalize expected)) (conversion_rule normalize proof) in
      generalise_list (shapes @ [graph]) (discharge condition proof)) (Internal_error.nth positions.shape.fields i))
    positions.shape.datatype.constructors

let field_contents (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.contents prepared.presentation ~source:positions.shape.source
    ~components:(List.map (List.map (fun (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~equations:prepared.equations ~position_rules:(Datatype.distinct positions.datatype @ positions.datatype.injective)

let constructor_realisation (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.realisation prepared.presentation ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components:(List.map (List.map (fun (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~shape_equations:positions.shape.equations ~equations:prepared.equations
    ~admissibility:(admissibility prepared)

let constructor_existence (prepared : prepared) =
  Container_constructor.existence prepared.presentation ~realisations:(constructor_realisation prepared)
    ~components:(List.map (List.map Option.some) prepared.positions.shape.fields)
    ~restrictions:(field_admissibility prepared)

let existence (prepared : prepared) =
  let c = prepared.presentation in
  let constructors = constructor_existence prepared in
  let shape = make_variable ("shape",c.shape_type)
  and graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let value = make_variable ("value",c.value_type) in
  let goal = make_iterated_forall ([shape;graph],make_implication (Container.admissible c shape graph,
    make_exists (value,make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph))))) in
  let cases = prepared.positions.shape.datatype.cases in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) (cases :: constructors) in
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >> strip_assume_tac (specialise shape cases) >>
    assum_list (fun assumptions ->
      let constructor,fields = strip_applications (right_side (conclusion (Rewrite.rewrite_conversion assumptions shape))) in
      let index = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
          prepared.positions.shape.datatype.constructors |> Internal_error.expected "the constructor's position" in
      let law = specialise_list (fields @ [graph]) (Internal_error.nth constructors index) in
      rewrite_tac assumptions >> accept_tac law))

let certify signature (prepared : prepared) =
  let admissibility = admissibility prepared in
  let representation = Container.representation_from_existence prepared.presentation
      ~existence:(existence prepared) ~separating:(separating prepared) in
  Container.certify signature prepared.obligations admissibility representation

let constructor_related ?target (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.related ?target prepared.presentation ~source:positions.shape.source ~shapes:positions.shape.datatype ~positions:positions.datatype
    ~components:(List.map (List.map (fun (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~equations:prepared.equations ~shape_equations:positions.shape.equations

let constructor_reflects ?target (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.reflects ?target prepared.presentation ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components:(List.map (List.map (fun (field : Container.t) -> field.presentation)) positions.shape.fields)
    ~branches:positions.branches ~contents:(field_contents prepared) ~shape_equations:positions.shape.equations

let constructor_relation_equations ?target (prepared : prepared) =
  let positions = prepared.positions in
  Container_constructor.relation_equations ?target prepared.presentation ~source:positions.shape.source
    ~shapes:positions.shape.datatype ~related:(constructor_related ?target prepared)
    ~reflects:(constructor_reflects ?target prepared) ~shape_equations:positions.shape.equations

let relation_preserves signature (prepared : prepared) (relator : relator) ~fields =
  let c = prepared.presentation in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let admitted theorem = context theorem = [] && hypotheses theorem = [] && Signature.admits signature theorem in
  if not (Signature.admits_term signature relator.constant && List.for_all admitted (relator.equations @ prepared.equations)) then
    invalid_arg "container: the polynomial relation belongs to another signature";
  let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
  if not (type_equal (type_of relator.constant) (make_function_type (relation_type,make_function_type (c.value_type,make_function_type (c.value_type,prop_type))))) ||
      List.length relator.fields <> List.length prepared.positions.shape.fields ||
      not (List.for_all2 (fun lifts components -> List.length lifts = List.length components) relator.fields prepared.positions.shape.fields) then
    invalid_arg "container: the polynomial relation has a different constructor interface";
  if List.length fields <> List.length relator.fields ||
      not (List.for_all2 (fun proofs lifts -> List.length proofs = List.length lifts) fields relator.fields) then
    invalid_arg "container: polynomial relation proofs must follow constructor and field order";
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
  let fields = List.mapi (fun i proofs -> List.mapi (fun j proof ->
    let field = Internal_error.nth (Internal_error.nth prepared.positions.shape.fields i) j in
    let left = make_variable ("left",field.presentation.value_type) and right = make_variable ("right",field.presentation.value_type) in
    let expected = make_iterated_forall ([relation;left;right],make_implication (
      make_applications (Internal_error.nth (Internal_error.nth relator.fields i) j,[relation;left;right]),Container.related field.presentation relation left right)) in
    if not (admitted proof) then invalid_arg "container: polynomial relation proofs must be closed and in the current signature";
    try by_normal expected proof with Failure _ | Kernel.Refused _ | Refusal.Refused _ ->
      invalid_arg "container: a polynomial field relation proof has the wrong conclusion") proofs) fields in
  let semantic = constructor_related prepared in
  let laws = List.mapi (fun i equation ->
    let variables,_ = strip_forall (conclusion equation) in
    let equation = specialise_list variables equation in
    let _,applied = strip_applications (left_side (conclusion equation)) in
    let relation = Internal_error.nth applied 0 and left = Internal_error.nth applied 1 and right = Internal_error.nth applied 2 in
    let _,arguments = strip_applications left in
    let fields = List.mapi (fun j proof other -> specialise_list [relation;Internal_error.nth arguments j;other] proof) (Internal_error.nth fields i) in
    let semantic witnesses = specialise_list (relation :: arguments @ witnesses) (Internal_error.nth semantic i) in
    generalise_list variables (Container_constructor.relation_case c ~relation ~left ~right ~equation ~semantic ~fields)) relator.equations in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let goal = make_iterated_forall ([relation;left;right],make_implication (
    make_applications (relator.constant,[relation;left;right]),Container.related c relation left right)) in
  let cases = prepared.positions.shape.source.cases in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) (cases :: laws) in
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >> strip_assume_tac (specialise left cases) >>
    assum_list (fun assumptions ->
      let constructor,arguments = strip_applications (right_side (conclusion (Rewrite.rewrite_conversion assumptions left))) in
      let index = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
          prepared.positions.shape.source.constructors |> Internal_error.expected "the constructor's position" in
      rewrite_tac assumptions >> accept_tac (specialise_list (relation :: arguments @ [right]) (Internal_error.nth laws index))))

let mapping_equations signature (prepared : prepared) ~container ~mapping ~fields =
  let container = Container.certify signature prepared.obligations container.Container.admissibility container.representation in
  let positions = prepared.positions in
  Container_constructor.mapping_equations signature ~container ~mapping ~source:positions.shape.source ~shapes:positions.shape.datatype
    ~components:positions.shape.fields ~fields ~branches:positions.branches ~shape_equations:positions.shape.equations
    ~realisations:(constructor_realisation prepared) ~projections:(field_contents prepared)

module Make (D : Datatype.Package) = struct
  let relator environment ~name (prepared : prepared) ~fields = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment and c = prepared.presentation in
    if List.length fields <> List.length prepared.positions.shape.fields ||
        not (List.for_all2 (fun fields components -> List.length fields = List.length components) fields prepared.positions.shape.fields) then
      invalid_arg "container: polynomial field relations must follow constructor and field order";
    let relation_type = make_function_type (c.parameter,make_function_type (c.parameter,prop_type)) in
    List.iter2 (List.iter2 (fun (field : Container.t) lifting ->
      let value = field.presentation.value_type in
      let expected = make_function_type (relation_type,make_function_type (value,make_function_type (value,prop_type))) in
      if not (type_equal (type_of lifting) expected && free_variables lifting = [] && Signature.admits_term signature lifting) then
        invalid_arg "container: a polynomial field relation has the wrong type or signature")) prepared.positions.shape.fields fields;
    let relation = make_variable ("R",relation_type) and right = make_variable ("right",c.value_type) in
    let variable term = Match_spec.Variable (destruct_variable term) in
    let clauses = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = List.mapi (fun j (field : Container.t) -> make_variable ("left_" ^ string_of_int j,field.presentation.value_type))
          (Internal_error.nth prepared.positions.shape.fields i) in
      let others = List.mapi (fun j argument -> make_variable ("right_" ^ string_of_int j,type_of argument)) arguments in
      let candidate = make_applications (constructor.constant,others) in
      let constraints = List.map2 (fun lifting (left,right) -> make_applications (lifting,[relation;left;right]))
          (Internal_error.nth fields i) (List.combine arguments others) in
      {Match_spec.arguments=[variable relation;Constructor (constructor.constant,List.map variable arguments);variable right];
       guard=None;body=make_iterated_exists (others,make_conjunctions (make_equation (right,candidate) :: constraints))})
        prepared.positions.shape.source.constructors in
    let defined = Definition.define_match_function environment {
      Match_spec.name=name;signature=make_function_type (relation_type,make_function_type (c.value_type,make_function_type (c.value_type,prop_type)));
      context=[];clauses} in
    let constant = make_constant (Environment.signature environment) (Ident.to_string name,[]) in
    {constant;equations=Logic.conjuncts defined.equations;fields})
  let shape environment ~name ~parameter (source : Datatype.t) ~fields = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    if not (is_type_variable parameter) then invalid_arg "container: the polynomial live parameter must be a type variable";
    if source.constructors = [] then invalid_arg "container: a polynomial layer needs a constructor";
    if List.length source.constructors <> List.length fields then
      invalid_arg "container: polynomial fields must follow source constructor order";
    let admitted theorem = context theorem = [] && hypotheses theorem = [] && Signature.admits signature theorem in
    if not (List.for_all admitted (source.cases :: source.induct :: source.recursion :: Datatype.distinct source @ source.injective)) then
      invalid_arg "container: the polynomial datatype belongs to another signature";
    let fields = List.map (List.map (fun (field : Container.t) ->
      let obligations = Container.prepare signature field.presentation in
      Container.certify signature obligations field.admissibility field.representation)) fields in
    List.iter2 (fun (constructor : Datatype.constructor) fields ->
      if List.length constructor.arguments <> List.length fields then
        invalid_arg "container: each polynomial constructor field needs its own container";
      List.iter2 (fun argument (field : Container.t) ->
        let ty = match argument with Datatype.Field ty -> ty
          | Rec | Nested _ -> invalid_arg "container: polynomial constructor recursion needs a recursive certificate" in
        if not (type_equal ty field.presentation.value_type && type_equal parameter field.presentation.parameter) then
          invalid_arg "container: a polynomial field has the wrong carrier or live parameter";
        if not (admitted field.admissibility && admitted field.representation) then
          invalid_arg "container: a polynomial field belongs to another signature") constructor.arguments fields)
      source.constructors fields;
    let generated role = Generated_name.internal role name in
    let parameters = List.mapi (fun i fields -> List.mapi (fun j _ -> make_type_variable
        ("field_" ^ string_of_int i ^ "_" ^ string_of_int j)) fields) fields in
    let schema = Internal_error.head (D.define_types environment {
      Datatype_spec.parameters=List.map destruct_type_variable (List.concat parameters);
      sorts=[{name=generated "shape_type";
        constructors=List.mapi (fun i parameters -> {
        Datatype_spec.name=generated ("shape_" ^ string_of_int i);
        arguments=List.map (fun ty -> Datatype_spec.Field ty) parameters}) parameters}]}) in
    let substitutions = List.map2 (fun (field : Container.t) parameter -> field.presentation.shape_type,to_type_variable parameter)
        (List.concat fields) (List.concat parameters) in
    let datatype = Datatype.instantiate substitutions schema in
    let clauses = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = List.mapi (fun j -> function Datatype.Field ty -> make_variable ("argument_" ^ string_of_int j,ty)
          | Rec | Nested _ -> assert false) constructor.arguments in
      let shapes = List.map2 (fun (field : Container.t) argument -> make_application (field.presentation.shape,argument))
          (Internal_error.nth fields i) arguments in
      {Match_spec.arguments=[Constructor (constructor.constant,List.map (fun argument -> Match_spec.Variable (destruct_variable argument)) arguments)];
       guard=None;body=make_applications ((Internal_error.nth datatype.constructors i).constant,shapes)}) source.constructors in
    let operation = generated "shape" in
    let defined = Definition.define_match_function environment {
      Match_spec.name=operation;signature=make_function_type (source.ty,datatype.ty);context=[];clauses} in
    let constant = make_constant (Environment.signature environment) (Ident.to_string operation,[]) in
    {source;parameter;datatype;fields;constant;equations=Logic.conjuncts defined.equations})

  let positions environment ~name (shape : shape) = Environment.transaction environment (fun () ->
    let signature = Environment.signature environment in
    if not (Signature.admits_term signature shape.constant && List.for_all (Signature.admits signature) shape.equations) then
      invalid_arg "container: polynomial shapes belong to another signature";
    let generated role = Generated_name.internal role name in
    let parameters = List.concat_map (List.concat_map (fun (field : Container.t) -> type_variables field.presentation.position_type)) shape.fields
      |> List.sort_uniq type_compare in
    let constructors = List.concat (List.mapi (fun i fields -> List.mapi (fun j (field : Container.t) -> {
      Datatype_spec.name=generated ("position_" ^ string_of_int i ^ "_" ^ string_of_int j);
      arguments=[Datatype_spec.Field field.presentation.position_type]}) fields) shape.fields) in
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
    let generated role = Generated_name.internal role name in
    let shape = positions.shape in
    let position = make_variable ("position",positions.datatype.ty) and entry = make_variable ("entry",shape.parameter) in
    let variable term = Match_spec.Variable (destruct_variable term) in
    let define role source result trailing build =
      let clauses = List.mapi (fun i (constructor : Datatype.constructor) ->
        let arguments = List.mapi (fun j -> function Datatype.Field ty -> make_variable ("argument_" ^ string_of_int j,ty)
          | Rec | Nested _ -> assert false) constructor.arguments in
        let terms = List.mapi (fun j (field : Container.t) ->
          let index = make_variable ("index_" ^ string_of_int j,field.presentation.position_type) in
          let selected = make_equation (position,make_application (Internal_error.nth (Internal_error.nth positions.branches i) j,index)) in
          make_exists (index,make_conjunction (selected,build field (Internal_error.nth arguments j) index))) (Internal_error.nth shape.fields i) in
        {Match_spec.arguments=Constructor (constructor.constant,List.map variable arguments) :: List.map variable trailing;
         guard=None;body=(match terms with [] -> falsity_term | _ -> make_disjunctions terms)}) source.Datatype.constructors in
      let operation = generated role in
      let defined = Definition.define_match_function environment {
        Match_spec.name=operation;signature=List.fold_right (fun domain range -> make_function_type (domain,range))
            (source.ty :: List.map type_of trailing) result;context=[];clauses} in
      make_constant (Environment.signature environment) (Ident.to_string operation,[]),Logic.conjuncts defined.equations in
    let contents,content_equations = define "contents" shape.source prop_type [position;entry]
        (fun field argument index -> make_applications (field.presentation.contents,[argument;index;entry])) in
    let enabled,enabled_equations = define "enabled" shape.datatype prop_type [position]
        (fun field argument index -> make_applications (field.presentation.enabled,[argument;index])) in
    let presentation : Container.presentation = {
      parameter=shape.parameter;value_type=shape.source.ty;shape_type=shape.datatype.ty;position_type=positions.datatype.ty;
      shape=shape.constant;contents;enabled} in
    let obligations = Container.prepare (Environment.signature environment) presentation in
    {positions;presentation;obligations;equations=shape.equations @ content_equations @ enabled_equations})
end
