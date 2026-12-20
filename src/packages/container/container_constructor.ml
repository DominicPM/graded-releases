[@@@warning "+4"]

open Kernel
open Syntax

let realisation (c : Container.presentation) ~(source : Datatype.t) ~shapes:(shape_datatype : Datatype.t)
    ~(components : Container.presentation list list) ~branches ~shape_equations ~equations ~admissibility =
  let open Conversion in
  let open Logic in
  let equality = Container.realisation_from_inclusion c admissibility in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let position = make_variable ("position",c.position_type) and entry = make_variable ("entry",c.parameter) in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let components = Internal_error.nth components i in
    let arguments = List.mapi (fun j component -> make_variable ("argument_" ^ string_of_int j,component.Container.value_type)) components
    and shapes = List.mapi (fun j component -> make_variable ("shape_" ^ string_of_int j,component.Container.shape_type)) components in
    let candidate = make_applications (constructor.constant,arguments) in
    let shape_constructor = (Internal_error.nth shape_datatype.constructors i).constant in
    let shape = make_applications (shape_constructor,shapes) in
    let constraints = List.mapi (fun j component -> make_conjunction (
      make_equation (make_application (component.Container.shape,Internal_error.nth arguments j),Internal_error.nth shapes j),
      make_equation (make_application (component.contents,Internal_error.nth arguments j),
        Container_graph.reindex (Internal_error.nth (Internal_error.nth branches i) j) graph))) components in
    let condition = make_conjunctions (Container.admissible c shape graph :: constraints) in
    let facts = conj_parts (List.length components + 1) (assumption condition) in
    let properties = Internal_error.tail facts in
    let shape_equal = List.fold_left application_congruence (reflexive shape_constructor) (List.map left_conjunct properties) in
    let compute = Rewrite.pure_rewrite_conversion shape_equations (make_application (c.shape,candidate)) in
    let shape_equal = transitivity (conversion_rule (binary_operands_conversion beta_normalise_conversion) compute) (conversion_rule (binary_operands_conversion beta_normalise_conversion) shape_equal) in
    let points = List.mapi (fun j component ->
      let p = make_variable ("index",component.Container.position_type) and x = make_variable ("value",c.parameter) in
      let point = beta_rule (apply_to_theorem (apply_to_theorem (right_conjunct (Internal_error.nth properties j)) p) x) in
      let source = left_side (conclusion point) in
      generalise_list [p;x] (discharge source (equality_modus_ponens point (assumption source)))) components in
    let inclusion_goal = make_iterated_forall ([position;entry],make_implication (
      make_applications (c.contents,[candidate;position;entry]),make_applications (graph,[position;entry]))) in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support inclusion_goal)
        (points @ equations) in
    let inclusion = Tactics.prove ~bound (make_implication (condition,inclusion_goal)) Tactics.(
      disch_tac >> rewrite_tac equations >> repeat (gen_tac <|> disch_then strip_assume_tac) >>
      assum_list (fun assumptions -> rewrite_tac assumptions >> Iprover.iprover ~depth:3 points)) in
    let graphs = modus_ponens (specialise_list [candidate;shape;graph] equality)
        (conj shape_equal (conj (Internal_error.head facts) (modus_ponens inclusion (assumption condition)))) in
    generalise_list (shapes @ arguments @ [graph]) (discharge condition (conj shape_equal graphs))) source.constructors

let existence (c : Container.presentation) ~realisations ~(components : Container.t option list list) ~restrictions =
  let open Conversion in
  let open Logic in
  List.mapi (fun i realisation ->
    let variables,body = strip_forall (conclusion realisation) in
    let components = Internal_error.nth components i in
    let count = List.length components in
    let shapes = List.take count variables and arguments = List.take count (List.drop count variables) in
    let graph = Internal_error.nth variables (2 * count) in
    let condition,property = destruct_implication body in
    let conditions = List.map conclusion (conj_parts (count + 1) (assumption condition)) in
    let root = Internal_error.head conditions and properties = Internal_error.tail conditions in
    let children = List.filter_map (fun (component,(argument,property)) -> match component with
      | Some _ -> None | None -> Some (make_exists (argument,property)))
        (List.combine components (List.combine arguments properties)) in
    let premise = make_conjunctions (root :: children) in
    let facts = conj_parts (1 + List.length children) (assumption premise) in
    let supplied = Internal_error.head facts and remaining = ref (Internal_error.tail facts) in
    let members = List.mapi (fun j -> function
      | None -> let member = Internal_error.head !remaining in remaining := Internal_error.tail !remaining; member
      | Some (field : Container.t) ->
          let admissible = modus_ponens (specialise_list (shapes @ [graph]) (Internal_error.nth (Internal_error.nth restrictions i) j)) supplied in
          let restricted = right_side (snd (destruct_conjunction (Internal_error.nth properties j))) in
          existence (modus_ponens (specialise_list [Internal_error.nth shapes j;restricted] field.representation) admissible)) components in
    let realised = modus_ponens (specialise_list variables realisation) (list_conj (supplied :: List.map assumption properties)) in
    let shape = right_side (fst (destruct_conjunction property)) in
    let value = make_variable ("value",c.value_type) in
    let target = make_exists (value,make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph))) in
    let candidate = snd (destruct_application (left_side (fst (destruct_conjunction property)))) in
    let proof = exists target candidate realised in
    let proof = List.fold_right (fun (argument,member) proof -> choose argument member proof) (List.combine arguments members) proof in
    generalise_list (shapes @ [graph]) (discharge premise proof)) realisations

let inductive_existence (c : Container.presentation) ~shapes:(shape_datatype : Datatype.t) ~constructors ~children =
  let open Conversion in
  let open Logic in
  let shape = make_variable ("shape",c.shape_type) and value = make_variable ("value",c.value_type) in
  let graph = make_variable ("graph",make_function_type (c.position_type,make_function_type (c.parameter,prop_type))) in
  let property = make_conjunction (make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
  let goal = make_iterated_forall ([shape;graph],make_implication (Container.admissible c shape graph,make_exists (value,property))) in
  let normalize = Conversion_proof.beta_eta in
  let normalized term = right_side (conclusion (normalize term)) in
  let matches expected theorem = alpha_equal (normalized expected) (normalized (conclusion theorem)) in
  let transport = Conversion_proof.by_conversion normalize in
  let finish (goal : Tactics.goal) =
    let _,property = destruct_exists goal.w in
    let shape = right_side (fst (destruct_conjunction property)) and graph = right_side (snd (destruct_conjunction property)) in
    let constructor,arguments = strip_applications shape in
    let index = List.find_index (fun (candidate : Datatype.constructor) -> term_equal constructor candidate.constant)
        shape_datatype.constructors |> Internal_error.expected "the constructor's position" in
    let applied = specialise_list (arguments @ [graph]) (Internal_error.nth constructors index) in
    let premise,_ = destruct_implication (conclusion applied) in
    let expected = List.map conclusion (conj_parts (1 + List.length (Internal_error.nth children index)) (assumption premise)) in
    let assumptions = List.map snd goal.asl in
    let root = List.find (matches (Internal_error.head expected)) assumptions in
    let proofs = List.map2 (fun restriction expected ->
      let domain = modus_ponens (specialise_list (arguments @ [graph]) restriction) root in
      let _,property = destruct_exists expected in
      let restricted = right_side (snd (destruct_conjunction property)) in
      let child = List.find_map (fun theorem -> try
        let specialized = specialise restricted theorem in
        let condition,_ = destruct_implication (conclusion specialized) in
        if matches condition domain then Some (modus_ponens specialized (transport condition domain)) else None
        with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None) assumptions |> Internal_error.expected "the matching fact" in
      transport expected child) (Internal_error.nth children index) (Internal_error.tail expected) in
    let proof = modus_ponens applied (list_conj (transport (Internal_error.head expected) root :: proofs)) in
    Tactics.accept_tac (transport goal.w proof) goal in
  let facts = shape_datatype.induct :: constructors @ List.concat children in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) facts in
  Tactics.prove ~bound goal Tactics.(Datatype.induction_tactic shape_datatype >> repeat conj_tac >>
    repeat (gen_tac <|> disch_then strip_assume_tac) >> finish)

let contents (c : Container.presentation) ~(source : Datatype.t) ~(components : Container.presentation list list) ~branches ~equations ~position_rules =
  let open Conversion in
  let open Logic in
  let rules = equations @ position_rules in
  let normalize = binary_operands_conversion (then_conversion beta_normalise_conversion Matching.eta_conversion) in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let arguments = List.mapi (fun j component -> make_variable ("argument_" ^ string_of_int j,component.Container.value_type)) (Internal_error.nth components i) in
    let source = make_applications (constructor.constant,arguments) in
    List.mapi (fun j (field : Container.presentation) ->
      let restricted = Container_graph.reindex (Internal_error.nth (Internal_error.nth branches i) j) (make_application (c.contents,source)) in
      let contents = make_application (field.contents,Internal_error.nth arguments j) in
      let p = make_variable ("position",field.position_type) and x = make_variable ("entry",c.parameter) in
      let left = make_applications (restricted,[p;x]) and right = make_applications (contents,[p;x]) in
      let point = transitivity (Rewrite.rewrite_conversion rules left) (sym (Rewrite.rewrite_conversion rules right)) in
      let proof = abstraction_congruence p (abstraction_congruence x point) in
      let proof = equality_modus_ponens (sym (normalize (make_equation (restricted,contents)))) (conversion_rule normalize proof) in
      generalise_list arguments proof) (Internal_error.nth components i)) source.constructors

let mapping_equations signature ~(container : Container.t) ~(mapping : Container_map.t)
    ~source:(source_datatype : Datatype.t) ~shapes:(shape_datatype : Datatype.t) ~components ~fields
    ~branches ~shape_equations ~realisations ~projections =
  let open Conversion in
  let open Logic in
  let obligations = Container.prepare signature container.presentation in
  let container = Container.certify signature obligations container.admissibility container.representation in
  let components = List.map (List.map (fun (field : Container.t) ->
    Container.certify signature (Container.prepare signature field.presentation) field.admissibility field.representation)) components in
  let mapping = Container_map.certify signature container ~target_parameter:mapping.target_parameter
      ~constant:mapping.constant ~computation:mapping.computation in
  if List.length fields <> List.length components ||
      not (List.for_all2 (fun fields components -> List.length fields = List.length components) fields components) then
    invalid_arg "container: polynomial field maps must follow constructor and field order";
  let fields = List.map2 (List.map2 (fun (field : Container.t) (mapping : Container_map.t) ->
    Container_map.certify signature field ~target_parameter:mapping.target_parameter
      ~constant:mapping.constant ~computation:mapping.computation)) components fields in
  let c = container.presentation and target_parameter = mapping.target_parameter in
  let target = Container.instantiate [target_parameter,to_type_variable c.parameter] container in
  let normalize = Conversion_proof.beta_eta in
  let normalize_eq = binary_operands_conversion normalize in
  let by_normal = Conversion_proof.by_conversion normalize in
  let f = make_variable ("f",make_function_type (c.parameter,target_parameter)) in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let components = Internal_error.nth components i and mappings = Internal_error.nth fields i in
    let arguments = List.mapi (fun j (field : Container.t) -> make_variable ("argument_" ^ string_of_int j,field.presentation.value_type)) components in
    let source = make_applications (constructor.constant,arguments) in
    let mapped = make_applications (mapping.constant,[f;source]) in
    let component_values = List.map2 (fun (mapping : Container_map.t) value ->
      make_applications (instantiate [target_parameter,to_type_variable mapping.target_parameter] mapping.constant,[f;value])) mappings arguments in
    let shapes = List.map2 (fun (field : Container.t) value -> make_application (field.presentation.shape,value)) components arguments in
    let graph = Container_graph.transport f (make_application (c.contents,source)) in
    let shape_law,contents_law = conjunct_pair (specialise_list [f;source] mapping.computation) in
    let inherited = Rewrite.pure_rewrite_rule [shape_law;contents_law] (specialise mapped target.admissibility) in
    let target_shape = make_applications ((Internal_error.nth shape_datatype.constructors i).constant,shapes) in
    let computation = Rewrite.pure_rewrite_conversion shape_equations (make_application (c.shape,source)) in
    let raw = conversion_rule (then_conversion (Rewrite.pure_rewrite_conversion shape_equations) normalize) inherited in
    let admissible = by_normal (Container.admissible target.presentation target_shape graph) raw in
    let properties = List.mapi (fun j (field_mapping : Container_map.t) ->
      let field_shape,field_contents = conjunct_pair (specialise_list [f;Internal_error.nth arguments j]
          (instantiate_type_variables [target_parameter,to_type_variable field_mapping.target_parameter] field_mapping.computation)) in
      let injection = Internal_error.nth (Internal_error.nth branches i) j in
      let projection = specialise_list arguments (Internal_error.nth (Internal_error.nth projections i) j) in
      let restriction = Container_graph.reindex_transport injection f (make_application (c.contents,source)) in
      let component = Internal_error.nth components j in
      let graph_variable = make_variable ("field_graph",make_function_type (component.presentation.position_type,make_function_type (c.parameter,prop_type))) in
      let transport = make_abstraction (graph_variable,Container_graph.transport f graph_variable) in
      let restriction = transitivity (conversion_rule normalize_eq restriction)
          (conversion_rule normalize_eq (beta_rule (apply_to_term transport projection))) in
      let contents = transitivity (conversion_rule normalize_eq field_contents) (sym (conversion_rule normalize_eq restriction)) in
      let expected = make_conjunction (make_equation (make_application ((Container.instantiate [target_parameter,to_type_variable c.parameter] component).presentation.shape,
            Internal_error.nth component_values j),Internal_error.nth shapes j),
        make_equation (make_application ((Container.instantiate [target_parameter,to_type_variable c.parameter] component).presentation.contents,
            Internal_error.nth component_values j),Container_graph.reindex injection graph)) in
      by_normal expected (conj field_shape contents)) mappings in
    let law = specialise_list (shapes @ component_values @ [graph])
        (instantiate_type_variables [target_parameter,to_type_variable c.parameter] (Internal_error.nth realisations i)) in
    let candidate = modus_ponens law (list_conj (admissible :: properties)) in
    let candidate_shape,candidate_contents = conjunct_pair candidate in
    let shape_equal = transitivity (transitivity (conversion_rule normalize_eq shape_law) (conversion_rule normalize_eq computation))
        (sym (conversion_rule normalize_eq candidate_shape)) in
    let contents_equal = transitivity (conversion_rule normalize_eq contents_law) (sym (conversion_rule normalize_eq candidate_contents)) in
    let value = make_applications (instantiate [target_parameter,to_type_variable c.parameter] constructor.constant,component_values) in
    let separate = specialise_list [mapped;value] (Container.separating target) in
    let expected,_ = destruct_implication (conclusion separate) in
    generalise_list (f :: arguments) (modus_ponens separate (by_normal expected (conj shape_equal contents_equal)))) source_datatype.constructors

let related ?target (c : Container.presentation) ~source:(source_datatype : Datatype.t) ~shapes:(shape_datatype : Datatype.t)
    ~positions:(position_datatype : Datatype.t) ~(components : Container.presentation list list) ~branches ~equations ~shape_equations =
  let open Conversion in
  let open Logic in
  let target = Option.value target ~default:c.parameter in
  let at_target = [target,to_type_variable c.parameter] in
  let at_both theorems = if type_equal target c.parameter then theorems
    else theorems @ List.map (instantiate_type_variables at_target) theorems in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let position = make_variable ("position",c.position_type) and x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let rules = at_both equations @ Datatype.distinct position_datatype @ position_datatype.injective in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.rewrite_conversion rules) beta_normalise_conversion) in
  let normalize_eq = binary_operands_conversion beta_normalise_conversion in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let fields = Internal_error.nth components i in
    let lefts = List.mapi (fun j (field : Container.presentation) -> make_variable ("left_" ^ string_of_int j,field.value_type)) fields
    and rights = List.mapi (fun j (field : Container.presentation) ->
      make_variable ("right_" ^ string_of_int j,substitute_types at_target field.value_type)) fields in
    let conditions = List.map2 (fun (field : Container.presentation) (left,right) -> Container.related field relation left right)
        fields (List.combine lefts rights) in
    let condition = make_conjunctions conditions in
    let certificates = if fields = [] then [] else conj_parts (List.length fields) (assumption condition) in
    let left = make_applications (constructor.constant,lefts)
    and right = make_applications (instantiate at_target constructor.constant,rights) in
    let shape_equal = List.fold_left application_congruence
        (reflexive (Internal_error.nth shape_datatype.constructors i).constant) (List.map left_conjunct certificates) in
    let shape_left = Rewrite.pure_rewrite_conversion shape_equations (make_application (c.shape,left))
    and shape_right = Rewrite.pure_rewrite_conversion (at_both shape_equations) (make_application (instantiate at_target c.shape,right)) in
    let shape_equal = transitivity (transitivity (conversion_rule normalize_eq shape_left) (conversion_rule normalize_eq shape_equal))
        (sym (conversion_rule normalize_eq shape_right)) in
    let property = Container.related c relation left right in
    let _,points = destruct_conjunction property in
    let goal = make_implication (condition,points) in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal)
        (position_datatype.cases :: rules) in
    let proof = Tactics.prove ~bound goal Tactics.(disch_tac >> repeat gen_tac >>
      strip_assume_tac (specialise position position_datatype.cases) >> assum_list (fun assumptions ->
        let constructor,indices = strip_applications (right_side (conclusion (Rewrite.rewrite_conversion assumptions position))) in
        let selected = List.find_index (term_equal constructor) (Internal_error.nth branches i) in
        let point = match selected,indices with
          | Some j,[index] -> Some (specialise index (right_conjunct (Internal_error.nth certificates j)))
          | _ -> None in
        rewrite_tac assumptions >> conv_tac normalize >> match point with
        | Some point -> accept_tac (conversion_rule normalize (specialise_list [x;y] point))
        | None -> Iprover.iprover ~depth:1 [])) in
    generalise_list (relation :: lefts @ rights) (discharge condition (conj shape_equal (modus_ponens proof (assumption condition)))))
      source_datatype.constructors

let reflects ?target (c : Container.presentation) ~source:(source_datatype : Datatype.t) ~shapes:(shape_datatype : Datatype.t)
    ~(components : Container.presentation list list) ~branches ~contents ~shape_equations =
  let open Conversion in
  let open Logic in
  let target = Option.value target ~default:c.parameter in
  let at_target = [target,to_type_variable c.parameter] in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let normalize = Conversion_proof.beta_eta in
  let normal term = right_side (conclusion (normalize term)) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shape_rules = shape_equations @ List.map (instantiate_type_variables at_target) shape_equations in
  List.mapi (fun i (constructor : Datatype.constructor) ->
    let fields = Internal_error.nth components i and laws = Internal_error.nth contents i and injections = Internal_error.nth branches i in
    let lefts = List.mapi (fun j (field : Container.presentation) -> make_variable ("left_" ^ string_of_int j,field.value_type)) fields
    and rights = List.mapi (fun j (field : Container.presentation) ->
      make_variable ("right_" ^ string_of_int j,substitute_types at_target field.value_type)) fields in
    let left = make_applications (constructor.constant,lefts)
    and right = make_applications (instantiate at_target constructor.constant,rights) in
    let related = Container.related c relation left right in
    let shapes,points = conjunct_pair (assumption related) in
    (* The two shapes are one shape constructor applied to the fields'
       shapes, which injectivity equates in pairs. *)
    let shape_left,shape_right = destruct_equation (conclusion shapes) in
    let shapes = transitivity (sym (Rewrite.pure_rewrite_conversion shape_rules shape_left))
        (transitivity shapes (Rewrite.pure_rewrite_conversion shape_rules shape_right)) in
    let field_shapes = if fields = [] then []
      else conj_parts (List.length fields)
          (equality_modus_ponens (Rewrite.pure_rewrite_conversion shape_datatype.injective (conclusion shapes)) shapes) in
    let field_shapes = List.map (fun theorem -> normal (conclusion theorem),theorem) field_shapes in
    let reflected = List.mapi (fun j (field : Container.presentation) ->
      let expected = Container.related field relation (Internal_error.nth lefts j) (Internal_error.nth rights j) in
      let expected_shapes,expected_points = destruct_conjunction expected in
      let shape = match List.find_opt (fun (form,_) -> alpha_equal form (normal expected_shapes)) field_shapes with
        | Some (_,theorem) -> by_normal expected_shapes theorem
        | None -> invalid_arg "container: a constructor's shape equation does not determine a field's shape" in
      let variables,body = strip_forall expected_points in
      let p,x,y = match variables with
        | [p;x;y] -> p,x,y
        | _ -> Internal_error.violated "a field relation over other than a position and two values" in
      let matching,_ = destruct_implication body in
      let stored_left,stored_right = conjunct_pair (assumption matching) in
      (* [⊢ contents (C values) (injection p) z] from the field's contents
         at [p], by the restriction of the constructor's contents. *)
      let stored law values element stored =
        let at = apply_to_theorem (apply_to_theorem (specialise_list values law) p) element in
        let at = conversion_rule (binary_operands_conversion normalize) at in
        equality_modus_ponens (sym at) (by_normal (right_side (conclusion at)) stored) in
      let law = Internal_error.nth laws j in
      let left_stored = stored law lefts x stored_left
      and right_stored = stored (instantiate_type_variables at_target law) rights y stored_right in
      let point = specialise_list [make_application (Internal_error.nth injections j,p);x;y] points in
      let premise,_ = destruct_implication (conclusion point) in
      let point = modus_ponens point (by_normal premise (conj left_stored right_stored)) in
      by_normal expected (conj shape (generalise_list [p;x;y] (discharge matching point)))) fields in
    let conclusion = if reflected = [] then truth else list_conj reflected in
    generalise_list (relation :: lefts @ rights) (discharge related conclusion)) source_datatype.constructors

let relation_equations ?target (c : Container.presentation) ~source:(source_datatype : Datatype.t)
    ~shapes:(shape_datatype : Datatype.t) ~related ~reflects ~shape_equations =
  let open Conversion in
  let open Logic in
  let target = Option.value target ~default:c.parameter in
  let at_target = [target,to_type_variable c.parameter] in
  let shape_rules = shape_equations @ List.map (instantiate_type_variables at_target) shape_equations in
  let same = List.map2 (fun related reflects ->
    let variables,_ = strip_forall (conclusion related) in
    generalise_list variables (implication_antisymmetry_rule (specialise_list variables reflects)
                                 (specialise_list variables related))) related reflects in
  (* Values of different constructors have different shapes. *)
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let values prefix ty (constructor : Datatype.constructor) =
    let rec arguments ty = match as_function_type ty with
      | Some (argument,rest) -> argument :: arguments rest
      | None -> [] in
    List.mapi (fun j argument -> make_variable (prefix ^ string_of_int j,substitute_types ty argument)) (arguments (type_of constructor.constant)) in
  let different = List.concat_map (fun (left_constructor : Datatype.constructor) ->
    List.filter_map (fun (right_constructor : Datatype.constructor) ->
      if term_equal left_constructor.constant right_constructor.constant then None else
      let lefts = values "left_" [] left_constructor and rights = values "right_" at_target right_constructor in
      let left = make_applications (left_constructor.constant,lefts)
      and right = make_applications (instantiate at_target right_constructor.constant,rights) in
      let related = Container.related c relation left right in
      let shapes = left_conjunct (assumption related) in
      let shape_left,shape_right = destruct_equation (conclusion shapes) in
      let shapes = transitivity (sym (Rewrite.pure_rewrite_conversion shape_rules shape_left))
          (transitivity shapes (Rewrite.pure_rewrite_conversion shape_rules shape_right)) in
      let absurd = equality_modus_ponens (Rewrite.pure_rewrite_conversion (Datatype.distinct shape_datatype) (conclusion shapes)) shapes in
      let equation = implication_antisymmetry_rule (discharge related absurd)
          (discharge falsity_term (contradiction related (assumption falsity_term))) in
      Some (generalise_list (relation :: lefts @ rights) equation)) source_datatype.constructors) source_datatype.constructors in
  same,different

let relation_case (c : Container.presentation) ~relation ~left ~right ~equation ~semantic ~fields =
  let open Conversion in
  let open Logic in
  let normalize = Conversion_proof.beta_eta in
  let by_normal = Conversion_proof.by_conversion normalize in
  let public,body = destruct_equation (conclusion equation) in
  let witnesses,condition = strip_exists body in
  if List.length witnesses <> List.length fields then
    invalid_arg "container: public relation cases need one proof per constructor field";
  let conditions = conj_parts (List.length witnesses + 1) (assumption condition) in
  let certificates = List.mapi (fun j preserve ->
    let preserved = preserve (Internal_error.nth witnesses j) in
    let expected,_ = destruct_implication (conclusion preserved) in
    modus_ponens preserved (by_normal expected (Internal_error.nth conditions (j + 1)))) fields in
  let law = semantic witnesses in
  let expected,_ = destruct_implication (conclusion law) in
  let law = modus_ponens law (by_normal expected (list_conj certificates)) in
  let predicate = make_abstraction (right,Container.related c relation left right) in
  let equality = conversion_rule (binary_operands_conversion normalize) (apply_to_term predicate (Internal_error.head conditions)) in
  let law = by_normal (Container.related c relation left right) (equality_modus_ponens (sym equality) (conversion_rule normalize law)) in
  let rec eliminate variables body = match variables with
    | [] -> law
    | variable :: rest ->
        let _,tail = destruct_exists body in choose variable (assumption body) (eliminate rest tail) in
  let law = eliminate witnesses body in
  let law = modus_ponens (discharge body law) (equality_modus_ponens equation (assumption public)) in
  discharge public law
