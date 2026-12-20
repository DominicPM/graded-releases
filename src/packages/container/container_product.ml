[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  container : Container.t;
  left : Container.t;
  right : Container.t;
  positions : Datatype.t;
  left_position : term;
  right_position : term;
  equations : thm list;
}

let related_equation ~tuple:(module Tuple : Tuple.S) ?target product =
  let c = product.container.Container.presentation in
  let a = product.left.presentation and b = product.right.presentation in
  let target = Option.value target ~default:c.parameter in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (target,prop_type))) in
  let u = make_variable ("left",c.value_type)
  and v = make_variable ("right",substitute_types [target,to_type_variable c.parameter] c.value_type) in
  let lifted = Container.related c relation u v in
  let factors = make_conjunction (Container.related a relation (Tuple.mk_fst u) (Tuple.mk_fst v),
      Container.related b relation (Tuple.mk_snd u) (Tuple.mk_snd v)) in
  let rules = product.equations @ Tuple.rewrites in
  let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion rules) beta_normalise_conversion) in
  let by_normal = Conversion_proof.by_conversion normalize in
  let shapes,points = conjunct_pair (assumption lifted) in
  let shape_variable = make_variable ("shape",c.shape_type) in
  let x = make_variable ("x",c.parameter) and y = make_variable ("y",target) in
  let factor container project shape_project constructor =
    let p = make_variable ("position",container.Container.presentation.position_type) in
    let shape = conversion_rule normalize (apply_to_term shape_project shapes) in
    let point = conversion_rule normalize (specialise_list [make_application (constructor,p);x;y] points) in
    by_normal (Container.related container.presentation relation (project u) (project v))
      (conj shape (generalise_list [p;x;y] point)) in
  let left_position = product.left_position and right_position = product.right_position in
  let left = factor product.left Tuple.mk_fst (operator (Tuple.mk_fst shape_variable)) left_position
  and right = factor product.right Tuple.mk_snd (operator (Tuple.mk_snd shape_variable)) right_position in
  let forward = discharge lifted (conj left right) in
  let left,right = conjunct_pair (assumption factors) in
  let left_shape,left_points = conjunct_pair left and right_shape,right_points = conjunct_pair right in
  let pair_function = operator (operator (Tuple.mk_pair (make_application (a.shape,Tuple.mk_fst u))
      (make_application (b.shape,Tuple.mk_snd u)))) in
  let shape = application_congruence (apply_to_term pair_function left_shape) right_shape in
  let expected_shape,expected_points = destruct_conjunction lifted in
  let shape = by_normal expected_shape shape in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (term_support lifted) rules in
  let position = make_variable ("position",c.position_type) in
  let pointwise = Tactics.prove ~bound (make_implication (factors,expected_points)) Tactics.(
    disch_tac >> repeat gen_tac >> strip_assume_tac (specialise position product.positions.cases) >>
    assum_list (fun assumptions ->
      let selected = right_side (conclusion (Rewrite.rewrite_conversion assumptions position)) in
      let constructor,arguments = strip_applications selected in
      let point = match arguments with
        | [index] when term_equal constructor left_position -> Some (specialise_list [index;x;y] left_points)
        | [index] when term_equal constructor right_position -> Some (specialise_list [index;x;y] right_points)
        | _ -> None in
      rewrite_tac assumptions >> conv_tac normalize >>
      match point with Some point -> accept_tac (conversion_rule normalize point) | None -> Iprover.iprover ~depth:1 [])) in
  let backward = discharge factors (conj shape (modus_ponens pointwise (assumption factors))) in
  generalise_list [relation;u;v] (implication_antisymmetry_rule forward backward)

let member_equation ~tuple:(module Tuple : Tuple.S) product =
  let c = product.container.Container.presentation in
  let a = product.left.presentation and b = product.right.presentation in
  let y = make_variable ("y",c.parameter) and value = make_variable ("value",c.value_type) in
  let membership = Container.member c y value in
  let left_member = Container.member a y (Tuple.mk_fst value) and right_member = Container.member b y (Tuple.mk_snd value) in
  let factors = make_disjunction (left_member,right_member) in
  let position,stored = destruct_exists membership in
  let at selected = substitute [selected,to_variable position] stored in
  let unfold term = Rewrite.pure_rewrite_conversion product.equations term in
  let stored_by factor_member witness theorem =
    let bound,body = destruct_exists factor_member in
    exists factor_member witness (Conversion_proof.by_normal (substitute [witness,to_variable bound] body) theorem) in
  (* A stored position is a left or right factor position, never [unused]. *)
  let cases = specialise position product.positions.cases in
  let unused,rest = destruct_disjunction (conclusion cases) in
  let left_case,right_case = destruct_disjunction rest in
  let selected_contents equation = conversion_rule unfold (substitution_rule [assumption equation] (assumption stored)) in
  let impossible = contradiction factors (selected_contents unused) in
  let selected case factor_member inject =
    let variable,equation = destruct_exists case in
    choose variable (assumption case) (inject (stored_by factor_member variable (selected_contents equation))) in
  let left = selected left_case left_member (fun theorem -> left_disjunction theorem right_member)
  and right = selected right_case right_member (right_disjunction left_member) in
  let forward = choose position (assumption membership)
      (disj_cases cases impossible (disj_cases (assumption rest) left right)) in
  (* A value stored by a factor is stored at its injected position. *)
  let injected factor_member constructor =
    let variable,body = destruct_exists factor_member in
    let selected = make_application (constructor,variable) in
    let unfolded = unfold (at selected) in
    let present = equality_modus_ponens (sym unfolded)
        (Conversion_proof.by_normal (right_side (conclusion unfolded)) (assumption body)) in
    choose variable (assumption factor_member) (exists membership selected present) in
  let backward = disj_cases (assumption factors) (injected left_member product.left_position)
      (injected right_member product.right_position) in
  generalise_list [y;value] (implication_antisymmetry_rule (discharge membership forward) (discharge factors backward))

module Make (D : Datatype.Package) (Tuple : Tuple.S) = struct
  let make environment ~name left right = Environment.transaction environment (fun () ->
    let a = left.Container.presentation and b = right.Container.presentation in
    if not (type_equal a.parameter b.parameter) then
      Refusal.refuse "container: product factors must have the same live parameter";
    let generated role = Generated_name.internal role name in
    let position_parameters = List.sort_uniq compare (type_variables a.position_type @ type_variables b.position_type) in
    let positions = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=List.map destruct_type_variable position_parameters;
         sorts=[{name=generated "positions";
           constructors=[{name=generated "unused";arguments=[]};
                       {name=generated "left";arguments=[Field a.position_type]};
                       {name=generated "right";arguments=[Field b.position_type]}]}]}) in
    let unused = (Internal_error.nth positions.constructors 0).constant
    and left_position = (Internal_error.nth positions.constructors 1).constant
    and right_position = (Internal_error.nth positions.constructors 2).constant in
    let value_type = Tuple.product_type a.value_type b.value_type in
    let shape_type = Tuple.product_type a.shape_type b.shape_type in
    let value = make_variable ("value",value_type) and shape = make_variable ("shape",shape_type) in
    let position = make_variable ("position",positions.ty) and x = make_variable ("x",a.parameter) in
    let p = make_variable ("left_position",a.position_type) and q = make_variable ("right_position",b.position_type) in
    let variable term = Match_spec.Variable (destruct_variable term) in
    let define role signature clauses =
      let name = generated role in
      let definition = Definition.define_match_function environment {Match_spec.name;signature;context=[];clauses} in
      make_constant (Environment.signature environment) (Ident.to_string name,[]),conjuncts definition.equations in
    let patterns argument extra constructor fields =
      variable argument :: Match_spec.Constructor (constructor,List.map variable fields) :: List.map variable extra in
    let clause arguments body = {Match_spec.arguments;guard=None;body} in
    let contents,contents_equations = define "contents"
        (make_function_type (value_type,make_function_type (positions.ty,make_function_type (a.parameter,prop_type))))
        [clause (patterns value [x] unused []) falsity_term;
         clause (patterns value [x] left_position [p])
           (make_applications (a.contents,[Tuple.mk_fst value;p;x]));
         clause (patterns value [x] right_position [q])
           (make_applications (b.contents,[Tuple.mk_snd value;q;x]))] in
    let enabled,enabled_equations = define "enabled"
        (make_function_type (shape_type,make_function_type (positions.ty,prop_type)))
        [clause (patterns shape [] unused []) falsity_term;
         clause (patterns shape [] left_position [p]) (make_applications (a.enabled,[Tuple.mk_fst shape;p]));
         clause (patterns shape [] right_position [q]) (make_applications (b.enabled,[Tuple.mk_snd shape;q]))] in
    let presentation = {Container.parameter=a.parameter;value_type;shape_type;position_type=positions.ty;
      shape=make_abstraction (value,Tuple.mk_pair (make_application (a.shape,Tuple.mk_fst value)) (make_application (b.shape,Tuple.mk_snd value)));
      contents;enabled} in
    let signature = Environment.signature environment in
    let prepared = Container.prepare signature presentation in
    let admissibility_goal,representation_goal = Container.obligations prepared in
    let rules = contents_equations @ enabled_equations @ Tuple.rewrites in
    let normalize = then_conversion beta_normalise_conversion (then_conversion (Rewrite.pure_rewrite_conversion rules) beta_normalise_conversion) in
    let by_normal = Conversion_proof.by_conversion normalize in
    let pair_eta value = Rewrite.pure_rewrite_conversion [Tuple.Product.pair_eta]
        (Tuple.mk_pair (Tuple.mk_fst value) (Tuple.mk_snd value)) in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
        (term_support admissibility_goal)
        [left.admissibility;right.admissibility;left.representation;right.representation] in
    (* A product position selects exactly one certified factor. Specialise that
       certificate before normalising; searching its generic statement would
       unfold and rematch the presentations of nested product factors. *)
    let admissibility = Tactics.prove ~bound admissibility_goal Tactics.(
      repeat gen_tac >> strip_assume_tac (specialise position positions.cases) >>
      assum_list (fun assumptions ->
        let selected = right_side (conclusion (Rewrite.rewrite_conversion assumptions position)) in
        let constructor,arguments = strip_applications selected in
        let certificate = match arguments with
          | [index] when term_equal constructor left_position ->
              Some (specialise_list [Tuple.mk_fst value;index] left.admissibility)
          | [index] when term_equal constructor right_position ->
              Some (specialise_list [Tuple.mk_snd value;index] right.admissibility)
          | _ -> None in
        rewrite_tac assumptions >> conv_tac normalize >>
        match certificate with
        | Some certificate -> accept_tac (conversion_rule normalize certificate)
        | None -> Iprover.iprover ~depth:1 [])) in
    let shape,body = destruct_forall representation_goal in
    let graph,body = destruct_forall body in
    let condition,unique_goal = destruct_implication body in
    let whole_value,whole = destruct_unique_exists unique_goal in
    let component container component_shape constructor component_position =
      let c = container.Container.presentation in
      let component_graph = make_abstractions ([component_position;x],
          make_applications (graph,[make_application (constructor,component_position);x])) in
      let expected = Container.admissible c component_shape component_graph in
      let at_position = specialise (make_application (constructor,component_position)) (assumption condition) in
      let component_admissibility = by_normal expected (generalise component_position at_position) in
      modus_ponens (specialise_list [component_shape;component_graph] container.representation) component_admissibility in
    let left_unique = component left (Tuple.mk_fst shape) left_position p in
    let right_unique = component right (Tuple.mk_snd shape) right_position q in
    let left_value,left_property = destruct_unique_exists (conclusion left_unique) in
    let right_value,right_property = destruct_unique_exists (conclusion right_unique) in
    let right_value' = variant [left_value;shape;graph] right_value in
    let right_property = substitute [right_value',to_variable right_value] right_property in
    let right_value = right_value' in
    let candidate = Tuple.mk_pair left_value right_value in
    let left_parts = conjunct_pair (assumption left_property) and right_parts = conjunct_pair (assumption right_property) in
    let shape_equal = application_congruence (apply_to_term (operator (operator (Tuple.mk_pair (make_application (a.shape,left_value))
        (make_application (b.shape,right_value))))) (fst left_parts)) (fst right_parts) in
    let shape_equal = transitivity shape_equal (pair_eta shape) in
    let shape_goal = make_equation (make_application (presentation.shape,candidate),shape) in
    let shape_equal = by_normal shape_goal shape_equal in
    let contents_goal = make_equation (make_application (contents,candidate),graph) in
    let point_at position = make_equation (make_applications (contents,[candidate;position;x]),make_applications (graph,[position;x])) in
    let at_left = conversion_rule normalize (apply_to_theorem (apply_to_theorem (snd left_parts) p) x) in
    let at_right = conversion_rule normalize (apply_to_theorem (apply_to_theorem (snd right_parts) q) x) in
    let at_left = by_normal (point_at (make_application (left_position,p))) at_left in
    let at_right = by_normal (point_at (make_application (right_position,q))) at_right in
    let disabled = conversion_rule normalize (left_conjunct (specialise unused (assumption condition))) in
    let graph_at_unused = make_applications (graph,[unused;x]) in
    let impossible = modus_ponens (not_elim (from_equals_falsity disabled))
        (exists (left_side (conclusion disabled)) x (assumption graph_at_unused)) in
    let graph_is_false = to_equals_falsity (not_intro (discharge graph_at_unused impossible)) in
    let at_unused = by_normal (point_at unused) (sym graph_is_false) in
    let pointwise_goal = make_iterated_forall ([position;x],point_at position) in
    let content_statement = List.fold_right (fun premise body -> make_implication (premise,body))
        [condition;left_property;right_property] pointwise_goal in
    let point_rules = List.map (conversion_rule normalize)
        [generalise_list [p;x] at_left;generalise_list [q;x] at_right;generalise x at_unused] in
    let contents_equal = Tactics.prove ~bound content_statement Tactics.(
      repeat disch_tac >> repeat gen_tac >>
      strip_assume_tac (specialise position positions.cases) >>
      assum_list (fun assumptions -> conv_tac beta_normalise_conversion >> rewrite_tac (assumptions @ rules) >>
        Iprover.iprover ~depth:2 point_rules)) in
    let contents_equal = List.fold_left modus_ponens contents_equal
        (List.map assumption [condition;left_property;right_property]) in
    let contents_equal = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
        (abstraction_congruence position (abstraction_congruence x (specialise_list [position;x] contents_equal))) in
    let contents_equal = by_normal contents_goal contents_equal in
    let witness = by_normal (substitute [candidate,to_variable whole_value] whole) (conj shape_equal contents_equal) in
    let witness_exists = exists (make_exists (whole_value,whole)) candidate witness in
    let witness_exists = choose right_value (existence right_unique) witness_exists in
    let witness_exists = choose left_value (existence left_unique) witness_exists in
    let u = whole_value and v = variant [whole_value;shape;graph] (make_variable ("other",value_type)) in
    let both = make_conjunction (whole,substitute [v,to_variable whole_value] whole) in
    let first,second = conjunct_pair (assumption both) in
    let same_shape = transitivity (left_conjunct first) (sym (left_conjunct second)) in
    let same_contents = transitivity (right_conjunct first) (sym (right_conjunct second)) in
    let component_equal container project shape_project constructor component_position =
      let shapes = conversion_rule normalize (apply_to_term shape_project same_shape) in
      let pointwise = conversion_rule normalize (apply_to_theorem (apply_to_theorem same_contents
          (make_application (constructor,component_position))) x) in
      let graphs = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
          (abstraction_congruence component_position (abstraction_congruence x pointwise)) in
      let separation = specialise_list [make_application (project,u);make_application (project,v)] (Container.separating container) in
      let premise,_ = destruct_implication (conclusion separation) in
      (* Extensional graph proofs eta-contract their pointwise abstractions.
         Compute the contents before comparing the separation premise in the
         same eta-normal form; contracting earlier hides computation rules. *)
      let normalize = then_conversion normalize (Rewrite.pure_rewrite_conversion [Schemas.eta_ax]) in
      let properties = equality_modus_ponens (sym (normalize premise)) (conversion_rule normalize (conj shapes graphs)) in
      modus_ponens separation properties in
    let fst_function = operator (Tuple.mk_fst u) and snd_function = operator (Tuple.mk_snd u) in
    let same_left = component_equal left fst_function (operator (Tuple.mk_fst shape)) left_position p
    and same_right = component_equal right snd_function (operator (Tuple.mk_snd shape)) right_position q in
    let pair_function = operator (operator (Tuple.mk_pair (Tuple.mk_fst u) (Tuple.mk_snd u))) in
    let pair_equal = application_congruence (apply_to_term pair_function same_left) same_right in
    let equal = transitivity (sym (pair_eta u)) (transitivity pair_equal (pair_eta v)) in
    let uniqueness = generalise_list [u;v] (discharge both equal) in
    let representation = generalise_list [shape;graph] (discharge condition (uexists_intro witness_exists uniqueness)) in
    let container = Container.certify signature prepared admissibility representation in
    {container;left;right;positions;left_position;right_position;
     equations=contents_equations @ enabled_equations})
end
