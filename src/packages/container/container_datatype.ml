[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type prepared = {
  datatype : Datatype.t;
  parameter : simple_type;
  slots : term list list;
  presentation : Container.presentation;
  obligations : Container.prepared;
  equations : thm list;
  position_rules : thm list;
  admissibility : thm;
}

let related prepared relation left right =
  let datatype = prepared.datatype and parameter = prepared.parameter in
  if not (type_equal (type_of left) datatype.ty && type_equal (type_of right) datatype.ty
      && type_equal (type_of relation) (make_function_type (parameter,make_function_type (parameter,prop_type)))) then
    invalid_arg "container: a layer relation has incompatible arguments";
  let alternatives = List.map (fun (constructor : Datatype.constructor) ->
    let avoid = ref (free_variables relation @ free_variables left @ free_variables right) in
    let fresh name ty =
      let variable = variant !avoid (make_variable (name,ty)) in avoid := variable :: !avoid; variable in
    let fields = List.mapi (fun i -> function
      | Datatype.Field ty when type_equal ty parameter ->
          let a = fresh ("left_" ^ string_of_int i) ty and b = fresh ("right_" ^ string_of_int i) ty in
          [a;b],a,b,Some (make_applications (relation,[a;b]))
      | Field ty -> let value = fresh ("field_" ^ string_of_int i) ty in [value],value,value,None
      | Rec | Nested _ -> assert false) constructor.arguments in
    let left_constructor = make_applications (constructor.constant,List.map (fun (_,a,_,_) -> a) fields) in
    let right_constructor = make_applications (constructor.constant,List.map (fun (_,_,b,_) -> b) fields) in
    make_iterated_exists (List.concat_map (fun (variables,_,_,_) -> variables) fields,
      make_conjunctions (make_equation (left,left_constructor) :: make_equation (right,right_constructor) ::
        List.filter_map (fun (_,_,_,related) -> related) fields))) datatype.constructors in
  make_disjunctions alternatives

let relation_preserves prepared =
  let c = prepared.presentation in
  let relation = make_variable ("R",make_function_type (c.parameter,make_function_type (c.parameter,prop_type))) in
  let left = make_variable ("left",c.value_type) and right = make_variable ("right",c.value_type) in
  let position = make_variable ("position",c.position_type) in
  let a = make_variable ("a",c.parameter) and b = make_variable ("b",c.parameter) in
  let shape value = make_application (c.shape,value) in
  let at value child = make_applications (c.contents,[value;position;child]) in
  let property = make_conjunction (make_equation (shape left,shape right),make_iterated_forall ([position;a;b],
      make_implication (make_conjunction (at left a,at right b),make_applications (relation,[a;b])))) in
  let goal = make_iterated_forall ([relation;left;right],make_implication (related prepared relation left right,property)) in
  let rules = prepared.equations @ prepared.position_rules in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem)) (term_support goal) rules in
  (* The two contents graphs may select different live slots. Their
     incompatibility becomes visible only after the prover substitutes the
     selected position, so retain the checked distinctness laws as facts. *)
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >> disch_then strip_assume_tac >>
    assum_list (fun assumptions -> rewrite_tac (assumptions @ rules) >> Iprover.iprover ~depth:6 prepared.position_rules))

let coinduction prepared ~observer principle =
  let carrier,_ = destruct_function_type (type_of observer) in
  let parameter = prepared.parameter in
  let r = make_variable ("R",make_function_type (parameter,make_function_type (parameter,prop_type))) in
  let a = make_variable ("left",prepared.presentation.value_type) and b = make_variable ("right",prepared.presentation.value_type) in
  let lifting = instantiate [carrier,to_type_variable parameter] (make_abstractions ([r;a;b],related prepared r a b)) in
  let relation = make_variable ("R",make_function_type (carrier,make_function_type (carrier,prop_type))) in
  let x = make_variable ("x",carrier) and y = make_variable ("y",carrier) in
  let related = make_applications (relation,[x;y]) in
  let observed x = make_application (observer,x) in
  let lifted = right_side (conclusion (beta_normalise_conversion (make_applications (lifting,[relation;observed x;observed y])))) in
  let premise = make_iterated_forall ([x;y],make_implication (related,lifted)) in
  let preserved = modus_ponens (specialise_list [x;y] (assumption premise)) (assumption related) in
  let preservation = instantiate_type_variables [carrier,to_type_variable parameter] (relation_preserves prepared) in
  let preserved = modus_ponens (specialise_list [relation;observed x;observed y] preservation) preserved in
  let preserved = generalise_list [x;y] (discharge related preserved) in
  generalise relation (discharge premise (modus_ponens (specialise relation principle) preserved))

let separating prepared =
  let datatype = prepared.datatype and c = prepared.presentation in
  let shape_substitution = type_match datatype.ty c.shape_type [] in
  let shape_rules = List.map (instantiate_type_variables shape_substitution) (Datatype.distinct datatype @ datatype.injective) in
  let rules = prepared.equations @ prepared.position_rules @ shape_rules in
  let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
      (type_support datatype.ty) (datatype.cases :: rules) in
  let arguments prefix (constructor : Datatype.constructor) = List.mapi (fun i -> function
      | Datatype.Field ty -> make_variable (prefix ^ string_of_int i,ty) | Rec | Nested _ -> assert false) constructor.arguments in
  let shape value = make_application (c.shape,value) and contents value = make_application (c.contents,value) in
  let premise left right = make_conjunction (make_equation (shape left,shape right),make_equation (contents left,contents right)) in
  let constructor_rules = List.concat (List.mapi (fun i (left : Datatype.constructor) ->
    List.mapi (fun j (right : Datatype.constructor) ->
      let left_arguments = arguments "left" left and right_arguments = arguments "right" right in
      let left_value = make_applications (left.constant,left_arguments) and right_value = make_applications (right.constant,right_arguments) in
      let hypothesis = premise left_value right_value in
      let shape_equal,contents_equal = conjunct_pair (assumption hypothesis) in
      let shape_equal = Rewrite.rewrite_rule rules shape_equal in
      let equal = if i <> j then contradiction (make_equation (left_value,right_value)) shape_equal else
        let available = ref (Internal_error.nth prepared.slots i) in
        let field_equalities = List.map2 (fun left right ->
          if type_equal (type_of left) prepared.parameter then (
            let slot = Internal_error.head !available in available := Internal_error.tail !available;
            Rewrite.rewrite_rule rules (apply_to_theorem (apply_to_theorem contents_equal slot) left))
          else List.find (fun theorem -> alpha_equal (conclusion theorem) (make_equation (left,right)))
              (conjuncts shape_equal)) left_arguments right_arguments in
        List.fold_left application_congruence (reflexive left.constant) field_equalities in
      generalise_list (left_arguments @ right_arguments) (discharge hypothesis equal)) datatype.constructors) datatype.constructors) in
  let left = make_variable ("left",datatype.ty) and right = make_variable ("right",datatype.ty) in
  let goal = make_iterated_forall ([left;right],make_implication (premise left right,make_equation (left,right))) in
  Tactics.prove ~bound goal Tactics.(repeat gen_tac >>
    strip_assume_tac (specialise left datatype.cases) >> strip_assume_tac (specialise right datatype.cases) >>
    assum_list (fun assumptions -> conv_tac (Rewrite.rewrite_conversion assumptions) >> Iprover.iprover ~depth:8 constructor_rules))

module Make (D : Datatype.Package) (Unit : Unit_representation.S) = struct
  let prepare environment ~name ~parameter datatype = Environment.transaction environment (fun () ->
    if not (is_type_variable parameter && type_member parameter (type_variables datatype.Datatype.ty)) then
      Refusal.refuse "container: the live position must be a declared datatype parameter";
    List.iter (fun (constructor : Datatype.constructor) -> List.iter (function
      | Datatype.Rec -> Refusal.refuse "container: recursive datatype layers require a recursive container certificate"
      | Nested _ -> Refusal.refuse "container: a nested datatype is not a container"
      | Field ty when not (type_equal ty parameter) && type_member parameter (type_variables ty) ->
          Refusal.refuse "container: a nested field needs its own container certificate"
      | Field _ -> ()) constructor.arguments) datatype.constructors;
    let generated role = Generated_name.internal role name in
    let counts = List.map (fun (constructor : Datatype.constructor) -> List.fold_left (fun count -> function
    | Datatype.Field ty when type_equal ty parameter -> count + 1
    | Field _ | Rec | Nested _ -> count) 0 constructor.arguments) datatype.constructors in
    let total = List.fold_left (+) 0 counts in
    let positions = Internal_error.head (D.define_types environment
        {Datatype_spec.parameters=[];
         sorts=[{name=generated "positions";
           constructors=List.init (total+1) (fun i -> {Datatype_spec.name=generated ("position_" ^ string_of_int i);arguments=[]})}]}) in
    let available = ref (Internal_error.tail positions.constructors) in
    let slots = List.map (fun count -> List.init count (fun _ ->
      let constructor = Internal_error.head !available in available := Internal_error.tail !available; constructor.Datatype.constant)) counts in
    let shape_type = substitute_types [type_of Unit.unit_tm,to_type_variable parameter] datatype.ty in
    let position = make_variable ("position",positions.ty) and x = make_variable ("x",parameter) in
    let disjunction = function [] -> falsity_term | terms -> make_disjunctions terms in
    let variables constructor = List.mapi (fun i -> function
      | Datatype.Field ty -> make_variable ("argument" ^ string_of_int i,ty)
      | Rec | Nested _ -> assert false) constructor.Datatype.arguments in
    let variables_pattern arguments = List.map (fun argument -> Match_spec.Variable (destruct_variable argument)) arguments in
    let clauses make = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = variables constructor in
      let slot_arguments = List.filter (fun argument -> type_equal (type_of argument) parameter) arguments in
      make i constructor arguments slot_arguments) datatype.constructors in
    let define role signature clauses =
      let name = generated role in
      let result = Definition.define_match_function environment {Match_spec.name;signature;context=[];clauses} in
      make_constant (Environment.signature environment) (Ident.to_string name,[]),conjuncts result.equations in
    let shape,shape_equations = define "shape" (make_function_type (datatype.ty,shape_type)) (clauses (fun _ constructor arguments _ ->
      let shape_constructor = instantiate [type_of Unit.unit_tm,to_type_variable parameter] constructor.constant in
      let shape_arguments = List.map (fun argument -> if type_equal (type_of argument) parameter then Unit.unit_tm else argument) arguments in
      {Match_spec.arguments=[Constructor (constructor.constant,variables_pattern arguments)];guard=None;
       body=make_applications (shape_constructor,shape_arguments)})) in
    let contents,contents_equations = define "contents"
        (make_function_type (datatype.ty,make_function_type (positions.ty,make_function_type (parameter,prop_type))))
        (clauses (fun i constructor arguments slot_arguments ->
      {Match_spec.arguments=Constructor (constructor.constant,variables_pattern arguments) :: variables_pattern [position;x];
       guard=None;body=List.map2 (fun slot argument -> make_conjunction (make_equation (position,slot),make_equation (x,argument)))
         (Internal_error.nth slots i) slot_arguments |> disjunction})) in
    let enabled,enabled_equations = define "enabled" (make_function_type (shape_type,make_function_type (positions.ty,prop_type)))
        (clauses (fun i constructor arguments _ ->
      let substitution = [type_of Unit.unit_tm,to_type_variable parameter] in
      let arguments = List.map (instantiate substitution) arguments in
      {Match_spec.arguments=Constructor (instantiate substitution constructor.constant,variables_pattern arguments) :: variables_pattern [position];
       guard=None;body=List.map (fun slot -> make_equation (position,slot)) (Internal_error.nth slots i) |> disjunction})) in
    let presentation = {Container.parameter;value_type=datatype.ty;shape_type;position_type=positions.ty;shape;contents;enabled} in
    let obligations = Container.prepare (Environment.signature environment) presentation in
    let goal,_ = Container.obligations obligations in
    let equations = shape_equations @ contents_equations @ enabled_equations in
    let rules = equations @ Datatype.distinct positions @ positions.injective in
    let facts = Datatype.distinct positions @ positions.injective in
    let bound = List.fold_left (fun grade theorem -> World.join grade (Kernel.grade theorem))
        (term_support goal) (datatype.induct :: rules) in
    let admissibility = Tactics.prove ~bound goal Tactics.(
      Datatype.induction_tactic datatype >> conv_tac beta_normalise_conversion >> conv_tac (Rewrite.rewrite_conversion rules) >>
      Iprover.iprover ~depth:12 facts) in
    {datatype;parameter;slots;presentation;obligations;equations;
     position_rules=facts;admissibility})

  let certify signature prepared =
    let datatype = prepared.datatype and c = prepared.presentation in
    let rules = prepared.equations @ prepared.position_rules in
    let bound = List.fold_left (fun bound theorem -> World.join bound (grade theorem))
        (type_support datatype.ty) (datatype.cases :: Unit.unit_unique :: rules) in
    let graph_type = make_function_type (c.position_type,make_function_type (prepared.parameter,prop_type)) in
    let graph = make_variable ("graph",graph_type) in
    let value = make_variable ("value",datatype.ty) in
    let property shape value = make_conjunction (
        make_equation (make_application (c.shape,value),shape),make_equation (make_application (c.contents,value),graph)) in
    let witness_rules = List.mapi (fun i (constructor : Datatype.constructor) ->
      let arguments = List.mapi (fun j -> function
        | Datatype.Field ty -> make_variable ("argument" ^ string_of_int j,ty) | Rec | Nested _ -> assert false) constructor.arguments in
      let live,fixed = List.partition (fun argument -> type_equal (type_of argument) prepared.parameter) arguments in
      let candidate = make_applications (constructor.constant,arguments) in
      let shape = right_side (conclusion (Rewrite.rewrite_conversion prepared.equations (make_application (c.shape,candidate)))) in
      let condition = Container.admissible c shape graph in
      let slots = Internal_error.nth prepared.slots i in
      let members = List.map2 (fun slot argument -> make_applications (graph,[slot;argument])) slots live in
      let contents_goal = List.fold_right (fun premise result -> make_implication (premise,result))
          (condition :: members) (make_equation (make_application (c.contents,candidate),graph)) in
      let contents = Tactics.prove ~bound contents_goal Tactics.(
        conv_tac beta_normalise_conversion >> conv_tac (Rewrite.rewrite_conversion rules) >>
        repeat disch_tac >> fun_ext_tac >> gen_tac >> fun_ext_tac >>
        conv_tac beta_normalise_conversion >> conv_tac (Rewrite.rewrite_conversion rules) >>
        Iprover.iprover ~depth:12 []) in
      let contents = List.fold_left modus_ponens contents (List.map assumption (condition :: members)) in
      let shape_equal = Rewrite.rewrite_conversion prepared.equations (make_application (c.shape,candidate)) in
      let exists_goal = make_exists (value,property shape value) in
      let existence = exists exists_goal candidate (conj shape_equal contents) in
      let domain = assumption condition in
      let existence = List.fold_right2 (fun slot argument proof ->
        let domain_at_slot = left_conjunct (specialise slot domain) in
        let enabled = Rewrite.rewrite_conversion rules (right_side (conclusion domain_at_slot)) in
        let inhabited = equality_modus_ponens (sym (transitivity domain_at_slot enabled)) truth in
        choose argument inhabited proof) slots live existence in
      generalise_list (fixed @ [graph]) (discharge condition existence)) datatype.constructors in
    let shape = make_variable ("shape",c.shape_type) in
    let condition = Container.admissible c shape graph in
    let exists_goal = make_exists (value,property shape value) in
    let existence_goal = make_iterated_forall ([shape;graph],make_implication (condition,exists_goal)) in
    let shape_substitution = type_match datatype.ty c.shape_type [] in
    let shape_cases = instantiate_type_variables shape_substitution datatype.cases in
    let existence = Tactics.prove ~bound existence_goal Tactics.(
      repeat gen_tac >> strip_assume_tac (specialise shape shape_cases) >>
      assum_list (fun assumptions ->
        conv_tac (Rewrite.rewrite_conversion (Unit.unit_unique :: assumptions)) >>
        Iprover.iprover ~depth:8 witness_rules)) in
    let a = make_variable ("a",datatype.ty) and b = make_variable ("b",datatype.ty) in
    let both = make_conjunction (property shape a,property shape b) in
    let first,second = conjunct_pair (assumption both) in
    let same_shape = transitivity (left_conjunct first) (sym (left_conjunct second)) in
    let same_contents = transitivity (right_conjunct first) (sym (right_conjunct second)) in
    let equal = modus_ponens (specialise_list [a;b] (separating prepared)) (conj same_shape same_contents) in
    let uniqueness = generalise_list [a;b] (discharge both equal) in
    let existence = modus_ponens (specialise_list [shape;graph] existence) (assumption condition) in
    let representation = generalise_list [shape;graph] (discharge condition (uexists_intro existence uniqueness)) in
    Container.certify signature prepared.obligations prepared.admissibility representation
end
