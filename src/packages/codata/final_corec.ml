[@@@warning "+4"]

open Kernel
open Syntax
open Conversion
open Logic

type t = { state_type : simple_type; constant : term; representation : thm; computation : thm }

let define environment ~name tree container = Environment.transaction environment (fun () ->
  let c = container.Container.presentation in
  let used = List.map destruct_type_variable (type_variables tree.Final_tree.subtype.ty @ type_variables c.value_type) in
  let rec fresh name = if List.mem name used then fresh (name ^ "'") else name in
  let state_type = make_type_variable (fresh "σ") in
  let source = Container.instantiate [state_type,to_type_variable c.parameter] container in
  let p = source.presentation in
  let coalgebra = make_variable ("coalgebra",make_function_type (state_type,p.value_type)) in
  let state = make_variable ("state",state_type) and next = make_variable ("next",state_type) in
  let path = make_variable ("path",tree.paths.ty) and position = make_variable ("position",p.position_type) in
  let label = make_variable ("label",p.shape_type) in
  let layer state = make_application (coalgebra,state) in
  let shape state = make_application (p.shape,layer state) in
  let content state next = make_applications (p.contents,[layer state;position;next]) in
  let result_type = make_function_type (state_type,make_function_type (p.shape_type,prop_type)) in
  let continuation = make_variable ("continuation",result_type) in
  let root_case = make_abstractions ([state;label],make_equation (label,shape state)) in
  let step_case = make_abstractions ([position;path;continuation;state;label],
      make_exists (next,make_conjunction (content state next,make_applications (continuation,[next;label])))) in
  let recursion = instantiate_type_variables [result_type,to_type_variable tree.paths.result_ty] tree.paths.recursion in
  let unique = beta_rule (specialise_list [root_case;step_case] recursion) in
  let evaluate_name = Generated_name.internal "evaluate" name in
  let evaluate_law = Environment.declare environment (fun signature -> new_specification signature
      (Ident.to_string evaluate_name) (Schemas.unique_skolem [coalgebra] (generalise coalgebra unique))) in
  let evaluate = make_constant (Environment.signature environment) (Ident.to_string evaluate_name,[]) in
  let root_rule,step_rule = conjunct_pair (specialise coalgebra evaluate_law) in
  let raw state = make_abstraction (path,make_applications (evaluate,[coalgebra;path;state])) in
  let shifted state = Final_tree.shift tree (raw state) position in
  let admissible state = specialise (layer state) source.admissibility in
  let at_position = specialise position (admissible state) in
  let shift_goal = make_implication (content state next,make_equation (shifted state,raw next)) in
  let step_at = beta_rule (specialise_list [position;path] step_rule) in
  let step_at = beta_rule (apply_to_theorem (apply_to_theorem step_at state) label) in
  let uniqueness = beta_rule (right_conjunct at_position) in
  let other = variant [state;next] (make_variable ("other",state_type)) in
  let selected = right_side (conclusion step_at) in
  let witness,property = destruct_exists selected in
  let property = substitute [other,to_variable witness] property in
  let member = beta_rule (assumption (content state next)) in
  let selected_parts = conjunct_pair (assumption property) in
  let same = modus_ponens (specialise_list [other;next] uniqueness) (conj (fst selected_parts) member) in
  let at_state s = make_applications (evaluate,[coalgebra;path;s;label]) in
  let equal = beta_rule (apply_to_term (make_abstraction (state,at_state state)) same) in
  let forward = choose other (assumption selected) (equality_modus_ponens equal (snd selected_parts)) in
  let backward = exists selected next (conj member (assumption (at_state next))) in
  let pointwise = transitivity step_at (implication_antisymmetry_rule (discharge selected forward) (discharge (at_state next) backward)) in
  let equal_raw = Rewrite.pure_rewrite_rule [Schemas.eta_ax] (abstraction_congruence path (abstraction_congruence label pointwise)) in
  let expected = snd (destruct_implication shift_goal) in
  let equal_raw = equality_modus_ponens (sym (beta_normalise_conversion expected)) (beta_rule equal_raw) in
  let shift_equation = discharge (content state next) equal_raw in
  let shift_equation = generalise_list [state;position;next] shift_equation in
  let graph_domain = beta_rule (left_conjunct at_position) in
  let invariant raw_value =
    let witness = variant (free_variables raw_value) state in
    make_exists (witness,make_equation (raw_value,raw witness)) in
  let raw_value = make_variable ("raw",fst (destruct_function_type (type_of tree.valid.const))) in
  let invariant_term = make_abstraction (raw_value,invariant raw_value) in
  let condition = Final_tree.condition ~valid:invariant_term tree (raw state) (shape state) in
  let by_beta expected theorem = equality_modus_ponens (sym (beta_normalise_conversion expected)) (beta_rule theorem) in
  let parts = strip_conjunctions condition in
  let root_proof = by_beta (Internal_error.head parts) (beta_rule (apply_to_theorem root_rule state)) in
  let active = right_side (conclusion graph_domain) in
  let content_member = assumption (right_side (conclusion (beta_normalise_conversion (content state next)))) in
  let shift_equal = modus_ponens (beta_rule (specialise_list [state;position;next] shift_equation)) content_member in
  let subtree_goal = invariant (shifted state) in
  let witness,property = destruct_exists subtree_goal in
  let subtree = exists subtree_goal next (by_beta (substitute [next,to_variable witness] property) shift_equal) in
  let children = equality_modus_ponens (sym graph_domain) (assumption active) in
  let subtree = choose next children subtree in
  let subtrees = generalise position (discharge active subtree) in
  let subtrees = by_beta (Internal_error.nth parts 1) subtrees in
  let labelled = make_applications (raw state,[make_applications (tree.step,[position;path]);label]) in
  let selected = equality_modus_ponens step_at (beta_rule (assumption labelled)) in
  let selected_property = substitute [next,to_variable (fst (destruct_exists (conclusion selected)))] (snd (destruct_exists (conclusion selected))) in
  let selected_content = left_conjunct (assumption selected_property) in
  let exists_content = exists (left_side (conclusion graph_domain)) next selected_content in
  let enabled = choose next selected (equality_modus_ponens graph_domain exists_content) in
  let enabled = generalise_list [position;path;label] (discharge labelled enabled) in
  let enabled = by_beta (Internal_error.nth parts 2) enabled in
  let condition_proof = generalise state (list_conj [root_proof;subtrees;enabled]) in
  let bound = grade condition_proof in
  let shape_variable = make_variable ("shape",p.shape_type) in
  let raw_condition raw_value = Final_tree.condition ~valid:invariant_term tree raw_value (shape state) in
  let chosen_state = assumption (make_equation (raw_value,raw state)) in
  let condition_equality = beta_rule (apply_to_term (make_abstraction (raw_value,raw_condition raw_value)) chosen_state) in
  let condition_at_raw = by_beta (raw_condition raw_value)
      (equality_modus_ponens (sym condition_equality) (beta_rule (specialise state condition_proof))) in
  let some_shape = make_exists (shape_variable,Final_tree.condition ~valid:invariant_term tree raw_value shape_variable) in
  let some_shape = exists some_shape (shape state) condition_at_raw in
  let some_shape = choose state (assumption (invariant raw_value)) some_shape in
  let postfixed = generalise raw_value (discharge (invariant raw_value) some_shape) in
  let invariant_closed = make_iterated_forall ([raw_value],make_implication (invariant raw_value,make_application (tree.valid.const,raw_value))) in
  let valid = Tactics.prove ~bound invariant_closed
      Tactics.(Inductive.rule_induction_tactic tree.valid >> conv_tac beta_normalise_conversion >>
        Iprover.iprover ~depth:6 [beta_rule postfixed]) in
  let raw_member = exists (invariant (raw state)) state (reflexive (raw state)) in
  let valid = modus_ponens (specialise (raw state) valid) raw_member in
  let unique = Subtype.unique_element tree.subtype (raw state) (conj valid tree.parameter_validity) in
  let representation = Environment.declare environment (fun signature -> new_specification signature
      (Ident.to_string name) (Schemas.unique_skolem [coalgebra;state] (generalise_list [coalgebra;state] unique))) in
  let constant = make_constant (Environment.signature environment) (Ident.to_string name,[]) in
  let unfolded state = make_applications (constant,[coalgebra;state]) in
  let rep_state state = specialise_list [coalgebra;state] representation in
  let root_shape = make_application (tree.root_shape,unfolded state) in
  let root_singleton = Internal_error.head (conj_parts 3 (specialise (unfolded state) tree.root_shape_law)) in
  let root_evaluation = beta_rule (apply_to_theorem (rep_state state) tree.root) in
  let root_evaluation = transitivity root_evaluation (beta_rule (apply_to_theorem root_rule state)) in
  let same_singletons = transitivity (sym root_singleton) root_evaluation in
  let roots_equal = equality_modus_ponens (beta_rule (apply_to_theorem same_singletons root_shape)) (reflexive root_shape) in
  let observed_shape,observed_contents = conjunct_pair (specialise (unfolded state) tree.out_law) in
  let shape_law = transitivity observed_shape roots_equal in
  let child = make_variable ("child",tree.subtype.ty) in
  let observed_at = beta_rule (apply_to_theorem (apply_to_theorem observed_contents position) child) in
  let graph = right_side (conclusion observed_at) in
  let image = make_exists (next,make_conjunction (content state next,make_equation (child,unfolded next))) in
  let shifted_representation = beta_rule (apply_to_term
      (make_abstraction (raw_value,Final_tree.shift tree raw_value position)) (rep_state state)) in
  let child_representation content =
    let shifted = modus_ponens (beta_rule (specialise_list [state;position;next] shift_equation)) (beta_rule content) in
    transitivity shifted_representation (transitivity shifted (sym (rep_state next))) in
  let active_equal = beta_rule (apply_to_theorem (apply_to_term p.enabled roots_equal) position) in
  let graph_assumption = assumption graph in
  let active_source = equality_modus_ponens active_equal (left_conjunct graph_assumption) in
  let content_exists = equality_modus_ponens (sym graph_domain) active_source in
  let content_assumption = assumption (right_side (conclusion (beta_normalise_conversion (content state next)))) in
  let equal_representations = transitivity (right_conjunct graph_assumption) (child_representation content_assumption) in
  let equal_children = modus_ponens (specialise_list [child;unfolded next] tree.subtype.injective) equal_representations in
  let image_member = exists image next
      (by_beta (snd (destruct_exists image)) (conj content_assumption equal_children)) in
  let forward = choose next content_exists image_member in
  let image_property = snd (destruct_exists image) in
  let chosen_image = assumption image_property in
  let source_content = left_conjunct chosen_image in
  let source_exists = exists (left_side (conclusion graph_domain)) next (beta_rule source_content) in
  let source_enabled = equality_modus_ponens graph_domain source_exists in
  let root_enabled = equality_modus_ponens (sym active_equal) source_enabled in
  let equal_representations = transitivity (apply_to_term tree.subtype.rep (right_conjunct chosen_image))
      (sym (child_representation source_content)) in
  let backwards = choose next (assumption image) (conj root_enabled equal_representations) in
  let pointwise = transitivity observed_at (implication_antisymmetry_rule (discharge graph forward) (discharge image backwards)) in
  let contents_law = Rewrite.pure_rewrite_rule [Schemas.eta_ax]
      (abstraction_congruence position (abstraction_congruence child pointwise)) in
  let computation = generalise_list [coalgebra;state] (conj shape_law contents_law) in
  {state_type;constant;representation;computation})

let inhabited syntax ~parameters ~unit ~unit_unique tree container corecursor =
  let c = container.Container.presentation in
  let unit_type = type_of unit in
  let source = Container.instantiate [unit_type,to_type_variable c.parameter] container in
  let p = source.presentation in
  let shape = make_variable ("shape",p.shape_type) in
  let position = make_variable ("position",p.position_type) and x = make_variable ("x",unit_type) in
  let graph = make_abstractions ([position;x],make_conjunction (
      make_applications (p.enabled,[shape;position]),make_equation (x,unit))) in
  let admissibility_goal = Container.admissible p shape graph in
  let admissibility = Tactics.prove ~bound:(World.join (term_support admissibility_goal) (grade unit_unique))
      admissibility_goal Tactics.(conv_tac beta_normalise_conversion >> Iprover.iprover ~depth:8 [unit_unique]) in
  let layer_exists = existence (modus_ponens (specialise_list [shape;graph] source.representation) admissibility) in
  let layer = make_variable ("layer",p.value_type) in
  let state = make_variable ("state",unit_type) in
  let unfold = instantiate [unit_type,to_type_variable corecursor.state_type] corecursor.constant in
  let value = make_applications (unfold,[make_abstraction (state,layer);unit]) in
  let element_exists = exists (Inhabitance.proposition tree.Final_tree.subtype.ty) value truth in
  let element_exists = choose layer layer_exists element_exists in
  let shape_exists = undischarge_all (Inhabitance.prove syntax ~parameters p.shape_type) in
  let inhabited = choose shape shape_exists element_exists in
  List.fold_right discharge (hypotheses inhabited) inhabited
