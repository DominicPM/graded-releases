[@@@warning "+4"]

(** Proof-producing interpretation of relational recursive expressions.
    The compiler supplies syntax and call sites, never trusted theorems. *)
open Kernel
open Syntax
open Conversion
open Logic
open Rewrite
open Recursive_expression

(** Every lookup returns a checked source theorem. The package consequently
    depends on the explicitly imported recursion theory, not a native axiom. *)
type context = {
  environment : Environment.t;
  fact : string -> thm;
  order : term;
  input : term;
  previous : term;
  bound : World.t;
  control : Search_control.t;
  ambient : term list;
  decrease : call -> thm;
}

let apply context name arguments result =
  apply_constant (Environment.signature context.environment) name arguments result

let rel context previous expression output =
  relation (Environment.signature context.environment) previous expression output

(** Check the complete reconstruction, including its assumptions and signature. *)
let prove context assumptions target tactic =
  Search_control.poll context.control;
  let variables = variable_set (context.ambient @ free_variables_of_list (target :: assumptions)) in
  let goal = Tactics.mk_goal ~bound:context.bound ~ctx:variables target in
  let assumed = assume ~context:(Context.of_terms variables) in
  let goal = {goal with Tactics.asl = List.mapi (fun index proposition ->
      string_of_int index, assumed proposition) assumptions} in
  let state = Proof_state.start (Environment.signature context.environment) goal |> Proof_state.apply tactic in
  match Proof_state.goals state with
  | [] -> Proof_state.theorem state
  | remaining ->
      let show = Printer.string_of_term (Printer.options (Environment.syntax context.environment)) in
      Refusal.refuse ("recursion: the expression certificate left an obligation: " ^
                String.concat "\n" (List.map (fun (goal : Tactics.goal) -> show goal.w) remaining))

let unique context expression =
  let variable = variant (context.previous :: context.input :: variables expression @ free_variables context.previous)
      (make_variable ("value", result_type expression)) in
  make_unique_exists (variable, rel context context.previous expression variable)

let predecessor context =
  apply context "Prelude.Recursion.predecessor_function"
    [context.order; context.input; context.previous] prop_type

(** A case theorem is assembled from exactly its constructor branches. Under
    its constructor equation, a branch's statement is the target with the
    case analysis computed on that constructor: both are read after the
    scrutinee is rewritten by the equation, the combinator's equation for the
    constructor applied and beta-reduced, and must then agree. The branches
    are combined with the datatype's checked coverage theorem. *)
let cases context assumptions scrutinee operator branches target branch_proof =
  let constructors = constructors context.environment operator scrutinee in
  let constructor_terms = List.map fst constructors in
  let result = make_type_variable (List.fold_left (fun name _ -> name ^ "'") "ρ"
      (List.filter (fun ty -> String.starts_with ~prefix:"ρ" (destruct_type_variable ty)) (term_type_variables target))) in
  let branch_theorems = List.mapi (fun j ((constructor, _), (variables, expression)) ->
      Search_control.step context.control;
      let equation = make_equation (scrutinee, make_applications (constructor, variables)) in
      let theorem = branch_proof variables equation expression in
      (* The combinator's equation for this constructor, at any result type. *)
      let types = List.map type_of variables in
      let branch_types = List.map (fun c ->
          let fields = Pattern_match.field_types (Pattern_match.arity_of context.environment c) (type_of c) in
          List.fold_right (fun ty r -> make_function_type (ty, r)) fields result) constructor_terms in
      let fs = List.mapi (fun i ty -> make_variable ("f" ^ string_of_int i, ty)) branch_types in
      let xs = List.mapi (fun i ty -> make_variable ("x" ^ string_of_int i, ty)) types in
      let computation = Pattern_match.computation context.environment operator constructor_terms j fs xs result in
      let computation = generalise_list (fs @ xs) computation in
      let read = then_conversion (pure_rewrite_conversion [assumption equation])
          (then_conversion (pure_rewrite_conversion [computation]) beta_normalise_conversion) in
      let stated = read target and proved = read (conclusion theorem) in
      if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
        Internal_error.violated "a case branch does not compute to its certificate";
      let lifted = equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem) in
      generalise_list variables (discharge equation lifted)) (List.combine constructors branches) in
  let coverage = specialise_matching scrutinee (snd (Internal_error.head constructors)) in
  let disjuncts = split_n destruct_disjunction (List.length constructors) (conclusion coverage) in
  let avoid = context.ambient @ free_variables_of_list (target :: assumptions) in
  let branch _ theorem =
    Search_control.step context.control;
    let count = ref 0 and body = ref (conclusion theorem) and scanning = ref true in
    while !scanning do
      Search_control.step context.control;
      match as_exists !body with
      | Some (_, next) -> incr count; body := next
      | None -> scanning := false
    done;
    choose_chain_fresh avoid !count theorem (fun witnesses equation ->
        let constructor = fst (strip_applications (right_side (conclusion equation))) in
        let index = List.find_index (fun (head, _) -> term_equal head constructor) constructors |> Internal_error.expected "the constructor's position" in
        modus_ponens (specialise_list witnesses (Internal_error.nth branch_theorems index)) equation) in
  let combined = disj_elim disjuncts coverage branch 0 in
  prove context assumptions target (Tactics.accept_tac combined)

(** {1 Maps of nested arguments} *)

let beta_normal term = right_side (conclusion (beta_normalise_conversion term))

(** The laws of a map node's container, at its element and result types:
    unique lifting, the lift of a map, the public map's law and the public
    membership's. *)
type map_laws = { relate_unique : thm; related_map : thm; map_law : thm; member_law : thm }

let map_laws (map : map) =
  let nesting = map.nesting in
  let result = result_type map.body in
  let source = [ type_of map.element, to_type_variable nesting.hole ] in
  let both = source @ [ result, to_type_variable nesting.target ] in
  let relate_unique =
    let law = Container.relate_unique nesting.container in
    let relation = Internal_error.head (fst (strip_forall (conclusion law))) in
    let element = fst (destruct_function_type (snd (destruct_function_type (type_of relation)))) in
    instantiate_type_variables (source @ [ result, to_type_variable element ]) law in
  { relate_unique; related_map = instantiate_type_variables both nesting.related_map;
    map_law = instantiate_type_variables both nesting.map_law;
    member_law = instantiate_type_variables source nesting.member_law }

(** [Γ, Δ ⊢ φ] from [Γ, membership[x] ⊢ φ] and [stored : Δ ⊢ contents value
    position x]: the stored value is a member, by the public membership's
    law. *)
let discharge_stored (map : map) laws theorem x position stored =
  let law = specialise_list [ x; map.value ] laws.member_law in
  let semantic = right_side (conclusion law) in
  let variable, body = destruct_exists semantic in
  let stored = Conversion_proof.by_normal (substitute [ position, to_variable variable ] body) stored in
  let member = equality_modus_ponens (sym law) (exists semantic position stored) in
  let membership = substitute [ x, to_variable map.element ] map.membership in
  modus_ponens (discharge membership theorem) (Conversion_proof.by_normal membership member)

(** The quantified variables of a statement, renamed apart from [avoid],
    and its body at them. *)
let apart avoid statement =
  let variables, body = strip_forall statement in
  let renamed = List.fold_left (fun renamed v -> renamed @ [ variant (renamed @ avoid) v ]) [] variables in
  renamed, substitute (List.combine renamed (List.map to_variable variables)) body

(** [⊢ related R value other = related S value other] for the lifted
    relations [R] and [S] of a map node from [agree x y : Γ ⊢ R' x y =
    S' x y], where [R x y] and [S x y] beta-reduce to [R' x y] and
    [S' x y], at each stored value [x] and result [y]; when [stored],
    [agree] may assume the membership of [x], which the stored value
    discharges. *)
let lifted_congruence (map : map) laws ~avoid ~stored ~left ~right agree =
  let transfer source target forward =
    let shape, points = conjunct_pair (assumption source) in
    let variables, body = apart (avoid @ free_variables_of_list [ source; target ]) (snd (destruct_conjunction target)) in
    let premise, conclusion_term = destruct_implication body in
    let position, x, y = match variables with
      | [ position; x; y ] -> position, x, y
      | _ -> Internal_error.violated "a lifted relation of another form" in
    let held = modus_ponens (specialise_list variables points) (assumption premise) in
    let equation = agree x y in
    let equation = if stored then discharge_stored map laws equation x position (left_conjunct (assumption premise))
      else equation in
    let equation = if forward then equation else sym equation in
    let moved = equality_modus_ponens equation (Conversion_proof.by_normal (left_side (conclusion equation)) held) in
    let points = generalise_list variables (discharge premise (Conversion_proof.by_normal conclusion_term moved)) in
    discharge source (conj shape points) in
  implication_antisymmetry_rule (transfer left right true) (transfer right left false)

(** [⊢ target] from [theorem], the two the same once their local
    definitions are computed and beta-normal. *)
let unfolding signature target theorem =
  let unfold = then_conversion (Local_definition.unfold signature) beta_normalise_conversion in
  let stated = unfold target and proved = unfold (conclusion theorem) in
  if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
    Internal_error.violated "a local definition does not unfold to its statement";
  equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem)

(** A theorem about a local definition's body, its variable free, at the
    bound value: once unfolded, the theorem about the local definition. *)
let at_bound (local : local) theorem = instantiate_theorem [ local.bound, to_variable local.variable ] theorem

(** The local definition's equation [x = v], the guard of the calls of
    its body. *)
let local_guard (local : local) = make_equation (local.variable, local.bound), Some local.variable

(** [⊢ target] about a local definition from [theorem] about its body under
    its equation: at the bound value the equation holds by reflexivity. *)
let let_certificate context (local : local) target theorem =
  let theorem = at_bound local (discharge (fst (local_guard local)) theorem) in
  let theorem = modus_ponens theorem (reflexive local.bound) in
  unfolding (Environment.signature context.environment) target theorem

(** Totality follows the expression tree. Binding uses constructive unique
    composition; function-valued results use unique choice under the binder. *)
let total context expression =
  let previous = predecessor context in
  let rec visit variables guards expression =
    Search_control.step context.control;
    let context = {context with ambient = variables @ context.ambient} in
    let target = unique context expression in
    match expression with
    | Return value -> specialise_matching value (context.fact "Prelude.UniqueChoice.unique_equal")
    | Call (argument, _) ->
        let decrease = context.decrease {argument; variables; guards = relevant guards [argument]} in
        let theorem = specialise_matching_list [context.order; context.input; context.previous; argument]
            (context.fact "Prelude.Recursion.predecessor_function_dest") in
        modus_ponens (modus_ponens theorem (assumption previous)) decrease
    | Bind (variable, first, body) ->
        let output = variant (variable :: free_variables target) (make_variable ("value", result_type body)) in
        let p = make_abstraction (variable, rel context context.previous first variable) in
        let q = make_abstractions ([variable; output], rel context context.previous body output) in
        let theorem = beta_rule (specialise_matching_list [p; q] (context.fact "Prelude.UniqueChoice.unique_bind")) in
        let first_proof = visit variables guards first in
        let second_proof = visit (variables @ [variable]) guards body in
        let second_proof = generalise variable (discharge (rel context context.previous first variable) second_proof) in
        modus_ponens (modus_ponens theorem first_proof) second_proof
    | Lambda (variable, body) ->
        let output = variant (variable :: free_variables target) (make_variable ("value", result_type body)) in
        let predicate = make_abstractions ([variable; output], rel context context.previous body output) in
        let theorem = beta_rule (specialise_matching predicate (context.fact "Prelude.UniqueChoice.unique_function")) in
        modus_ponens theorem (generalise variable (visit (variables @ [variable]) guards body))
    | Cases (scrutinee, operator, _, branches) ->
        cases context (previous :: List.map fst guards) scrutinee operator branches target
          (fun fields equation branch -> visit (variables @ fields) (guards @ [equation, None]) branch)
    | Map map ->
        (* A unique result at each stored value lifts to a unique related
           value of the container. *)
        let laws = map_laws map in
        let body = visit (variables @ [map.element]) (guards @ [map.membership, Some map.element]) map.body in
        let law = specialise_list [ lifted (rel context context.previous) map; map.value ] laws.relate_unique in
        let premise, _ = destruct_implication (conclusion law) in
        let avoid = context.ambient @ free_variables_of_list (premise :: conclusion body :: hypotheses body) in
        let stored_variables, stored_body = apart avoid premise in
        let position, x = match stored_variables with
          | [ position; x ] -> position, x
          | _ -> Internal_error.violated "a unique lifting of another form" in
        let stored, unique = destruct_implication stored_body in
        let instance = instantiate_theorem [ x, to_variable map.element ] body in
        let instance = discharge_stored map laws instance x position (assumption stored) in
        let premise_proof = generalise_list stored_variables (discharge stored (Conversion_proof.by_normal unique instance)) in
        Conversion_proof.by_normal target (modus_ponens law premise_proof)
    | Let local ->
        let_certificate context local target
          (visit (variables @ [local.variable]) (guards @ [local_guard local]) local.within)
  in
  visit [] [] expression

(** [⊢ left = right] by congruence, the two terms agreeing except where
    one of the [facts], [⊢ ∀v. a = b] read at its own bound variable,
    equates them. The facts' variables are the binders of the terms, so
    each is used as stated. *)
let congruence facts left right =
  let facts = List.map (fun fact -> specialise_list (fst (strip_forall (conclusion fact))) fact) facts in
  let rec go left right =
    if alpha_equal left right then reflexive left
    else match List.find_opt (fun fact -> alpha_equal (left_side (conclusion fact)) left && alpha_equal (right_side (conclusion fact)) right) facts with
      | Some fact -> fact
      | None ->
          (* Expressions of different forms cannot be related. *)
          match[@warning "-4"] left, right with
          | Application (f, x, _), Application (g, y, _) -> application_congruence (go f g) (go x y)
          | Abstraction (v, b, _), Abstraction (w, c, _) when term_equal (var_term v) (var_term w) -> abstraction_congruence (var_term v) (go b c)
          | _ -> Internal_error.violated "relational expressions that differ other than by their facts" in
  go left right

(** [⊢ (∃v. v = a ∧ q) = q[a/v]], for [a] free of [v]. *)
let one_point existential =
  let variable, body = destruct_exists existential in
  let equation, rest = destruct_conjunction body in
  let value = right_side equation in
  let instance = substitute [value, to_variable variable] rest in
  let forward =
    let witness = assumption body in
    let at, holds = conjunct_pair witness in
    choose variable (assumption existential) (substitution_rule [at] holds) in
  let backward = exists existential value (conj (reflexive value) (assumption instance)) in
  implication_antisymmetry_rule (discharge existential forward) (discharge instance backward)

(** [⊢ (∀v. f v = b) = (f = λv. b)]: extensionality. *)
let extensionality universal =
  let variable, body = destruct_forall universal in
  let applied, value = destruct_equation body in
  let f = operator applied in
  let abstraction = make_abstraction (variable, value) in
  let equal = make_equation (f, abstraction) in
  let forward = transitivity (sym (Schemas.eta f)) (abstraction_congruence variable (specialise variable (assumption universal))) in
  let backward = generalise variable (transitivity (apply_to_theorem (assumption equal) variable) (beta_conversion (make_application (abstraction, variable)))) in
  implication_antisymmetry_rule (discharge universal forward) (discharge equal backward)

(** The theorem, restated with the target's bound variable names. *)
let stated target theorem =
  if not (alpha_equal (conclusion theorem) target) then Internal_error.violated "a relational certificate proved another statement";
  equality_modus_ponens (alpha (conclusion theorem) target) theorem

(** Locality is congruence of relational expressions. Only call nodes use the
    relation-specific agreement hypothesis; their decrease proof licenses it. *)
let local context other expression =
  let z = variant (free_variables other @ free_variables context.previous) (make_variable ("argument", type_of context.input)) in
  let _, value_type = destruct_function_type (type_of context.previous) in
  let value_type, _ = destruct_function_type value_type in
  let v = variant [z] (make_variable ("value", value_type)) in
  let agreement = make_iterated_forall ([z; v], make_implication
      (make_applications (context.order, [z; context.input]),
       make_equation (make_applications (context.previous, [z; v]), make_applications (other, [z; v])))) in
  let rec visit variables guards expression output =
    Search_control.step context.control;
    let context = {context with ambient = variables @ context.ambient} in
    let left = rel context context.previous expression output in
    let right = rel context other expression output in
    let target = make_equation (left, right) in
    let assumptions = agreement :: List.map fst guards in
    let congruence facts = stated target (congruence facts left right) in
    match expression with
    | Return _ -> reflexive left
    | Call (argument, _) ->
        modus_ponens (specialise_list [argument; output] (assumption agreement))
          (context.decrease {argument; variables; guards = relevant guards [argument]})
    | Bind (variable, first, body) ->
        let first = generalise variable (visit variables guards first variable) in
        let body = generalise variable (visit (variables @ [variable]) guards body output) in
        congruence [first; body]
    | Lambda (variable, body) ->
        congruence [generalise variable (visit (variables @ [variable]) guards body (make_application (output, variable)))]
    | Cases (scrutinee, operator, _, branches) ->
        cases context assumptions scrutinee operator branches target
          (fun fields equation branch -> visit (variables @ fields) (guards @ [equation, None]) branch output)
    | Map map ->
        (* The lifted relations agree, the body's agreeing at each stored
           value, where its calls decrease. *)
        let laws = map_laws map in
        let image = variant (Recursive_expression.variables (Map map) @ free_variables_of_list [ left; right ])
            (make_variable ("image", result_type map.body)) in
        let body = visit (variables @ [map.element]) (guards @ [map.membership, Some map.element]) map.body image in
        let avoid = context.ambient @ free_variables_of_list (conclusion body :: hypotheses body) in
        stated target (lifted_congruence map laws ~avoid ~stored:true ~left ~right (fun x y ->
            instantiate_theorem [ x, to_variable map.element; y, to_variable image ] body))
    | Let local ->
        let_certificate context local target
          (visit (variables @ [local.variable]) (guards @ [local_guard local]) local.within output)
  in
  let output = variant (variables expression @ free_variables agreement) (make_variable ("result", result_type expression)) in
  generalise output (visit [] [] expression output), agreement

(** Interpreting calls by a total function recovers the original term. This
    certificate relates the recursion theorem to the user's source equations. *)
let graph context function_ expression =
  let signature = Environment.signature context.environment in
  let argument_type, result = destruct_function_type (type_of function_) in
  let argument = variant (free_variables function_) (make_variable ("argument", argument_type)) in
  let output = variant (argument :: free_variables function_) (make_variable ("result", result)) in
  let previous = make_abstractions ([argument; output], make_equation (output, make_application (function_, argument))) in
  let rec visit locals guards expression output =
    Search_control.step context.control;
    let context = {context with ambient = locals @ context.ambient} in
    let left = right_side (conclusion (beta_normalise_conversion (rel context previous expression output))) in
    let right = make_equation (output, value signature function_ expression) in
    let target = make_equation (left, right) in
    match expression with
    | Return _ | Call _ -> reflexive left
    | Bind (variable, first, body) ->
        (* The bound value is the first expression's, by its own fact. *)
        let first_value = value signature function_ first and body_value = value signature function_ body in
        let pointed = make_exists (variable, make_conjunction (make_equation (variable, first_value), make_equation (output, body_value))) in
        let facts = [generalise variable (visit locals guards first variable);
                     generalise variable (visit (locals @ [variable]) guards body output)] in
        stated target (transitivity (congruence facts left pointed) (one_point pointed))
    | Lambda (variable, body) ->
        let pointwise = make_forall (variable, make_equation (make_application (output, variable), value signature function_ body)) in
        let facts = [generalise variable (visit (locals @ [variable]) guards body (make_application (output, variable)))] in
        stated target (transitivity (congruence facts left pointwise) (extensionality pointwise))
    | Cases (scrutinee, operator, _, branches) ->
        cases context guards scrutinee operator branches target
          (fun fields equation branch -> visit (locals @ fields) (guards @ [equation]) branch output)
    | Map map ->
        (* The lifted relation of the body's graph is the lifted equation
           with the body's value, which relates a value to its map alone. *)
        let laws = map_laws map in
        let element_type = type_of map.element in
        let image = variant (Recursive_expression.variables (Map map) @ free_variables_of_list [ left; output; function_ ])
            (make_variable ("image", result_type map.body)) in
        let body = visit (locals @ [map.element]) guards map.body image in
        let lifted_graph = Datatype_registry.related map.nesting ~element:element_type
            (Recursive_expression.lifted (rel context previous) map) map.value output in
        let mapped_function = make_abstraction (map.element, value signature function_ map.body) in
        let equal = make_abstractions ([ map.element; image ],
                                       make_equation (image, make_application (mapped_function, map.element))) in
        let lifted_equal = Datatype_registry.related map.nesting ~element:element_type equal map.value output in
        let avoid = context.ambient @ free_variables_of_list (conclusion body :: hypotheses body) in
        let to_equal = lifted_congruence map laws ~avoid ~stored:false ~left:lifted_graph ~right:lifted_equal (fun x y ->
            instantiate_theorem [ x, to_variable map.element; y, to_variable image ] body) in
        let public = specialise_list [ mapped_function; map.value ] laws.map_law in
        let mapped = right_side (conclusion public) in
        (* The map's value is related, and it is the only related value. *)
        let related_mapped =
          let law = specialise_list [ equal; mapped_function; map.value ] laws.related_map in
          let premise, _ = destruct_implication (conclusion law) in
          let stored_variables, stored_body = strip_forall premise in
          let stored, holds = destruct_implication stored_body in
          let reflexivity = reflexive (beta_normal (make_application (mapped_function, Internal_error.nth stored_variables 1))) in
          modus_ponens law (generalise_list stored_variables (discharge stored (Conversion_proof.by_normal holds reflexivity))) in
        let at_mapped = substitute [ mapped, to_variable output ] lifted_equal in
        let related_mapped = Conversion_proof.by_normal at_mapped related_mapped in
        let equation = make_equation (output, mapped) in
        let backward =
          discharge equation (equality_modus_ponens (sym (substitution_conversion [ assumption equation ] lifted_equal)) related_mapped) in
        let forward =
          let law = specialise_list [ equal; map.value ] laws.relate_unique in
          let premise, _ = destruct_implication (conclusion law) in
          let stored_variables, stored_body = strip_forall premise in
          let stored, unique = destruct_implication stored_body in
          let point = specialise_matching (make_application (mapped_function, Internal_error.nth stored_variables 1))
              (context.fact "Prelude.UniqueChoice.unique_equal") in
          let unique_related = modus_ponens law
              (generalise_list stored_variables (discharge stored (Conversion_proof.by_normal unique point))) in
          let same = specialise_list [ output; mapped ] (uniqueness unique_related) in
          let both, _ = destruct_implication (conclusion same) in
          let first, second = destruct_conjunction both in
          discharge lifted_equal (modus_ponens same (conj (Conversion_proof.by_normal first (assumption lifted_equal))
                                                         (Conversion_proof.by_normal second related_mapped))) in
        let to_mapped = implication_antisymmetry_rule forward backward in
        let to_public = application_congruence (reflexive (operator equation)) (sym public) in
        Conversion_proof.by_normal target (transitivity to_equal (transitivity to_mapped to_public))
    | Let local ->
        let_certificate context local target (visit (locals @ [local.variable]) guards local.within output)
  in
  let output = variant (variables expression @ free_variables function_ @ free_variables context.input) (make_variable ("value", result_type expression)) in
  generalise output (visit [] [] expression output)
