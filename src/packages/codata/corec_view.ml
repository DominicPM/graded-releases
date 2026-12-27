[@@@warning "+4"]

open Kernel

let refuse message = Refusal.refuse ("cofun: " ^ message)

let constant_name term = if Syntax.is_constant term then fst (Syntax.destruct_constant term) else ""

(* The parts of a view at an instance [ty] of its codata. *)
let observation_at (view : Codata_view.t) ty = instantiate (Syntax.type_match view.ty ty []) view.observation

(* A theorem [⊢ ∀xs. l = r] at the arguments [arguments], at the instance of
   its types that makes [l] the term [target]. *)
let instance theorem arguments target =
  let specialised = Logic.specialise_matching_list arguments theorem in
  let left = Syntax.left_side (conclusion specialised) in
  match Syntax.type_match (type_of left) (type_of target) [] with
  | [] -> specialised
  | substitution -> instantiate_type_variables substitution specialised

(* The equations' right sides, by name of the head of their left. *)
let heads theorem = fst (Syntax.strip_applications (Syntax.right_side (snd (Syntax.strip_forall (conclusion theorem)))))

let layer_constructors (view : Codata_view.t) = List.map (fun equation -> constant_name (heads equation)) view.view_constructors

let layer_case (view : Codata_view.t) = constant_name (heads view.case_view)

(* Fresh variables for the fields a branch of a case analysis takes, named
   as the branch binds them where it does. *)
let binders avoid count branch =
  let named = fst (Syntax.strip_abstractions branch) in
  let rec go avoid count ty acc =
    if count = 0 then List.rev acc
    else
      let domain, range = Syntax.destruct_function_type ty in
      let index = List.length acc in
      let name = match List.nth_opt named index with
        | Some bound -> fst (Syntax.destruct_variable bound)
        | None -> "y" ^ string_of_int (index + 1) in
      let variable = variant avoid (make_variable (name, domain)) in
      go (variable :: avoid) (count - 1) range (variable :: acc) in
  go avoid count (type_of branch) []

(* A conversion under [count] abstractions. *)
let rec under count conversion =
  if count = 0 then conversion else Conversion.abstraction_conversion (under (count - 1) conversion)

(* [⊢ head a₁ … aₙ = head b₁ … bₙ] from [⊢ aᵢ = bᵢ]. *)
let congruence head equations = List.fold_left application_congruence (reflexivity head) equations

let eliminators (syntax : Syntax_context.t) =
  List.map (fun (_, (datatype : Datatype_registry.t)) -> constant_name datatype.eliminator.combinator, datatype)
    (Datatype_registry.datatypes syntax.datatypes)

(* [⊢ T.view t = t'], carrying the view through view constructors and the
   branches of case analyses. *)
let push syntax (view : Codata_view.t) =
  let eliminators = eliminators syntax in
  let names = Codata_view.constructor_names view and case = constant_name view.case in
  let rec push term =
    let observation = observation_at view (type_of term) in
    let observed = make_application (observation, term) in
    let head, arguments = Syntax.strip_applications term in
    let name = constant_name head in
    match List.find_index (String.equal name) names with
    | Some index when List.length arguments = Internal_error.nth view.arities index ->
        instance (Internal_error.nth view.view_constructors index) arguments observed
    | Some _ -> reflexivity observed
    | None when name = case && List.length arguments = List.length names + 1 ->
        let unfolded = instance view.case_view arguments term in
        transitivity (application_congruence (reflexivity observation) unfolded)
          (push (Syntax.right_side (conclusion unfolded)))
    | None ->
        match List.assoc_opt name eliminators with
        | Some datatype when List.length arguments = List.length datatype.constructors + 1 ->
            distribute observation observed arguments datatype
        | _ -> reflexivity observed
  (* [⊢ T.view (D.case g₁ … gₖ x) = D.case (λys. t₁') … (λys. tₖ') x], with
     the view carried into each branch. *)
  and distribute observation observed arguments (datatype : Datatype_registry.t) =
    let count = List.length datatype.constructors in
    let branches = List.filteri (fun index _ -> index < count) arguments in
    let scrutinee = Internal_error.nth arguments count in
    let arities = List.map (fun (constructor : Datatype_registry.constructor) -> List.length constructor.arguments)
        datatype.constructors in
    let avoid = free_variables observed in
    let lifted = List.map2 (fun branch arity ->
        let ys = binders avoid arity branch in
        Syntax.make_abstractions (ys, Matching.beta_norm
          (make_application (observation, Syntax.make_applications (branch, ys))))) branches arities in
    let result = type_of observed in
    let eliminator = datatype.eliminator in
    let combinator = Syntax.at_type eliminator.combinator (List.fold_right (fun branch range -> Syntax.make_function_type (type_of branch, range))
        lifted (Syntax.make_function_type (type_of scrutinee, result))) in
    let distributed = Syntax.make_applications (combinator, lifted @ [ scrutinee ]) in
    let eliminations = eliminator.equations in
    let proved =
      Tactics.prove ~bound:(Tactics.joined_grade (datatype.cases :: eliminations))
        (Syntax.make_equation (observed, distributed))
        Tactics.(strip_assume_tac (Logic.specialise_matching scrutinee datatype.cases)
                 >> Reasoner.auto ~ss:(Simp.addsimps Simp.basic_ss eliminations) []) in
    let inward term = push (snd (Syntax.destruct_application term)) in
    let branches = List.map2 (fun branch arity -> under arity inward branch) lifted arities in
    transitivity proved (congruence combinator (branches @ [ reflexivity scrutinee ])) in
  push

(* The term whose view [term] is, undoing {!push}. *)
let pull syntax (view : Codata_view.t) ty =
  let eliminators = eliminators syntax in
  let layers = layer_constructors view and layer_case = layer_case view in
  let observation = constant_name view.observation in
  let substitution = Syntax.type_match view.ty ty [] in
  let constructors = List.map (instantiate substitution) view.constructors in
  let rec pull term =
    let head, arguments = Syntax.strip_applications term in
    let name = constant_name head in
    let branches count arities =
      List.map2 (fun branch arity ->
          let ys, body = Syntax.strip_abstractions branch in
          if List.length ys < arity then refuse "an equation in constructor form could not be read back";
          let outer = List.filteri (fun index _ -> index < arity) ys and inner = List.filteri (fun index _ -> index >= arity) ys in
          Syntax.make_abstractions (outer, pull (Syntax.make_abstractions (inner, body))))
        (List.filteri (fun index _ -> index < count) arguments) arities in
    let rebuild operator branches scrutinee =
      let operator = Syntax.at_type operator (List.fold_right (fun branch range ->
          Syntax.make_function_type (type_of branch, range)) branches (Syntax.make_function_type (type_of scrutinee, ty))) in
      Syntax.make_applications (operator, branches @ [ scrutinee ]) in
    match List.find_index (String.equal name) layers with
    | Some index when List.length arguments = Internal_error.nth view.arities index ->
        Syntax.make_applications (Internal_error.nth constructors index, arguments)
    | _ when name = observation && List.length arguments = 1 -> Internal_error.head arguments
    | _ ->
        match List.assoc_opt name eliminators with
        | Some datatype when List.length arguments = List.length datatype.constructors + 1 ->
            let count = List.length datatype.constructors in
            let scrutinee = Internal_error.nth arguments count in
            let arities = List.map (fun (c : Datatype_registry.constructor) -> List.length c.arguments) datatype.constructors in
            let observed, inner = Syntax.strip_applications scrutinee in
            if name = layer_case && constant_name observed = observation && List.length inner = 1 then
              rebuild view.case (branches count arities) (Internal_error.head inner)
            else rebuild datatype.eliminator.combinator (branches count arities) scrutinee
        | _ -> refuse "an equation in constructor form could not be read back" in
  pull

let observe syntax (spec : Corec_spec.t) =
  let constructor_form (clause : Corec_spec.clause) =
    let head, _ = Syntax.strip_applications clause.left in
    is_variable head && fst (Syntax.destruct_variable head) = Ident.to_string spec.name in
  match List.partition constructor_form spec.clauses with
  | [], _ -> None
  | _ :: _, _ :: _ -> refuse "equations in constructor form and observations cannot be mixed"
  | clauses, [] ->
      let ty = type_of (Internal_error.head clauses).left in
      let codata = match Syntax.as_type ty with
        | Some (name, _) -> Ident.of_string name
        | None -> refuse "an equation in constructor form needs codata declared with constructors" in
      let view = match Codata_view.find syntax.Syntax_context.views codata with
        | Some view -> view
        | None -> refuse ("an equation in constructor form needs codata declared with constructors, which "
                          ^ Ident.to_string codata ^ " is not") in
      let push = push syntax view in
      let observe (clause : Corec_spec.clause) =
        let observation = observation_at view (type_of clause.left) in
        { clause with left = make_application (observation, clause.left);
                      right = Syntax.right_side (conclusion (push clause.right)) } in
      Some ({ spec with clauses = List.map observe clauses }, view)

(* [⊢ t = t'], each observation [T.view u] within [t] carried inward as
   {!push} carries it. A completed equation may observe a value its
   pattern constructs, as [T.view (More x r)] where a clause returns its
   input [r], which reads back as the value and is carried to the layer. *)
let carry syntax (view : Codata_view.t) =
  let push = push syntax view and observation = constant_name view.observation in
  let rec carry term =
    let head, arguments = Syntax.strip_applications term in
    match arguments with
    | [ value ] when constant_name head = observation -> push value
    | _ ->
        if Syntax.is_application term then
          let f, x = Syntax.destruct_application term in
          application_congruence (carry f) (carry x)
        else if Syntax.is_abstraction term then Conversion.abstraction_conversion carry term
        else reflexivity term in
  carry

let restate syntax (view : Codata_view.t) equations =
  let push = push syntax view and carry = carry syntax view in
  List.map (fun equation ->
      let variables, body = Syntax.strip_forall (conclusion equation) in
      let premises, observation = Syntax.strip_implications body in
      let assumed = List.fold_left (fun theorem premise -> Logic.modus_ponens theorem (assume premise))
          (Logic.specialise_list variables equation) premises in
      let left, right = Syntax.destruct_equation observation in
      let value = snd (Syntax.destruct_application left) in
      let written = pull syntax view (type_of value) right in
      let carried = push written and observed = carry right in
      if not (Kernel.alpha_equal (Syntax.right_side (conclusion carried)) (Syntax.right_side (conclusion observed))) then
        refuse "an equation in constructor form could not be restated";
      let equal = transitivity assumed (transitivity observed (Conversion.sym carried)) in
      let stated = Logic.modus_ponens (Logic.specialise_matching_list [ value; written ] view.extensional) equal in
      Logic.generalise_list variables (List.fold_right Logic.discharge premises stated))
    equations
