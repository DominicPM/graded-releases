[@@@warning "+4"]

(** Conservative definitions from well-founded recursive equations. *)
open Kernel
open Syntax
open Conversion
open Logic
open Rewrite
open Recursive_expression

type analysis = {
  signature : signature;
  compiled : Pattern_match.t;
  spec : Definition_spec.t;
  parameters : term list;
  arguments : term list;
  input : term;
  projections : term list;
  columns : term list;
  previous : term;
  expression : Recursive_expression.t;
  calls : Recursive_expression.call list;
}

type prepared = {
  compiled : Pattern_match.t;
  spec : Definition_spec.t;
  parameters : term list;
  arguments : term list;
  input : term;
  projections : term list;
  order : term;
  previous : term;
  expression : Recursive_expression.t;
  calls : Recursive_expression.call list;
  obligation : term;
}

type result = {
  equations : thm;
  simps : thm list;
  induction : thm;
  cases : thm;
  case_names : string list;
  unique : thm;
}

let implication premises conclusion = List.fold_right (fun p q -> make_implication (p, q)) premises conclusion

(** The binders a call's decrease depends on: those its argument or guards
    mention. The others would be quantified vacuously, and a vacuous
    quantifier over a type that may be empty says nothing to use. *)
let relevant (call : Recursive_expression.call) =
  List.filter (fun v -> is_free_in v call.argument || List.exists (is_free_in v) call.guards) call.variables

(** Preserve the user's initial quantifier order, then bind the remaining
    pattern variables in argument order. *)
let clause_variables (clause : Definition_spec.clause) =
  let initial = List.map make_variable clause.quantified in
  let all = List.map make_variable (List.concat_map Definition_spec.pattern_variables clause.arguments) in
  initial @ List.filter (fun variable -> not (term_member variable initial)) all

let equations_for spec function_ =
  let original = make_variable (Ident.to_string spec.Definition_spec.name, spec.signature) in
  List.map (fun (clause : Definition_spec.clause) ->
      make_iterated_forall (clause_variables clause,
        make_equation (make_applications (function_, List.map Definition_spec.pattern_term clause.arguments),
               substitute [function_, to_variable original] clause.body))) spec.clauses |> make_conjunctions

(** Read-only analysis validates direct callers as well as parsed source.
    The equations are compiled into one case tree over the arguments, which
    becomes the single variable equation the recursion certifies. *)
let analyse_compiled environment ?control ?resolve ~tuple ?(parameters = []) (source : Definition_spec.t) compiled =
  let module T = (val tuple : Tuple.S) in
  let control = Search_control.resolve control in
  Search_control.poll control;
  let signature = Environment.signature environment in
  let first = Internal_error.head source.clauses in
  let arity = List.length first.arguments in
  if arity > 512 then Search_control.exceeded "recursive function arity exceeds 512";
  let count = List.length source.context + List.length parameters in
  let prefix = Pattern_match.fixed_parameters ~package:"recursion" ~count source in
  if not (List.equal term_equal (List.filteri (fun index _ -> index >= List.length source.context) prefix) parameters) then
    Refusal.refuse "recursion: the equations' fixed parameters are not the ones given";
  let (compiled : Pattern_match.t) = compiled ~prefix:count in
  let body = Pattern_match.term_of environment compiled.result (fun i -> compiled.leaves.(i).body) compiled.tree in
  let spec = {source with clauses = [{Definition_spec.quantified = [];
                                       arguments = List.map (fun c -> Definition_spec.Variable (destruct_variable c)) compiled.columns; body}]} in
  let first = Internal_error.head spec.clauses in
  let types = List.filteri (fun i _ -> i >= count) first.arguments
    |> List.map (fun pattern -> type_of (Definition_spec.pattern_term pattern)) in
  if types = [] then Refusal.refuse "recursion: expected an explicit argument";
  let function_ = make_variable (Ident.to_string spec.name, spec.signature) in
  let avoid = function_ :: prefix @ Function_induction.tree_variables compiled in
  let arguments = List.mapi (fun i ty -> variant avoid (make_variable ("argument" ^ string_of_int i, ty))) types in
  let input = variant (arguments @ avoid) (make_variable ("input", T.tuple_type types)) in
  let projections = T.projections (List.length types) input in
  let columns = List.filteri (fun i _ -> i >= count) compiled.columns in
  let substitutions = List.combine projections (List.map to_variable columns) in
  let expression = compile environment ?resolve ~control ~tuple ~function_ ~arity ~parameters:prefix
      (substitute substitutions body) in
  let pending = ref [expression, 0] in
  while !pending <> [] do
    Search_control.step control;
    match !pending with
    | [] -> ()
    | (expression, depth) :: rest ->
        if depth > 512 then Search_control.exceeded "recursive certificate depth exceeds 512";
        pending := rest;
        (match expression with
         | Return _ | Call _ -> ()
         | Bind (_, first, body) -> pending := (first, depth + 1) :: (body, depth + 1) :: !pending
         | Lambda (_, body) -> pending := (body, depth + 1) :: !pending
         | Cases (_, _, _, branches) ->
             pending := List.map (fun (_, body) -> body, depth + 1) branches @ !pending
         | Map map -> pending := (map.body, depth + 1) :: !pending
         | Let local -> pending := (local.within, depth + 1) :: !pending)
  done;
  let previous = variant (input :: arguments @ avoid) (make_variable ("previous", make_function_type (type_of input, make_function_type (type_of first.body, prop_type)))) in
  let calls = calls environment expression in
  {signature; compiled; spec; parameters = prefix; arguments; input; projections; columns; previous; expression; calls}

let analyse environment ?control ?resolve ~tuple ?(parameters=[]) source =
  Definition.validate environment source;
  analyse_compiled environment ?control ?resolve ~tuple ~parameters source
    (fun ~prefix -> Pattern_match.compile environment ~prefix source)

let analyse_match environment ?control ?resolve ~tuple ?(parameters=[]) source =
  Match_validate.validate (Environment.syntax environment) source;
  analyse_compiled environment ?control ?resolve ~tuple ~parameters (Match_spec.metadata source)
    (fun ~prefix -> Pattern_match.compile_match (Environment.syntax environment) ~prefix source)

let prepare ?(describe = fun _ -> None) (analysis : analysis) ~order =
  let {signature; compiled; spec; parameters; arguments; input; projections; previous; expression; calls; _} = analysis in
  let order = right_side (conclusion (beta_normalise_conversion order)) in
  let expected = make_function_type (type_of input, make_function_type (type_of input, prop_type)) in
  if not (type_equal (type_of order) expected) then Refusal.refuse "recursion: the relation must compare tuples of explicit arguments";
  (match List.filter (fun v -> not (term_member v parameters)) (free_variables order) with
   | [] -> ()
   | unfixed ->
       let one = List.compare_length_with unfixed 1 = 0 in
       Refusal.refuse (Printf.sprintf "recursion: the relation mentions %s, which %s neither %s nor %s in scope%s"
                   (String.concat ", " (List.map (fun v -> fst (destruct_variable v)) unfixed))
                   (if one then "is" else "are") (if one then "a fixed parameter" else "fixed parameters")
                   (if one then "a constant" else "constants")
                   (String.concat "" (List.filter_map (fun v -> Option.map (( ^ ) "; ") (describe v)) unfixed))));
  let founded = apply_constant signature "Prelude.WellFounded.well_founded" [order] prop_type in
  let conditions = List.map (fun call -> make_iterated_forall (input :: relevant call,
      implication call.guards (make_applications (order, [call.argument; input])))) calls in
  let obligation = make_iterated_forall (parameters, make_conjunctions (founded :: conditions)) in
  {compiled; spec; parameters; arguments; input; projections; order; previous; expression; calls; obligation}

let obligation prepared = prepared.obligation

(** [⊢ (λx₁ … xₙ. f x₁ … xₙ) = f], by eta once for each binder. *)
let rec eta_all f = function
  | [] -> reflexive f
  | v :: rest -> transitivity (abstraction_congruence v (eta_all (make_application (f, v)) rest)) (Schemas.eta f)

let arguments_conversion conv term =
  let head, arguments = strip_applications term in
  List.fold_left (fun th argument -> application_congruence th (conv argument)) (reflexive head) arguments

(** What an expression's variable stands for at a leaf: a field of the
    tree, or the value of an intermediate result. The tree's fields and the
    expression's variables are named independently, so one may share
    another's name: a field is read through the leaf's path alone, and a
    value through the expression's variables before it. *)
type split = Field of term | Value of term

(** Each leaf's part of the expression the definition compiled to. The body
    compiled was the tree's term, so each split of the tree became a case
    analysis with a branch for each of its constructors, unless no call lies
    below it. For each leaf: the expression's variables for the splits above
    it, paired with the tree's fields or the results' values; the leaf's
    sub-expression; and the number of calls before it, in the order
    {!Recursive_expression.calls} numbers the termination obligation's. *)
let leaf_expressions environment ~value_of (compiled : Pattern_match.t) expression =
  let count expression = List.length (calls environment expression) in
  let rec walk tree expression splits evaluations (found, before) =
    (* Only a matching tree and expression go further. *)
    match[@warning "-4"] (tree, expression) with
    | Pattern_match.Leaf i, _ ->
        ((i, evaluations @ [ (splits, expression, before) ]) :: found, before + count expression)
    | Test _, Bind (variable, first, body) ->
        let evaluation = (splits, first, before) in
        let value = value_of first in
        walk tree body
          (splits @ [ (variable, Value value) ])
          (evaluations @ [ evaluation ])
          (found, before + count first)
    | (Split split | Test split), Cases (_, _, _, branches)
      when List.length branches = List.length split.branches ->
        List.fold_left2
          (fun state (branch : Pattern_match.branch) (variables, body) ->
            walk branch.subtree body (splits @ List.combine variables (List.map (fun field -> Field field) branch.fields))
              evaluations state)
          (found, before) split.branches branches
    | (Split _ | Test _), _ ->
        if count expression <> 0 then
          Internal_error.violated "a split of the case tree was not compiled to a case analysis";
        ( List.map
            (fun i -> (i, evaluations @ [ (splits, expression, before) ]))
            (Pattern_match.leaves_of tree)
          @ found,
          before )
  in
  fst (walk compiled.tree expression [] [] ([], 0))

(** The variables a relational expression binds to intermediate results,
    each with the expression whose result it is. *)
let bindings expression =
  let rec go expression found = match expression with
    | Return _ | Call _ -> found
    | Bind (variable, first, body) -> go body (go first ((variable, first) :: found))
    | Lambda (_, body) -> go body found
    | Cases (_, _, _, branches) -> List.fold_left (fun found (_, body) -> go body found) found branches
    | Map map -> go map.body found
    | Let local -> go local.within found in
  go expression []

(** Functional induction for a well-founded definition: well-founded
    induction on the tuples of the arguments, with each induction hypothesis
    justified by the termination certificate's decrease for its call.

    A leaf's induction hypotheses are its calls as {!Recursive_expression.sites}
    reads them, and the obligation's decreases are the calls of the
    expression, read in the same order; so the [k]th hypothesis of a leaf
    is justified by the [k]th decrease under it, and its variables are
    instantiated by what they stand for at the leaf: a split variable by the
    tree's field along the leaf's path, a binder by the hypothesis's own,
    and an intermediate result by its value, the constant's call for a
    call. *)
let functional_induction environment ~tuple ~fact ~(compiled : Pattern_match.t) ~constant ~order ~founded ~decreases ~input
    ~expression ~leaves =
  let module T = (val tuple : Tuple.S) in
  let pairs = pure_rewrite_conversion [T.Product.fst_pair; T.Product.snd_pair] in
  let normalise = then_conversion beta_normalise_conversion pairs in
  let reduce = T.projection_conversion in
  let count = List.length compiled.prefix in
  let original = compiled.function_ in
  let signature = Environment.signature environment in
  let predicate, explicit, premises, hypotheses = Function_induction.rule_statement environment compiled ~constant leaves in
  let assumed = List.map (fun (p : Function_induction.premise) -> assumption p.presented) premises in
  let premise_of i = List.find (fun ((p : Function_induction.premise), _) -> p.leaf = i) (List.combine premises assumed) in
  let types = List.map type_of explicit in
  let q_body y = make_applications (predicate, T.projections (List.length types) y) in
  let avoid = predicate :: input :: Function_induction.tree_variables compiled in
  let y = variant avoid (make_variable ("y", type_of input)) in
  let related a b = make_applications (order, [a; b]) in
  let tuple_value = make_abstraction (input, make_applications (constant, compiled.prefix @ T.projections (List.length types) input)) in
  let parts = leaf_expressions environment ~value_of:(value signature tuple_value) compiled expression in
  (* [⊢ φ] from [⊢ ψ], the two being equal once beta-reduced and projected. *)
  let transfer target theorem =
    let stated = normalise target and proved = normalise (conclusion theorem) in
    if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
      Internal_error.violated "a decrease of the termination proof does not instantiate to its induction hypothesis";
    equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem) in
  (* [⊢ R (tuple c) (tuple e)] under the hypothesis's guards, for the
     [position]th call of leaf [i]. *)
  let decrease i position (site : Recursive_expression.site) guards e c =
    let leaf = compiled.leaves.(i) in
    let rec select position = function
      | [] -> Internal_error.violated "an induction hypothesis has no evaluation site"
      | (splits,part,before)::rest ->
          let local=calls environment part in
          if position<List.length local then splits,part,before,position,Internal_error.nth local position
          else select (position-List.length local) rest in
    let splits,part,before,position,local=select position (List.assoc i parts) in
    let call,theorem=Internal_error.nth decreases (before+position) in
    let inner = List.filteri (fun index _ -> index >= List.length splits) call.variables in
    if not (List.equal term_equal inner local.variables) then
      Internal_error.violated "the obligation's call is not the leaf's";
    let results = bindings part in
    let rec assign values binders = function
      | [] -> if binders <> [] then Internal_error.violated "a hypothesis has binders its call does not"; values
      | variable :: rest ->
          match assoc_term variable results with
          | Some first ->
              (* The result's value reads the columns of the input, as the
                 splits' fields do, which the leaf's arguments instantiate. *)
              let value = substitute ((T.tuple e, to_variable input) :: List.map (fun (v, value) -> value, to_variable v) values)
                  (value signature tuple_value first) in
              assign ((variable, right_side (conclusion (normalise value))) :: values) binders rest
          | None ->
              match binders with
              | binder :: binders -> assign ((variable, binder) :: values) binders rest
              | [] -> Internal_error.violated "a call has binders its hypothesis does not" in
    let initial = List.fold_left (fun values (v, split) ->
        let at_leaf = match split with
          | Field field -> Pattern_match.apply_path leaf.path field
          | Value value ->
              let substitutions = List.map (fun (v, value) -> value, to_variable v) values in
              Pattern_match.apply_path leaf.path (substitute ((T.tuple e, to_variable input) :: substitutions) value) in
        values @ [ v, right_side (conclusion (normalise at_leaf)) ]) [] splits in
    let values = assign initial site.binders inner in
    let value_of v = match assoc_term v values with Some value -> value | None -> v in
    let instance = specialise_list (T.tuple e :: List.map value_of (relevant call)) theorem in
    (* The splits' guards hold by reflexivity at the leaf; the guards within
       its right side are the hypothesis's own. *)
    let path = List.length call.guards - List.length local.guards in
    let rec discharge index theorem guards =
      if index = List.length call.guards then theorem
      else
        let antecedent, _ = destruct_implication (conclusion theorem) in
        if index < path then
          let left, _ = destruct_equation (right_side (conclusion (normalise antecedent))) in
          let fact=if alpha_equal left (right_side (right_side (conclusion (normalise antecedent)))) then reflexive left
            else assumption (right_side (conclusion (normalise antecedent))) in
          discharge (index + 1) (modus_ponens theorem (transfer antecedent fact)) guards
        else match List.find_opt(fun guard ->
            alpha_equal (right_side(conclusion(normalise antecedent))) (right_side(conclusion(normalise(conclusion guard))))) guards with
          | Some guard -> discharge (index+1) (modus_ponens theorem (transfer antecedent guard)) guards
          | None -> Internal_error.violated "a call has guards its hypothesis does not" in
    transfer (related (T.tuple c) (T.tuple e)) (discharge 0 instance guards) in
  let phi = make_implication (make_forall (y, make_implication (related y (T.tuple explicit), q_body y)), make_applications (predicate, explicit)) in
  let step = Pattern_match.cases_over (Pattern_match.map_tree(substitute[constant,to_variable original]) compiled.tree) phi (fun i phi_i ->
      let premise, assumed = premise_of i in
      let instance = specialise_list premise.variables assumed in
      let antecedent, _ = destruct_implication phi_i in
      let wih = assumption antecedent in
      let leaf = compiled.leaves.(i) in
      let e = List.filteri (fun index _ -> index >= count) leaf.arguments in
      let closed = Function_induction.close premise instance (fun site hypothesis ->
          let position = Internal_error.expected "the position" (List.find_index (fun (other, _) -> other == site) premise.hypotheses) in
          Function_induction.hypothesis hypothesis (fun guards _ ->
              let c = List.map (substitute [constant, to_variable original]) site.arguments in
              let d = decrease i position site guards e c in
              conversion_rule (arguments_conversion reduce) (modus_ponens (specialise (T.tuple c) wih) d))) in
      discharge antecedent closed) in
  let x = input in
  let predicate_of_tuples = make_abstraction (x, q_body x) in
  let wf = beta_rule (specialise_matching_list [order; predicate_of_tuples] (fact "Prelude.WellFounded.induction")) in
  let at_x = instantiate_theorem (List.combine (T.projections (List.length types) x) (List.map to_variable explicit)) step in
  let z = variant (x :: avoid) (make_variable ("z", type_of x)) in
  let template = make_implication (make_forall (y, make_implication (related y z, q_body y)), q_body x) in
  let congruence = apply_to_term (make_abstraction (z, template)) (T.tuple_eta (List.length types) x) in
  let unfolded = transitivity (sym (beta_conversion (left_side (conclusion congruence)))) (transitivity congruence (beta_conversion (right_side (conclusion congruence)))) in
  let step_x = equality_modus_ponens unfolded at_x in
  (* Specialising the induction principle beta-reduces the order's
     applications, which an abstraction such as [λa b. b = Suc a] changes;
     the step is reduced to match. *)
  let all = modus_ponens (modus_ponens wf founded) (beta_rule (generalise x step_x)) in
  let final = conversion_rule (arguments_conversion reduce) (specialise (T.tuple explicit) all) in
  generalise predicate (Function_induction.discharge_premises hypotheses premises
                   (Function_induction.generalise_conclusion compiled explicit final))

(** [⊢ goal] from a certificate of what [definition] unfolds [goal] to.
    Unfolding beta-reduces the order wherever the definition applies it,
    which changes the statement when the order is written as an abstraction,
    as [λa b. b = Suc a] is; the certificate applies it unreduced, so both
    are compared in beta-normal form. *)
let fold_step definition goal certificate =
  let unfolded = then_conversion (pure_rewrite_conversion [definition]) beta_normalise_conversion goal in
  equality_modus_ponens (sym unfolded) (beta_rule certificate)

(** Assemble a checked recursive function before extending the signature. *)
let finish environment ?control ?(simp = true) ~tuple ~fact ~bound prepared termination =
  let module T = (val tuple : Tuple.S) in
  let control = Search_control.resolve control in
  Search_control.poll control;
  Environment.transaction environment (fun () ->
      let signature = Environment.signature environment in
      let checked = Proof_state.certify signature (Tactics.mk_goal ~bound prepared.obligation)
          ~operation:"termination" termination in
      let hypotheses = specialise_list prepared.parameters checked |> conj_parts (List.length prepared.calls + 1) in
      let founded = Internal_error.head hypotheses in
      let call_proofs = List.combine prepared.calls (Internal_error.tail hypotheses) in
      let decrease call =
        let theorem = match List.find_opt (fun (site, _) -> Recursive_expression.same_call site call) call_proofs with
          | Some (_, theorem) -> theorem | None -> Internal_error.violated "a recursive call without its recorded decrease" in
        List.fold_left (fun theorem guard -> modus_ponens theorem (assumption guard))
          (specialise_list (prepared.input :: relevant call) theorem) call.guards in
      let context = Recursion_certificate.{environment; fact; order = prepared.order;
        input = prepared.input; previous = prepared.previous; bound = grade termination; control; ambient = prepared.parameters; decrease} in
      let result_type = result_type prepared.expression in
      let output = variant (prepared.previous :: prepared.input :: prepared.parameters @ Recursive_expression.variables prepared.expression)
          (make_variable ("result", result_type)) in
      let step = make_abstractions ([prepared.previous; prepared.input; output],
          relation signature prepared.previous prepared.expression output) in
      let total = Recursion_certificate.total context prepared.expression in
      let total = generalise_list [prepared.input; prepared.previous]
          (discharge (Recursion_certificate.predecessor context) total) in
      let total_goal = apply_constant signature "Prelude.Recursion.total_step" [prepared.order; step] prop_type in
      let total = fold_step (fact "Prelude.Recursion.total_step.def") total_goal total in
      let other = variant (prepared.previous :: free_variables step) (make_variable ("other", type_of prepared.previous)) in
      let local, agreement = Recursion_certificate.local context other prepared.expression in
      let local = generalise_list [prepared.input; prepared.previous; other] (discharge agreement local) in
      let local_goal = apply_constant signature "Prelude.Recursion.local_step" [prepared.order; step] prop_type in
      let local = fold_step (fact "Prelude.Recursion.local_step.def") local_goal local in
      let tuple_unique = specialise_matching_list [prepared.order; step] (fact "Prelude.Recursion.unique_recursion")
        |> fun theorem -> modus_ponens (modus_ponens (modus_ponens theorem founded) local) total in
      let tuple_function = variant (free_variables step) (make_variable ("function", make_function_type (type_of prepared.input, result_type))) in
      let curried_type = List.fold_right (fun argument result -> make_function_type (type_of argument, result)) prepared.arguments result_type in
      let curried = variant (tuple_function :: free_variables step) (make_variable ("curried", curried_type)) in
      let forward = make_abstraction (tuple_function, make_abstractions (prepared.arguments,
          make_application (tuple_function, T.tuple prepared.arguments))) in
      let backward = make_abstraction (curried, make_abstraction (prepared.input, make_applications (curried, prepared.projections))) in
      let predicate = make_abstraction (tuple_function, apply_constant signature "Prelude.Recursion.solution" [step; tuple_function] prop_type) in
      let transport = beta_rule (specialise_matching_list [forward; backward; predicate] (fact "Prelude.UniqueChoice.unique_transport")) in
      let left_goal, rest = destruct_implication (conclusion transport) in
      let right_goal, _ = destruct_implication rest in
      let count = List.length prepared.arguments in
      (* [⊢ ∀f. (λinput. f (tuple (projections input))) = f]: the tuple of an
         input's projections is the input. *)
      let left =
        let f, body = destruct_forall left_goal in
        let input, _ = destruct_abstraction (left_side body) in
        generalise f (transitivity (abstraction_congruence input (apply_to_term f (T.tuple_eta count input))) (Schemas.eta f)) in
      (* [⊢ ∀g. (λargs. g (projections (tuple args))) = g]: projecting a
         tuple gives its components. *)
      let right =
        let g, body = destruct_forall right_goal in
        let rec binders count term = if count = 0 then [], term else
            let v, inner = destruct_abstraction term in let vs, inner = binders (count - 1) inner in v :: vs, inner in
        let arguments, applied = binders count (left_side body) in
        generalise g (transitivity (List.fold_right abstraction_congruence arguments (arguments_conversion T.projection_conversion applied)) (eta_all g arguments)) in
      let curried_unique = modus_ponens (modus_ponens (modus_ponens transport left) right) tuple_unique in
      let unique = List.fold_right (fun parameter theorem ->
          let variable, body = destruct_unique_exists (conclusion theorem) in
          let predicate = make_abstractions ([parameter; variable], body) in
          modus_ponens (beta_rule (specialise_matching predicate (fact "Prelude.UniqueChoice.unique_function"))) (generalise parameter theorem))
          prepared.parameters curried_unique in
      let definition = Environment.declare environment (fun signature ->
          new_specification signature (Ident.to_string prepared.spec.name) unique) in
      let constant = make_constant_at_type (Environment.signature environment) (Ident.to_string prepared.spec.name, prepared.spec.signature) in
      let tuple_value = make_abstraction (prepared.input, make_applications (constant, prepared.parameters @ prepared.projections)) in
      let interpretation = Recursion_certificate.graph context tuple_function prepared.expression in
      let interpretation = instantiate_theorem [tuple_value, to_variable tuple_function] interpretation |> beta_rule in
      let original = make_variable (Ident.to_string prepared.spec.name, prepared.spec.signature) in
      let clause = Internal_error.head prepared.spec.clauses in
      let compiled = prepared.compiled in
      let columns = compiled.columns in
      let pairs = pure_rewrite_conversion [T.Product.fst_pair; T.Product.snd_pair] in
      (* Eta as well: a map node's value maps [λx. f x] where the equation
         may pass [f]. An operation read through the map of its function,
         [op (λg. g) (map F v)], is read back as [op F v] by its naturality
         law, on both sides alike. *)
      let eta term = try Matching.binder_eta_conversion term with Refusal.Refused _ -> reflexive term in
      let natural = match Recursive_expression.naturality_laws prepared.expression with
        | [] -> reflexive
        | laws -> then_conversion (pure_rewrite_conversion laws) beta_normalise_conversion in
      let normalise = then_conversion beta_normalise_conversion (then_conversion pairs (then_conversion natural eta)) in
      (* The definition's step at the arguments' tuple, read through the
         graph of its calls, is the equation's right side up to beta and the
         projections of the tuples the calls pass. *)
      let variable_equation =
        let explicit = List.filteri (fun index _ -> index >= List.length prepared.parameters) columns in
        let input = T.tuple explicit in
        let unfolding = specialise_list prepared.parameters definition
          |> pure_rewrite_rule [fact "Prelude.Recursion.solution.def"] |> specialise input |> beta_rule in
        let graph = instantiate_theorem [input, to_variable prepared.input] interpretation |> beta_rule in
        let output = make_applications (constant, prepared.parameters @ T.projections (List.length explicit) input) in
        let output = right_side (conclusion (beta_normalise_conversion output)) in
        let reading = specialise output graph in
        if not (alpha_equal (left_side (conclusion reading)) (conclusion unfolding)) then
          Internal_error.violated "a recursive definition's step does not match its graph";
        let computed = equality_modus_ponens reading unfolding in
        let target = substitute [constant, to_variable original] clause.body in
        let left = normalise (left_side (conclusion computed)) and right = normalise (right_side (conclusion computed)) in
        let written = normalise target in
        let syntax = Environment.syntax environment in
        let call = make_applications (constant, columns) in
        if not (alpha_equal (right_side (conclusion left)) call) then
          Package_diagnostic.mismatch ~syntax "recursion: the equation's left side does not read back as the call"
            ~expected:call ~reached:(right_side (conclusion left));
        if not (alpha_equal (right_side (conclusion right)) (right_side (conclusion written))) then
          Package_diagnostic.mismatch ~syntax "recursion: the equation and its relational value disagree"
            ~expected:(right_side (conclusion written)) ~reached:(right_side (conclusion right));
        generalise_list columns (transitivity (sym left) (transitivity computed (transitivity right (sym written)))) in
      let candidate = variant (constant :: prepared.parameters @ Recursive_expression.variables prepared.expression
                               @ Function_induction.tree_variables compiled)
          (make_variable ("candidate", prepared.spec.signature)) in
      let candidate_equations = equations_for prepared.spec candidate in
      let source_clause = specialise_list (prepared.parameters @ prepared.projections) (assumption candidate_equations) in
      let candidate_tuple = make_abstraction (prepared.input, make_applications (candidate, prepared.parameters @ prepared.projections)) in
      let candidate_graph = Recursion_certificate.graph context tuple_function prepared.expression
        |> instantiate_theorem [candidate_tuple, to_variable tuple_function] |> beta_rule in
      let candidate_value = value signature candidate_tuple prepared.expression
        |> beta_normalise_conversion |> conclusion |> right_side in
      (* The equation's right side and the relational value differ only by
         beta-reduction and by projections of the tuples the calls pass. *)
      let pointwise =
        let written = normalise (right_side (conclusion source_clause)) and evaluated = normalise candidate_value in
        if not (alpha_equal (right_side (conclusion written)) (right_side (conclusion evaluated))) then
          Package_diagnostic.mismatch ~syntax:(Environment.syntax environment)
            "recursion: the equation and its relational value disagree"
            ~expected:(right_side (conclusion written)) ~reached:(right_side (conclusion evaluated));
        transitivity source_clause (transitivity written (sym evaluated)) in
      let candidate_solution = apply_constant signature "Prelude.Recursion.solution" [step; candidate_tuple] prop_type in
      let candidate_output = make_applications (candidate, prepared.parameters @ prepared.projections) in
      let graph_equation = specialise candidate_output candidate_graph in
      let relational = equality_modus_ponens (sym graph_equation) pointwise |> generalise prepared.input in
      let unfolding = (then_conversion (pure_rewrite_conversion [fact "Prelude.Recursion.solution.def"]) beta_normalise_conversion) candidate_solution in
      let candidate_solution = equality_modus_ponens (sym unfolding) relational in
      let candidate_solution = generalise_list prepared.parameters candidate_solution in
      let unique_tree = modus_ponens (specialise_list [candidate; constant] (uniqueness unique))
          (conj candidate_solution definition)
        |> discharge candidate_equations |> generalise candidate in
      (* The completed equations, read off the case tree. *)
      let order = Function_induction.order compiled in
      let evaluations = Pattern_match.descend environment (Pattern_match.map_tree(substitute[constant,to_variable original]) compiled.tree) (specialise_list columns variable_equation) in
      let completed i =
        let leaf = compiled.leaves.(i) in
        let evaluated = List.assoc i evaluations in
        if not (alpha_equal (right_side (conclusion evaluated)) (substitute [constant, to_variable original] leaf.body)) then
          Internal_error.violated "a completed recursion equation does not follow from its case tree";
        generalise_list (compiled.prefix @ List.map fst leaf.presented) (instantiate_theorem leaf.presented (Pattern_match.discharge_guards ~substitutions:[constant,to_variable original] leaf evaluated)) in
      let equations = list_conj (List.map completed order) in
      (* Any function satisfying the completed equations satisfies the tree's
         equation, by cases along the tree, and so is the constant. *)
      let unique_equations =
        let stated g = make_conjunctions (List.map (fun i ->
            let leaf = compiled.leaves.(i) in
            let eq = make_equation (make_applications (g, leaf.arguments), substitute [g, to_variable original] leaf.body) in
            make_iterated_forall (compiled.prefix @ List.map fst leaf.presented, substitute leaf.presented (implication (List.map(substitute[g,to_variable original]) leaf.guards) eq))) order) in
        let hypothesis = stated candidate in
        let statements = split_n destruct_conjunction (List.length order) hypothesis in
        let assumed = List.map assumption statements in
        let tree_term = substitute [candidate, to_variable original] clause.body in
        let phi = make_equation (make_applications (candidate, columns), tree_term) in
        let reductions = Pattern_match.descend environment (Pattern_match.map_tree(substitute[candidate,to_variable original]) compiled.tree) (reflexive tree_term) in
        let tree_equation = Pattern_match.cases_over (Pattern_match.map_tree(substitute[candidate,to_variable original]) compiled.tree) phi (fun i _ ->
            let leaf = compiled.leaves.(i) in
            let position = List.find_index (( = ) i) order |> Internal_error.expected "the clause's position" in
            let own = specialise_list (compiled.prefix @ List.map (fun (_, v) -> var_term v) leaf.presented) (Internal_error.nth assumed position) in
            let own=List.fold_left (fun th guard -> modus_ponens th (assumption guard)) own (List.map(substitute[candidate,to_variable original]) leaf.guards) in
            transitivity own (sym (List.assoc i reductions))) in
        let tree_equation = generalise_list columns tree_equation in
        let tree_equation = List.fold_left (fun th part -> cut_hypothesis part th) tree_equation
            (conj_parts (List.length order) (assumption hypothesis)) in
        generalise candidate (discharge hypothesis (modus_ponens (specialise candidate unique_tree) tree_equation)) in
      let simps = if Pattern_match.has_split compiled then [equations] else [] in
      if simp then Environment.add_simps environment simps;
      if prepared.spec.context <> [] then Environment.register_dictionaries environment prepared.spec.name prepared.spec.context;
      let induction = functional_induction environment ~tuple ~fact ~compiled ~constant ~order:prepared.order ~founded
          ~decreases:(List.combine prepared.calls (Internal_error.tail hypotheses)) ~input:prepared.input
          ~expression:prepared.expression ~leaves:order in
      (* The code entry's principle is closed, as its equations are: it
         holds for every value of the fixed parameters, a context's among
         them, which code supplies to the function as it does the
         dictionaries. The published principle holds them fixed, as
         a proof within that context uses it. *)
      let dictionaries = List.filteri (fun i _ -> i < List.length prepared.spec.context) compiled.prefix in
      Environment.register_code environment (Code_registry.make (Environment.signature environment)
          ~presentation:(Match_spec.of_definition prepared.spec) ~equations
          ~kind:(Well_founded (generalise_list prepared.parameters induction))
          ~witnesses:[checked; unique_equations]);
      let induction = generalise_list dictionaries induction in
      {equations; simps; induction; cases = generalise_list dictionaries (Function_induction.cases_rule ~constant compiled order);
       case_names = Function_induction.names compiled order; unique = unique_equations})

(* No declaration requests a grade for the package's own certificate, which
   stands at the grade it has. *)
let define_with environment ?control ?simp ~tuple ~fact analysis ~order ~certificate =
  let prepared = prepare analysis ~order in
  let termination = certificate prepared.obligation in
  finish environment ?control ?simp ~tuple ~fact ~bound:(grade termination) prepared termination

let input (analysis : analysis) = analysis.input

let display (analysis : analysis) arguments =
  let name = Ident.basename analysis.spec.name in
  let rec drop count ty = if count = 0 then ty else drop (count - 1) (snd (destruct_function_type ty)) in
  let result = drop (List.length analysis.parameters + List.length arguments) analysis.spec.signature in
  make_applications (make_variable (name, List.fold_right (fun argument ty -> make_function_type (type_of argument, ty)) arguments result),
                     arguments)

let positions (analysis : analysis) =
  List.map2 (fun column projection -> fst (destruct_variable column), projection) analysis.columns analysis.projections

let calls (analysis : analysis) = analysis.calls

let expression (analysis : analysis) = analysis.expression

let compiled (analysis : analysis) = analysis.compiled

let parameters (analysis : analysis) = analysis.parameters

let arguments (analysis : analysis) = analysis.arguments
