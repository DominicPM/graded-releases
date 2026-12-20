[@@@warning "+4"]

(** The graph of a function given by recursive equations that need not
    terminate, the least relation closed under the relational reading of
    the equations' case tree, and the function it describes on its
    domain. *)
open Kernel
open Syntax
open Conversion
open Logic
open Recursive_expression

type t = {
  constant : term;
  definition : thm;
  intro : thm;
  cases : thm;
  deterministic : thm;
  relation : term;
  relation_induct : thm;
  relation_intro : thm;
  relation_unfold : thm;
  relation_deterministic : thm;
}

let refuse message = Refusal.refuse ("partial recursion: " ^ message)

(* A call under a binder would make the step quantify the graph over the
   binder's values, which no rule of the graph can state. *)
let rec check_calls = function
  | Return _ | Call _ -> ()
  | Bind (_, first, body) -> check_calls first; check_calls body
  | Cases (_, _, _, branches) -> List.iter (fun (_, body) -> check_calls body) branches
  | Let local -> check_calls local.within
  | Lambda _ | Map _ ->
      refuse "a recursive call under a binder has no graph; call the function outside the abstraction"

(* The first reference in the equations, in the order of the case tree, to
   the function with fewer arguments than it takes, with its equation
   counting from one and its eta-expansion. Such a reference is read as
   that expansion, an abstraction around a call, so it is a call under a
   binder although the equations write none. *)
let unapplied (compiled : Pattern_match.t) =
  let functions = [ (compiled.function_, List.length compiled.columns) ] in
  (* Only these forms have what is asked for here; any other form has nothing. *)
  let[@warning "-4"] rec find term =
    match expansion functions ~avoid:[] term with
    | Some expanded -> Some (term, expanded)
    | None ->
        let head, arguments = strip_applications term in
        let within = match head with Abstraction (_, body, _) -> find body | _ -> None in
        if Option.is_some within then within else List.find_map find arguments in
  List.find_map (fun index ->
      let leaf = compiled.leaves.(index) in
      Option.map (fun (reference, expanded) -> (leaf.equation + 1, reference, expanded))
        (List.find_map find (leaf.body :: leaf.guards)))
    (Pattern_match.leaves_of compiled.tree)

(* The refusal of [check_calls], saying, where the equations pass the
   function too few arguments, that it is that reference which makes the
   call under a binder. *)
let check_bodies environment analysis =
  try check_calls (Well_founded_definition.expression analysis) with Failure _ | Kernel.Refused _ | Refusal.Refused _ as refusal ->
    let compiled = Well_founded_definition.compiled analysis in
    match unapplied compiled with
    | None -> raise refusal
    | Some (equation, reference, expanded) ->
        let name = Ident.basename (Ident.of_string (fst (destruct_variable compiled.function_))) in
        let named = substitute [ (make_variable (name, type_of compiled.function_), to_variable compiled.function_) ] in
        refuse (Printf.sprintf
            "%s in equation %d passes %s fewer arguments than it takes, so it reads as %s, a recursive call \
             under a binder, which has no graph; apply %s to all its arguments outside any abstraction"
            (show environment (named reference)) equation name (show environment (named expanded)) name)

(* [Γ ⊢ φ] from [th : Γ, h ⊢ φ] and [proof : Δ ⊢ h]. *)
let prove_hypothesis proof theorem = modus_ponens (discharge (conclusion proof) theorem) proof

(* [hypothesis ⊢ rel G e o ⇒ rel H e o], [hypothesis] being
   [∀i r. G i r ⇒ H i r]: the step is monotone in the graph of its calls. *)
let monotone context signature hypothesis g h expression output =
  let rec visit expression output =
    Search_control.step context.Recursion_certificate.control;
    let left = relation signature g expression output and right = relation signature h expression output in
    match expression with
    | Return _ -> discharge left (assumption left)
    | Call (argument, _) ->
        discharge left (modus_ponens (specialise_list [ argument; output ] (assumption hypothesis)) (assumption left))
    | Bind (variable, first, body) ->
        let _, inner = destruct_exists left in
        let held_first, held_body = conjunct_pair (assumption inner) in
        let mapped = conj (modus_ponens (visit first variable) held_first) (modus_ponens (visit body output) held_body) in
        discharge left (choose variable (assumption left) (exists right variable mapped))
    | Cases (scrutinee, operator, _, branches) ->
        Recursion_certificate.cases context [ hypothesis ] scrutinee operator branches (make_implication (left, right))
          (fun _ _ branch -> visit branch output)
    | Let local -> Recursion_certificate.unfolding signature (make_implication (left, right)) (Recursion_certificate.at_bound local (visit local.within output))
    | Lambda _ | Map _ -> check_calls expression; assert false in
  visit expression output

(* [rel Q e o, rel L e o' ⊢ o = o'], [Q] being [λi r. ∀r'. L i r' ⇒ r = r']:
   two readings of one tree, the first's calls unique in [L], agree. *)
let agreeing context signature q l expression output other =
  let rec visit expression output other =
    Search_control.step context.Recursion_certificate.control;
    let left = relation signature q expression output and right = relation signature l expression other in
    match expression with
    | Return _ -> transitivity (assumption left) (sym (assumption right))
    | Call _ ->
        let unique = equality_modus_ponens (list_beta_conversion left) (assumption left) in
        modus_ponens (specialise other unique) (assumption right)
    | Bind (variable, first, body) ->
        let _, left_inner = destruct_exists left in
        let bound, right_inner = destruct_exists right in
        let avoid = free_variables_of_list [ left; right ] @ variables expression in
        let renamed = variant avoid (make_variable (fst (destruct_variable variable) ^ "'", type_of variable)) in
        let right_at = substitute [ renamed, to_variable bound ] right_inner in
        let mine_first, mine_body = conjunct_pair (assumption left_inner) in
        let their_first, their_body = conjunct_pair (assumption right_at) in
        let same = prove_hypothesis their_first (prove_hypothesis mine_first (visit first variable renamed)) in
        let their_body = substitution_rule [ sym same ] their_body in
        let agreed = prove_hypothesis their_body (prove_hypothesis mine_body (visit body output other)) in
        choose variable (assumption left) (choose renamed (assumption right) agreed)
    | Cases (scrutinee, operator, _, branches) ->
        let target = make_implication (left, make_implication (right, make_equation (output, other))) in
        let proved = Recursion_certificate.cases context [] scrutinee operator branches target (fun _ _ branch ->
            let branch_left = relation signature q branch output and branch_right = relation signature l branch other in
            discharge branch_left (discharge branch_right (visit branch output other))) in
        modus_ponens (modus_ponens proved (assumption left)) (assumption right)
    | Let local ->
        let at term = substitute [ local.bound, to_variable local.variable ] term in
        let inner_left = at (relation signature q local.within output)
        and inner_right = at (relation signature l local.within other) in
        let held = Recursion_certificate.at_bound local (visit local.within output other) in
        prove_hypothesis (Recursion_certificate.unfolding signature inner_right (assumption right))
          (prove_hypothesis (Recursion_certificate.unfolding signature inner_left (assumption left)) held)
    | Lambda _ | Map _ -> check_calls expression; assert false in
  visit expression output other

let define_graph environment ?control ~tuple ~fact ~name analysis =
  Environment.transaction environment @@ fun () ->
  let module T = (val tuple : Tuple.S) in
  let control = Search_control.resolve control in
  Search_control.poll control;
  let expression = Well_founded_definition.expression analysis in
  check_bodies environment analysis;
  let signature = Environment.signature environment in
  let name = Ident.to_string name in
  if declares_constant signature name then
    refuse ("constant " ^ name ^ " is already declared");
  let parameters = Well_founded_definition.parameters analysis in
  let arguments = Well_founded_definition.arguments analysis in
  let input = Well_founded_definition.input analysis in
  let result = result_type expression in
  let relation_type = make_function_type (type_of input, make_function_type (result, prop_type)) in
  let avoid = input :: parameters @ arguments @ variables expression in
  let output = variant avoid (make_variable ("r", result)) in
  let other = variant (output :: avoid) (make_variable ("r'", result)) in
  let fresh base avoid = variant avoid (make_variable (base, relation_type)) in
  let graph = fresh "G" (output :: other :: avoid) in
  let least = fresh "graph" (graph :: output :: other :: avoid) in
  let step g = relation signature g expression output in
  let closed g = make_iterated_forall ([ input; output ], make_implication (step g, make_applications (g, [ input; output ]))) in
  let applied g = make_applications (g, [ input; output ]) in
  (* [f.graph = λps xs r. ∀G. closed G ⇒ G (tuple xs) r]. *)
  let body = make_abstractions (parameters @ arguments @ [ output ], make_forall (graph,
      make_implication (closed graph, make_applications (graph, [ T.tuple arguments; output ])))) in
  let definition = Environment.declare environment (fun signature ->
      new_basic_definition signature (make_equation (make_variable (name, type_of body), body))) in
  let constant = left_side (conclusion definition) in
  let context = { Recursion_certificate.environment; fact; order = input; input; previous = graph;
    bound = World.intuitionistic; control; ambient = parameters;
    decrease = (fun _ -> Internal_error.violated "a graph has no decrease") } in
  (* The laws are proved of a relation [graph] assumed to be the least
     closed one, then instantiated at the definition. *)
  let least_statement = make_iterated_forall ([ input; output ], make_equation (applied least,
      make_forall (graph, make_implication (closed graph, applied graph)))) in
  let least_hypothesis = assumption least_statement in
  let unfold_least = specialise_list [ input; output ] least_hypothesis in
  (* [∀Q. closed Q ⇒ ∀i r. graph i r ⇒ Q i r]. *)
  let induct_at q =
    let held = equality_modus_ponens unfold_least (assumption (applied least)) in
    let instance = modus_ponens (specialise q held) (assumption (closed q)) in
    discharge (closed q) (generalise_list [ input; output ] (discharge (applied least) instance)) in
  let below g = make_iterated_forall ([ input; output ], make_implication (applied least, applied g)) in
  (* [∀i r. step[graph] i r ⇒ graph i r]. *)
  let intro =
    let contained = modus_ponens (induct_at graph) (assumption (closed graph)) in
    let mapped = prove_hypothesis contained (monotone context signature (below graph) least graph expression output) in
    let at_graph = modus_ponens (specialise_list [ input; output ] (assumption (closed graph))) (modus_ponens mapped (assumption (step least))) in
    let least_holds = equality_modus_ponens (sym unfold_least) (generalise graph (discharge (closed graph) at_graph)) in
    generalise_list [ input; output ] (discharge (step least) least_holds) in
  (* [∀i r. graph i r ⇒ step[graph] i r], by induction at the step itself. *)
  let unfold =
    let stepped = make_abstractions ([ input; output ], step least) in
    let reduce term = list_beta_conversion term in
    let a = variant (graph :: avoid) (make_variable ("a", type_of input)) and b = variant (output :: avoid) (make_variable ("b", result)) in
    let into_least = generalise_list [ a; b ] (discharge (make_applications (stepped, [ a; b ]))
        (modus_ponens (specialise_list [ a; b ] intro)
           (equality_modus_ponens (reduce (make_applications (stepped, [ a; b ]))) (assumption (make_applications (stepped, [ a; b ])))))) in
    let into_least = equality_modus_ponens (alpha (conclusion into_least)
        (make_iterated_forall ([ input; output ], make_implication (applied stepped, applied least)))) into_least in
    let hypothesis = conclusion into_least in
    let monotonic = prove_hypothesis into_least (monotone context signature hypothesis stepped least expression output) in
    let closed_step = generalise_list [ input; output ] (discharge (step stepped)
        (equality_modus_ponens (sym (reduce (applied stepped))) (modus_ponens monotonic (assumption (step stepped))))) in
    let induction = specialise_list [ input; output ] (modus_ponens (induct_at stepped) closed_step) in
    generalise_list [ input; output ] (discharge (applied least)
        (equality_modus_ponens (reduce (applied stepped)) (modus_ponens induction (assumption (applied least))))) in
  (* [∀i r r'. graph i r ⇒ graph i r' ⇒ r = r'], by induction at uniqueness. *)
  let deterministic =
    let at_other = make_applications (least, [ input; other ]) in
    let unique = make_abstractions ([ input; output ], make_forall (other, make_implication (at_other, make_equation (output, other)))) in
    let agreed = agreeing context signature unique least expression output other in
    let agreed = prove_hypothesis (modus_ponens (specialise_list [ input; other ] unfold) (assumption at_other)) agreed in
    let reduce = list_beta_conversion (applied unique) in
    let closed_unique = generalise_list [ input; output ] (discharge (step unique)
        (equality_modus_ponens (sym reduce) (generalise other (discharge at_other agreed)))) in
    let induction = specialise_list [ input; output ] (modus_ponens (induct_at unique) closed_unique) in
    let held = equality_modus_ponens reduce (modus_ponens induction (assumption (applied least))) in
    generalise_list [ input; output; other ] (discharge (applied least) (discharge at_other
      (modus_ponens (specialise other held) (assumption at_other)))) in
  (* The assumed relation is the definition read over a tuple. *)
  let tuple_graph = make_abstractions ([ input; output ],
      make_applications (constant, parameters @ T.projections (List.length arguments) input @ [ output ])) in
  let least_proof =
    let definition_at = then_conversion list_beta_conversion
        (then_conversion (Rewrite.pure_rewrite_conversion [ definition ]) list_beta_conversion) in
    let read = definition_at (make_applications (tuple_graph, [ input; output ])) in
    let read = if List.length arguments = 1 then read else
        let eta = T.tuple_eta (List.length arguments) input in
        transitivity read (Rewrite.pure_rewrite_conversion [ eta ] (right_side (conclusion read))) in
    let wanted = substitute [ tuple_graph, to_variable least ] least_statement in
    let proved = generalise_list [ input; output ] read in
    if not (alpha_equal (conclusion proved) wanted) then Internal_error.violated "the definition does not read as the least relation";
    equality_modus_ponens (alpha (conclusion proved) wanted) proved in
  let instantiate theorem =
    let at = instantiate_theorem [ tuple_graph, to_variable least ] (discharge least_statement theorem) in
    modus_ponens at least_proof in
  (* Over the explicit arguments: the tuple's projections computed and the
     graph's applications reduced. *)
  let normal = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion T.rewrites) in
  let named = List.fold_left (fun named (written, argument) ->
      named @ [ variant (named @ output :: other :: parameters) (make_variable (written, type_of argument)) ])
      [] (Well_founded_definition.positions analysis) in
  let publish theorem extra =
    let at = specialise_list (T.tuple named :: output :: extra) (instantiate theorem) in
    generalise_list (parameters @ named @ output :: extra) (conversion_rule normal at) in
  let relation_induct =
    let q = fresh "Q" (least :: graph :: avoid) in
    generalise_list (parameters @ [ q ]) (instantiate (induct_at q)) in
  let relation_intro = instantiate intro and relation_unfold = instantiate unfold in
  let relation_deterministic = instantiate deterministic in
  let intro = publish intro [] and unfold = publish unfold [] in
  let cases =
    let at theorem = specialise_list (parameters @ named @ [ output ]) theorem in
    generalise_list (parameters @ named @ [ output ]) (implication_antisymmetry_rule (at unfold) (at intro)) in
  { constant; definition; intro; cases; deterministic = publish deterministic [ other ];
    relation = tuple_graph; relation_induct; relation_intro; relation_unfold; relation_deterministic }

type result = {
  terminates : term;
  terminates_definition : thm;
  terminating : Subtype.t;
  call : thm option;
  range : thm;
  result : term;
  result_graph : thm;
  equations : thm list;
  induct : thm;
  domain_induct : thm;
}

(* [⊢ φ r] from [equation : ⊢ l = r] and [theorem : ⊢ φ l], [φ] given as
   the function of its hole. *)
let transport phi equation theorem =
  let left, _ = destruct_equation (conclusion equation) in
  let avoid = free_variables_of_list (conclusion equation :: conclusion theorem :: hypotheses theorem) in
  let hole = variant avoid (make_variable ("hole", type_of left)) in
  let congruence = apply_to_term (make_abstraction (hole, phi hole)) equation in
  let before = beta_conversion (left_side (conclusion congruence))
  and after = beta_conversion (right_side (conclusion congruence)) in
  equality_modus_ponens (transitivity (sym before) (transitivity congruence after)) theorem

(* [⊢ target] from a theorem that reduces by [conversion] to what [target]
   reduces to. *)
let transfer conversion target theorem =
  let stated = conversion target and proved = conversion (conclusion theorem) in
  if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
    Internal_error.violated "a law does not reduce to its statement";
  equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem)

(* [conversion] repeated until it changes nothing. *)
let exhaustively control conversion term =
  let rec go term =
    Search_control.step control;
    let step = conversion term in
    if alpha_equal (right_side (conclusion step)) term then reflexive term
    else transitivity step (go (right_side (conclusion step))) in
  go term

(* The equations computing the case analysis [operator] on each constructor
   at the scrutinee's type, at any result type, as [Recursion_certificate.cases]
   reads a branch. *)
let computations environment operator scrutinee =
  let constructors = List.map fst (constructors environment operator scrutinee) in
  let taken = List.map destruct_type_variable (term_type_variables scrutinee) in
  let rec name candidate = if List.mem candidate taken then name (candidate ^ "'") else candidate in
  let result = make_type_variable (name "ρ") in
  List.mapi (fun j constructor ->
      let fields = Pattern_match.field_types (Pattern_match.arity_of environment constructor) (type_of constructor) in
      let branch_types = List.map (fun c ->
          let fields = Pattern_match.field_types (Pattern_match.arity_of environment c) (type_of c) in
          List.fold_right (fun ty r -> make_function_type (ty, r)) fields result) constructors in
      let fs = List.mapi (fun i ty -> make_variable ("f" ^ string_of_int i, ty)) branch_types in
      let xs = List.mapi (fun i ty -> make_variable ("x" ^ string_of_int i, ty)) fields in
      generalise_list (fs @ xs) (Pattern_match.computation environment operator constructors j fs xs result))
    constructors

(* The case analyses of the equations: the splits of their tree and those of
   the compiled expression, each with a scrutinee. *)
let case_analyses (compiled : Pattern_match.t) expression =
  let rec of_tree = function
    | Pattern_match.Leaf _ -> []
    | Split split | Test split ->
        (match split.interface.operator with Some operator -> [ operator, split.scrutinee ] | None -> [])
        @ List.concat_map (fun (branch : Pattern_match.branch) -> of_tree branch.subtree) split.branches in
  let rec of_expression = function
    | Return _ | Call _ -> []
    | Bind (_, first, body) -> of_expression first @ of_expression body
    | Cases (scrutinee, operator, _, branches) ->
        (operator, scrutinee) :: List.concat_map (fun (_, body) -> of_expression body) branches
    | Lambda (_, body) -> of_expression body
    | Map map -> of_expression map.body
    | Let local -> of_expression local.within in
  let found = of_tree compiled.tree @ of_expression expression in
  List.fold_left (fun kept (operator, scrutinee) ->
      if List.exists (fun (seen, other) -> seen = operator && type_equal (type_of other) (type_of scrutinee)) kept then kept
      else kept @ [ operator, scrutinee ]) [] found

let[@warning "-4"] pure = function Return _ -> true | _ -> false

let define_result environment ?control ~tuple ~fact ~name (graph : t) analysis =
  Environment.transaction environment @@ fun () ->
  let module T = (val tuple : Tuple.S) in
  let control = Search_control.resolve control in
  Search_control.poll control;
  let signature = Environment.signature environment in
  let base = Ident.to_string name in
  let named suffix = base ^ "." ^ suffix in
  List.iter (fun suffix ->
      if declares_constant signature (named suffix) then
        refuse ("constant " ^ named suffix ^ " is already declared")) [ "terminates"; "argument"; "call"; "result" ];
  let expression = Well_founded_definition.expression analysis in
  let compiled = Well_founded_definition.compiled analysis in
  let parameters = Well_founded_definition.parameters analysis in
  let arguments = Well_founded_definition.arguments analysis in
  let input = Well_founded_definition.input analysis in
  let count = List.length arguments in
  let width = List.length parameters + count in
  let result_type = result_type expression in
  (* A constant's definition mentions only the type variables of its type,
     and the domain's type is that of the arguments. *)
  let carried = List.concat_map (fun term -> type_variables (type_of term)) (parameters @ arguments) in
  if not (List.for_all (fun variable -> type_member variable carried) (type_variables result_type)) then
    refuse ("the result type of " ^ Ident.basename name ^ " has a type variable that the type of no argument has, so its domain "
            ^ Ident.basename name ^ ".terminates cannot be a constant");
  let presented = Array.to_list compiled.leaves |> List.concat_map (fun (leaf : Pattern_match.leaf) -> List.map fst leaf.presented) in
  let positions = List.fold_left (fun positions (written, argument) ->
      positions @ [ variant (positions @ parameters) (make_variable (written, type_of argument)) ])
      [] (Well_founded_definition.positions analysis) in
  let avoid = input :: parameters @ positions @ arguments @ variables expression
              @ Function_induction.tree_variables compiled @ presented in
  let output = variant avoid (make_variable ("r", result_type)) in
  let other = variant (output :: avoid) (make_variable ("r'", result_type)) in
  let graph_at values result = make_applications (graph.constant, values @ [ result ]) in
  (* [f.terminates = λps xs. ∃r. f.graph ps xs r]. *)
  let terminates_definition =
    let body = make_abstractions (parameters @ positions, make_exists (output, graph_at (parameters @ positions) output)) in
    Environment.declare environment (fun signature ->
        new_basic_definition signature (make_equation (make_variable (named "terminates", type_of body), body))) in
  let terminates = left_side (conclusion terminates_definition) in
  let unfold_terminates = then_conversion (Rewrite.pure_rewrite_conversion [ terminates_definition ]) beta_normalise_conversion in
  (* The comprehension of the terminating tuples of fixed parameters and
     explicit arguments. *)
  let carrier = variant avoid (make_variable ("c", T.tuple_type (List.map type_of (parameters @ arguments)))) in
  let predicate = make_abstraction (carrier, make_applications (terminates, T.projections width carrier)) in
  let terminating = Environment.declare environment (fun signature ->
      Subtype.define signature (Subtype_spec.of_predicate ~name:(Ident.of_string (named "terminating"))
                                  ~representation:(Ident.of_string (named "argument")) predicate)) in
  let argument_of element = make_application (terminating.rep, element) in
  let element = variant avoid (make_variable ("t", terminating.ty)) in
  let avoid = element :: avoid in
  let components element = T.projections width (argument_of element) in
  (* [f.result t] is the unique result of the graph at [t]'s argument. *)
  let specification =
    let member = Subtype.member_rep terminating element in
    let exists_result = equality_modus_ponens (unfold_terminates (conclusion member)) member in
    let both = make_conjunction (graph_at (components element) output, graph_at (components element) other) in
    let first, second = conjunct_pair (assumption both) in
    let deterministic = specialise_list (components element @ [ output; other ]) graph.deterministic in
    let unique = generalise_list [ output; other ] (discharge both (modus_ponens (modus_ponens deterministic first) second)) in
    let relation = make_abstractions ([ element; output ], graph_at (components element) output) in
    let instance = beta_rule (specialise_matching relation (fact "Prelude.UniqueChoice.unique_function")) in
    let unique_function = modus_ponens instance (generalise element (uexists_intro exists_result unique)) in
    Environment.declare environment (fun signature -> new_specification signature (named "result") unique_function) in
  let result = make_constant_at_type (Environment.signature environment)
      (named "result", make_function_type (terminating.ty, result_type)) in
  let value_of element = make_application (result, element) in
  let normal = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion T.rewrites) in
  let tuple_of argument = T.tuple (parameters @ T.projections count argument) in
  (* [argument u = (ps, a) ⊢ G a (result u)], [G] the graph over tuples. *)
  let called element argument hypothesis =
    let held = specialise element specification in
    let moved = transport (fun hole -> graph_at (T.projections width hole) (value_of element)) hypothesis held in
    transfer normal (make_applications (graph.relation, [ argument; value_of element ])) moved in
  (* The value of the expression satisfies [k]: each call is the result at
     any element whose argument is the call's. The elements bound so far,
     [scope], are passed on, so that each is named apart from those around
     it. *)
  let rec read expression scope k =
    match expression with
    | Return value -> k value scope
    | Call (argument, _) ->
        let bound = variant (scope @ avoid) (make_variable ("u", terminating.ty)) in
        make_forall (bound, make_implication (make_equation (argument_of bound, tuple_of argument),
                                              k (value_of bound) (bound :: scope)))
    | Bind (variable, first, body) ->
        read first scope (fun value scope -> substitute [ value, to_variable variable ] (read body scope k))
    | Cases (scrutinee, operator, ty, branches) when List.for_all (fun (_, body) -> pure body) branches ->
        let values = List.map (function[@warning "-4"] variables, Return value -> make_abstractions (variables, value) | _ -> assert false) branches in
        k (apply_constant signature operator (values @ [ scrutinee ]) ty) scope
    | Cases (scrutinee, operator, _, branches) ->
        apply_constant signature operator
          (List.map (fun (variables, body) -> make_abstractions (variables, read body scope k)) branches @ [ scrutinee ]) prop_type
    | Let local -> local_definition signature local (read local.within scope k)
    | Lambda _ | Map _ -> check_calls expression; assert false in
  let previous = variant avoid (make_variable ("G", type_of graph.relation)) in
  let context = { Recursion_certificate.environment; fact; order = input; input; previous;
    bound = World.intuitionistic; control; ambient = parameters;
    decrease = (fun _ -> Internal_error.violated "a graph has no decrease") } in
  (* [⊢ rel[G] e o ⇒ k o ⇒ read e k]: the expression's value, related to
     [o] through the graph, is the value [read] gives it. *)
  let rec visit expression output scope k =
    Search_control.step control;
    let related = relation signature graph.relation expression output and wanted = k output scope in
    let statement = read expression scope k in
    match expression with
    | Return _ ->
        discharge related (discharge wanted (transport (fun hole -> k hole scope) (assumption related) (assumption wanted)))
    | Call (argument, _) ->
        let element, body = destruct_forall statement in
        let hypothesis, _ = destruct_implication body in
        let value = value_of element in
        let same = modus_ponens (modus_ponens (specialise_list [ argument; output; value ] graph.relation_deterministic)
                                   (assumption related)) (called element argument (assumption hypothesis)) in
        let held = transport (fun hole -> k hole (element :: scope)) same (assumption wanted) in
        discharge related (discharge wanted (generalise element (discharge hypothesis held)))
    | Bind (variable, first, body) ->
        let _, inner = destruct_exists related in
        let held_first, held_body = conjunct_pair (assumption inner) in
        let rest_held = modus_ponens (modus_ponens (visit body output scope k) held_body) (assumption wanted) in
        let continue value scope = substitute [ value, to_variable variable ] (read body scope k) in
        let first_held = modus_ponens (modus_ponens (visit first variable scope continue) held_first) rest_held in
        discharge related (discharge wanted (choose variable (assumption related) first_held))
    | Cases (scrutinee, operator, _, branches) ->
        let target = make_implication (related, make_implication (wanted, statement)) in
        Recursion_certificate.cases context [] scrutinee operator branches target (fun _ _ branch -> visit branch output scope k)
    | Let local ->
        Recursion_certificate.unfolding signature (make_implication (related, make_implication (wanted, statement)))
          (Recursion_certificate.at_bound local (visit local.within output scope k))
    | Lambda _ | Map _ -> check_calls expression; assert false in
  (* [⊢ argument t = (ps, input) ⇒ read e (λx. result t = x)]. *)
  let tuple_equation =
    let hypothesis = make_equation (argument_of element, tuple_of input) in
    let value = value_of element in
    let held = called element input (assumption hypothesis) in
    let step = modus_ponens (specialise_list [ input; value ] graph.relation_unfold) held in
    let read = visit expression value [] (fun other _ -> make_equation (value, other)) in
    discharge hypothesis (modus_ponens (modus_ponens read step) (reflexive value)) in
  (* [⊢ ∀ps xs t r. argument t = (ps, xs) ⇒ (result t = r ⇔ f.graph ps xs r)]. *)
  let result_graph =
    let hypothesis = make_equation (argument_of element, T.tuple (parameters @ positions)) in
    let value = value_of element in
    let moved = transport (fun hole -> graph_at (T.projections width hole) value) (assumption hypothesis)
        (specialise element specification) in
    let held = transfer normal (graph_at (parameters @ positions) value) moved in
    let equal = make_equation (value, output) and related = graph_at (parameters @ positions) output in
    let forward = discharge equal (transport (fun hole -> graph_at (parameters @ positions) hole) (assumption equal) held) in
    let backward = discharge related (modus_ponens (modus_ponens
        (specialise_list (parameters @ positions @ [ value; output ]) graph.deterministic) held) (assumption related)) in
    generalise_list (parameters @ positions @ [ element; output ])
      (discharge hypothesis (implication_antisymmetry_rule forward backward)) in
  (* One equation for each completed equation: the tuple's equation at the
     leaf's arguments, its case analyses computed. *)
  let rules = List.concat_map (fun (operator, scrutinee) -> computations environment operator scrutinee)
      (case_analyses compiled expression) in
  let equation i =
    let leaf = compiled.leaves.(i) in
    let explicit = List.filteri (fun index _ -> index >= List.length parameters) leaf.arguments in
    let at = instantiate_theorem [ T.tuple explicit, to_variable input ] tuple_equation in
    let guards = List.map assumption leaf.guards in
    let reduce = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion (guards @ rules @ T.rewrites)) in
    let reduced = conversion_rule (exhaustively control reduce) (conversion_rule normal at) in
    let hypothesis, _ = destruct_implication (conclusion reduced) in
    (* The elements of the calls made first, before any case analysis, are
       quantified with [t], their arguments premises after [t]'s. *)
    let rec hoist theorem =
      match as_forall (conclusion theorem) with
      | Some (bound, body) when type_equal (type_of bound) terminating.ty && is_implication body ->
          let premise, _ = destruct_implication body in
          let elements, premises, final = hoist (modus_ponens (specialise bound theorem) (assumption premise)) in
          bound :: elements, premise :: premises, final
      | _ -> [], [], theorem in
    let elements, premises, final = hoist (modus_ponens reduced (assumption hypothesis)) in
    let stated = List.fold_right discharge (leaf.guards @ hypothesis :: premises) final in
    generalise_list (parameters @ List.map fst leaf.presented @ element :: elements) (instantiate_theorem leaf.presented stated) in
  let equations = List.map equation (Function_induction.order compiled) in
  (* [⊢ ∀ps Q. (∀xs r. step[λa s. Q a s ∧ f.graph ps a s] xs r ⇒ Q xs r) ⇒
     ∀xs r. f.graph ps xs r ⇒ Q xs r]: induction on the graph over the
     explicit arguments, at a predicate [Q] of them and the result,
     strengthened by the graph itself so that each call's result is the
     graph's. *)
  let induct =
    let property = variant avoid (make_variable ("Q", List.fold_right (fun argument ty ->
        make_function_type (type_of argument, ty)) arguments (make_function_type (result_type, prop_type)))) in
    let holds argument value = make_applications (property, T.projections count argument @ [ value ]) in
    let strengthened = make_abstractions ([ input; output ],
        make_conjunction (holds input output, make_applications (graph.relation, [ input; output ]))) in
    let step predicate = relation signature predicate expression output in
    (* The premise over the explicit arguments, as it is published. *)
    let premise = make_iterated_forall (positions @ [ output ], make_implication (
        right_side (conclusion (normal (substitute [ T.tuple positions, to_variable input ] (step strengthened)))),
        make_applications (property, positions @ [ output ]))) in
    let at_tuple =
      let stated = specialise_list (T.projections count input @ [ output ]) (assumption premise) in
      let antecedent, _ = destruct_implication (conclusion stated) in
      let eta = T.tuple_eta count input in
      let moved = transport (fun hole -> substitute [ hole, to_variable input ] (step strengthened)) (sym eta)
          (assumption (step strengthened)) in
      modus_ponens stated (transfer normal antecedent moved) in
    let applied = make_applications (strengthened, [ input; output ]) in
    let below = make_iterated_forall ([ input; output ], make_implication (applied, make_applications (graph.relation, [ input; output ]))) in
    let weakened = generalise_list [ input; output ] (discharge applied
        (snd (conjunct_pair (equality_modus_ponens (list_beta_conversion applied) (assumption applied))))) in
    let monotonic = prove_hypothesis weakened (monotone context signature below strengthened graph.relation expression output) in
    let related = modus_ponens (specialise_list [ input; output ] graph.relation_intro)
        (modus_ponens monotonic (assumption (step strengthened))) in
    let closed = generalise_list [ input; output ] (discharge (step strengthened)
        (equality_modus_ponens (sym (list_beta_conversion applied)) (conj at_tuple related))) in
    let induction = modus_ponens (specialise_list (parameters @ [ strengthened ]) graph.relation_induct) closed in
    let graph_holds = graph_at (parameters @ positions) output in
    let instance = specialise_list [ T.tuple positions; output ] induction in
    let antecedent, _ = destruct_implication (conclusion instance) in
    let held = modus_ponens instance (transfer normal antecedent (assumption graph_holds)) in
    let property_holds = transfer normal (make_applications (property, positions @ [ output ]))
        (fst (conjunct_pair (equality_modus_ponens (list_beta_conversion (conclusion held)) held))) in
    let concluded = generalise_list (positions @ [ output ]) (discharge graph_holds property_holds) in
    generalise_list (parameters @ [ property ]) (discharge premise concluded) in
  (* [⊢ ∀ps P. (∀xs r. step[λa s. P a ∧ f.graph ps a s] xs r ⇒ P xs) ⇒
     ∀xs. f.terminates ps xs ⇒ P xs]: the graph's induction at a predicate
     of the arguments alone. *)
  let domain_induct =
    let property = variant avoid (make_variable ("P", List.fold_right (fun argument ty ->
        make_function_type (type_of argument, ty)) arguments prop_type)) in
    let ignoring = make_abstractions (positions @ [ output ], make_applications (property, positions)) in
    let instance = conversion_rule beta_normalise_conversion (specialise_list (parameters @ [ ignoring ]) induct) in
    let premise, _ = destruct_implication (conclusion instance) in
    let induction = modus_ponens instance (assumption premise) in
    let terminating = make_applications (terminates, parameters @ positions) in
    let witnessed = equality_modus_ponens (unfold_terminates terminating) (assumption terminating) in
    let witness, graph_holds = destruct_exists (conclusion witnessed) in
    let held = modus_ponens (specialise_list (positions @ [ witness ]) induction) (assumption graph_holds) in
    let concluded = generalise_list positions (discharge terminating (choose witness witnessed held)) in
    generalise_list (parameters @ [ property ]) (discharge premise concluded) in
  (* With fixed parameters, which outside a locale are the class
     dictionaries, an element's argument is stated as [f.call ps xs]: the
     dictionaries a use supplies from the type are then its arguments, and no
     law asks for a dictionary to be written. *)
  let call = if parameters = [] then None else
      let body = make_abstractions (parameters @ positions, T.tuple (parameters @ positions)) in
      Some (Environment.declare environment (fun signature ->
          new_basic_definition signature (make_equation (make_variable (named "call", type_of body), body)))) in
  let fold = match call with
    | None -> fun theorem -> theorem
    | Some definition ->
        let applied = make_applications (left_side (conclusion definition), parameters @ positions) in
        let unfolded = then_conversion (Rewrite.pure_rewrite_conversion [ definition ]) beta_normalise_conversion applied in
        let folded = generalise_list (parameters @ positions) (sym unfolded) in
        let representation = fst (destruct_constant terminating.rep) in
        let at_argument term =
          let left, _ = destruct_equation term in
          match destruct_application left with
          | operator, _ when is_constant operator && fst (destruct_constant operator) = representation ->
              operand_conversion (Rewrite.top_rewrite_conversion folded) term
          | _ -> Refusal.refuse "not an element's argument" in
        conversion_rule (once_depth_conversion ~control at_argument) in
  (* [⊢ ∀ps xs. f.terminates ps xs ⇔ (∃s. f.argument s = f.call ps xs)]. *)
  let range =
    let at = Subtype.range_at terminating (T.tuple (parameters @ positions)) in
    generalise_list (parameters @ positions) (fold (conversion_rule (left_operand_conversion normal) at)) in
  { terminates; terminates_definition; terminating; call; range; result;
    result_graph = fold result_graph; equations = List.map fold equations; induct; domain_induct }

type computation = {
  step : thm;
  definition : thm;
  converges : thm;
  unfold : thm;
}

(* The universal prefix of [theorem] specialised by the names of its bound
   variables, matching types; a name without a term ends the prefix. *)
let specialise_named bindings theorem =
  let rec go theorem =
    match as_forall (conclusion theorem) with
    | Some (bound, _) ->
        (match List.assoc_opt (fst (destruct_variable bound)) bindings with
         | Some term -> go (specialise_matching term theorem)
         | None -> theorem)
    | None -> theorem in
  go theorem

(* The name of a term's head constant, and its arguments. *)
let head term =
  let operator, arguments = strip_applications term in
  fst (destruct_constant operator), arguments

(* [⊢ (a = b) = (b = a)]. *)
let commute a b =
  let forward = make_equation (a, b) and backward = make_equation (b, a) in
  implication_antisymmetry_rule (discharge forward (sym (assumption forward)))
    (discharge backward (sym (assumption backward)))

(* The body of a universally quantified statement, and the conclusion of an
   implication's chain. *)
let rec matrix term = match as_forall term with Some (_, body) -> matrix body | None -> term
let rec final term = match as_implication term with Some (_, rest) -> final rest | None -> term

let define_computation environment ?control ~tuple ~fact ~name (graph : t) analysis =
  Environment.transaction environment @@ fun () ->
  let module T = (val tuple : Tuple.S) in
  let control = Search_control.resolve control in
  Search_control.poll control;
  let signature = Environment.signature environment in
  let base = Ident.to_string name in
  let named suffix = base ^ "." ^ suffix in
  List.iter (fun constant ->
      if declares_constant signature constant then
        refuse ("constant " ^ constant ^ " is already declared")) [ base; named "step" ];
  let expression = Well_founded_definition.expression analysis in
  let parameters = Well_founded_definition.parameters analysis in
  let arguments = Well_founded_definition.arguments analysis in
  let input = Well_founded_definition.input analysis in
  let count = List.length arguments in
  let result = result_type expression in
  let delay_fact suffix = fact ("Prelude.Delay.delay." ^ suffix) in
  let recursion_fact suffix = fact ("Prelude.Recursion." ^ suffix) in
  let now_converges = delay_fact "now_converges" and bind_converges = delay_fact "bind_converges" in
  let immediate_now = delay_fact "immediate_now" and immediate_bind = delay_fact "immediate_bind" in
  let fixpoint_converges = delay_fact "fixpoint_converges" and fixpoint_unfold = delay_fact "fixpoint_unfold" in
  (* The delay monad's type and constants, read off its laws. *)
  let converges_name, now_name, delay_name =
    let left, _ = destruct_equation (matrix (conclusion now_converges)) in
    let converges, now_arguments = head left in
    let now = Internal_error.head now_arguments in
    converges, fst (head now), fst (destruct_type (type_of now)) in
  let first_argument law = Internal_error.head (snd (head (fst (destruct_equation (final (matrix (conclusion law))))))) in
  let bind_name = fst (head (first_argument bind_converges)) in
  let fixpoint_name = fst (head (first_argument fixpoint_converges)) in
  let immediate_name = fst (head (matrix (conclusion immediate_now))) in
  let delay ty = make_type signature (delay_name, [ ty ]) in
  let now value = apply_constant signature now_name [ value ] (delay (type_of value)) in
  let converges computation value = apply_constant signature converges_name [ computation; value ] prop_type in
  let immediate computation = apply_constant signature immediate_name [ computation ] prop_type in
  (* The body read in the delay monad: a value returns now, a call is [d] at
     its argument, and a call's result is bound by [delay.bind]. *)
  let rec translate d = function
    | Return value -> now value
    | Call (argument, _) -> make_application (d, argument)
    | Bind (variable, first, body) ->
        apply_constant signature bind_name [ translate d first; make_abstraction (variable, translate d body) ]
          (delay (result_type body))
    | Cases (scrutinee, operator, ty, branches) ->
        apply_constant signature operator
          (List.map (fun (variables, body) -> make_abstractions (variables, translate d body)) branches @ [ scrutinee ])
          (delay ty)
    | Let local -> local_definition signature local (translate d local.within)
    | (Lambda _ | Map _) as expression -> check_calls expression; assert false in
  let positions = List.fold_left (fun positions (written, argument) ->
      positions @ [ variant (positions @ parameters) (make_variable (written, type_of argument)) ])
      [] (Well_founded_definition.positions analysis) in
  let avoid = input :: parameters @ positions @ arguments @ variables expression in
  let output = variant avoid (make_variable ("r", result)) in
  let avoid = output :: avoid in
  let fresh base ty taken = variant (taken @ avoid) (make_variable (base, ty)) in
  let relation_type = make_function_type (type_of input, make_function_type (result, prop_type)) in
  let computations = fresh "D" (make_function_type (type_of input, delay result)) [] in
  let g = fresh "G" relation_type [ computations ] in
  let h = fresh "H" relation_type [ computations; g ] in
  let family = fresh "P" (make_function_type (nat_type, relation_type)) [ computations; g; h ] in
  let declared = [ computations; g; h; family ] in
  let element = fresh "a" (type_of input) declared and value = fresh "s" result declared in
  (* [f.step = λps D i. body[D]] and [f = λps xs. delay.fixpoint (f.step ps) (xs)]. *)
  let step_definition =
    let body = make_abstractions (parameters @ [ computations; input ], translate computations expression) in
    Environment.declare environment (fun signature ->
        new_basic_definition signature (make_equation (make_variable (named "step", type_of body), body))) in
  let step_at = make_applications (left_side (conclusion step_definition), parameters) in
  let definition =
    let body = make_abstractions (parameters @ arguments,
                                  apply_constant signature fixpoint_name [ step_at; T.tuple arguments ] (delay result)) in
    Environment.declare environment (fun signature ->
        new_basic_definition signature (make_equation (make_variable (base, type_of body), body))) in
  let constant = left_side (conclusion definition) in
  let context = { Recursion_certificate.environment; fact; order = input; input; previous = g;
    bound = World.intuitionistic; control; ambient = parameters;
    decrease = (fun _ -> Internal_error.violated "a computation has no decrease") } in
  let restate = transfer beta_normalise_conversion in
  let operator term = fst (destruct_application term) in
  (* [⊢ body[D] ⇓ o = rel[λa s. D a ⇓ s] e o]: the step reads as the
     relational step at what the calls return. *)
  let returned = make_abstractions ([ element; value ], converges (make_application (computations, element)) value) in
  let rec reads expression output =
    Search_control.step control;
    let stated = make_equation (converges (translate computations expression) output,
                                relation signature returned expression output) in
    match expression with
    | Return value ->
        restate stated (transitivity (specialise_named [ "a", value; "r", output ] now_converges) (commute value output))
    | Call _ -> restate stated (reflexive (left_side stated))
    | Bind (variable, first, body) ->
        let first_term = translate computations first and body_term = translate computations body in
        let law = specialise_named [ "d", first_term; "g", make_abstraction (variable, body_term); "r", output ] bind_converges in
        let conjunction = make_conjunction (converges first_term variable, converges body_term output) in
        let quantified = make_exists (variable, conjunction) in
        let law = restate (make_equation (left_side stated, quantified)) law in
        let both = application_congruence (apply_to_term (operator (operator conjunction)) (reads first variable))
            (reads body output) in
        restate stated (transitivity law (apply_to_term (operator quantified) (abstraction_congruence variable both)))
    | Cases (scrutinee, operator, _, branches) ->
        Recursion_certificate.cases context [] scrutinee operator branches stated (fun _ _ branch -> reads branch output)
    | Let local -> Recursion_certificate.unfolding signature stated (Recursion_certificate.at_bound local (reads local.within output))
    | Lambda _ | Map _ -> check_calls expression; assert false in
  (* [∀a. immediate (D a) ⊢ immediate body[D]]: the step returns at once
     when its calls do. *)
  let prompt_hypothesis = make_forall (element, immediate (make_application (computations, element))) in
  let rec prompt expression =
    Search_control.step control;
    match expression with
    | Return value -> specialise_named [ "a", value ] immediate_now
    | Call (argument, _) -> specialise argument (assumption prompt_hypothesis)
    | Bind (variable, first, body) ->
        let rest = make_abstraction (variable, translate computations body) in
        let law = modus_ponens (specialise_named [ "d", translate computations first; "g", rest ] immediate_bind)
            (prompt first) in
        let premise, _ = destruct_implication (conclusion law) in
        modus_ponens law (restate premise (generalise variable (prompt body)))
    | Cases (scrutinee, operator, _, branches) ->
        Recursion_certificate.cases context [ prompt_hypothesis ] scrutinee operator branches
          (immediate (translate computations expression)) (fun _ _ branch -> prompt branch)
    | Let local ->
        Recursion_certificate.unfolding signature (immediate (translate computations expression)) (Recursion_certificate.at_bound local (prompt local.within))
    | Lambda _ | Map _ -> check_calls expression; assert false in
  (* [directed_family P ⊢ rel[λa s. ∃k. P k a s] e o ⇒ ∃k. rel[P k] e o]:
     the calls' results, finitely many, all lie in one member. *)
  let index = fresh "k" nat_type declared in
  let directed_at = specialise_matching family (recursion_fact "directed_family.def") in
  let directed = left_side (conclusion directed_at) in
  let bounded = equality_modus_ponens directed_at (assumption directed) in
  let union = make_abstractions ([ element; value ], make_exists (index, make_applications (family, [ index; element; value ]))) in
  let member k = make_application (family, k) in
  let rec continuous expression output =
    Search_control.step control;
    let left = relation signature union expression output in
    let some = make_exists (index, relation signature (member index) expression output) in
    match expression with
    | Return _ -> discharge left (exists some zero_term (assumption left))
    | Call _ -> discharge left (restate some (assumption left))
    | Bind (variable, first, body) ->
        let _, inner = destruct_exists left in
        let held_first, held_body = conjunct_pair (assumption inner) in
        let first_some = modus_ponens (continuous first variable) held_first in
        let body_some = modus_ponens (continuous body output) held_body in
        let taken = index :: output :: declared @ variables expression in
        let first_index = fresh "k" nat_type taken in
        let body_index = fresh "k" nat_type (first_index :: taken) in
        let common = fresh "k" nat_type (first_index :: body_index :: taken) in
        let at index theorem =
          let bound, body = destruct_exists (conclusion theorem) in
          substitute [ index, to_variable bound ] body in
        let first_at = at first_index first_some and body_at = at body_index body_some in
        let bound = specialise_list [ first_index; body_index ] bounded in
        let first_below, body_below = conjunct_pair (assumption (at common bound)) in
        let lift below index expression output =
          let raised = monotone context signature (conclusion below) (member index) (member common) expression output in
          prove_hypothesis below raised in
        let mapped = conj (modus_ponens (lift first_below first_index first variable) (assumption first_at))
            (modus_ponens (lift body_below body_index body output) (assumption body_at)) in
        let found = exists some common (exists (relation signature (member common) expression output) variable mapped) in
        let found = choose first_index first_some (choose body_index body_some (choose common bound found)) in
        discharge left (choose variable (assumption left) found)
    | Cases (scrutinee, operator, _, branches) ->
        Recursion_certificate.cases context [ directed ] scrutinee operator branches (make_implication (left, some))
          (fun _ _ branch -> continuous branch output)
    | Let local -> Recursion_certificate.unfolding signature (make_implication (left, some)) (Recursion_certificate.at_bound local (continuous local.within output))
    | Lambda _ | Map _ -> check_calls expression; assert false in
  (* The hypotheses of [delay.fixpoint_converges] at the step, its rule on
     relations and the graph, each proved unfolded. *)
  let rule = make_abstractions ([ g; input; output ], relation signature g expression output) in
  let definitions = List.map delay_fact [ "reads.def"; "prompt.def" ]
                    @ List.map recursion_fact [ "monotone_step.def"; "continuous_step.def"; "least_solution.def";
                                                "directed_family.def" ] in
  let unfolded = exhaustively control (then_conversion
      (Rewrite.pure_rewrite_conversion (step_definition :: definitions)) beta_normalise_conversion) in
  let proofs =
    let below = make_iterated_forall ([ input; output ], make_implication (make_applications (g, [ input; output ]),
                                                                          make_applications (h, [ input; output ]))) in
    let raised = monotone context signature below g h expression output in
    [ generalise_list [ computations; input; output ] (reads expression output);
      generalise_list [ g; h ] (discharge below (generalise_list [ input; output ] raised));
      generalise family (discharge directed (generalise_list [ input; output ] (continuous expression output)));
      generalise computations (discharge prompt_hypothesis (generalise input (prompt expression)));
      conj graph.relation_intro (specialise_list parameters graph.relation_induct);
      graph.relation_deterministic ] in
  let at law =
    let law = specialise_named [ "step", step_at; "rule", rule; "graph", graph.relation;
                                 "x", T.tuple positions; "r", output ] law in
    List.fold_left (fun law proof ->
        let premise, _ = destruct_implication (conclusion law) in
        modus_ponens law (transfer unfolded premise proof)) law proofs in
  (* Published over the explicit arguments, with [f ps xs] for the fixpoint
     and each call [f ps a]. *)
  let normal = then_conversion beta_normalise_conversion (Rewrite.pure_rewrite_conversion T.rewrites) in
  let computed = exhaustively control (then_conversion
      (Rewrite.pure_rewrite_conversion [ definition; step_definition ]) normal) in
  let applied values = make_applications (constant, parameters @ values) in
  let publish statement theorem = generalise_list (parameters @ positions @ [ output ]) (transfer computed statement theorem) in
  let converges_law =
    publish (make_equation (converges (applied positions) output,
                            make_applications (graph.constant, parameters @ positions @ [ output ])))
      (at fixpoint_converges) in
  let unfold_law =
    let calls = make_abstraction (element, applied (T.projections count element)) in
    let body = substitute [ T.tuple positions, to_variable input ] (translate calls expression) in
    publish (make_equation (converges (applied positions) output,
                            converges (right_side (conclusion (normal body))) output))
      (at fixpoint_unfold) in
  { step = step_definition; definition; converges = converges_law; unfold = unfold_law }
