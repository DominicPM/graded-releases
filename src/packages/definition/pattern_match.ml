[@@@warning "+4"]

(** Compilation of sequential pattern equations into case trees, and the
    proofs that relate a tree to the equations it was compiled from. *)
open Kernel
open Syntax
open Conversion
open Logic

include Match_tree

let constructor_name term = fst (destruct_constant term)

let field_types = Recursive_expression.field_types

let case_operators = Recursive_expression.case_operators

let interface environment ty name = interface_syntax (Environment.syntax environment) ty name

let arity_of environment constructor =
  Syntax_context.constructor_arity (Environment.syntax environment) (fst (destruct_constant constructor))

let type_hint = Recursive_expression.type_hint

let internal name = String.length name > 0 && name.[0] = '_'

(* The name a pattern gives its argument, unless it is generated. *)
let written_name = function
  | Definition_spec.Variable (name, _) when not (internal name) -> Some name
  | Variable _ | Constructor _ -> None

let apart = Recursive_expression.apart

type row = {
  index : int;
  cells : Definition_spec.pattern option list;
  bindings : (term * var) list;
  body : term;
}

let replace_at c replacement list =
  List.concat (List.mapi (fun i x -> if i = c then replacement else [x]) list)

let apply_path path term = List.fold_left (fun term (value, variable) -> substitute [value, variable] term) term path

let occurrence_order terms =
  List.fold_left (fun acc term ->
      List.fold_left (fun acc v -> if term_member v acc then acc else acc @ [v]) acc (free_variables term)) [] terms

(** [compile environment ~prefix ?root spec] reads the equations of [spec]
    as sequential, first-match patterns over its arguments and compiles them
    into a case tree. The first [prefix] arguments are fixed variables. With
    [root], the tree splits that argument first. Every argument vector must
    be matched and every equation used. *)
let compile environment ~prefix:count ?root (spec : Definition_spec.t) =
  let function_ = make_variable (Ident.to_string spec.name, spec.signature) in
  let first = Internal_error.head spec.clauses in
  let arity = List.length first.arguments in
  let result = type_of first.body in
  let rows = List.mapi (fun index (clause : Definition_spec.clause) ->
      {index; cells = List.map Option.some clause.arguments; bindings = []; body = clause.body}) spec.clauses in
  (* An argument is named after a variable that stands for it in some
     equation, unless another equation names a part of a pattern so: the
     parts are then free to keep their written names. *)
  let nested = List.concat_map (fun (clause : Definition_spec.clause) ->
      List.concat_map (function
          | Definition_spec.Constructor _ as pattern -> List.map fst (Definition_spec.pattern_variables pattern)
          | Variable _ -> []) clause.arguments) spec.clauses in
  let hint_at i =
    List.find_map (fun (clause : Definition_spec.clause) ->
        match written_name (Internal_error.nth clause.arguments i) with
        | Some name when not (List.mem name nested) -> Some name
        | _ -> None) spec.clauses in
  let prefix = fixed_parameters ~package:"define" ~count spec in
  let columns = List.fold_left (fun columns i ->
      if i < count then columns @ [Internal_error.nth prefix i] else
      let ty = type_of (Definition_spec.pattern_term (Internal_error.nth first.arguments i)) in
      let name = Option.value ~default:(type_hint ty) (hint_at i) in
      columns @ [apart (function_ :: columns) name ty]) [] (List.init arity Fun.id) in
  let leaves = ref [] and used = Hashtbl.create 8 in
  let show_lhs lhs =
    let explicit = List.filteri (fun i _ -> i >= count) lhs in
    let display = make_variable (Ident.basename spec.name, List.fold_right (fun a t -> make_function_type (type_of a, t)) explicit result) in
    let term = make_applications (display, explicit) in
    Printer.string_of_term {(Printer.options (Environment.syntax environment)) with fixed = free_variables term} term in
  let field_hint rows c constructor i ty =
    (* Only this constructor names its field. *)
    List.find_map (fun row -> match Internal_error.nth row.cells c with
    | Some (Definition_spec.Constructor (head, patterns)) when constructor_name head = constructor_name constructor ->
        written_name (Internal_error.nth patterns i)
    | Some (Definition_spec.Constructor _ | Variable _) | None -> None) rows |> Option.value ~default:(type_hint ty) in
  let rec build columns rows path lhs avoid =
    match rows with
    | [] -> Refusal.refuse ("define: the equations do not cover " ^ show_lhs lhs)
    | first :: _ ->
        let constructor_column = List.find_index (function Some (Definition_spec.Constructor _) -> true | Some (Variable _) | None -> false) first.cells in
        let column = match root, path with
          | Some root, [] -> Some root
          | _ -> constructor_column in
        match column with
        | None ->
            Hashtbl.replace used first.index ();
            let bindings = first.bindings @ List.concat (List.map2 (fun column cell -> match cell with
            | Some (Definition_spec.Variable v) -> [column, to_variable (make_variable v)]
            | Some (Constructor _) | None -> []) columns first.cells) in
            let body = apply_path path (substitute bindings first.body) in
            let variables = occurrence_order lhs in
            let presented = presented_names (Environment.syntax environment) ~avoid:(function_ :: prefix) ~fixed:prefix
                ~path ~bindings variables in
            let leaf = {equation = first.index; arguments = lhs; body; path; guards = []; variables; presented} in
            leaves := leaf :: !leaves;
            Leaf (List.length !leaves - 1)
        | Some c ->
            let scrutinee = Internal_error.nth columns c in
            let name = match List.find_map (fun row -> match Internal_error.nth row.cells c with
            | Some (Definition_spec.Constructor (head, _)) -> Some (constructor_name head)
            | Some (Variable _) | None -> None) rows with
              | Some name -> name
              | None -> Refusal.refuse "define: no constructor pattern at the recursion argument" in
            let interface = interface environment (type_of scrutinee) name in
            let branches = List.map (fun constructor ->
                let arity = arity_of environment constructor in
                let types = field_types arity (type_of constructor) in
                let fields = List.fold_left (fun fields (i, ty) ->
                    fields @ [apart (fields @ avoid) (field_hint rows c constructor i ty) ty])
                    [] (List.mapi (fun i ty -> i, ty) types) in
                let value = make_applications (constructor, fields) in
                let rows = List.filter_map (fun row -> match Internal_error.nth row.cells c with
                    | Some (Definition_spec.Constructor (head, patterns)) ->
                        if constructor_name head = constructor_name constructor then
                          Some {row with cells = replace_at c (List.map Option.some patterns) row.cells}
                        else None
                    | Some (Definition_spec.Variable v) ->
                        Some {row with bindings = (scrutinee, to_variable (make_variable v)) :: row.bindings;
                                       cells = replace_at c (List.map (fun _ -> None) fields) row.cells}
                    | None -> Some {row with cells = replace_at c (List.map (fun _ -> None) fields) row.cells}) rows in
                let subtree = build (replace_at c fields columns) rows (path @ [value, to_variable scrutinee])
                    (List.map (substitute [value, to_variable scrutinee]) lhs) (fields @ avoid) in
                {constructor; fields; subtree}) interface.constructors in
            Split {scrutinee; interface; branches}
  in
  let tree = build columns rows [] columns (function_ :: columns) in
  List.iteri (fun index _ ->
      if not (Hashtbl.mem used index) then
        Refusal.refuse (Printf.sprintf "define: equation %d is never used, since earlier equations match everything it matches" (index + 1)))
    spec.clauses;
  let names = List.mapi (fun i column ->
      match List.find_map (fun (clause : Definition_spec.clause) ->
          written_name (Internal_error.nth clause.arguments i)) spec.clauses with
      | Some name -> name
      | None -> fst (destruct_variable column)) columns in
  {function_; prefix; columns; names; result; tree; leaves = Array.of_list (List.rev !leaves); literals = []}

(** The leaves under a tree, in order. *)
let rec leaves_of = function
  | Leaf i -> [i]
  | Split split | Test split -> List.concat_map (fun branch -> leaves_of branch.subtree) split.branches

let has_split compiled = match compiled.tree with Leaf _ -> false | Split _ | Test _ -> true

let operator_of environment (split : split) = match split.interface.operator with
  | Some operator -> operator
  | None ->
      Refusal.refuse ("define: matching inside a " ^ Printer.string_of_type (Printer.options (Environment.syntax environment)) (type_of split.scrutinee)
                      ^ " needs its case analysis; declare or import its case_analysis notation")

(** The tree as a term: nested case analyses, with [leaf i] at each leaf. *)
let rec term_of environment result leaf = function
  | Leaf i -> leaf i
  | Split split | Test split ->
      let operator = operator_of environment split in
      let branches = List.map (fun branch ->
          make_abstractions (branch.fields, term_of environment result leaf branch.subtree)) split.branches in
      Recursive_expression.apply_constant (Environment.signature environment) operator (branches @ [split.scrutinee]) result

(** [⊢ op b1 … bn (C_j a1 … am) = b_j a1 … am] for the [j]th constructor. *)
let computation environment operator constructors j branches arguments result =
  let avoid = free_variables_of_list (branches @ arguments) in
  let fs = List.fold_left (fun fs b -> fs @ [variant (fs @ avoid) (make_variable ("f", type_of b))]) [] branches in
  let xs = List.fold_left (fun xs a -> xs @ [variant (xs @ fs @ avoid) (make_variable ("x", type_of a))]) [] arguments in
  let signature = Environment.signature environment in
  let lhs = Recursive_expression.apply_constant signature operator (fs @ [make_applications (Internal_error.nth constructors j, xs)]) result in
  let expected = make_applications (Internal_error.nth fs j, xs) in
  let equations = Simp.rules_for (Environment.snapshot environment).simplifier operator |> List.concat_map conjuncts in
  let computes equation = match Rewrite.top_rewrite_conversion equation lhs with
    | th when alpha_equal (right_side (conclusion th)) expected -> Some th
    | _ | exception Refusal.Refused _ -> None in
  match List.find_map computes equations with
  | Some th -> instantiate_theorem (List.combine (branches @ arguments) (List.map to_variable (fs @ xs))) th
  | None -> Refusal.refuse ("define: the case analysis " ^ operator ^ " has no equation computing it on "
                      ^ constructor_name (Internal_error.nth constructors j))

(** Beta-reduce an abstraction over [count] variables applied to [count]
    arguments, and nothing else. *)
let rec head_beta count term =
  if count = 0 then reflexive term else
  let inner = operator_conversion (head_beta (count - 1)) term in
  transitivity inner (beta_conversion (right_side (conclusion inner)))

(** [descend environment tree theorem]: [theorem] is [⊢ l = t], with [t]
    the tree's term over its free split variables. For each leaf, [⊢ l' = b]
    where [l'] is [l] along the leaf's path and [b] the leaf's term: each
    split variable is instantiated by its constructor and the case analysis
    reduced. The work at a split is shared by the leaves below it. *)
let descend environment tree theorem =
  let rec go tree theorem acc =
    match tree with
    | Leaf i -> (i, theorem) :: acc
    | Test split ->
        let operator = operator_of environment split in
        List.fold_left (fun acc (j, branch) ->
            let guard = make_equation (split.scrutinee, branch.constructor) in
            let term = right_side (conclusion theorem) in
            let changed = application_congruence (reflexive (Syntax.operator term)) (assumption guard) in
            let instance = transitivity theorem changed in
            let _, arguments = strip_applications (right_side (conclusion instance)) in
            let branches = List.filteri (fun i _ -> i < List.length split.branches) arguments in
            let step = computation environment operator split.interface.constructors j branches [] (type_of term) in
            go branch.subtree (transitivity instance step) acc) acc (List.mapi (fun j b -> j,b) split.branches)
    | Split split ->
        let operator = operator_of environment split in
        List.fold_left (fun acc (j, branch) ->
            let value = make_applications (branch.constructor, branch.fields) in
            let instance = instantiate_theorem [value, to_variable split.scrutinee] theorem in
            let term = right_side (conclusion instance) in
            let _, arguments = strip_applications term in
            let branches = List.filteri (fun i _ -> i < List.length split.branches) arguments in
            let step = computation environment operator split.interface.constructors j branches branch.fields (type_of term) in
            let reduced = transitivity instance (transitivity step (head_beta (List.length branch.fields) (right_side (conclusion step)))) in
            go branch.subtree reduced acc) acc (List.mapi (fun j b -> j, b) split.branches)
  in
  List.rev (go tree theorem [])

(** From [⊢ s = t] and [⊢ φ[t/s]], derive [⊢ φ]. *)
let transport phi variable equation theorem =
  let lambda = make_abstraction (variable, phi) in
  let congruence = apply_to_term lambda equation in
  let left = beta_conversion (left_side (conclusion congruence)) and right = beta_conversion (right_side (conclusion congruence)) in
  let unfolded = transitivity (sym left) (transitivity congruence right) in
  equality_modus_ponens (sym unfolded) theorem

(** [cases_over tree phi leaf] proves [phi], in which the tree's split
    variables are free, from a proof of each leaf's instance: [leaf i phi_i]
    proves [phi_i], [phi] under the leaf's path. Each split is closed by the
    datatype's exhaustion theorem. *)
let cases_over tree phi leaf =
  let rec go tree phi leaf =
    match tree with
    | Leaf i -> leaf i phi
    | Test split ->
        let proofs = List.map (fun branch ->
            let guard = make_equation (split.scrutinee, branch.constructor) in
            go branch.subtree (make_implication(guard,phi)) (fun i guarded ->
                let guard,phi=destruct_implication guarded in discharge guard (leaf i phi))) split.branches in
        let coverage = specialise split.scrutinee split.interface.exhaustion in
        let disjuncts = split_n destruct_disjunction (List.length split.branches) (conclusion coverage) in
        disj_elim disjuncts coverage (fun index alternative -> modus_ponens (Internal_error.nth proofs index) alternative) 0
    | Split split ->
        let proofs = List.map (fun branch ->
            let value = make_applications (branch.constructor, branch.fields) in
            generalise_list branch.fields (go branch.subtree (substitute [value, to_variable split.scrutinee] phi) leaf)) split.branches in
        let coverage = specialise split.scrutinee split.interface.exhaustion in
        let disjuncts = split_n destruct_disjunction (List.length split.branches) (conclusion coverage) in
        let avoid = split.scrutinee :: free_variables phi @ free_variables_of_list (List.concat_map (fun th -> hypotheses th) proofs) in
        disj_elim disjuncts coverage (fun _ alternative ->
            let count = List.length (fst (strip_exists (conclusion alternative))) in
            choose_chain_fresh avoid count alternative (fun witnesses equation ->
                let constructor = fst (strip_applications (right_side (conclusion equation))) in
                let index = List.find_index (fun branch -> constructor_name branch.constructor = constructor_name constructor) split.branches |> Internal_error.expected "the constructor's position" in
                let instance = specialise_list witnesses (Internal_error.nth proofs index) in
                transport phi split.scrutinee equation instance)) 0
  in
  go tree phi leaf

(** [cases_with_equations tree phi leaf] proves [phi] by the tree's case
    splits without substituting into it: [leaf i equations] proves [phi]
    from the path's equations [s = C ys], outermost first, which it may use
    as hypotheses. *)
let cases_with_equations tree phi leaf =
  let rec go tree equations =
    match tree with
    | Leaf i -> leaf i (List.rev equations)
    | Test split ->
        let proofs = List.map (fun branch ->
            let guard = make_equation (split.scrutinee, branch.constructor) in
            discharge guard (go branch.subtree (assumption guard :: equations))) split.branches in
        let coverage = specialise split.scrutinee split.interface.exhaustion in
        let disjuncts = split_n destruct_disjunction (List.length split.branches) (conclusion coverage) in
        disj_elim disjuncts coverage (fun index alternative -> modus_ponens (Internal_error.nth proofs index) alternative) 0
    | Split split ->
        let proofs = List.map (fun branch ->
            let equation = make_equation (split.scrutinee, make_applications (branch.constructor, branch.fields)) in
            generalise_list branch.fields (discharge equation (go branch.subtree (assumption equation :: equations)))) split.branches in
        let coverage = specialise split.scrutinee split.interface.exhaustion in
        let disjuncts = split_n destruct_disjunction (List.length split.branches) (conclusion coverage) in
        let avoid = split.scrutinee :: free_variables phi @ free_variables_of_list (List.concat_map (fun th -> hypotheses th) proofs) in
        disj_elim disjuncts coverage (fun _ alternative ->
            let count = List.length (fst (strip_exists (conclusion alternative))) in
            choose_chain_fresh avoid count alternative (fun witnesses equation ->
                let constructor = fst (strip_applications (right_side (conclusion equation))) in
                let index = List.find_index (fun branch -> constructor_name branch.constructor = constructor_name constructor) split.branches |> Internal_error.expected "the constructor's position" in
                modus_ponens (specialise_list witnesses (Internal_error.nth proofs index)) equation)) 0
  in
  go tree []

(** The equation [column = value] for a column along a leaf's path, from the
    path's equations: its own split, with each later split substituted. *)
let path_equation equations column =
  let rec from = function
    | [] -> None
    | e :: rest when term_equal (left_side (conclusion e)) column -> Some (List.fold_left (fun th later -> if is_variable(left_side(conclusion later)) then substitution_rule [later] th else th) e rest)
    | _ :: rest -> from rest in
  from equations

let discharge_guards ?(substitutions=[]) leaf theorem =
  List.fold_right discharge (List.map (substitute substitutions) leaf.guards) theorem

(* The head and arguments of the left side of an equation [⊢ ∀xs. f ps = r]. *)
let equation_arguments theorem =
  strip_applications (left_side (snd (strip_forall (conclusion theorem))))

(* Each equation of a theorem on its own, [⊢ ∀xs. A ∧ B] giving
   [⊢ ∀ys. A] and [⊢ ∀zs. B], each quantified over the variables it uses. *)
let rec equation_clauses theorem =
  let variables, body = strip_forall (conclusion theorem) in
  if not (is_conjunction body) then [theorem] else
    List.concat_map (fun conjunct ->
        let used = free_variables (conclusion conjunct) in
        equation_clauses (generalise_list (List.filter (fun x -> term_member x used) variables) conjunct))
      (conjuncts (specialise_list variables theorem))

let expansion_limit = 4096

let complete_equations ?control ?(limit = expansion_limit) (syntax : Syntax_context.t) equations =
  let control = Search_control.resolve control in
  let constructor term = match[@warning "-4"] strip_applications term with
    | Constant (symbol, _), arguments when Datatype_registry.is_constructor syntax.datatypes symbol.name ->
        Some (symbol.name, arguments)
    | _ -> None in
  (* Whether some argument vector matches both patterns; a pattern that is
     neither a variable nor a constructor may match anything it equals. *)
  let rec unifiable p q =
    Search_control.step control;
    is_variable p || is_variable q ||
    match constructor p, constructor q with
    | Some (c, ps), Some (d, qs) -> String.equal c d && List.equal unifiable ps qs
    | Some _, None | None, Some _ | None, None -> true in
  (* Whether every argument vector [q] matches also matches [p]. *)
  let rec generalises p q =
    Search_control.step control;
    is_variable p ||
    match constructor p, constructor q with
    | Some (c, ps), Some (d, qs) -> String.equal c d && List.equal generalises ps qs
    | Some _, None | None, Some _ | None, None -> term_equal p q in
  (* A variable of [q], with the constructor [p] has in its place. *)
  let rec splitting p q =
    if is_variable p then None
    else if is_variable q then Option.map (fun (name, _) -> q, name) (constructor p)
    else match constructor p, constructor q with
      | Some (_, ps), Some (_, qs) -> List.find_map (fun (p, q) -> splitting p q) (List.combine ps qs)
      | Some _, None | None, Some _ | None, None -> None in
  (* Every instance a split produces is one more equation to keep, and the
     datatype's constructors may be as many as a processor's instructions, so
     the instances of one function are counted against [limit]. *)
  let produced = ref 0 in
  (* The equation at each constructor of the split variable's type. *)
  let instances clause (variable, name) =
    let variables, _ = strip_forall (conclusion clause) in
    let interface = interface_syntax syntax (type_of variable) name in
    List.map (fun constructor ->
        Search_control.step control;
        incr produced;
        if !produced > limit then
          Refusal.refuse (Printf.sprintf "the overlapping equations expand to more than %d instances; \
                                          state them with patterns that do not overlap" limit);
        let types = field_types (arity interface constructor) (type_of constructor) in
        let fields = List.rev (List.fold_left (fun fields ty ->
            apart (variables @ List.rev fields) (type_hint ty) ty :: fields) [] types) in
        let value = make_applications (constructor, fields) in
        let place values = List.concat_map (fun x -> if term_equal x variable then values else [x]) variables in
        generalise_list (place fields) (specialise_list (place [value]) clause))
      interface.constructors in
  let changed = ref false in
  (* The earlier equations are searched in their own order, so that the first
     overlapping one decides; they are kept in a growable array rather than a
     list that is appended to. *)
  let earlier = Dynarray.create () in
  let first_overlap head arguments =
    let found = ref None and index = ref 0 in
    while Option.is_none !found && !index < Dynarray.length earlier do
      Search_control.step control;
      let other = Dynarray.get earlier !index in
      let other_head, others = other in
      if term_equal other_head head && List.compare_lengths others arguments = 0 && List.for_all2 unifiable others arguments
      then found := Some other;
      incr index
    done;
    !found in
  let rec complete clause =
    Search_control.step control;
    let head, arguments = equation_arguments clause in
    match first_overlap head arguments with
    | None -> [clause]
    | Some (_, other) when List.for_all2 generalises other arguments -> changed := true; []
    | Some (_, other) ->
        match List.find_map (fun (p, q) -> splitting p q) (List.combine other arguments) with
        | None -> [clause]
        | Some split -> changed := true; List.concat_map complete (instances clause split) in
  let clauses = List.concat_map equation_clauses equations in
  (* Guarded or propositional statements are not pattern equations. *)
  if not (List.for_all (fun clause -> Option.is_some (as_equation (snd (strip_forall (conclusion clause))))) clauses)
  then equations else
  let completed = List.fold_left (fun completed clause ->
      let instances = complete clause in
      Dynarray.add_last earlier (equation_arguments clause);
      List.rev_append instances completed) [] clauses in
  if !changed then List.rev completed else equations
