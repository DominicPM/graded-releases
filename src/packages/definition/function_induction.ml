[@@@warning "+4"]

(** Functional induction and case rules for definitions compiled from
    pattern equations. The statements are read off the completed equations;
    every proof goes through the kernel. *)
open Kernel
open Syntax
open Conversion
open Logic
open Rewrite
module P = Pattern_match

let implication premises conclusion = List.fold_right (fun p q -> make_implication (p, q)) premises conclusion

let drop count list = List.filteri (fun i _ -> i >= count) list

(** The recursive calls of a leaf's right side, read by the one collector
    every recursive definition shares. *)
let calls environment (compiled : P.t) body =
  Recursive_expression.sites environment ~package:"define" ~function_:compiled.function_
    ~arity:(List.length compiled.columns) ~parameters:compiled.prefix ~avoid:compiled.columns body

(** The leaves in the order the definition publishes them: by equation, and
    along the tree within one equation. *)
let order (compiled : P.t) =
  List.stable_sort (fun i j -> compare compiled.leaves.(i).P.equation compiled.leaves.(j).P.equation)
    (P.leaves_of compiled.tree)

(** Branch names: [eqN] for the equation numbered [N], and [eqN_K] for the
    [K]th of several instances that completion makes of it. *)
let names (compiled : P.t) order =
  let counts = Hashtbl.create 8 in
  List.iter (fun i -> let e = compiled.leaves.(i).P.equation in
              Hashtbl.replace counts e (1 + Option.value ~default:0 (Hashtbl.find_opt counts e))) order;
  let seen = Hashtbl.create 8 in
  List.map (fun i ->
      let e = compiled.leaves.(i).P.equation in
      let k = 1 + Option.value ~default:0 (Hashtbl.find_opt seen e) in
      Hashtbl.replace seen e k;
      if Hashtbl.find counts e = 1 then Printf.sprintf "eq%d" (e + 1) else Printf.sprintf "eq%d_%d" (e + 1) k) order

(** Every variable of the tree, which fresh names must avoid. *)
let tree_variables (compiled : P.t) =
  compiled.function_ :: compiled.columns
  @ List.concat_map (fun (leaf : P.leaf) -> free_variables_of_list (leaf.body :: leaf.arguments) @ List.map fst leaf.presented)
      (Array.to_list compiled.leaves)

type premise = {
  leaf : int;
  guards : term list;
  variables : term list;
  hypotheses : (Recursive_expression.site * term) list;
  callees : int list;
  statement : term;
  presented : term;
}

(** The calls of any of a group of functions defined together in a term of
    the definition [compiled], one of them, each with the index of the
    function it calls. *)
let group_calls environment (members : P.t array) (compiled : P.t) body =
  Recursive_expression.group_sites environment ~package:"define"
    ~functions:(Array.to_list (Array.map (fun (member : P.t) -> member.function_, List.length member.columns) members))
    ~parameters:compiled.prefix ~avoid:compiled.columns body

(** One premise per leaf of the [i]th of a group of functions: its
    equation's instance of its predicate, under an induction hypothesis for
    every call of any of the functions in its right side, at the predicate
    of the function called. Every function is read as its constant. *)
let group_premises environment (members : P.t array) ~constants predicates i order =
  let compiled = members.(i) in
  let count = List.length compiled.prefix in
  let substitution = Array.to_list (Array.map2 (fun constant (member : P.t) -> constant, to_variable member.function_) constants members) in
  List.map (fun l ->
      let leaf = compiled.leaves.(l) in
      let _, guard_calls = List.fold_left (fun (prior, found) guard ->
          let sites = group_calls environment members compiled (left_side guard) |> List.map (fun (j, (site : Recursive_expression.site)) ->
              j, {site with guards = prior @ site.guards}) in
          prior @ [guard], found @ sites) ([], []) leaf.guards in
      let found = guard_calls @ group_calls environment members compiled leaf.body in
      let hypotheses = List.map (fun (j, (call : Recursive_expression.site)) ->
          let used = List.filter (fun b -> List.exists (is_free_in b) (call.guards @ call.arguments)) call.binders in
          call, substitute substitution
            (make_iterated_forall (used, implication call.guards (make_applications (predicates.(j), call.arguments))))) found in
      let variables = List.filter (fun v -> not (term_member v compiled.prefix)) leaf.variables in
      let guards = List.map (substitute substitution) leaf.guards in
      let body = implication guards (implication (List.map snd hypotheses) (make_applications (predicates.(i), drop count leaf.arguments))) in
      let presented = make_iterated_forall (List.map fst leaf.presented, substitute leaf.presented body) in
      {leaf = l; guards; variables; hypotheses; callees = List.map fst found; statement = make_iterated_forall (variables, body); presented})
    order

(** One premise per leaf: its equation's instance of the predicate, under an
    induction hypothesis for every recursive call of its right side. *)
let premises environment (compiled : P.t) ~constant predicate order =
  group_premises environment [| compiled |] ~constants:[| constant |] [| predicate |] 0 order

(** The functional induction rule, [∀P. (case₁ ∧ … ∧ caseₙ) ⇒ ∀x₁ … xₖ. P x₁ … xₖ],
    and the predicate and premises it is stated with. *)
let rule_statement environment compiled ~constant order =
  let count = List.length compiled.P.prefix in
  let explicit = drop count compiled.columns in
  let predicate = P.apart (tree_variables compiled) "P"
      (List.fold_right (fun c t -> make_function_type (type_of c, t)) explicit prop_type) in
  let premises = premises environment compiled ~constant predicate order in
  predicate, explicit, premises, make_conjunctions (List.map (fun p -> p.presented) premises)

(** The explicit arguments as the rule's conclusion quantifies them, named
    as the equations name them where they can be. *)
let conclusion_variables (compiled : P.t) =
  let count = List.length compiled.prefix in
  List.fold_left (fun acc (column, name) -> acc @ [P.apart (acc @ compiled.prefix) name (type_of column)]) []
    (drop count (List.combine compiled.columns compiled.names))

(** Generalise the rule's conclusion over the explicit arguments under their
    display names. *)
let generalise_conclusion (compiled : P.t) explicit theorem =
  let names = conclusion_variables compiled in
  generalise_list names (instantiate_theorem (List.combine names (List.map to_variable explicit)) theorem)

(** The hypotheses of a premise instantiated at its leaf, in order. *)
let leaf_hypotheses premise theorem =
  let rec go count term =
    if count = 0 then [] else
    let antecedent, rest = destruct_implication term in
    antecedent :: go (count - 1) rest in
  go (List.length premise.hypotheses) (conclusion theorem)

(** Close a premise at its leaf from proofs of its induction hypotheses,
    each given the index of the function its call calls. *)
let close_group premise instance prove =
  let instance = List.fold_left (fun th guard -> modus_ponens th (assumption guard)) instance premise.guards in
  let antecedents = leaf_hypotheses premise instance in
  List.fold_left2 (fun th antecedent ((call, _), callee) ->
      let proof = prove callee call antecedent in
      if not (alpha_equal (conclusion proof) antecedent) then Refusal.refuse "define: an induction hypothesis was proved in another form";
      modus_ponens th proof) instance antecedents (List.combine premise.hypotheses premise.callees)

(** Close a premise at its leaf from proofs of its induction hypotheses. *)
let close premise instance prove = close_group premise instance (fun _ call antecedent -> prove call antecedent)

(** Prove [∀bs. gs ⇒ P c] from a proof of [P c] under the guards. *)
let hypothesis antecedent prove_conclusion =
  let rec strip term = match as_forall term with
    | Some (v, body) -> let vs, body = strip body in v :: vs, body
    | None -> [], term in
  let binders, body = strip antecedent in
  let rec guards term = match as_implication term with
    | Some (g, rest) -> let gs, c = guards rest in g :: gs, c
    | None -> [], term in
  let guards, conclusion = guards body in
  let proof = prove_conclusion (List.map assumption guards) conclusion in
  generalise_list binders (List.fold_right discharge guards proof)

(** Discharge the premises, each assumed on its own while the tree is
    walked, as the one conjunction the rule states. *)
let discharge_premises hypotheses premises theorem =
  let parts = conj_parts (List.length premises) (assumption hypotheses) in
  discharge hypotheses (List.fold_left (fun th part -> cut_hypothesis part th) theorem parts)

(** Structural functional induction, by induction on the datatype of the
    argument at [root], which the tree splits first. *)
let structural environment (compiled : P.t) ~root ~constant order =
  let predicate, explicit, premises, hypotheses = rule_statement environment compiled ~constant order in
  let count = List.length compiled.prefix in
  let assumed = List.map (fun p -> assumption p.presented) premises in
  let premise_of i = List.find (fun (p, _) -> p.leaf = i) (List.combine premises assumed) in
  let split = match compiled.tree with P.Split split -> split | P.Leaf _ | P.Test _ -> Refusal.refuse "define: structural recursion needs a pattern" in
  let a_p = Internal_error.nth compiled.columns root in
  let others = List.filter (fun c -> not (term_equal c a_p)) explicit in
  let q = make_abstraction (a_p, make_iterated_forall (others, make_applications (predicate, explicit))) in
  let datatype = Pattern_match.datatype split.interface in
  let element = type_of a_p in
  let types = type_match datatype.ty element [] in
  let induct = beta_rule (specialise q (instantiate_type_variables types datatype.induct)) in
  let steps_tm, _ = destruct_implication (conclusion induct) in
  let steps = split_n destruct_conjunction (List.length datatype.constructors) steps_tm in
  let steps = List.map2 (fun (dc : Datatype_registry.constructor) step_tm ->
      let branch = List.find (fun (b : P.branch) -> P.constructor_name b.constructor = Ident.to_string dc.name) split.branches in
      let rec instantiate fields term = match fields with
        | [] -> term
        | field :: rest -> let v, body = destruct_forall term in instantiate rest (substitute [field, to_variable v] body) in
      let target = instantiate branch.fields step_tm in
      (* The induction theorem has a hypothesis for each recursive and each
         nested argument, the latter by the nesting's universal predicate. *)
      let kinds = List.filter (function Datatype_registry.Rec, _ | Nested _, _ -> true | Field _, _ -> false)
          (List.combine dc.arguments branch.fields) in
      let recursive = kinds <> [] in
      let assumption = if recursive then Some (fst (destruct_implication target)) else None in
      let value = make_applications (branch.constructor, branch.fields) in
      let conclusion = make_applications (predicate, List.map (fun c -> if term_equal c a_p then value else c) explicit) in
      let phi = match assumption with Some a -> make_implication (a, conclusion) | None -> conclusion in
      let proof = P.cases_over (P.map_tree (substitute[constant,to_variable compiled.function_]) branch.subtree) phi (fun i phi_i ->
          let premise, assumed = premise_of i in
          let instance = specialise_list premise.variables assumed in
          let ih, _ = match assumption with Some _ -> let a, c = destruct_implication phi_i in Some a, c | None -> None, phi_i in
          let parts = match ih with
            | Some a -> List.combine kinds (conj_parts (List.length kinds) (Conversion.assumption a))
            | None -> [] in
          let ihs = List.filter_map (function (Datatype_registry.Rec, _), th -> Some th | ((Field _ | Nested _), _), _ -> None) parts in
          let nested = List.filter_map (function
          | (Datatype_registry.Nested nesting, field), th ->
              Some (Datatype_registry.instantiate_nesting types nesting, field, th)
          | ((Field _ | Rec), _), _ -> None) parts in
          let closed = close premise instance (fun call antecedent ->
              hypothesis antecedent (fun guards _ ->
                  let c_p = Internal_error.nth call.arguments (root - count) in
                  let c_others = List.filteri (fun i _ -> i <> root - count) call.arguments in
                  let c_others = List.map (substitute [constant, to_variable compiled.function_]) c_others in
                  let matching = List.find_opt (fun th ->
                      let _, body = strip_forall (Kernel.conclusion th) in
                      let _, args = strip_applications body in
                      alpha_equal (Internal_error.nth args (root - count)) c_p) ihs in
                  match matching with
                  | Some th -> specialise_list c_others th
                  | None ->
                      (* A call through a nested argument is on a member of
                         it, by its guards or by reflexivity for an access
                         path, and the member has the property by the
                         universal predicate's hypothesis. *)
                      let c_p = substitute [constant, to_variable compiled.function_] c_p in
                      let holds = List.find_map (fun (nesting, field, every) ->
                          let goal = Subterm.membership element nesting c_p field in
                          match Container_proof.derive (reflexive c_p :: guards @ Subterm.projections nesting.paths guards) goal with
                          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
                          | member -> Some (Subterm.member_holds element nesting q c_p field ~member ~every)) nested in
                      match holds with
                      | Some holds -> specialise_list c_others (beta_rule holds)
                      | None -> Internal_error.violated "a recursive call of a structural definition is not on an immediate subterm")) in
          match ih with Some a -> discharge a closed | None -> closed) in
      let proof = match assumption with
        | Some a -> discharge a (generalise_list others (undischarge proof))
        | None -> generalise_list others proof in
      generalise_list branch.fields proof) datatype.constructors steps in
  let all = modus_ponens induct (list_conj steps) in
  let conclusion = specialise_list others (specialise a_p all) in
  generalise predicate (discharge_premises hypotheses premises (generalise_conclusion compiled explicit conclusion))

(** {1 Functions defined together} *)

(** The explicit arguments of a definition, its columns after the fixed
    parameters. *)
let explicit (compiled : P.t) = drop (List.length compiled.prefix) compiled.columns

(** Each function's constant for its variable. *)
let constant_substitution (members : P.t array) constants =
  Array.to_list (Array.map2 (fun constant (member : P.t) -> constant, to_variable member.function_) constants members)

let group_statement environment (members : P.t array) ~constants orders =
  let avoid = List.concat_map tree_variables (Array.to_list members) in
  let predicates = Array.make (Array.length members) truth_term in
  Array.iteri (fun i (compiled : P.t) ->
      let taken = avoid @ Array.to_list (Array.sub predicates 0 i) in
      predicates.(i) <- P.apart taken ("P" ^ string_of_int (i + 1))
          (List.fold_right (fun c t -> make_function_type (type_of c, t)) (explicit compiled) prop_type)) members;
  let premises = Array.mapi (fun i _ -> group_premises environment members ~constants predicates i orders.(i)) members in
  let hypotheses = make_conjunctions (List.concat_map (List.map (fun p -> p.presented)) (Array.to_list premises)) in
  predicates, premises, hypotheses

let group_names (members : P.t array) orders =
  List.concat (List.mapi (fun i (compiled : P.t) ->
      let name = Ident.basename (Ident.of_string (fst (destruct_variable compiled.function_))) in
      List.map (fun case -> name ^ "_" ^ case) (names compiled orders.(i))) (Array.to_list members))

let group_rule (members : P.t array) predicates premises hypotheses proofs =
  let parts = Array.to_list (Array.mapi (fun i proof -> generalise_conclusion members.(i) (explicit members.(i)) proof) proofs) in
  generalise_list (Array.to_list predicates)
    (discharge_premises hypotheses (List.concat (Array.to_list premises)) (list_conj parts))

let group_structural environment (members : P.t array) ~constants ~orders ~roots ~induct ~sorts ~argument_sort =
  let predicates, premises, hypotheses = group_statement environment members ~constants orders in
  let read = substitute (constant_substitution members constants) in
  let sort_of i = Internal_error.expected "the position" (List.find_index (Int.equal i) sorts) in
  let a_p i = Internal_error.nth members.(i).columns roots.(i) in
  let others i = List.filter (fun c -> not (term_equal c (a_p i))) (explicit members.(i)) in
  let split i = match members.(i).tree with
    | P.Split split -> split
    | P.Leaf _ | P.Test _ -> Refusal.refuse "define: structural recursion needs a pattern" in
  let datatype i = P.datatype (split i).interface in
  let q i = make_abstraction (a_p i, make_iterated_forall (others i, make_applications (predicates.(i), explicit members.(i)))) in
  let instance = beta_rule (specialise_list (List.map q sorts) induct) in
  let steps_tm, _ = destruct_implication (conclusion instance) in
  let ordered = List.concat_map (fun i -> List.map (fun dc -> i, dc) (datatype i).constructors) sorts in
  let steps = split_n destruct_conjunction (List.length ordered) steps_tm in
  let assumed = Array.map (List.map (fun p -> p, assumption p.presented)) premises in
  let count i = List.length members.(i).prefix in
  let steps = List.map2 (fun (i, (dc : Datatype_registry.constructor)) step_tm ->
      let branch = List.find (fun (b : P.branch) -> P.constructor_name b.constructor = Ident.to_string dc.name) (split i).branches in
      let rec instantiate fields term = match fields with
        | [] -> term
        | field :: rest -> let v, body = destruct_forall term in instantiate rest (substitute [field, to_variable v] body) in
      let target = instantiate branch.fields step_tm in
      (* The joint induction has a hypothesis for each argument whose type
         is one of the group's, at that type's predicate. *)
      let kinds = List.filter_map (fun (argument, field) -> Option.map (fun t -> t, field) (argument_sort i argument))
          (List.combine dc.arguments branch.fields) in
      let assumed_step = if kinds = [] then None else Some (fst (destruct_implication target)) in
      let value = make_applications (branch.constructor, branch.fields) in
      let goal = make_applications (predicates.(i),
                                    List.map (fun c -> if term_equal c (a_p i) then value else c) (explicit members.(i))) in
      let phi = match assumed_step with Some a -> make_implication (a, goal) | None -> goal in
      let proof = P.cases_over (P.map_tree read branch.subtree) phi (fun l phi_l ->
          let premise, assumed = List.find (fun (p, _) -> p.leaf = l) assumed.(i) in
          let instance = specialise_list premise.variables assumed in
          let ih = Option.map (fun _ -> fst (destruct_implication phi_l)) assumed_step in
          let parts = match ih with
            | Some a -> List.combine (List.map fst kinds) (conj_parts (List.length kinds) (Conversion.assumption a))
            | None -> [] in
          let closed = close_group premise instance (fun callee (call : Recursive_expression.site) antecedent ->
              hypothesis antecedent (fun _ _ ->
                  let root = roots.(callee) - count callee in
                  let c_p = Internal_error.nth call.arguments root in
                  let c_others = List.map read (List.filteri (fun index _ -> index <> root) call.arguments) in
                  match List.find_opt (fun (sort, th) ->
                      sort = sort_of callee &&
                      (let _, body = strip_forall (Kernel.conclusion th) in
                       let _, arguments = strip_applications body in
                       alpha_equal (Internal_error.nth arguments root) c_p)) parts with
                  | Some (_, th) -> specialise_list c_others th
                  | None -> Internal_error.violated "a call of functions defined together is not on an immediate subterm")) in
          match ih with Some a -> discharge a closed | None -> closed) in
      let proof = match assumed_step with
        | Some a -> discharge a (generalise_list (others i) (undischarge proof))
        | None -> generalise_list (others i) proof in
      generalise_list branch.fields proof) ordered steps in
  let all = conj_parts (List.length sorts) (modus_ponens instance (list_conj steps)) in
  let proofs = Array.mapi (fun i _ -> specialise_list (others i) (specialise (a_p i) (Internal_error.nth all (sort_of i)))) members in
  group_rule members predicates premises hypotheses proofs

let restrict environment (members : P.t array) ~constants ~orders rule i =
  let compiled = members.(i) in
  let siblings = substitute (List.filteri (fun j _ -> j <> i) (constant_substitution members constants)) in
  let own = { compiled with tree = P.map_tree siblings compiled.tree;
                            leaves = Array.map (fun (leaf : P.leaf) ->
                                { leaf with body = siblings leaf.body; guards = List.map siblings leaf.guards }) compiled.leaves } in
  let predicate, _, local, local_hypotheses = rule_statement environment own ~constant:constants.(i) orders.(i) in
  let trivial j =
    if j = i then predicate else make_abstractions (explicit members.(j), truth_term) in
  let instance = beta_rule (specialise_list (List.init (Array.length members) trivial) rule) in
  let joint, _ = destruct_implication (Kernel.conclusion instance) in
  let owners = List.concat (List.mapi (fun j order -> List.map (fun _ -> j) order) (Array.to_list orders)) in
  let statements = split_n destruct_conjunction (List.length owners) joint in
  let pending = ref (conj_parts (List.length local) (assumption local_hypotheses)) in
  let rec antecedents term = match as_implication term with
    | Some (antecedent, rest) -> let found, goal = antecedents rest in antecedent :: found, goal
    | None -> [], term in
  let proofs = List.map2 (fun j statement ->
      let variables, body = strip_forall statement in
      let assumptions, goal = antecedents body in
      let proved =
        if j <> i then truth
        else
          (* The function's own premise, its guards and its hypotheses at
             its own calls being among the joint premise's. *)
          let own = Internal_error.head !pending in
          pending := Internal_error.tail !pending;
          let rec apply th = match as_implication (Kernel.conclusion th) with
            | Some (antecedent, _) ->
                (match List.find_opt (alpha_equal antecedent) assumptions with
                 | Some found -> apply (modus_ponens th (assumption found))
                 | None -> Internal_error.violated "a hypothesis of a function's own induction is not one of the joint rule's")
            | None -> th in
          apply (specialise_list variables own) in
      if not (alpha_equal (Kernel.conclusion proved) goal) then
        Internal_error.violated "a premise of the joint rule is not its function's";
      generalise_list variables (List.fold_right discharge assumptions proved)) owners statements in
  let all = modus_ponens instance (list_conj proofs) in
  generalise predicate (discharge local_hypotheses (Internal_error.nth (conj_parts (Array.length members) all) i))

(** The case rule: every argument vector matches one completed equation,
    [∀x₁ … xₖ thesis. (∀vs. x = pattern ⇒ thesis) ⇒ … ⇒ thesis]. *)
let cases_rule ?constant (source : P.t) order =
  let substitutions=Option.fold ~none:[] ~some:(fun c->[c,to_variable source.function_]) constant in
  let compiled={source with tree=P.map_tree(substitute substitutions) source.tree;
      leaves=Array.map(fun(leaf:P.leaf)->{leaf with guards=List.map(substitute substitutions) leaf.guards}) source.leaves} in
  let count = List.length compiled.prefix in
  let explicit = drop count compiled.columns in
  let thesis = P.apart (tree_variables compiled) "thesis" prop_type in
  let shape i =
    let leaf = compiled.leaves.(i) in
    let equations = List.filter_map (fun (column, argument) ->
        if term_equal column argument then None else Some (column, make_equation (column, argument)))
        (List.combine explicit (drop count leaf.arguments)) in
    let bound = List.filter (fun v -> not (term_member v compiled.columns)) leaf.variables in
    bound, equations @ List.map (fun g -> left_side g,g) leaf.guards in
  let premises = List.map (fun i ->
      let bound, equations = shape i in
      i, make_iterated_forall (bound, implication (List.map snd equations) thesis)) order in
  (* Each argument vector reaches one leaf, where the equations of its path
     are those of the leaf's premise. *)
  let proof = P.cases_with_equations compiled.tree thesis (fun i path ->
      let bound, equations = shape i in
      let premise = specialise_list bound (assumption (List.assoc i premises)) in
      List.fold_left (fun th (column, equation) ->
          match P.path_equation path column with
          | Some fact when alpha_equal (conclusion fact) equation -> modus_ponens th fact
          | _ ->
              let fact = conversion_rule (pure_rewrite_conversion path) (assumption equation) in
              if alpha_equal (left_side (conclusion fact)) (right_side (conclusion fact)) then
                modus_ponens th (equality_modus_ponens (sym (pure_rewrite_conversion path equation)) (reflexive (left_side (conclusion fact))))
              else Refusal.refuse "define: a case rule premise does not follow its leaf's path") premise equations) in
  let names = conclusion_variables compiled in
  let rule = List.fold_right (fun (_, premise) th -> discharge premise th) premises proof in
  generalise_list (names @ [thesis]) (instantiate_theorem (List.combine names (List.map to_variable explicit)) rule)
