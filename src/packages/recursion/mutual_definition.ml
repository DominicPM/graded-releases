[@@@warning "+4"]

(** Functions defined together by well-founded recursion, through one
    function computing all of their results. *)
open Kernel
open Syntax
open Conversion
open Logic
module P = Pattern_match

exception Different_arguments of string

type analysis = {
  specs : Definition_spec.t array;
  compiled : P.t array;
  arguments : term list;
  terms : term array;
  tupled : Well_founded_definition.analysis;
}

let tupled analysis = analysis.tupled

let implication premises conclusion = List.fold_right (fun p q -> make_implication (p, q)) premises conclusion

let type_variable_names ty = List.sort_uniq String.compare (List.map destruct_type_variable (type_variables ty))

let shown (spec : Definition_spec.t) = Ident.basename spec.name

let analyse environment ?control ~tuple (specs : Definition_spec.t list) =
  let module T = (val tuple : Tuple.S) in
  let m = List.length specs in
  if m < 2 then Internal_error.violated "functions defined together are at least two";
  Definition.validate_group specs;
  let first = Internal_error.head specs in
  let fs = List.map (fun (spec : Definition_spec.t) -> make_variable (Ident.to_string spec.name, spec.signature)) specs in
  List.iter (fun (spec : Definition_spec.t) ->
      if spec.context <> [] then Refusal.refuse ("define: " ^ shown spec ^ " is defined together with other functions, which take no class context");
      if type_variable_names spec.signature <> type_variable_names first.signature then
        Refusal.refuse ("define: functions defined together have the same type variables, but " ^ shown spec ^ " has others");
      Definition.validate ~siblings:fs environment spec) specs;
  let arity (spec : Definition_spec.t) = List.length (Internal_error.head spec.clauses).arguments in
  let k = arity first in
  let domain (spec : Definition_spec.t) = P.field_types (arity spec) spec.signature in
  List.iter (fun (spec : Definition_spec.t) ->
      if arity spec <> k || not (List.equal type_equal (domain spec) (domain first)) then
        raise (Different_arguments ("define: functions defined together by well-founded recursion take arguments of the same types, but "
                                    ^ shown spec ^ "'s are not " ^ shown first ^ "'s"))) specs;
  let specs = Array.of_list specs and fs = Array.of_list fs in
  let compiled = Array.map (fun spec -> P.compile environment ~prefix:0 spec) specs in
  let results = Array.map (fun (c : P.t) -> c.result) compiled in
  let name = Generated_name.internal "mutual" first.name in
  let signature = List.fold_right (fun a b -> make_function_type (a, b)) (domain first) (T.tuple_type (Array.to_list results)) in
  let tupled_function = make_variable (Ident.to_string name, signature) in
  let avoid = tupled_function :: Array.to_list fs @ List.concat_map Function_induction.tree_variables (Array.to_list compiled) in
  let arguments = List.fold_left (fun acc (column, readable) ->
      acc @ [ P.apart (acc @ avoid) readable (type_of column) ]) [] (List.combine compiled.(0).columns compiled.(0).names) in
  (* Each function's call is the component of the tupled function's result
     at its arguments. *)
  let calls = Array.to_list (Array.mapi (fun j f ->
      let ys = List.mapi (fun index ty -> variant (avoid @ arguments) (make_variable ("y" ^ string_of_int (index + 1), ty))) (domain specs.(j)) in
      make_abstractions (ys, T.project m j (make_applications (tupled_function, ys))), to_variable f) fs) in
  let normal term = right_side (conclusion (beta_normalise_conversion term)) in
  let terms = Array.map (fun (c : P.t) ->
      let tree = P.term_of environment c.result (fun leaf -> c.leaves.(leaf).body) c.tree in
      normal (substitute calls (substitute (List.combine arguments (List.map to_variable c.columns)) tree))) compiled in
  let spec = { Definition_spec.name; signature; context = [];
               clauses = [ { quantified = []; arguments = List.map (fun v -> Definition_spec.Variable (destruct_variable v)) arguments;
                             body = T.tuple (Array.to_list terms) } ] } in
  let tupled = Well_founded_definition.analyse environment ?control ~tuple spec in
  { specs; compiled; arguments; terms; tupled }

(** The leaves of a tree's antecedents that belong to [leaf]: those whose
    first guards, one for each split of the leaf's path, each equate a
    constructor application with the same constructor applied to binders,
    as the path's patterns do. Each comes with the values of the binders
    these guards give. *)
let path_values (leaf : P.leaf) antecedent =
  let binders, body = strip_forall antecedent in
  let rec guards count term =
    if count = 0 then Some []
    else match as_implication term with
      | Some (guard, rest) -> Option.map (fun others -> guard :: others) (guards (count - 1) rest)
      | None -> None in
  match guards (List.length leaf.path) body with
  | None -> None
  | Some path ->
      let rec assign values = function
        | [] -> Some values
        | guard :: rest ->
            let left, right = destruct_equation guard in
            let left = substitute (List.map (fun (v, value) -> value, to_variable v) values) left in
            let head, fields = strip_applications right in
            let head', parts = strip_applications left in
            if is_constant head && is_constant head' && fst (destruct_constant head) = fst (destruct_constant head')
               && List.length fields = List.length parts
               && List.for_all (fun field -> is_variable field && term_member field binders) fields
            then assign (values @ List.combine fields parts) rest
            else None in
      Option.map (fun values -> binders, values) (assign [] path)

let finish environment ~tuple analysis (tupled : Well_founded_definition.result) =
  let module T = (val tuple : Tuple.S) in
  let {specs; compiled; arguments; terms; _} = analysis in
  let m = Array.length specs in
  let signature () = Environment.signature environment in
  let tupled_name = (Well_founded_definition.compiled analysis.tupled).function_ in
  let tupled_constant = make_constant_at_type (signature ()) (fst (destruct_variable tupled_name), type_of tupled_name) in
  let tupled_equation = match conj_parts 1 tupled.equations with [ th ] -> th | _ -> Internal_error.violated "one tupled equation" in
  (* Each function is the component of the tupled function's result. *)
  let definitions = Array.mapi (fun i (spec : Definition_spec.t) ->
      let f = make_variable (Ident.to_string spec.name, spec.signature) in
      let value = make_abstractions (arguments, T.project m i (make_applications (tupled_constant, arguments))) in
      Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (f, value)))) specs in
  let constants = Array.map (fun (spec : Definition_spec.t) ->
      make_constant_at_type (signature ()) (Ident.to_string spec.name, spec.signature)) specs in
  let substitutions = Array.to_list (Array.map2 (fun constant (c : P.t) -> constant, to_variable c.function_) constants compiled) in
  let unfold = then_conversion (Rewrite.pure_rewrite_conversion (Array.to_list definitions)) beta_normalise_conversion in
  (* [⊢ φ] from [⊢ ψ], the two being equal once every function is unfolded
     to its component of the tupled function. *)
  let transfer target theorem =
    let stated = unfold target and proved = unfold (conclusion theorem) in
    if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
      Internal_error.violated "a statement of functions defined together differs from its tupled form";
    equality_modus_ponens (sym stated) (equality_modus_ponens proved theorem) in
  let functions = Array.to_list (Array.mapi (fun i _ ->
      let c = compiled.(i) in
      let columns = c.columns in
      (* [⊢ fᵢ xs = tree], the tree's term with every function's constant. *)
      let unfolded = unfold (make_applications (constants.(i), columns)) in
      let tupled_at = specialise_list columns tupled_equation in
      let z = variant (columns @ arguments) (make_variable ("z", type_of (left_side (conclusion tupled_at)))) in
      let projected = beta_rule (apply_to_term (make_abstraction (z, T.project m i z)) tupled_at) in
      let projected = transitivity projected (T.projection_conversion (right_side (conclusion projected))) in
      let tree = substitute substitutions (P.term_of environment c.result (fun leaf -> c.leaves.(leaf).body) c.tree) in
      let computed = transitivity unfolded projected in
      let written = unfold tree in
      if not (alpha_equal (right_side (conclusion computed)) (right_side (conclusion written))) then
        Internal_error.violated "a function defined together is not its component of the tupled function";
      let equation = transitivity computed (sym written) in
      let order = Function_induction.order c in
      let evaluated = P.descend environment (P.map_tree (substitute substitutions) c.tree) equation in
      let completed l =
        let leaf = c.leaves.(l) in
        let evaluated = List.assoc l evaluated in
        if not (alpha_equal (right_side (conclusion evaluated)) (substitute substitutions leaf.body)) then
          Internal_error.violated "a completed mutual equation does not follow from its case tree";
        generalise_list (List.map fst leaf.presented)
          (instantiate_theorem leaf.presented (P.discharge_guards ~substitutions leaf evaluated)) in
      let equations = list_conj (List.map completed order) in
      equations, order) specs) in
  let orders = Array.of_list (List.map snd functions) in
  (* The joint induction, by the tupled function's: its predicate is the
     conjunction of the functions', and each of its hypotheses, a call of
     the tupled function, is the hypothesis of the call of a function it
     stands for, at the leaf of that function's tree whose path its guards
     take. *)
  let predicates, premises, hypotheses = Function_induction.group_statement environment compiled ~constants orders in
  let conjoined = make_abstractions (arguments, make_conjunctions (Array.to_list (Array.map (fun p ->
      make_applications (p, arguments)) predicates))) in
  let instance = beta_rule (specialise conjoined tupled.induction) in
  let premise, _ = destruct_implication (conclusion instance) in
  let xs, body = strip_forall premise in
  let rec antecedents term = match as_implication term with
    | Some (antecedent, rest) -> let found, goal = antecedents rest in antecedent :: found, goal
    | None -> [], term in
  let assumed, goal = antecedents body in
  let site_count term = List.length (Recursive_expression.sites environment ~package:"define" ~function_:tupled_name
                                       ~arity:(List.length arguments) ~parameters:[] term) in
  let counts = Array.map site_count terms in
  if Array.fold_left ( + ) 0 counts <> List.length assumed then
    Internal_error.violated "the tupled function's calls are not its functions'";
  let offsets = Array.make m 0 in
  Array.iteri (fun i _ -> if i > 0 then offsets.(i) <- offsets.(i - 1) + counts.(i - 1)) counts;
  let chunk i = List.filteri (fun index _ -> index >= offsets.(i) && index < offsets.(i) + counts.(i)) assumed in
  let own i =
    let c = compiled.(i) in
    let at = substitute (List.combine c.columns (List.map to_variable xs)) in
    let phi = implication (List.map at (chunk i)) (make_applications (predicates.(i), c.columns)) in
    let proof = P.cases_over (P.map_tree (substitute substitutions) c.tree) phi (fun l phi_l ->
        let leaf = c.leaves.(l) in
        let held, _ = antecedents phi_l in
        let mine = List.filter_map (fun antecedent ->
            Option.map (fun (binders, values) -> antecedent, binders, values) (path_values leaf antecedent)) held in
        let premise = List.find (fun (p : Function_induction.premise) -> p.leaf = l) premises.(i) in
        if List.length mine <> List.length premise.hypotheses then
          Internal_error.violated "a leaf's calls are not the tupled function's";
        let instance = specialise_list premise.variables (assumption premise.presented) in
        let closed = Function_induction.close_group premise instance (fun callee call antecedent ->
            let position = Internal_error.expected "the position" (List.find_index (fun (other, _) -> other == call) premise.hypotheses) in
            let tupled_hypothesis, binders, values = Internal_error.nth mine position in
            let targets, _ = strip_forall antecedent in
            Function_induction.hypothesis antecedent (fun guards stated ->
                let rec values_of pending = function
                  | [] -> if pending <> [] then Internal_error.violated "a call has binders its tupled call does not"; []
                  | binder :: rest ->
                      match assoc_term binder values with
                      | Some value -> value :: values_of pending rest
                      | None -> match pending with
                        | target :: pending -> target :: values_of pending rest
                        | [] -> Internal_error.violated "a tupled call has binders its call does not" in
                let theorem = specialise_list (values_of targets binders) (assumption tupled_hypothesis) in
                (* The path's guards hold at the leaf by reflexivity; the
                   others are the call's own. *)
                let rec discharge_guards path theorem guards =
                  match as_implication (conclusion theorem) with
                  | Some (antecedent, _) when path > 0 ->
                      let left, right = destruct_equation antecedent in
                      if not (alpha_equal left right) then Internal_error.violated "a tupled call's path is not its leaf's";
                      discharge_guards (path - 1) (modus_ponens theorem (reflexive left)) guards
                  | Some (antecedent, _) ->
                      (match guards with
                       | guard :: rest -> discharge_guards 0 (modus_ponens theorem (transfer antecedent guard)) rest
                       | [] -> theorem)
                  | None -> theorem in
                let conjunction = discharge_guards (List.length leaf.path) theorem guards in
                transfer stated (Internal_error.nth (conj_parts m conjunction) callee))) in
        List.fold_right discharge held closed) in
    generalise_list c.columns proof in
  let parts = List.init m (fun i -> List.fold_left (fun th antecedent -> modus_ponens th (assumption antecedent))
                                       (specialise_list xs (own i)) (chunk i)) in
  let conjunction = list_conj parts in
  if not (alpha_equal (conclusion conjunction) goal) then Internal_error.violated "the tupled predicate is not the functions'";
  let step = generalise_list xs (List.fold_right discharge assumed conjunction) in
  let all = modus_ponens instance step in
  let proofs = Array.mapi (fun i (c : P.t) ->
      Internal_error.nth (conj_parts m (specialise_list (Function_induction.explicit c) all)) i) compiled in
  let induction = Function_induction.group_rule compiled predicates premises hypotheses proofs in
  let functions = List.mapi (fun i (equations, order) ->
      let c = compiled.(i) in
      let others = substitute (List.filteri (fun j _ -> j <> i) substitutions) in
      let own = { c with tree = P.map_tree others c.tree;
                         leaves = Array.map (fun (leaf : P.leaf) ->
                             { leaf with body = others leaf.body; guards = List.map others leaf.guards }) c.leaves } in
      let presented = { (specs.(i)) with clauses = List.map (fun (clause : Definition_spec.clause) ->
          { clause with body = others clause.body }) specs.(i).clauses } in
      let induction = Function_induction.restrict environment compiled ~constants ~orders induction i in
      Environment.register_code environment (Code_registry.make (signature ())
          ~presentation:(Match_spec.of_definition presented) ~equations ~kind:(Well_founded induction)
          ~witnesses:[ tupled.unique ]);
      { Definition.equations;
        induction;
        cases = Function_induction.cases_rule ~constant:constants.(i) own order;
        case_names = Function_induction.names c order }) functions in
  { Definition.functions; induction; case_names = Function_induction.group_names compiled orders }

let define environment ?control ~tuple ~fact analysis =
  Environment.transaction environment @@ fun () ->
  let tupled = Subterm_recursion.define environment ?control ~simp:false ~tuple ~fact analysis.tupled in
  finish environment ~tuple analysis tupled

let complete environment ?control ~tuple ~fact ~bound analysis prepared termination =
  Environment.transaction environment @@ fun () ->
  let tupled = Well_founded_definition.finish environment ?control ~simp:false ~tuple ~fact ~bound prepared termination in
  finish environment ~tuple analysis tupled
