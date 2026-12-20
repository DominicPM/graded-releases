[@@@warning "+4"]

(** Well-founded recursion along the subterms of the arguments, in a
    lexicographic order the call matrix gives; see the interface. *)

open Kernel
open Syntax
open Conversion
open Logic

exception No_order of string

(** One chosen argument: its projection from the input, and its
    datatype's subterm relation at its type, as a relation, its equations
    and its well-foundedness. *)
type column = {
  projection : term;
  relation : term;
  equations : thm list;
  founded : thm;
}

type plan = {
  columns : column list;
  order : term;
}

let show environment term =
  Printer.string_of_term { (Printer.options (Environment.syntax environment)) with fixed = free_variables term } term

let optional fact name = try Some (fact name) with Failure _ | Kernel.Refused _ | Refusal.Refused _ | Not_found -> None

(** The subterm relation of an argument's type, at that type. *)
let relation_at environment ~fact ty =
  match Subterm.find environment ~fact:(optional fact) ty with
  | None -> None
  | Some subterm ->
      let domain = fst (destruct_function_type (type_of subterm.relation)) in
      match type_match_opt domain ty [] with
      | None -> None
      | Some types -> Some (Kernel.instantiate types subterm.relation,
                       List.map (instantiate_type_variables types) subterm.equations,
                       instantiate_type_variables types subterm.well_founded)

let closure signature relation =
  Recursive_expression.apply_constant signature "Prelude.Termination.transitive_closure" [ relation ] (type_of relation)

(** The matrix as {!Termination_search.explain} sets it out, followed by
    each call that no argument orders: the call to change, which need not be
    the first that is not structural. *)
let unordered environment ~tuple analysis (matrix : Termination_search.matrix) =
  let module T = (val tuple : Tuple.S) in
  let count = List.length matrix.positions in
  let blocking = List.concat (List.mapi (fun index (call : Recursive_expression.call) ->
      if not (Array.for_all (( = ) Termination_search.Unknown) matrix.entries.(index)) then [] else
      let components = List.init count (fun position ->
          right_side (conclusion (T.projection_conversion (T.project count position call.argument)))) in
      [ Printf.sprintf "\n  call %d is %s" (index + 1)
          (show environment (Well_founded_definition.display analysis components)) ]) matrix.calls) in
  Termination_search.explain matrix ^ String.concat "" blocking

let plan environment ~tuple ~fact analysis =
  let module T = (val tuple : Tuple.S) in
  let signature = Environment.signature environment in
  let matrix = Termination_search.matrix environment ~tuple analysis in
  let positions = Well_founded_definition.positions analysis in
  let relations = List.map (fun (_, projection) -> relation_at environment ~fact (type_of projection)) positions in
  match Termination_search.select ~admissible:(fun index -> Option.is_some (Internal_error.nth relations index)) matrix with
  | None | Some [] -> raise (No_order (unordered environment ~tuple analysis matrix))
  | Some chosen ->
      let columns = List.map (fun position ->
          let relation, equations, founded = Internal_error.expected "the relation" (Internal_error.nth relations position) in
          { projection = snd (Internal_error.nth positions position); relation; equations; founded }) chosen in
      let input = Well_founded_definition.input analysis in
      let rec combined = function
        | [ column ] -> closure signature column.relation
        | column :: rest ->
            let first = closure signature column.relation and rest = combined rest in
            let pair = T.tuple_type [ type_of column.projection; fst (destruct_function_type (type_of rest)) ] in
            Recursive_expression.apply_constant signature "Prelude.Termination.lexicographic" [ first; rest ]
              (make_function_type (pair, make_function_type (pair, prop_type)))
        | [] -> Internal_error.violated "an order of no argument" in
      let relation = combined columns in
      let measure = make_abstraction (input, T.tuple (List.map (fun column -> column.projection) columns)) in
      let order = Recursive_expression.apply_constant signature "Prelude.Termination.inverse_image" [ relation; measure ]
          (make_function_type (type_of input, make_function_type (type_of input, prop_type))) in
      { columns; order }

let order plan = plan.order

(** Strip every leading universal quantifier and implication. *)
let rec premises term =
  if is_forall term then let v, body = destruct_forall term in let vs, ps, c = premises body in v :: vs, ps, c
  else if is_implication term then let p, body = destruct_implication term in let vs, ps, c = premises body in vs, p :: ps, c
  else [], [], term

(** [⊢ well_founded order], built up from the subterm relations'. *)
let founded ~fact plan =
  let rec relation = function
    | [ column ] -> Rewrite.match_mp (fact "Prelude.Termination.transitive_closure_well_founded") column.founded
    | column :: rest ->
        let first = relation [ column ] in
        Rewrite.match_mp (Rewrite.match_mp (fact "Prelude.Termination.lexicographic_well_founded") first) (relation rest)
    | [] -> Internal_error.violated "an order of no argument" in
  let _, measure = destruct_application plan.order in
  specialise_matching measure (Rewrite.match_mp (fact "Prelude.Termination.inverse_image_well_founded") (relation plan.columns))

(** [⊢ S child parent] for an immediate step of a descent: [parent] is
    taken apart by a guard [parent = c fields], and the equation of the
    relation at [c] gives a disjunct that reflexivity or a guard proves. *)
let step environment column assumed ~facts (child, parent) =
  let datatypes = Environment.datatypes environment in
  let guard = match List.find_opt (fun theorem ->
      let statement = conclusion theorem in
      is_equation statement && alpha_equal (left_side statement) parent
      (* Only a constant head can be a constructor. *)
      && (match[@warning "-4"] strip_applications (right_side statement) with
          | Constant (symbol, _), _ -> Datatype_registry.is_constructor datatypes symbol.name
          | _ -> false)) assumed with
    | Some guard -> guard
    | None -> Internal_error.violated "no guard takes the parent of a descent step apart" in
  let shape = right_side (conclusion guard) in
  let head, fields = strip_applications shape in
  let name = fst (destruct_constant head) in
  let datatype = Datatype_registry.datatype_of_constructor datatypes (Ident.of_string name) in
  let index = Internal_error.expected "the position" (List.find_index (fun (constructor : Datatype_registry.constructor) ->
      fst (destruct_constant constructor.constant) = name) datatype.constructors) in
  let equation = specialise_list (child :: fields) (Internal_error.nth column.equations index) in
  (* A member of a nested argument may be stored in an element of an
     element, read by the access paths of the values the guards take
     apart, or found in a source of an operation's result by a membership
     law registered [[recursion]], as the termination search finds it. *)
  let paths = List.concat_map (fun (constructor : Datatype_registry.constructor) ->
      List.concat_map (function Datatype_registry.Nested (nesting : Datatype_registry.nesting) -> nesting.paths | Rec | Field _ -> [])
        constructor.arguments) datatype.constructors in
  let disjunction = Container_proof.derive (reflexive child :: assumed @ Subterm.projections paths assumed
                                           @ Lazy.force facts)
      (right_side (conclusion equation)) in
  let at_shape = equality_modus_ponens (sym equation) disjunction in
  equality_modus_ponens (application_congruence (reflexive (make_application (column.relation, child))) (sym guard)) at_shape

(** [⊢ transitive_closure S component projection] along the descent. *)
let descends environment ~fact column assumed component known steps =
  let single = fact "Prelude.Termination.transitive_closure_single"
  and append = fact "Prelude.Termination.transitive_closure_append" in
  (* The membership facts apply every registered law to every guard: they
     are read once for the descent, not once for each step. *)
  let facts = lazy (Termination_search.membership_facts environment assumed) in
  let step = step environment column assumed ~facts in
  let chain = match steps with
    | first :: rest ->
        (* The further step is read up to beta, as the law instantiated at
           an abstraction states it. *)
        List.fold_left (fun chain ((_, parent) as link) ->
            let extended = specialise_matching parent (Rewrite.match_mp append chain) in
            let premise, _ = destruct_implication (conclusion extended) in
            modus_ponens extended (Conversion_proof.by_normal premise (step link)))
          (Rewrite.match_mp single (step first)) rest
    | [] -> Internal_error.violated "a descent of no step" in
  (* The descent starts from the component as the case analysis knows it. *)
  if alpha_equal component (fst (Internal_error.head steps)) then chain
  else
    let closure, arguments = strip_applications (conclusion chain) in
    let relation = make_application (closure, Internal_error.head arguments) in
    let same = application_congruence (application_congruence (reflexive relation) known) (reflexive (Internal_error.nth arguments 2)) in
    equality_modus_ponens (sym same) chain

(* The termination search chose the columns because it found every
   call's descent along them: a proof of that descent that fails is a
   defect of the search or of the proof, not of the definition. *)
let unproved environment analysis ~tuple (call : Recursive_expression.call) reason =
  let module T = (val tuple : Tuple.S) in
  let positions = Well_founded_definition.positions analysis in
  let count = List.length positions in
  let components = List.init count (fun index ->
      right_side (conclusion (T.projection_conversion (T.project count index call.argument)))) in
  Internal_error.violated (Printf.sprintf "the selected subterm descent of the recursive call %s did not prove its decrease: %s"
                             (show environment (Well_founded_definition.display analysis components)) reason)

let define environment ?control ?simp ~tuple ~fact analysis =
  let plan = plan environment ~tuple ~fact analysis in
  let unfold =
    let rules = Rewrite.pure_rewrite_conversion
        [ fact "Prelude.Termination.inverse_image_apply"; fact "Prelude.Termination.lexicographic_pair" ] in
    let module T = (val tuple : Tuple.S) in
    let pairs = Rewrite.pure_rewrite_conversion [ T.Product.fst_pair; T.Product.snd_pair ] in
    then_conversion rules (then_conversion beta_normalise_conversion (then_conversion pairs rules)) in
  (* [⊢ ∀vs. guards ⇒ order call input]: the order read as the disjunction
     of the lexicographic product, the call unchanged at the arguments
     before the one it descends at. *)
  let decrease (call : Recursive_expression.call) statement =
    let variables, guards, goal = premises statement in
    let assumed = List.map assumption guards in
    let unfolded = unfold goal in
    let rec levels columns term = match columns with
      | [] -> Internal_error.violated "a call unchanged at every chosen argument"
      | column :: rest ->
          let last = rest = [] in
          let smaller, others = if last then term, None else let l, r = destruct_disjunction term in l, Some r in
          let component = Internal_error.nth (snd (strip_applications smaller)) 1 in
          let known = Termination_search.known environment call assumed component in
          match Termination_search.descent environment call component column.projection with
          | Some steps ->
              let proof = descends environment ~fact column assumed component known steps in
              (match others with None -> proof | Some others -> left_disjunction proof others)
          | None ->
              let others = Internal_error.expected "the other relation" others in
              let equal, below = destruct_conjunction others in
              let same = transitivity known (reflexive (right_side equal)) in
              right_disjunction smaller (conj same (levels rest below)) in
    match levels plan.columns (right_side (conclusion unfolded)) with
    | proof -> generalise_list variables (List.fold_right discharge guards (equality_modus_ponens (sym unfolded) proof))
    | exception (Kernel.Refused reason | Refusal.Refused reason) -> unproved environment analysis ~tuple call reason in
  let calls = Well_founded_definition.calls analysis in
  let certificate obligation =
    let rec strip term = if is_forall term then let v, body = destruct_forall term in let vs, b = strip body in v :: vs, b else [], term in
    let parameters, body = strip obligation in
    let parts = split_n destruct_conjunction (1 + List.length calls) body in
    generalise_list parameters (list_conj (founded ~fact plan :: List.map2 decrease calls (Internal_error.tail parts))) in
  Well_founded_definition.define_with environment ?control ?simp ~tuple ~fact analysis ~order:plan.order ~certificate
