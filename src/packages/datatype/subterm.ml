[@@@warning "+4"]

(** The immediate-subterm relation of a recursive datatype; see the
    interface. *)

open Kernel
open Syntax
open Conversion
open Logic
open Rewrite

type t = Datatype_registry.subterm = {
  relation : term;
  equations : thm list;
  well_founded : thm;
}

let name datatype = Generated_name.member "subterm" datatype

let well_founded_name datatype = Generated_name.member "subterm_well_founded" datatype

let recursive (entry : Datatype.t) =
  List.exists (fun (constructor : Datatype.constructor) ->
      List.exists (function Datatype.Rec | Nested _ -> true | Field _ -> false) constructor.arguments) entry.constructors

(* A nested argument's public operation at the datatype [ty], applied to
   [arguments] and beta-normal, as the datatype's theorems state it. *)
let applied ty (nesting : Datatype_registry.nesting) operation arguments =
  let operation = instantiate [ ty, to_type_variable nesting.hole ] operation in
  right_side (conclusion (beta_normalise_conversion (make_applications (operation, arguments))))

let membership ty (nesting : Datatype_registry.nesting) y u = applied ty nesting nesting.member [ y; u ]

let field_paths paths guards =
  (* Only a constant heads a constructor application. *)
  let[@warning "-4"] constructor term = match fst (strip_applications term) with
    | Constant (symbol, _) -> Some symbol.name
    | _ -> None in
  (* The guards come outermost first, so a value taken apart is reached
     first by its own path, [q = snd p] before [q = (r, k)]: the fields
     are read from the outermost value, [r = fst (snd p)]. *)
  List.fold_left (fun known guard ->
      let statement = conclusion guard in
      if not (is_equation statement) then known else
      let value, shape = destruct_equation statement in
      let reached = List.find_opt (fun fact -> alpha_equal (left_side (conclusion fact)) value) known in
      known @ List.filter_map (fun rule ->
          let _, law = strip_forall (conclusion rule) in
          let projection, operand = destruct_application (left_side law) in
          (* Only a rule whose constructor heads [shape] reads it. *)
          if constructor operand = None || constructor operand <> constructor shape then None
          else
            match type_match_opt (fst (destruct_function_type (type_of projection))) (type_of value) [] with
            | None -> None
            | Some types ->
                let projection = instantiate types projection in
                match specialise_matching_list (snd (strip_applications shape)) rule with
                | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _ | Invalid_argument _) -> None
                | computed when alpha_equal (left_side (conclusion computed)) (make_application (projection, shape)) ->
                    (* [x = π value], and [x = π path] when [value = path]. *)
                    let field = sym (transitivity (apply_to_term projection guard) computed) in
                    Some (match reached with
                        | Some path -> transitivity field (apply_to_term projection path)
                        | None -> field)
                | _ -> None) paths) [] guards

let projections paths guards =
  let read = field_paths paths guards in
  (* A membership stated at a variable the paths reach, as [y ∈ g] with
     [g = fst p], is also stated at the path, so that the membership of the
     element in the field needs no equational reasoning. *)
  let restated = List.filter_map (fun guard ->
      if is_equation (conclusion guard) then None else
      let at_paths = substitution_rule (List.filter (fun fact -> is_variable (left_side (conclusion fact))) read) guard in
      if alpha_equal (conclusion at_paths) (conclusion guard) then None else Some at_paths) guards in
  read @ restated

(* [Γ ⊢ P y] from [member : Γ ⊢ member y u] and [every : Γ ⊢ every P u],
   through the container's own membership and universal predicate. *)
let member_holds ty (nesting : Datatype_registry.nesting) predicate y u ~member ~every =
  let source = [ ty, to_type_variable nesting.hole ] in
  let member_law = specialise_list [ y; u ] (instantiate_type_variables source nesting.member_law)
  and every_law = specialise_list [ predicate; u ] (instantiate_type_variables source nesting.every_law) in
  let stored = equality_modus_ponens member_law (Conversion_proof.by_normal (left_side (conclusion member_law)) member)
  and holds = equality_modus_ponens every_law (Conversion_proof.by_normal (left_side (conclusion every_law)) every) in
  let avoid = free_variables_of_list (conclusion stored :: conclusion holds :: hypotheses stored @ hypotheses holds) in
  choose_chain_fresh avoid 1 stored (fun positions at ->
      Conversion_proof.by_normal (make_application (predicate, y))
        (Container_proof.discharge_premise (specialise_list (positions @ [ y ]) holds) at))

(* The eliminator's equations at result type [prop], each split into its
   branch variables, its constructor's arguments and its statement. *)
let opened_equations (entry : Datatype.t) (eliminator : Datatype_registry.eliminator) =
  let k = List.length entry.constructors in
  let rec result ty count = if count = 0 then ty else result (snd (destruct_function_type ty)) (count - 1) in
  let rho = result (type_of eliminator.combinator) (k + 1) in
  List.map (fun equation ->
      let equation = instantiate_type_variables [ prop_type, to_type_variable rho ] equation in
      let variables, _ = strip_forall (conclusion equation) in
      let branches = List.filteri (fun index _ -> index < k) variables in
      let arguments = List.filteri (fun index _ -> index >= k) variables in
      branches, arguments, equation) eliminator.equations

(* The relation, its equations and its well-foundedness. Named, it is
   declared as [T.subterm]; otherwise it is the closed abstraction itself,
   and its equations and well-foundedness are stated of that. *)
let build environment ~intro ?datatype (entry : Datatype.t) eliminator =
  let ty = entry.ty in
  let opened = opened_equations entry eliminator in
  let branches = match opened with (branches, _, _) :: _ -> branches | [] -> invalid_arg "Subterm.define: no constructor" in
  let taken = branches @ List.concat_map (fun (_, arguments, _) -> arguments) opened in
  let y = variant taken (make_variable ("y", ty)) in
  let x = variant (y :: taken) (make_variable ("x", ty)) in
  let predicate = variant (x :: y :: taken) (make_variable ("P", make_function_type (ty, prop_type))) in
  (* For each constructor, its arguments, its recursive and nested ones in
     declared order, and the disjunction saying that [y] is one of the
     former or stored in one of the latter. *)
  let shapes = List.map2 (fun (constructor : Datatype.constructor) (_, arguments, equation) ->
      let recursive = List.concat (List.map2 (fun argument kind -> match kind with
          | Datatype.Rec -> [ (argument, None) ]
          | Nested nesting -> [ (argument, Some nesting) ]
          | Field _ -> []) arguments constructor.arguments) in
      let disjuncts = List.map (function
          | t, None -> make_equation (y, t)
          | u, Some nesting -> applied ty nesting nesting.member [ y; u ]) recursive in
      let disjunction = if disjuncts = [] then falsity_term else make_disjunctions disjuncts in
      arguments, recursive, disjuncts, disjunction, equation) entry.constructors opened in
  let cases = List.map (fun (arguments, _, _, disjunction, _) -> make_abstractions (arguments, disjunction)) shapes in
  let combinator, constructed =
    let _, _, equation = Internal_error.head opened in
    let _, body = strip_forall (conclusion equation) in
    let head, _ = strip_applications (left_side body) in
    head, List.map (fun (_, _, equation) ->
        let _, body = strip_forall (conclusion equation) in
        Internal_error.nth (snd (strip_applications (left_side body))) (List.length branches)) opened in
  let body = make_abstractions ([ y; x ], make_application (make_applications (combinator, cases), x)) in
  let relation, unfold = match datatype with
    | None -> body, beta_normalise_conversion
    | Some datatype ->
        let relation_name = Ident.to_string (name datatype) in
        if declares_constant (Environment.signature environment) relation_name then
          Refusal.refuse ("data: constant " ^ relation_name ^ " is already declared");
        let definition = Environment.declare environment (fun signature ->
            new_basic_definition signature (make_equation (make_variable (relation_name, type_of body), body))) in
        left_side (conclusion definition), then_conversion (pure_rewrite_conversion [ definition ]) beta_normalise_conversion in
  (* [⊢ T.subterm y (c args) = (y = t1 ∨ … ∨ y = tr)]: unfold the
     definition, then compute the case analysis. *)
  let opened_equations = List.map2 (fun (arguments, _, _, _, equation) value ->
      let left = make_applications (relation, [ y; value ]) in
      transitivity (unfold left) (beta_rule (specialise_list (cases @ arguments) equation)))
      shapes constructed in
  let equations = List.map2 (fun (arguments, _, _, _, _) equation -> generalise_list (y :: arguments) equation)
      shapes opened_equations in
  (* Well-foundedness by structural induction: at a constructor, every
     immediate subterm satisfies the predicate by the induction hypotheses,
     so the step gives it at the constructor. *)
  let related a b = make_applications (relation, [ a; b ]) in
  let step_term = make_forall (x, make_implication (
      make_forall (y, make_implication (related y x, make_application (predicate, y))),
      make_application (predicate, x))) in
  let step = assumption step_term in
  let induct = specialise predicate entry.induct in
  let constructor_step (arguments, recursive, disjuncts, _, _) value equation =
    (* The induction hypotheses, as the induction theorem states them: [P t]
       for a recursive argument and [every P u] for a nested one. *)
    let hypothesis = make_conjunctions (List.map (function
        | t, None -> make_application (predicate, t)
        | u, Some nesting -> applied ty nesting nesting.every [ predicate; u ]) recursive) in
    let hypotheses = conj_parts (List.length recursive) (assumption hypothesis) in
    let subterm = related y value in
    let cases = equality_modus_ponens equation (assumption subterm) in
    let at_y =
      if recursive = [] then contradiction (make_application (predicate, y)) cases
      else
        let from j proof = match Internal_error.nth recursive j with
          | _, None -> equality_modus_ponens (sym (apply_to_term predicate proof)) (Internal_error.nth hypotheses j)
          | u, Some nesting -> member_holds ty nesting predicate y u ~member:proof ~every:(Internal_error.nth hypotheses j) in
        if List.length disjuncts = 1 then from 0 cases
        else disj_elim disjuncts cases from 0 in
    let below = generalise y (discharge subterm at_y) in
    let at_value = modus_ponens (specialise value step) below in
    generalise_list arguments (if recursive = [] then at_value else discharge hypothesis at_value) in
  let steps = List.map2 (fun (shape, value) equation -> constructor_step shape value equation)
      (List.combine shapes constructed) opened_equations in
  let every = modus_ponens induct (list_conj steps) in
  let principle = generalise predicate (discharge step_term every) in
  let intro = specialise_matching relation intro in
  let well_founded = modus_ponens intro principle in
  { relation; equations; well_founded }

let constructed ~fact (entry : Datatype.t) make =
  if recursive entry then
    Option.map (fun intro -> make intro entry.eliminator) (fact "Prelude.WellFounded.well_founded_intro")
  else None

let define environment ~fact ~datatype entry =
  Environment.transaction environment @@ fun () ->
  constructed ~fact entry (fun intro eliminator ->
      let subterm = build environment ~intro ~datatype entry eliminator in
      Environment.record_subterm environment datatype subterm;
      subterm)

let abstraction environment ~fact entry =
  constructed ~fact entry (fun intro eliminator -> build environment ~intro entry eliminator)

let type_head ty = match as_type ty with
  | Some (name, _) -> Some name
  | None -> None

let find environment ~fact ty =
  let datatypes = Environment.datatypes environment in
  match type_head ty with
  | None -> None
  | Some head ->
      List.find_map (fun (name, (entry : Datatype.t)) ->
          if type_head entry.ty <> Some head then None
          else match Datatype_registry.subterm datatypes name with
            | Some subterm -> Some subterm
            | None -> abstraction environment ~fact entry) (Datatype_registry.datatypes datatypes)

let documentation ~datatype { equations; _ } =
  let short = Ident.basename datatype in
  let rec disjuncts term =
    if is_disjunction term then let left, right = destruct_disjunction term in disjuncts left @ disjuncts right
    else [ term ] in
  let membership term = not (is_equation term || term_equal term falsity_term) in
  let nested = List.exists (fun theorem ->
      let _, body = strip_forall (conclusion theorem) in
      List.exists membership (disjuncts (right_side body))) equations in
  let equation theorem =
    let _, body = strip_forall (conclusion theorem) in
    let left, right = destruct_equation body in
    let _, arguments = strip_applications left in
    (* Only a bare variable keeps its name. *)
    let[@warning "-4"] spelling term = match strip_applications term with
      | Variable { var_name = name; _ }, [] -> name
      | head, arguments ->
          let atom = function
            | Variable { var_name = name; _ } -> name
            | Constant (symbol, _) -> Ident.basename (Ident.of_string symbol.name)
            | _ -> "…" in
          "(" ^ String.concat " " (List.map atom (head :: arguments)) ^ ")" in
    let rec disjunction term =
      if is_disjunction term then
        let left, right = destruct_disjunction term in
        disjunction left ^ " ∨ " ^ disjunction right
      else if term_equal term falsity_term then "⊥"
      else if is_equation term then
        let left, right = destruct_equation term in
        spelling left ^ " = " ^ spelling right
      else
        (* A public membership is spelt as its head applied to variables,
           and any other way of storing [y] in a nested argument in words. *)
        (* Only a constant over variables is a stored element. *)
        match[@warning "-4"] strip_applications term with
        | Constant (symbol, _), members when List.for_all is_variable members ->
            String.concat " " (Ident.basename (Ident.of_string symbol.name) :: List.map spelling members)
        | _ ->
            let element = Internal_error.head arguments in
            let stores = List.filter (fun v -> not (term_equal v element)) (free_variables term) in
            spelling element ^ " stored in " ^ String.concat ", " (List.map spelling stores) in
    "- `" ^ short ^ ".subterm " ^ String.concat " " (List.map spelling arguments) ^ " ⇔ " ^ disjunction right ^ "`" in
  String.concat "\n" ([
      "The immediate subterms of `" ^ short ^ "`: `" ^ short ^ ".subterm y x` holds when `y` is a recursive";
      "argument of the constructor `x` is built by"
      ^ (if nested then ", or is stored in one of its nested arguments." else ".");
      "";
    ] @ List.map equation equations @ [
      "";
      "These are the equations `" ^ short ^ ".subterm.simps`. The relation is well-founded,";
      "`" ^ short ^ ".subterm_well_founded`, so a recursive call on an immediate subterm, or, through";
      "its transitive closure, on a subterm at any depth, terminates." ])
