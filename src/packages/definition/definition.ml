[@@@warning "+4"]

(** Conservative definitions by equations, independent of concrete syntax. *)
open Kernel
open Syntax
open Conversion
open Logic
open Rewrite

(** A clause of a definition by equations: the constructor it matches, the
   arguments before and after the pattern, the pattern's own arguments, the
   right side, and the variables the equation quantifies. *)
type clause = {
  index : int;
  pat : term;
  before : term list;
  pargs : term list;
  after : term list;
  body : term;
  quantified : term list;
}

(** Drop the [i]th element of a list. *)
let drop_nth i l = List.filteri (fun j _ -> j <> i) l

(** The positions at which an equation matches a constructor. *)
let pattern_positions args =
  List.filter_map (fun (i, pattern) ->
      match pattern with
      | Definition_spec.Variable _ -> None
      | Definition_spec.Constructor _ -> Some i)
    (List.mapi (fun i pattern -> (i, pattern)) args)

(** Every variable bound somewhere in a term. *)
(* Only an abstraction binds a variable. *)
let[@warning "-4"] rec bound_variables term = match term with
  | Abstraction (v, b, _) -> var_term v :: bound_variables b
  | Application (f, x, _) -> bound_variables f @ bound_variables x
  | _ -> []

(** Replace each call [f e1 ... en] of the function being defined, whose
   [p]th argument is a recursive argument [t_j] of the pattern, by [y_j]
   applied to the other arguments. The [y_j] are named apart from every
   variable of the body, bound ones included, so nothing captures them. *)
let abstract_calls environment f ~parameters p arity children term =
  Recursive_expression.rewrite_calls environment ~package:"define" ~function_:f ~arity ~parameters
    (fun bound arguments trailing ->
      let argument = Internal_error.nth arguments p in
      match assoc_term argument children with
      | Some y when not (term_member argument bound) -> make_applications (y, drop_nth p arguments @ trailing)
      | _ -> Internal_error.violated "a structural call is not on an immediate subterm") term

(** Derive a theorem whose conclusion beta-converts, up to eta, to that of
    another. Moving a function's split argument back to its place abstracts
    the arguments after it, so a call given fewer of them, such as
    [bind m (f xs)] for an [f] of two arguments, reads as its
    eta-expansion on one side alone. *)
let by_beta tm th =
  let stated = beta_normalise_conversion tm and proved = conversion_rule beta_normalise_conversion th in
  let target = right_side (conclusion stated) in
  if not (alpha_equal (conclusion proved) target || Matching.eta_equal (conclusion proved) target) then
    Internal_error.violated "a structural equation differs from its recursion's beyond beta and eta";
  equality_modus_ponens (sym stated) (Matching.eta_bridge target proved)

(** {1 Calls through nested arguments} *)

(** A nested argument of a pattern: its value, the laws of its container,
    with the declared parameters instantiated, and the variable standing
    for its image under the map of the function being defined. *)
type nested = { field : term; nesting : Datatype_registry.nesting; image : term }

let beta_normal term = right_side (conclusion (beta_normalise_conversion term))

(** The type of a nested argument's image at the [result] type. *)
let image_type (nesting : Datatype_registry.nesting) result =
  substitute_types [ result, to_type_variable nesting.hole ] nesting.body

(** A type variable named apart from every type variable of [types]. *)
let type_apart types name =
  let taken = List.map destruct_type_variable (List.concat_map type_variables types) in
  let rec go name = if List.mem name taken then go (name ^ "'") else name in
  make_type_variable (go name)

(** The eliminators that read a value by the projections of nested
    arguments' access paths: for each datatype of one constructor every
    field of which one of the [nestings]' path rules projects, as a
    product's [fst] and [snd] do, [⊢ ∀f. E f = λv. f (π₁ v) … (πₙ v)], [E]
    its eliminator. A tuple pattern [λ(a, b). t] elaborates to
    [uncurry (λa b. t)]; by these rules it reads as the public map of a
    nested argument is written, by projections. *)
let projection_rules environment (nestings : Datatype_registry.nesting list) =
  let datatypes = Environment.datatypes environment in
  (* Each path rule [∀xs. π (c xs) = x_i]: its projection, its constructor
     and the field it reads. *)
  let projections = List.filter_map (fun rule ->
      let variables, law = strip_forall (conclusion rule) in
      let left, right = destruct_equation law in
      let projection, operand = destruct_application left in
      let constructor, fields = strip_applications operand in
      match List.find_index (term_equal right) fields with
      | Some index when is_constant constructor && List.equal term_equal fields variables ->
          Some (fst (destruct_constant constructor), (index, projection, rule))
      | _ -> None) (List.concat_map (fun (nesting : Datatype_registry.nesting) -> nesting.paths) nestings) in
  let constructors = List.sort_uniq String.compare (List.map fst projections) in
  List.filter_map (fun name ->
      if not (Datatype_registry.is_constructor datatypes name) then None else
      let datatype = Datatype_registry.datatype_of_constructor datatypes (Ident.of_string name) in
      match datatype.constructors, datatype.eliminator.equations with
      | [ constructor ], [ equation ] ->
          let count = List.length constructor.arguments in
          let reading index = List.find_map (fun (constructor, (field, projection, rule)) ->
              if constructor = name && field = index then Some (projection, rule) else None) projections in
          let readings = List.init count reading in
          if List.exists Option.is_none readings then None else
          let readings = List.filter_map Fun.id readings in
          (* [⊢ ∀f xs. E f (c xs) = f xs] at the eliminator's own types. *)
          let quantified, law = strip_forall (conclusion equation) in
          let f = Internal_error.head quantified in
          let eliminated = make_application (fst (strip_applications (left_side law)), f) in
          let value = variant quantified (make_variable ("value", fst (destruct_function_type (type_of eliminated)))) in
          let at projection = make_application (Kernel.instantiate (type_match
              (fst (destruct_function_type (type_of projection))) (type_of value) []) projection, value) in
          let cases = specialise_matching value datatype.cases in
          let proof = choose_chain_fresh (value :: quantified) count cases (fun fields split ->
              (* [split : value = c fields] *)
              let opened = transitivity (apply_to_term eliminated split) (specialise_list (f :: fields) equation) in
              let projected = List.fold_left (fun proof (projection, rule) ->
                  let projection = fst (destruct_application (at projection)) in
                  application_congruence proof
                    (transitivity (apply_to_term projection split) (specialise_matching_list fields rule)))
                  (reflexive f) readings in
              transitivity opened (sym projected)) in
          let function_ = transitivity (sym (Schemas.eta eliminated)) (abstraction_congruence value proof) in
          Some (generalise f function_)
      | _ -> None) constructors

(** The names of the constants of a term. *)
let constant_names term =
  let rec go found term = match term with
    | Kernel.Constant (symbol, _) -> if List.mem symbol.name found then found else symbol.name :: found
    | Variable _ -> found
    | Application (f, x, _) -> go (go found f) x
    | Abstraction (_, body, _) -> go found body in
  go [] term

(** [⊢ c = λxs. t] from a definition [⊢ ∀xs. c xs = t] whose body does not
    mention [c], so that it unfolds wherever [c] occurs, applied or not. *)
let unfolding theorem =
  let variables, law = strip_forall (conclusion theorem) in
  if not (is_equation law) then None else
  let left, right = destruct_equation law in
  let head, arguments = strip_applications left in
  match head with
  | Kernel.Constant (symbol, _) when List.equal term_equal arguments variables
                                    && not (List.mem symbol.name (constant_names right)) ->
      Some (List.fold_left (fun equation variable ->
          let operator = fst (destruct_application (left_side (conclusion equation))) in
          transitivity (sym (Schemas.eta operator)) (abstraction_congruence variable equation))
          (specialise_list variables theorem) (List.rev variables))
  | Kernel.Constant _ | Variable _ | Application _ | Abstraction _ -> None

(** How many definitions a map written through definitions is unfolded
    through, nearest first. *)
let maximum_unfoldings = 64

(** The unfoldings of the definitions [definitions] gives of the constants
    of [term] other than [kept], and of those their bodies expose in turn,
    nearest first, at most {!maximum_unfoldings} of them, with whether
    another was left folded: a map written through definitions, such as
    [map_items f items] or [List.map (Product.map (g f) identity) items],
    reads as the public map they stand for once they are unfolded. *)
let unfoldings ~definitions ~kept term =
  let rec go rules count limited seen = function
    | [] -> List.rev rules, limited
    | name :: pending when List.mem name seen || List.mem name kept -> go rules count limited seen pending
    | name :: pending ->
        match List.find_map unfolding (definitions (name ^ ".def")) with
        | Some rule when count < maximum_unfoldings ->
            go (rule :: rules) (count + 1) limited (name :: seen) (pending @ constant_names (right_side (conclusion rule)))
        | Some _ -> go rules count true (name :: seen) pending
        | None -> go rules count limited (name :: seen) pending in
  go [] 0 false [] (constant_names term)

(** Express the calls of [term] that reach the immediate subterms stored in
    nested arguments through the images of those arguments, for a function
    of [arity] arguments whose pattern is at [p] and whose result, once the
    pattern's argument is given, has type [result]:

    - a call on an access path of a nested argument [u], built from [u] by
      applying it to arguments and by the projections its path rules
      compute, as [f (u e)] or [f (fst u)], becomes the same path of [u]'s
      image, [y e] or [fst y], applied to the call's other arguments;
    - the public map over [u] of a function whose argument [t] occurs only
      as the pattern argument of calls, [map (λt. B[f t]) u], becomes the
      map of [λz. B[z]] over the image, or the image itself when that is
      [λz. z], as [List.map f ts] becomes [y].

    Calls of any other form are left as they are. The image of [u] is its
    public map by the function, so the rewritten term equals the original
    once each image is unfolded, the maps' composition and path laws
    applied, and the result beta- and eta-reduced. [composed] collects each
    nesting with a function [λz. B[z]] mapped over an image, other than
    [λz. z], by which {!composed_laws} restates the composition. [limited] is
    set when a map was read with a definition left folded at
    {!maximum_unfoldings}. *)
let through_nestings environment ?(definitions = fun _ -> []) ?(unfolded = ref []) ?(composed = ref []) ?(limited = ref false) f ~parameters ~arity p ~element ~result nested term =
  if nested = [] then term else
  let avoid = ref (f :: free_variables term @ bound_variables term
                   @ List.concat_map (fun n -> free_variables n.field @ [ n.image ]) nested) in
  let fresh name ty =
    let v = variant !avoid (make_variable (name, ty)) in
    avoid := v :: !avoid;
    v in
  let calls rewrite term =
    Recursive_expression.rewrite_calls environment ~package:"define" ~function_:f ~arity ~parameters
      (fun _ arguments trailing ->
        match rewrite (Internal_error.nth arguments p) with
        | Some image -> make_applications (image, drop_nth p arguments @ trailing)
        | None -> make_applications (f, arguments @ trailing)) term in
  (* A map whose function takes its elements apart by a tuple pattern, or
     is written through definitions, matches as the public map once the
     pattern reads by projections and the definitions are unfolded; the
     unfoldings used are recorded in [unfolded], by which the equations
     are restated. *)
  let projections = projection_rules environment (List.map (fun n -> n.nesting) nested) in
  let projected ~kept term =
    let unfoldings, reached = unfoldings ~definitions ~kept term in
    if reached then limited := true;
    let rules = unfoldings @ projections in
    if rules = [] then None else
      match then_conversion (pure_rewrite_conversion rules) beta_normalise_conversion term with
      | expanded -> Some (right_side (conclusion expanded), unfoldings)
      | exception Refusal.Refused _ -> None in
  let record unfoldings =
    unfolded := !unfolded @ List.filter (fun rule ->
        not (List.exists (fun known -> alpha_equal (conclusion known) (conclusion rule)) !unfolded)) unfoldings in
  let under_map term n =
    let target = type_apart [ element; result; type_of term; type_of n.field ] "τ" in
    let function_ = fresh "function" (make_function_type (element, target)) in
    let pattern = beta_normal (make_applications (Recursive_expression.public_map n.nesting element target, [ function_; n.field ])) in
    let matching term = Matching.first_order ~fixed:(type_variables element @ type_variables (type_of n.field))
        (free_variables n.field) pattern term in
    let matched = match matching term with
      | substitution -> Some substitution
      | exception (Matching.Match_miss _ | Refusal.Refused _) ->
          (* Only a term of the map's type that mentions the field can
             stand for its map. *)
          if Option.is_none (type_match_opt (type_of pattern) (type_of term) [])
          || not (List.for_all (fun v -> is_free_in v term) (free_variables n.field)) then None else
          match projected ~kept:(constant_names pattern) term with
          | Some (expanded, unfoldings) ->
              (match matching expanded with
               | substitution -> record unfoldings; Some substitution
               | exception (Matching.Match_miss _ | Refusal.Refused _) -> None)
          | None -> None in
    match matched with
    | None -> None
    | Some (terms, types) ->
        let applied = match replacement terms function_, replacement terms (Kernel.instantiate types function_) with
          | Some applied, _ | None, Some applied -> Some applied
          | None, None -> None in
        Option.bind applied (fun applied ->
            (* Only an abstraction has a name to reuse. *)
            let element_variable = fresh (match[@warning "-4"] applied with
                | Abstraction (v, _, _) -> v.var_name
                | _ -> Pattern_match.type_hint element) element in
            let value = fresh "z" result in
            let body = calls (fun argument ->
                if alpha_equal argument element_variable then Some value else None)
                (beta_normal (make_application (applied, element_variable))) in
            if is_free_in element_variable body then None
            else begin
              (* The calls on the element are read through its membership
                 in the field, as {!Recursive_expression.sites} reads them
                 for the induction rule, which only a container interface
                 for a map that is an operation, as [List.map] is, gives;
                 a map built from the field's parts, as a pair's is, reads
                 its calls along their access paths instead. *)
              if is_free_in value body && is_constant n.nesting.map then
                Recursive_expression.require_congruence environment ~package:"define" ~functions:[ f ] term;
              if term_equal body value then Some n.image
              else begin
                let after = make_abstraction (value, body) in
                composed := (n.nesting, after) :: !composed;
                Some (beta_normal (make_applications (Recursive_expression.public_map n.nesting result (type_of body), [ after; n.image ])))
              end
            end) in
  let rec maps term =
    if not (is_free_in f term) then term
    else match List.find_map (under_map term) nested with
      | Some replacement -> replacement
      | None ->
          (* Only an application has subterms to map. *)
          match[@warning "-4"] term with
          | Application (g, x, _) -> make_application (maps g, maps x)
          | Abstraction (v, b, _) -> make_abstraction (var_term v, maps b)
          | _ -> term in
  (* The image of a path of a nested argument: the same path of the image,
     each projection at the image's types. *)
  let path argument =
    List.find_map (fun n ->
        Option.bind (Datatype_registry.path n.nesting ~field:n.field argument) (fun steps ->
            List.fold_left (fun image step -> Option.bind image (fun image -> match step with
                | Datatype_registry.Apply argument -> Some (make_application (image, argument))
                | Project projection ->
                    match type_match_opt (fst (destruct_function_type (type_of projection))) (type_of image) [] with
                    | None -> None
                    | Some types -> Some (make_application (Kernel.instantiate types projection, image))))
              (Some n.image) steps |> Option.map (fun image -> n, image))) nested in
  calls (fun argument -> match path argument with
      | Some (_, image) when type_equal (type_of image) result && not (alpha_equal image argument) -> Some image
      | _ -> None) (maps term)

(** [⊢ φ] from a theorem whose conclusion equals [φ] once both are
    normalised by beta-reduction, the [rules], beta-reduction again, and
    eta-reduction under binders other than the quantifiers'. *)
let by_rules rules =
  if rules = [] then by_beta else
  let attempt conversion term = try conversion term with Refusal.Refused _ -> reflexive term in
  let step = then_conversion (attempt beta_normalise_conversion) (attempt (pure_rewrite_conversion rules)) in
  let normal = then_conversion step (then_conversion step
      (then_conversion (attempt beta_normalise_conversion) (attempt Matching.binder_eta_conversion))) in
  fun tm th ->
    let stated = normal tm and proved = normal (conclusion th) in
    if not (alpha_equal (right_side (conclusion stated)) (right_side (conclusion proved))) then
      Package_diagnostic.mismatch "define: a call through a nested argument does not compute to its image"
        ~expected:(right_side (conclusion stated)) ~reached:(right_side (conclusion proved));
    equality_modus_ponens (sym stated) (equality_modus_ponens proved th)

(** For each function [g] that {!through_nestings} mapped over an image, the
    composition law of its nesting at the function [f] the recursion maps and
    at [g], beta-normal, [⊢ map g (map f value) = map (λx. g (f x)) value],
    quantified over [value] and the variables of [g] that [f] does not
    mention. The law of a composite nesting, such as that of [list (ρ × ν)],
    applies its functions to a component of the bound element, so matching
    does not find them in an instance; stated at [g] it does. *)
let composed_laws composed f =
  List.filter_map (fun ((nesting : Datatype_registry.nesting), g) ->
      match specialise_matching_list [ f; g ] nesting.composition with
      | law ->
          let others = List.filter (fun v -> not (is_free_in v f)) (free_variables g) in
          Some (generalise_list others (conversion_rule beta_normalise_conversion law))
      | exception (Refusal.Refused _ | Matching.Match_miss _) -> None) composed

(** The nested arguments of a datatype's constructors. *)
let nestings (dt : Datatype_registry.t) =
  List.concat_map (fun (c : Datatype_registry.constructor) ->
      List.filter_map (function Datatype_registry.Nested n -> Some n | Rec | Field _ -> None) c.arguments) dt.constructors

(** The rules that compute images of nested arguments: each nesting's
    composition law, unless it is beta-reduced away, and its path rules. *)
let nesting_rules (dt : Datatype_registry.t) =
  List.concat_map (fun (n : Datatype_registry.nesting) ->
      let _, law = strip_forall (conclusion n.composition) in
      let left, right = destruct_equation law in
      (if is_constant (fst (strip_applications left)) && not (alpha_equal left right) then [ n.composition ] else [])
      @ n.paths) (nestings dt)

(** Abstract over several variables, the last innermost. *)
let abs_list vs th = List.fold_left (fun th v -> abstraction_congruence v th) th (List.rev vs)

(** The primitive recursive definition of [spec] over [dt]: every equation
    matches a constructor in the same one argument, one equation for each
    constructor. {!define_function} builds such a presentation from the
    branches of its case tree, so these are its invariants, not the user's
    mistakes; a breach is an internal error. *)
let define_recursive environment ?definitions ~parameters (dt : Datatype_registry.t) spec =
  let name = Ident.to_string spec.Definition_spec.name in
  let k = List.length dt.constructors in
  let f = make_variable (name, spec.signature) in
  let arity = List.length (Internal_error.head spec.clauses).arguments in
  let positions = List.map (fun (cl : Definition_spec.clause) ->
      pattern_positions cl.arguments) spec.clauses in
  let p =
    match List.sort_uniq compare positions with
    | [[p]] -> p
    | _ -> Internal_error.violated "define_recursive needs every equation to match in one argument"
  in
  let read_clause (cl : Definition_spec.clause) =
    let args = List.map Definition_spec.pattern_term cl.arguments in
    let pat = Internal_error.nth args p in
    let c, pargs = strip_applications pat in
    let index =
      List.find_index (fun (c' : Datatype_registry.constructor) -> is_constant c && Ident.to_string c'.name = fst (destruct_constant c)) dt.constructors
      |> Option.value ~default:(-1) in
    if index < 0 || List.length (Internal_error.nth dt.constructors index).arguments <> List.length pargs then
      Internal_error.violated "define_recursive needs fully applied constructors of its datatype";
    let before = List.filteri (fun j _ -> j < p) args and after = List.filteri (fun j _ -> j > p) args in
    { index; pat; before; pargs; after; body = cl.body;
      quantified = List.map make_variable cl.quantified }
  in
  let clauses = List.map read_clause spec.clauses in
  if List.sort compare (List.map (fun cl -> cl.index) clauses) <> List.init k Fun.id then
    Internal_error.violated "define_recursive needs one equation for each constructor";
  let clause_of i = List.find (fun cl -> cl.index = i) clauses in
  (* The recursion runs over the pattern's argument, so the function is
     first defined with that argument alone and the others in its result. *)
  let cl0 = clause_of 0 in
  let dty = type_of cl0.pat in
  let tyi = type_match dt.ty dty [] in
  let other_tys = List.map type_of (cl0.before @ cl0.after) in
  let res = type_of cl0.body in
  let res' = List.fold_right (fun a b -> make_function_type (a, b)) other_tys res in
  let unfolded = ref [] and composed = ref [] in
  let fterm i =
    let cl = clause_of i in
    let spec_args = (Internal_error.nth dt.constructors i).arguments in
    let avoid = free_variables cl.body @ bound_variables cl.body @ cl.before @ cl.pargs @ cl.after in
    (* The recursion theorem gives a result for each recursive argument and
       for each nested one, the function mapped over it. A call on a
       recursive argument becomes its result; a call through a nested one
       is expressed by the image first. *)
    let results = List.concat (List.map2 (fun argument field -> match argument with
        | Datatype_registry.Rec -> [ (field, None, res') ]
        | Nested nesting ->
            let nesting = Datatype_registry.instantiate_nesting tyi nesting in
            [ (field, Some nesting, image_type nesting res') ]
        | Field _ -> []) spec_args cl.pargs) in
    let ys = List.mapi (fun j (_, _, ty) -> variant avoid (make_variable ("y" ^ string_of_int (j + 1), ty))) results in
    let children = List.filter_map (fun ((field, nesting, _), y) -> if nesting = None then Some (field, y) else None)
        (List.combine results ys) in
    let nested = List.filter_map (fun ((field, nesting, _), image) ->
        Option.map (fun nesting -> { field; nesting; image }) nesting) (List.combine results ys) in
    let body = through_nestings environment ?definitions ~unfolded ~composed f ~parameters ~arity p ~element:dty
        ~result:res' nested cl.body in
    make_abstractions
      ( cl.pargs @ ys,
        make_abstractions
          (cl.before @ cl.after, abstract_calls environment f ~parameters p arity children body) )
  in
  (* The definitions unfolded to read a map as a nested argument's public
     map restate its equations too, once each body has been read, as do the
     compositions with the function [mapped] over the images. *)
  let by_rules mapped tm th =
    by_rules (composed_laws !composed mapped @ nesting_rules dt @ projection_rules environment (nestings dt) @ !unfolded) tm th in
  let rec_th = instantiate_type_variables ((res', to_type_variable dt.result_ty) :: tyi) dt.recursion in
  let unique_fn = beta_rule (specialise_list (List.init k fterm) rec_th) in
  (* Move the pattern's argument back to its place among the others. *)
  let avoid = f :: free_variables_of_list (List.concat_map (fun cl -> cl.body :: cl.before @ cl.pargs @ cl.after) clauses) in
  let bs = List.mapi (fun j ty -> variant avoid (make_variable ("b" ^ string_of_int (j + 1), ty))) (List.map type_of cl0.before) in
  let zs = List.mapi (fun j ty -> variant (bs @ avoid) (make_variable ("z" ^ string_of_int (j + 1), ty))) (List.map type_of cl0.after) in
  let d = variant (bs @ zs @ avoid) (make_variable ("d", dty)) in
  let swap fn = make_abstractions (bs @ [ d ] @ zs, make_applications (fn, (d :: bs) @ zs)) in
  let unswap g = make_abstractions ((d :: bs) @ zs, make_applications (g, bs @ [ d ] @ zs)) in
  let eqn_of g cl =
    let lhs = make_applications (g, cl.before @ [ cl.pat ] @ cl.after) in
    make_iterated_forall (cl.before @ cl.pargs @ cl.after, make_equation (lhs, substitute [ (g, to_variable f) ] cl.body))
  in
  let equations g = make_conjunctions (List.map (eqn_of g) clauses) in
  (* From the equations for [g], the recursion's statement for [unswap g]. *)
  let position i = Internal_error.expected "the position" (List.find_index (fun cl -> cl.index = i) clauses) in
  let to_recursion g eqs_th target =
    let parts = conj_parts (List.length clauses) eqs_th in
    let prove i tgt =
      let cl = clause_of i in
      let th = specialise_list (cl.before @ cl.pargs @ cl.after) (Internal_error.nth parts (position i)) in
      by_rules (unswap g) tgt (generalise_list cl.pargs (abs_list (cl.before @ cl.after) th))
    in
    list_conj (List.mapi prove (split_n destruct_conjunction k target))
  in
  (* From the recursion's statement for [fn], the equations for [swap fn]. *)
  let to_equations fn rec_body =
    let parts = conj_parts k rec_body in
    let prove cl =
      let th = specialise_list cl.pargs (Internal_error.nth parts cl.index) in
      let applied = List.fold_left apply_to_theorem th (cl.before @ cl.after) in
      by_rules fn (eqn_of (swap fn) cl) (generalise_list (cl.before @ cl.pargs @ cl.after) applied)
    in
    list_conj (List.map prove clauses)
  in
  let fn_ty = make_function_type (dty, res') in
  let fnv = variant (f :: avoid) (make_variable ("fn", fn_ty)) in
  let exist_th =
    let ex = existence unique_fn in
    let bv, body = destruct_exists (conclusion ex) in
    choose fnv ex
      (exists (make_exists (f, equations f)) (swap fnv)
         (to_equations fnv (assumption (substitute [ (fnv, to_variable bv) ] body))))
  in
  let uniq_th =
    let g1 = variant (f :: fnv :: avoid) (make_variable ("g", type_of f)) in
    let g2 = variant (g1 :: f :: fnv :: avoid) (make_variable ("g'", type_of f)) in
    let hyp = make_conjunction (equations g1, equations g2) in
    let h1, h2 = conjunct_pair (assumption hyp) in
    let imp = specialise_list [ unswap g1; unswap g2 ] (uniqueness unique_fn) in
    let t1, t2 = destruct_conjunction (fst (destruct_implication (conclusion imp))) in
    let same = modus_ponens imp (conj (to_recursion g1 h1 t1) (to_recursion g2 h2 t2)) in
    let pointwise = beta_rule (List.fold_left apply_to_theorem same ((d :: bs) @ zs)) in
    let eq = pure_rewrite_rule [ Schemas.eta_ax ] (abs_list (bs @ [ d ] @ zs) pointwise) in
    generalise_list [ g1; g2 ] (discharge hyp eq)
  in
  let def = Environment.declare environment (fun signature -> new_specification signature name (uexists_intro exist_th uniq_th)) in
  let def_list = conj_parts (List.length clauses) def in
  let restate cl th =
    let all = cl.before @ cl.pargs @ cl.after in
    let rest = List.filter (fun v -> not (term_member v cl.quantified)) all in
    generalise_list (cl.quantified @ rest) (specialise_list all th)
  in
  let eqs = list_conj (List.map2 restate clauses def_list) in
  eqs, !unfolded

(** A term as a rejection quotes it, its free variables printed as written. *)
let show environment term =
  Printer.string_of_term { (Printer.options (Environment.syntax environment)) with fixed = free_variables term } term

exception Not_structural of { name : string; calls : (int * term) list; unfolding_limit : bool }

let not_structural_message ?matrix environment ~calls ~unfolding_limit =
  let limit = if not unfolding_limit then "" else
      Printf.sprintf "\nOnly the first %d definitions a map over a nested argument is written through were unfolded to read it as that argument's map"
        maximum_unfoldings in
  match calls, matrix with
  | [], _ -> invalid_arg "Definition.not_structural_message: no call"
  | (equation, call) :: _, None ->
      Printf.sprintf "define: the recursive call %s in equation %d is not on an immediate subterm of a pattern; for well-founded recursion, give a `termination` clause%s"
        (show environment call) equation limit
  | (equation, call) :: _, Some matrix ->
      Printf.sprintf "define: the recursive call %s in equation %d is not on an immediate subterm of a pattern, and no lexicographic order of the arguments decreases along their subterms in every call:\n%s\nFor well-founded recursion along another order, give a `termination` clause%s"
        (show environment call) equation matrix limit

(** Validate direct OCaml presentations before any signature mutation. Each
    rejection names the equation it is about, counting from one, as
    {!Pattern_match.compile} does; and what the kernel would refuse when the
    constant is declared, a name already taken or a type variable its type
    does not mention, is refused here in the package's own terms. *)
let validate ?(siblings = []) environment (spec : Definition_spec.t) =
  let signature = Environment.signature environment in
  if spec.clauses = [] then Refusal.refuse "define: expected at least one equation";
  let name = Ident.to_string spec.name in
  let f = make_variable (name, spec.signature) in
  if not (Signature.admits_term signature f) then Refusal.refuse "define: the type belongs to another signature";
  (if declares_constant signature name then
     Refusal.refuse ("define: constant " ^ name ^ " is already declared"));
  ignore (List.fold_left (fun ty class_ ->
      let registered = match Class_registry.find (Environment.classes environment) class_ with
        | Some registered -> registered
        | None -> Refusal.refuse ("define: unknown class " ^ Ident.to_string class_) in
      let domain, result = destruct_function_type ty in
      if not (Class_registry.is_dictionary registered domain) then
        Refusal.refuse "define: class context does not match the leading dictionary types";
      result) spec.signature spec.context);
  let arity = List.length (Internal_error.head spec.clauses).arguments in
  let syntax = Environment.syntax environment in
  let rec check_pattern equation = function
    | Definition_spec.Variable _ -> ()
    | Constructor (head, patterns) as pattern ->
        if not (is_constant head) then
          Refusal.refuse (Printf.sprintf "define: equation %d matches %s, which is not headed by a constructor"
                            equation (show environment (Definition_spec.pattern_term pattern)));
        let constructor = fst (destruct_constant head) in
        if not (Syntax_context.is_constructor syntax constructor) then
          Refusal.refuse (Printf.sprintf "define: equation %d matches on %s, which is not a constructor" equation constructor);
        let expected = Syntax_context.constructor_arity syntax constructor in
        if List.length patterns <> expected then
          Refusal.refuse (Printf.sprintf "define: equation %d applies the constructor %s to %d %s, but it takes %d"
                            equation constructor (List.length patterns)
                            (if List.length patterns = 1 then "pattern" else "patterns") expected);
        List.iter (check_pattern equation) patterns in
  let declared = type_variables spec.signature in
  List.iteri (fun index (cl : Definition_spec.clause) ->
      let equation = index + 1 in
      if not (List.for_all (Signature.admits_term signature)
          (cl.body :: List.map Definition_spec.pattern_term cl.arguments)) then
        Refusal.refuse (Printf.sprintf "define: equation %d belongs to another signature" equation);
      if List.length cl.arguments <> arity then
        Refusal.refuse (Printf.sprintf "define: equation %d has %d %s, but equation 1 has %d"
                          equation (List.length cl.arguments)
                          (if List.length cl.arguments = 1 then "argument" else "arguments") arity);
      List.iter (check_pattern equation) cl.arguments;
      let vars = List.map make_variable (List.concat_map Definition_spec.pattern_variables cl.arguments) in
      List.iteri (fun position v ->
          if term_equal v f then
            Refusal.refuse (Printf.sprintf "define: equation %d uses %s, the function being defined, as a pattern variable"
                              equation name);
          if term_member v (List.filteri (fun other _ -> other < position) vars) then
            Refusal.refuse (Printf.sprintf "define: equation %d binds %s more than once in its patterns"
                              equation (fst (destruct_variable v)))) vars;
      let quantified = List.map make_variable cl.quantified in
      List.iteri (fun position v ->
          if not (term_member v vars) then
            Refusal.refuse (Printf.sprintf "define: equation %d quantifies %s, which is not one of its pattern variables"
                              equation (fst (destruct_variable v)));
          if term_member v (List.filteri (fun other _ -> other < position) quantified) then
            Refusal.refuse (Printf.sprintf "define: equation %d quantifies %s more than once" equation (fst (destruct_variable v))))
        quantified;
      List.iter (fun v ->
          if not (term_member v (f :: vars @ siblings)) then
            Refusal.refuse (Printf.sprintf "define: the right side of equation %d mentions %s, which is neither bound by its patterns nor a constant in scope"
                              equation (fst (destruct_variable v)))) (free_variables cl.body);
      let lhs = match make_applications (f, List.map Definition_spec.pattern_term cl.arguments) with
        | lhs -> lhs
        | exception Refusal.Refused _ ->
            Refusal.refuse (Printf.sprintf "define: the arguments of equation %d do not fit the type of %s" equation name) in
      if not (type_equal (type_of lhs) (type_of cl.body)) then
        Refusal.refuse (Printf.sprintf "define: the right side of equation %d has another type than its left side" equation);
      List.iter (fun variable ->
          if not (type_member variable declared) then
            Refusal.refuse (Printf.sprintf "define: equation %d mentions the type variable %s, which the type of %s does not"
                              equation (destruct_type_variable variable) name))
        (term_type_variables (make_equation (lhs, cl.body)))) spec.clauses

let patterned (spec : Definition_spec.t) =
  List.exists (fun (clause : Definition_spec.clause) ->
      List.exists (function Definition_spec.Constructor _ -> true | Variable _ -> false) clause.arguments) spec.clauses

(** A wildcard's variable, renamed to something a reader can say. *)
let readable avoid variable =
  let name, ty = destruct_variable variable in
  if Pattern_match.internal name then Pattern_match.apart avoid (Pattern_match.type_hint ty) ty else variable

(** A definition by one equation over variables. *)
let plain environment (spec : Definition_spec.t) =
  let name = Ident.to_string spec.name in
  let f = make_variable (name, spec.signature) in
  let cl = Internal_error.head spec.clauses in
  if List.length spec.clauses <> 1 then
    Refusal.refuse "define: a definition without patterns has one equation";
  if is_free_in f cl.body then Refusal.refuse "define: a recursive definition needs a constructor pattern";
  let args = List.map Definition_spec.pattern_term cl.arguments in
  let def = Environment.declare environment (fun signature -> new_basic_definition signature (make_equation (f, make_abstractions (args, cl.body)))) in
  let vars = List.map make_variable cl.quantified in
  let rest = List.filter (fun v -> not (term_member v vars)) args in
  let theorem = generalise_list (vars @ rest) (beta_rule (List.fold_left apply_to_theorem def args)) in
  let renaming = List.fold_left (fun renaming v ->
      let fresh = readable (f :: args @ List.map fst renaming) v in
      if term_equal fresh v then renaming else renaming @ [fresh, to_variable v]) [] args in
  if renaming = [] then theorem else
  let renamed v = Option.value ~default:v (replacement renaming v) in
  generalise_list (List.map renamed (vars @ rest)) (instantiate_theorem renaming (specialise_list (vars @ rest) theorem))

type function_ = { equations : thm; induction : thm; cases : thm; case_names : string list }

type group = { functions : function_ list; induction : thm; case_names : string list }

(** Replace a recursive call's argument at [p] by the root field it equals
    on this leaf, so that the call is visibly on an immediate subterm. *)
let fold_calls environment f ~parameters arity p fields term =
  Recursive_expression.rewrite_calls environment ~partial:true ~package:"define" ~function_:f ~arity ~parameters
    (fun _ arguments trailing ->
      let arguments = List.mapi (fun i a ->
          if i <> p then a else
          match List.find_opt (fun (_, value) -> alpha_equal value a) fields with
          | Some (field, _) -> field
          | None -> a) arguments in
      make_applications (f, arguments @ trailing)) term

(** Structural recursion: the tree splits the recursion argument first, and
    each of its branches is one clause of a primitive recursive definition
    whose body holds the rest of the tree. The completed equations are then
    read off those clauses by evaluating the case analyses. *)
let define_compiled environment ?definitions ?(fixed = 0) ~validate_spec ~recursive ~(compile : prefix:int -> ?root:int -> unit -> Pattern_match.t) ~pattern_columns (spec : Definition_spec.t) =
  Environment.transaction environment @@ fun () ->
  validate_spec ();
  let count = List.length spec.context + fixed in
  let name = Ident.to_string spec.name in
  let f = make_variable (name, spec.signature) in
  let arity = List.length (Internal_error.head spec.clauses).arguments in
  let (heuristic : Pattern_match.t) = compile ~prefix:count () in
  let columns = pattern_columns in
  let first = match heuristic.tree with
    | Pattern_match.Split split -> List.find_index (fun c -> term_equal c split.scrutinee) heuristic.columns
    | Leaf _ | Test _ -> None in
  let candidates = (match first with Some c -> [c] | None -> []) @ List.filter (fun c -> Some c <> first) columns in
  (* Whether reading a map over a nested argument stopped unfolding the
     definitions it is written through at the limit, which a refusal says. *)
  let limited = ref false in
  let root_fields (compiled : Pattern_match.t) j (leaf : Pattern_match.leaf) =
    let split = match compiled.tree with Pattern_match.Split split -> split | Leaf _ | Test _ -> assert false in
    let branch = Internal_error.nth split.branches j in
    let constructor = Pattern_match.constructor_name branch.constructor in
    let declared = List.find (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name = constructor)
        (Pattern_match.datatype split.interface).constructors in
    List.filteri (fun i _ -> Internal_error.nth declared.arguments i = Datatype_registry.Rec) branch.fields
    |> List.map (fun field -> field, Pattern_match.apply_path leaf.path field) in
  (* The nested arguments of the [root] argument's split that this leaf
     does not split further, with stand-ins for their images, and a
     conversion expressing the calls through them by those images, as the
     primitive recursive definition does. *)
  let through_root (compiled : Pattern_match.t) root j (leaf : Pattern_match.leaf) =
    let split = match compiled.tree with Pattern_match.Split split -> split | Leaf _ | Test _ -> assert false in
    let branch = Internal_error.nth split.branches j in
    let constructor = Pattern_match.constructor_name branch.constructor in
    let declared = List.find (fun (c : Datatype_registry.constructor) -> Ident.to_string c.name = constructor)
        (Pattern_match.datatype split.interface).constructors in
    let element = type_of (Internal_error.nth compiled.columns root) in
    let instance = type_match (Pattern_match.datatype split.interface).ty element [] in
    let others = List.filteri (fun k _ -> k <> root) compiled.columns in
    let result = List.fold_right (fun c ty -> make_function_type (type_of c, ty)) others compiled.result in
    let avoid = Function_induction.tree_variables compiled in
    let nested = List.concat (List.map2 (fun argument field -> match argument with
    | Datatype_registry.Nested nesting when term_equal (Pattern_match.apply_path leaf.path field) field ->
            let nesting = Datatype_registry.instantiate_nesting instance nesting in
            [ { field; nesting; image = variant avoid (make_variable ("image", image_type nesting result)) } ]
        | Field _ | Rec | Nested _ -> []) declared.arguments branch.fields) in
    through_nestings environment ?definitions ~limited f ~parameters:compiled.prefix ~arity root ~element ~result nested in
  (* Each call, with its equation, that does not descend to a field of the
     [root] argument's split, in the order the case tree reaches them; none
     when every call does. A call through a nested argument descends when
     the image of the argument expresses it. *)
  let inadmissible root (compiled : Pattern_match.t) =
    match compiled.tree with
    | Pattern_match.Leaf _ | Pattern_match.Test _ -> Internal_error.violated "a recursive candidate tree does not split"
    | Split split ->
        List.concat_map (fun (j, (branch : Pattern_match.branch)) ->
            List.concat_map (fun i ->
                let leaf = compiled.leaves.(i) in
                let fields = root_fields compiled j leaf in
                let convert term =
                  through_root compiled root j leaf (fold_calls environment f ~parameters:compiled.prefix arity root fields term) in
                List.filter_map (fun (site : Recursive_expression.site) ->
                    let a = Internal_error.nth site.arguments (root - count) in
                    if List.exists (fun (field, _) -> term_equal field a) fields then None else Some (leaf.equation, site))
                  (List.concat_map (Function_induction.calls environment compiled)
                     (convert leaf.body :: List.map (fun g -> convert (left_side g)) leaf.guards)))
              (Pattern_match.leaves_of branch.subtree))
          (List.mapi (fun j b -> j, b) split.branches) in
  let direct () =
    let compiled=heuristic in
    let body=Pattern_match.term_of environment compiled.result (fun i -> compiled.leaves.(i).body) compiled.tree in
    let core={spec with clauses=[{Definition_spec.quantified=[];
        arguments=List.map (fun c -> Definition_spec.Variable (destruct_variable c)) compiled.columns;body}]} in
    let definition=plain environment core in
    let instantiated=specialise_list compiled.columns definition in
    let evaluated=Pattern_match.descend environment compiled.tree instantiated in
    let order=Function_induction.order compiled in
    let equations=list_conj (List.map (fun i ->
        let leaf=compiled.leaves.(i) in
        generalise_list (compiled.prefix @ List.map fst leaf.presented)
          (instantiate_theorem leaf.presented (Pattern_match.discharge_guards leaf (List.assoc i evaluated)))) order) in
    let constant=make_constant_at_type (Environment.signature environment) (name,spec.signature) in
    let predicate,explicit,premises,hypotheses=Function_induction.rule_statement environment compiled ~constant order in
    let proof=Pattern_match.cases_over compiled.tree (make_applications(predicate,explicit)) (fun i _ ->
        let premise=List.find (fun (p:Function_induction.premise) -> p.leaf=i) premises in
        let instance=specialise_list (List.map (fun (_, v) -> var_term v) compiled.leaves.(i).presented) (assumption premise.presented) in
        Function_induction.close premise instance (fun _ _ -> assert false)) in
    let induction=generalise predicate (Function_induction.discharge_premises hypotheses premises
        (Function_induction.generalise_conclusion compiled explicit proof)) in
    let dictionaries=List.filteri(fun i _->i<List.length spec.context) compiled.prefix in
    {equations;induction=generalise_list dictionaries induction;
     cases=generalise_list dictionaries (Function_induction.cases_rule ~constant compiled order);
     case_names=Function_induction.names compiled order} in
  let publish result =
    if spec.context <> [] then Environment.register_dictionaries environment spec.name spec.context;
    result in
  (* A function that does not recurse is its case tree. One that splits a
     codata view must be: codata has no structural recursion to define it by. *)
  let splits_view = match heuristic.tree with
    | Pattern_match.Split split -> (match split.interface.source with Match_tree.View _ -> true | Datatype _ -> false)
    | Leaf _ | Test _ -> false in
  if not recursive && (first = None || splits_view) then publish (direct ()) else
  let root, compiled =
    if not recursive then
      match first with
      | Some c -> c, heuristic
      | None -> Refusal.refuse "define: a function by pattern matching needs a constructor pattern"
    else
      (* Each candidate is compiled only once the ones before it fail. *)
      let attempts = List.map (fun c -> c, lazy (
          let compiled = compile ~prefix:count ~root:c () in
          compiled, inadmissible c compiled)) candidates in
      match List.find_opt (fun (_, attempt) -> snd (Lazy.force attempt) = []) attempts with
      | Some (c, attempt) -> c, fst (Lazy.force attempt)
      | None ->
          match attempts with
          | (_, attempt) :: _ ->
              let compiled, failures = Lazy.force attempt in
              let call (equation, (site : Recursive_expression.site)) =
                let display = make_variable (Ident.basename spec.name,
                    List.fold_right (fun a ty -> make_function_type (type_of a, ty)) site.arguments compiled.result) in
                equation + 1, make_applications (display, site.arguments) in
              raise (Not_structural {name; calls = List.map call failures; unfolding_limit = !limited})
          | [] -> Internal_error.violated "a recursive definition without a pattern column" in
  let split = match compiled.tree with Pattern_match.Split split -> split | Leaf _ | Test _ -> assert false in
  let clauses = List.mapi (fun j (branch : Pattern_match.branch) ->
      let arguments = List.mapi (fun i column ->
          if i = root then Definition_spec.Constructor (branch.constructor, List.map (fun v -> Definition_spec.Variable (destruct_variable v)) branch.fields)
          else Definition_spec.Variable (destruct_variable column)) compiled.columns in
      let body = Pattern_match.term_of environment compiled.result (fun i ->
          let leaf = compiled.leaves.(i) in
          fold_calls environment f ~parameters:compiled.prefix arity root (root_fields compiled j leaf) leaf.body) (Pattern_match.map_tests [] (fun path condition ->
            let fields=List.map(fun field->field,Pattern_match.apply_path path field) branch.fields in
            fold_calls environment f ~parameters:compiled.prefix arity root fields condition) branch.subtree) in
      {Definition_spec.quantified = []; arguments; body}) split.branches in
  let dt = Pattern_match.datatype split.interface in
  let flat, unfolded = define_recursive environment ?definitions ~parameters:compiled.prefix dt {spec with clauses} in
  let flat = conj_parts (List.length clauses) flat in
  let constant = make_constant_at_type (Environment.signature environment) (name, spec.signature) in
  let order = Function_induction.order compiled in
  let evaluated = List.concat (List.mapi (fun j (branch : Pattern_match.branch) ->
      let before = List.filteri (fun k _ -> k < root) compiled.columns and after = List.filteri (fun k _ -> k > root) compiled.columns in
      Pattern_match.descend environment (Pattern_match.map_tree(substitute[constant,to_variable f]) branch.subtree) (specialise_list (before @ branch.fields @ after) (Internal_error.nth flat j)))
      split.branches) in
  let equation i =
    let leaf = compiled.leaves.(i) in
    let evaluated = List.assoc i evaluated in
    let expected = substitute [constant, to_variable f] leaf.body in
    if not (alpha_equal (right_side (conclusion evaluated)) expected) then
      Package_diagnostic.mismatch ~syntax:(Environment.syntax environment)
        (Printf.sprintf "define: the completed equation %d, an instance of equation %d, does not follow from the case tree"
           (i + 1) (leaf.equation + 1))
        ~expected ~reached:(right_side (conclusion evaluated));
    generalise_list (compiled.prefix @ List.map fst leaf.presented) (instantiate_theorem leaf.presented (Pattern_match.discharge_guards ~substitutions:[constant,to_variable f] leaf evaluated)) in
  let equations = list_conj (List.map equation order) in
  (* Facts are closed: the rules quantify the class dictionaries first. The
     parameters of a locale are left to its export. *)
  let dictionaries = List.filteri (fun i _ -> i < List.length spec.context) compiled.prefix in
  (* The induction hypotheses are read from the bodies with the
     definitions unfolded through which a map was read as a nested
     argument's, so that each call is on a stored value. *)
  let read = if unfolded = [] then compiled else
      let unfold body = right_side (conclusion (then_conversion (try_conversion (pure_rewrite_conversion unfolded))
                                                   beta_normalise_conversion body)) in
      {compiled with leaves = Array.map (fun (leaf : Pattern_match.leaf) -> {leaf with body = unfold leaf.body}) compiled.leaves} in
  let induction = generalise_list dictionaries (Function_induction.structural environment read ~root ~constant order) in
  let cases = generalise_list dictionaries (Function_induction.cases_rule ~constant compiled order) in
  publish {equations; induction; cases; case_names = Function_induction.names compiled order}

let retain_code ?oracle environment presentation equations kind witnesses =
  Environment.register_code environment (Code_registry.make ?oracle (Environment.signature environment)
      ~presentation ~equations ~kind ~witnesses)

let define_function environment ?definitions ?(fixed = 0) (spec : Definition_spec.t) =
  Environment.transaction environment @@ fun () ->
  if spec.clauses = [] then Refusal.refuse "define: expected at least one equation";
  let arity = List.length (Internal_error.head spec.clauses).arguments in
  let pattern_columns =
    List.filter
      (fun i ->
        List.exists
          (fun (cl : Definition_spec.clause) ->
            match List.nth_opt cl.arguments i with Some (Definition_spec.Constructor _) -> true | Some (Variable _) | None -> false)
          spec.clauses)
      (List.init arity Fun.id)
  in
  let recursive = List.exists (fun (cl : Definition_spec.clause) ->
      is_free_in (make_variable (Ident.to_string spec.name, spec.signature)) cl.body) spec.clauses in
  let result = define_compiled environment ?definitions ~fixed ~recursive
    ~validate_spec:(fun () -> validate environment spec)
    ~compile:(fun ~prefix ?root () -> Pattern_match.compile environment ~prefix ?root spec)
    ~pattern_columns spec in
  retain_code environment (Match_spec.of_definition spec) result.equations
    (if recursive then Code_registry.Structural else Plain) [result.induction; result.cases];
  result

let define_match_function environment ?definitions ?(fixed = 0) (spec : Match_spec.t) =
  Environment.transaction environment @@ fun () ->
  if spec.clauses = [] then Refusal.refuse "match: expected at least one clause";
  let rec constructor = function
    | Match_spec.Constructor _ -> true
    | As (p, _) | When (p, _) -> constructor p
    | And (p, q) | Or (p, q) -> constructor p || constructor q
    | Variable _ | Literal _ -> false
  in
  let arity = List.length (Internal_error.head spec.clauses).arguments in
  let pattern_columns =
    List.filter
      (fun i ->
        List.exists
          (fun (cl : Match_spec.clause) -> Option.fold ~none:false ~some:constructor (List.nth_opt cl.arguments i))
          spec.clauses)
      (List.init arity Fun.id)
  in
  let recursive = List.exists
         (fun (cl : Match_spec.clause) ->
           List.exists
             (is_free_in (make_variable (Ident.to_string spec.name, spec.signature)))
             ((cl.body :: Option.to_list cl.guard) @ List.concat_map Match_spec.terms cl.arguments))
         spec.clauses in
  let result = define_compiled environment ?definitions ~fixed ~recursive
    ~validate_spec:(fun () -> Match_validate.validate (Environment.syntax environment) spec)
    ~compile:(fun ~prefix ?root () ->
      Pattern_match.compile_match (Environment.syntax environment) ~prefix ?root spec)
    ~pattern_columns (Match_spec.metadata spec) in
  retain_code environment spec result.equations
    (if recursive then Code_registry.Structural else Plain) [result.induction; result.cases];
  result


let define environment ?(simp = true) ?(oracle = false) spec =
  Environment.transaction environment (fun () ->
      validate environment spec;
      if oracle && patterned spec then Refusal.refuse "define: an oracle is a plain definition, without patterns";
      let th = if patterned spec then (define_function environment spec).equations else
          let th = plain environment spec in
          if spec.context <> [] then Environment.register_dictionaries environment spec.name spec.context;
          retain_code ~oracle environment (Match_spec.of_definition spec) th Code_registry.Plain [];
          th in
      if simp then Environment.add_simps environment [th];
      th)

(** {1 Functions defined together} *)

exception Not_structural_group of string

let not_structural reason = raise (Not_structural_group reason)

(** The type variables of a type, by name. *)
let type_variable_names ty = List.sort_uniq String.compare (List.map destruct_type_variable (type_variables ty))

let validate_group (specs : Definition_spec.t list) =
  let seen = Hashtbl.create 8 in
  List.iter (fun (spec : Definition_spec.t) ->
      let name = Ident.to_string spec.name in
      if Hashtbl.mem seen name then
        Refusal.refuse ("define: " ^ Ident.basename spec.name ^ " is defined more than once");
      Hashtbl.replace seen name ()) specs

(** Structural recursion over the types of a group declared together: one
    function for each type of the group, each splitting first the argument
    its first equation matches, all defined at once by the group's joint
    recursion. A call of any of the functions descends to an immediate
    subterm of the split argument, of the type of the function called.
    The joint recursion gives the functions together, but a constant is
    specified alone, so each is specified in turn: the first as the one
    function for which the others exist, each later one likewise with the
    earlier constants in place, its uniqueness coming from that of the
    group's functions. *)
let define_mutual_functions environment (specs : Definition_spec.t list) =
  Environment.transaction environment @@ fun () ->
  let m = List.length specs in
  if m < 2 then Internal_error.violated "functions defined together are at least two";
  validate_group specs;
  let names = List.map (fun (spec : Definition_spec.t) -> Ident.to_string spec.name) specs in
  let fs = List.map (fun (spec : Definition_spec.t) -> make_variable (Ident.to_string spec.name, spec.signature)) specs in
  List.iter2 (fun (spec : Definition_spec.t) name ->
      let name = Ident.basename (Ident.of_string name) in
      if spec.context <> [] then Refusal.refuse ("define: " ^ name ^ " is defined together with other functions, which take no class context");
      if type_variable_names spec.signature <> type_variable_names (Internal_error.head specs).signature then
        Refusal.refuse ("define: functions defined together have the same type variables, but " ^ name ^ " has others");
      validate ~siblings:fs environment spec) specs names;
  let fs = Array.of_list fs and specs = Array.of_list specs and names = Array.of_list names in
  let shown i = Ident.basename specs.(i).name in
  let arity = Array.map (fun (spec : Definition_spec.t) -> List.length (Internal_error.head spec.clauses).arguments) specs in
  (* Each function's tree, splitting first the argument its first equation
     matches, which is that function's recursive argument. *)
  let compiled = Array.mapi (fun i (spec : Definition_spec.t) ->
      let heuristic = Pattern_match.compile environment ~prefix:0 spec in
      let root = match heuristic.tree with
        | Pattern_match.Split split -> List.find_index (fun c -> term_equal c split.scrutinee) heuristic.columns
        | Leaf _ | Test _ -> None in
      match root with
      | Some root -> root, Pattern_match.compile environment ~prefix:0 ~root spec
      | None -> not_structural ("define: " ^ shown i ^ ", defined together with other functions, needs a constructor pattern")) specs in
  let split i = match (snd compiled.(i)).tree with
    | Pattern_match.Split split -> split
    | Leaf _ | Test _ -> Internal_error.violated "a mutual tree splits first" in
  let root i = fst compiled.(i) and tree i = snd compiled.(i) in
  let datatype i = Pattern_match.datatype (split i).interface in
  (* The group, and the function defined on each of its types. *)
  let group = match (datatype 0).group with
    | Some group -> group
    | None -> not_structural ("define: " ^ shown 0 ^ " recurses on a type declared alone, so functions defined together with it cannot recurse on others") in
  let sorts = List.length group.sorts in
  let sort_of i = match (datatype i).group with
    | Some other when alpha_equal (conclusion other.mutual_recursion) (conclusion group.mutual_recursion) -> other.sort
    | _ -> not_structural ("define: " ^ shown i ^ " recurses on a type outside the group of " ^ shown 0 ^ "'s") in
  let function_of = Array.make sorts (-1) in
  Array.iteri (fun i _ ->
      let s = sort_of i in
      if function_of.(s) >= 0 then
        not_structural ("define: " ^ shown function_of.(s) ^ " and " ^ shown i ^ " both recurse on " ^ Printer.string_of_type (Printer.options (Environment.syntax environment)) (Internal_error.nth group.sorts s));
      function_of.(s) <- i) specs;
  Array.iteri (fun s i -> if i < 0 then
                  not_structural ("define: functions defined together recurse on every type of their group, and none recurses on "
                            ^ Printer.string_of_type (Printer.options (Environment.syntax environment)) (Internal_error.nth group.sorts s)))
    function_of;
  let tyi = type_match (Internal_error.nth group.sorts (sort_of 0)) (type_of (Internal_error.nth (tree 0).columns (root 0))) [] in
  Array.iteri (fun i _ ->
      let own = type_of (Internal_error.nth (tree i).columns (root i)) in
      if not (type_equal (substitute_types tyi (Internal_error.nth group.sorts (sort_of i))) own) then
        not_structural ("define: functions defined together recurse on their group at the same parameters, but " ^ shown i ^ " does not")) specs;
  (* The sort of each argument of a constructor that is a type of the group. *)
  let child_sort argument = match argument with
    | Datatype_registry.Rec -> None
    | Field ty -> List.find_index (type_equal ty) group.sorts
    | Nested _ -> Internal_error.violated "a group has no nested arguments" in
  let sort_of_argument i argument = match argument with
  | Datatype_registry.Rec -> Some (sort_of i)
  | (Field _ | Nested _) as other -> child_sort other in
  (* Each function's clauses, one for each constructor of its split, whose
     bodies hold the rest of its tree, its calls folded onto the split's
     fields. *)
  let fold_all fields term =
    let rec go t term = if t = m then term else
        go (t + 1) (fold_calls environment fs.(t) ~parameters:[] arity.(t) (root t) (fields t) term) in
    go 0 term in
  (* The fields of constructor branch [j] of function [i]'s split whose
     type is that of function [t]'s recursion. *)
  let fields_of_sort i j t =
    let branch = Internal_error.nth (split i).branches j in
    let declared = List.find (fun (c : Datatype_registry.constructor) ->
        Ident.to_string c.name = Pattern_match.constructor_name branch.constructor) (datatype i).constructors in
    List.filteri (fun index _ -> sort_of_argument i (Internal_error.nth declared.arguments index) = Some (sort_of t)) branch.fields in
  let along path i j t = List.map (fun field -> field, Pattern_match.apply_path path field) (fields_of_sort i j t) in
  let clauses = Array.init m (fun i ->
      let compiled = tree i in
      List.mapi (fun j (branch : Pattern_match.branch) ->
          let arguments = List.mapi (fun c column ->
              if c = root i then Definition_spec.Constructor (branch.constructor, List.map (fun v -> Definition_spec.Variable (destruct_variable v)) branch.fields)
              else Definition_spec.Variable (destruct_variable column)) compiled.columns in
          let body = Pattern_match.term_of environment compiled.result (fun leaf ->
              fold_all (along compiled.leaves.(leaf).path i j) compiled.leaves.(leaf).body)
              (Pattern_match.map_tests [] (fun path condition -> fold_all (along path i j) condition) branch.subtree) in
          let before = List.filteri (fun c _ -> c < root i) compiled.columns and after = List.filteri (fun c _ -> c > root i) compiled.columns in
          let index = Internal_error.expected "the position" (List.find_index (fun (c : Datatype_registry.constructor) ->
              Ident.to_string c.name = Pattern_match.constructor_name branch.constructor) (datatype i).constructors) in
          { index; pat = make_applications (branch.constructor, branch.fields); before; pargs = branch.fields; after; body;
            quantified = [] }, arguments)
        (split i).branches) in
  (* Every call descends to a field of the split of the type of the
     function it calls. *)
  Array.iteri (fun i clauses -> List.iter (fun (cl, _) ->
      let declared = Internal_error.nth (datatype i).constructors cl.index in
      Array.iteri (fun t f ->
          let children = List.filteri (fun index _ -> sort_of_argument i (Internal_error.nth declared.arguments index) = Some (sort_of t)) cl.pargs in
          List.iter (fun (site : Recursive_expression.site) ->
              let argument = Internal_error.nth site.arguments (root t) in
              if not (term_member argument children) || term_member argument site.binders then
                not_structural (Printf.sprintf "define: the call %s in %s is not on an immediate subterm of the pattern of %s's type"
                            (show environment (make_applications (make_variable (Ident.basename specs.(t).name, type_of f), site.arguments)))
                            (shown i) (shown t)))
            (Recursive_expression.sites environment ~package:"define" ~function_:f ~arity:arity.(t) ~parameters:[] cl.body)) fs) clauses) clauses;
  (* The recursion runs over each function's split argument, with its other
     arguments in its result. *)
  let others i = let cl, _ = Internal_error.head clauses.(i) in cl.before @ cl.after in
  let result i = List.fold_right (fun a b -> make_function_type (type_of a, b)) (others i) (tree i).result in
  let ordered = List.init sorts (fun s -> function_of.(s)) in
  let fterm i (cl : clause) =
    let declared = Internal_error.nth (datatype i).constructors cl.index in
    let children = List.filter_map (fun (argument, field) ->
        Option.map (fun t -> field, t) (sort_of_argument i argument)) (List.combine declared.arguments cl.pargs) in
    let avoid = free_variables cl.body @ bound_variables cl.body @ cl.before @ cl.pargs @ cl.after in
    let ys = List.mapi (fun j (_, t) -> variant avoid (make_variable ("y" ^ string_of_int (j + 1), result function_of.(t)))) children in
    let body = Array.fold_left (fun body t ->
        abstract_calls environment fs.(t) ~parameters:[] (root t) arity.(t)
          (List.filter_map (fun ((field, s), y) -> if s = sort_of t then Some (field, y) else None) (List.combine children ys)) body)
        cl.body (Array.init m Fun.id) in
    make_abstractions (cl.pargs @ ys, make_abstractions (cl.before @ cl.after, body)) in
  let clause_of i index = fst (List.find (fun ((cl : clause), _) -> cl.index = index) clauses.(i)) in
  let global = List.concat_map (fun i -> List.mapi (fun index _ -> i, index) (datatype i).constructors) ordered in
  let count = List.length global in
  let recursion =
    let variables, body = strip_forall (conclusion group.mutual_recursion) in
    ignore variables;
    let functions, _ = strip_exists (fst (destruct_conjunction body)) in
    let results = List.map2 (fun fn i -> result i, to_type_variable (snd (destruct_function_type (type_of fn)))) functions ordered in
    let instantiated = instantiate_type_variables (results @ tyi) group.mutual_recursion in
    beta_rule (specialise_list (List.map (fun (i, index) -> fterm i (clause_of i index)) global) instantiated) in
  let existence_part, uniqueness_part = conjunct_pair recursion in
  (* Move each function's split argument back to its place among the others. *)
  let all_variables = Array.to_list fs @ List.concat_map (fun i -> List.concat_map (fun ((cl : clause), _) ->
      free_variables_of_list (cl.body :: cl.before @ cl.pargs @ cl.after)) clauses.(i)) (List.init m Fun.id) in
  let placed = Array.map (fun i ->
      let cl = fst (Internal_error.head clauses.(i)) in
      let bs = List.mapi (fun j a -> variant all_variables (make_variable ("b" ^ string_of_int (j + 1), type_of a))) cl.before in
      let zs = List.mapi (fun j a -> variant (bs @ all_variables) (make_variable ("z" ^ string_of_int (j + 1), type_of a))) cl.after in
      let d = variant (bs @ zs @ all_variables) (make_variable ("d", type_of cl.pat)) in
      bs, d, zs) (Array.init m Fun.id) in
  let swap i fn = let bs, d, zs = placed.(i) in make_abstractions (bs @ [ d ] @ zs, make_applications (fn, (d :: bs) @ zs)) in
  let unswap i g = let bs, d, zs = placed.(i) in make_abstractions ((d :: bs) @ zs, make_applications (g, bs @ [ d ] @ zs)) in
  let eqn_of gs i (cl : clause) =
    let lhs = make_applications (gs.(i), cl.before @ [ cl.pat ] @ cl.after) in
    make_iterated_forall (cl.before @ cl.pargs @ cl.after,
                          make_equation (lhs, substitute (List.mapi (fun t f -> gs.(t), to_variable f) (Array.to_list fs)) cl.body)) in
  let equations gs = make_conjunctions (List.init m (fun i -> make_conjunctions (List.map (fun (cl, _) -> eqn_of gs i cl) clauses.(i)))) in
  let position i index = Internal_error.expected "the position" (List.find_index (fun ((cl : clause), _) -> cl.index = index) clauses.(i)) in
  (* From the recursion's equations for [fns], in sort order, the
     equations for the functions they swap to. *)
  let to_equations fns recursion_th =
    let parts = conj_parts count recursion_th in
    let swapped = Array.init m (fun i -> swap i (Internal_error.nth fns (sort_of i))) in
    list_conj (List.init m (fun i -> list_conj (List.map (fun ((cl : clause), _) ->
        let part = Internal_error.nth parts (Internal_error.expected "the position" (List.find_index (fun (i', index) -> i' = i && index = cl.index) global)) in
        let applied = List.fold_left apply_to_theorem (specialise_list cl.pargs part) (cl.before @ cl.after) in
        by_beta (eqn_of swapped i cl) (generalise_list (cl.before @ cl.pargs @ cl.after) applied)) clauses.(i)))) in
  (* From the equations for [gs], the recursion's statement [target] for
     the functions they unswap to. *)
  let to_recursion gs equations_th target =
    let parts = Array.of_list (List.map2 (fun i th -> conj_parts (List.length clauses.(i)) th)
                                 (List.init m Fun.id) (conj_parts m equations_th)) in
    ignore gs;
    list_conj (List.map2 (fun (i, index) tgt ->
        let cl = clause_of i index in
        let th = specialise_list (cl.before @ cl.pargs @ cl.after) (Internal_error.nth parts.(i) (position i index)) in
        by_beta tgt (generalise_list cl.pargs (abs_list (cl.before @ cl.after) th)))
        global (split_n destruct_conjunction count target)) in
  let avoid = all_variables @ List.concat_map (fun (bs, d, zs) -> d :: bs @ zs) (Array.to_list placed) in
  let first_existence =
    choose_chain_fresh avoid sorts existence_part (fun fns recursion_th ->
        let eqs = to_equations fns recursion_th in
        exists_chain (make_iterated_exists (Array.to_list fs, equations fs)) (List.init m (fun i -> swap i (Internal_error.nth fns (sort_of i)))) eqs) in
  (* Specify each function in turn, the earlier ones by their constants. *)
  let constants = Array.copy fs in
  let rec specify i existence =
    if i = m then existence
    else
      let rest = List.filteri (fun t _ -> t > i) (Array.to_list fs) in
      let property x = let gs = Array.copy constants in gs.(i) <- x; make_iterated_exists (rest, equations gs) in
      let a = variant avoid (make_variable ("g", type_of fs.(i))) in
      let a' = variant (a :: avoid) (make_variable ("g'", type_of fs.(i))) in
      let hypothesis = make_conjunction (property a, property a') in
      let first, second = conjunct_pair (assumption hypothesis) in
      let same = choose_chain_fresh (a :: a' :: avoid) (List.length rest) first (fun chosen eqs ->
          choose_chain_fresh (chosen @ a :: a' :: avoid) (List.length rest) second (fun chosen' eqs' ->
              let family x chosen = Array.init m (fun t -> if t < i then constants.(t) else if t = i then x else Internal_error.nth chosen (t - i - 1)) in
              let gs = family a chosen and gs' = family a' chosen' in
              let unswapped gs = List.map (fun s -> unswap function_of.(s) gs.(function_of.(s))) (List.init sorts Fun.id) in
              let implication = specialise_list (unswapped gs @ unswapped gs') uniqueness_part in
              let t1, t2 = destruct_conjunction (fst (destruct_implication (conclusion implication))) in
              let equal = modus_ponens implication (conj (to_recursion gs eqs t1) (to_recursion gs' eqs' t2)) in
              let bs, d, zs = placed.(i) in
              let pointwise = beta_rule (List.fold_left apply_to_theorem (Internal_error.nth (conj_parts sorts equal) (sort_of i)) ((d :: bs) @ zs)) in
              pure_rewrite_rule [ Schemas.eta_ax ] (abs_list (bs @ [ d ] @ zs) pointwise))) in
      let uniqueness = generalise_list [ a; a' ] (discharge hypothesis same) in
      let specified = Environment.declare environment (fun signature ->
          new_specification signature names.(i) (uexists_intro existence uniqueness)) in
      constants.(i) <- make_constant_at_type (Environment.signature environment) (names.(i), specs.(i).signature);
      specify (i + 1) specified in
  let defined = specify 0 first_existence in
  let substitutions = List.mapi (fun t f -> constants.(t), to_variable f) (Array.to_list fs) in
  (* Each function's completed equations, by evaluating its clauses' case
     analyses, and its own induction and case rules, in which the other
     functions are constants. *)
  let functions = List.mapi (fun i flat ->
      let compiled = tree i in
      let constant = constants.(i) in
      let flat = conj_parts (List.length clauses.(i)) flat in
      let others_constant = List.filteri (fun t _ -> t <> i) substitutions in
      let sub = substitute others_constant in
      let own = { compiled with tree = Pattern_match.map_tree sub compiled.tree;
                                leaves = Array.map (fun (leaf : Pattern_match.leaf) ->
                                    { leaf with body = sub leaf.body; guards = List.map sub leaf.guards }) compiled.leaves } in
      let order = Function_induction.order own in
      let before = List.filteri (fun c _ -> c < root i) compiled.columns and after = List.filteri (fun c _ -> c > root i) compiled.columns in
      let evaluated = List.concat (List.mapi (fun j (branch : Pattern_match.branch) ->
          Pattern_match.descend environment (Pattern_match.map_tree (substitute substitutions) branch.subtree)
            (specialise_list (before @ branch.fields @ after) (Internal_error.nth flat j))) (split i).branches) in
      let equation leaf_index =
        let leaf = compiled.leaves.(leaf_index) in
        let evaluated = List.assoc leaf_index evaluated in
        if not (alpha_equal (right_side (conclusion evaluated)) (substitute substitutions leaf.body)) then
          Package_diagnostic.mismatch ~syntax:(Environment.syntax environment)
            (Printf.sprintf "define: the completed equation %d of %s, an instance of its equation %d, does not follow from the case tree"
               (leaf_index + 1) (fst (destruct_constant constant)) (leaf.equation + 1))
            ~expected:(substitute substitutions leaf.body) ~reached:(right_side (conclusion evaluated));
        generalise_list (List.map fst leaf.presented)
          (instantiate_theorem leaf.presented (Pattern_match.discharge_guards ~substitutions leaf evaluated)) in
      let equations = list_conj (List.map equation order) in
      let induction = Function_induction.structural environment own ~root:(root i) ~constant order in
      let cases = Function_induction.cases_rule ~constant own order in
      let presented = { (specs.(i)) with clauses = List.map (fun (cl : Definition_spec.clause) ->
          { cl with body = sub cl.body }) specs.(i).clauses } in
      retain_code environment (Match_spec.of_definition presented) equations Code_registry.Structural [ induction; cases ];
      { equations; induction; cases; case_names = Function_induction.names own order })
    (conj_parts m defined) in
  (* The joint induction, by the group's, at the functions' types. *)
  let members = Array.init m tree in
  let orders = Array.map Function_induction.order members in
  let induction = Function_induction.group_structural environment members ~constants ~orders ~roots:(Array.init m root)
      ~induct:(instantiate_type_variables tyi group.mutual_induct) ~sorts:ordered ~argument_sort:sort_of_argument in
  { functions; induction; case_names = Function_induction.group_names members orders }
