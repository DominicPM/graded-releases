[@@@warning "+4"]

(** Quotients, derived by conservative extension: a comprehension of the
    classes, a projection by unique specification, and the laws of the
    paper's proposition on quotients, each derived from only what it needs
    so that it carries exactly the grade the proposition states. *)

open Kernel
open Syntax
open Conversion
open Logic

type t = {
  name : Ident.t;
  ty : simple_type;
  rep : term;
  projection : term;
  relation : term;
  eq_iff : thm;
  represented : thm;
  cases : thm;
  induct : thm;
  lift : thm;
}

let restore ~name ~ty ~rep ~projection ~relation ~eq_iff ~represented ~cases ~induct ~lift =
  {name; ty; rep; projection; relation; eq_iff; represented; cases; induct; lift}

type laws = { eq_iff : thm; represented : thm }

(** {1 Lifting} *)

(** A projected argument [q x], the primed variable standing for another
    representative, and the laws of [q]. *)
type projected = { projection : term; variable : term; primed : term; laws : laws }

type argument = Plain of term | Projected of projected

let refuse message = Refusal.refuse ("quotient: " ^ message)

(** The projection a published [eq_iff] law speaks of. *)
let projection_of (eq_iff : thm) =
  let _, body = strip_forall (conclusion eq_iff) in
  operator (fst (destruct_equation (fst (destruct_equation body))))

(** The laws of a projection, moved to the types it is used at. *)
let laws_at lookup projection =
  if not (is_constant projection) then None
  else
    match lookup projection with
    | None -> None
    | Some (laws : laws) ->
        (* Another constant into the quotient type is not its projection. *)
        (* Only a constant with a generic equivalence is lifted. *)
        match[@warning "-4"] projection_of laws.eq_iff with
        | Constant (generic_symbol, _) as generic when
            (match projection with Constant (symbol, _) -> symbol_equal symbol generic_symbol | _ -> false) ->
            let theta = type_match (type_of generic) (type_of projection) [] in
            Some { eq_iff = instantiate_type_variables theta laws.eq_iff; represented = instantiate_type_variables theta laws.represented }
        | _ | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

(** [R a b] as the law [eq_iff] states it, with [(q a = q b) = R a b]. *)
let related_law (laws : laws) a b = specialise_list [ a; b ] laws.eq_iff

let related laws a b = right_side (conclusion (related_law laws a b))

(** Strip the outer universals, renaming each bound variable away from
    [avoid] and the variables already taken. *)
let strip_fresh avoid term =
  let rec go taken acc term =
    match as_forall term with
    | Some (variable, body) ->
        let fresh = variant taken variable in
        go (fresh :: taken) (fresh :: acc) (substitute [ (fresh, to_variable variable) ] body)
    | None -> (List.rev acc, term)
  in
  go avoid [] term

let respectful ?(avoid = []) lookup goal =
  let normal = beta_normalise_conversion goal in
  let goal' = right_side (conclusion normal) in
  let specified, body =
    match as_unique_exists goal' with Some shape -> shape | None -> refuse "the goal is not a unique existence claim" in
  let taken = specified :: avoid @ free_variables goal' in
  let variables, equation = strip_fresh taken body in
  let taken = taken @ variables in
  let left, result =
    match as_equation equation with Some matched -> matched | None -> refuse "the specification is not a single equation" in
  let head, written = strip_applications left in
  if not (alpha_equal head specified) || written = [] then
    refuse "the equation's left-hand side must apply the constant being specified to arguments";
  if is_free_in specified result then refuse "the right-hand side mentions the constant being specified";
  let quantified v = List.exists (alpha_equal v) variables in
  let arguments, _ =
    List.fold_left
      (fun (arguments, taken) argument ->
        let position = string_of_int (List.length arguments + 1) in
        (* Only a quantified variable or a lifted argument is taken. *)
        match[@warning "-4"] argument with
        | Variable _ when quantified argument -> (arguments @ [ Plain argument ], taken)
        | Application (projection, variable, _) when is_variable variable && quantified variable -> (
            match laws_at lookup projection with
            | Some laws ->
                let primed = variant taken (make_variable (fst (destruct_variable variable) ^ "'", type_of variable)) in
                (arguments @ [ Projected { projection; variable; primed; laws } ], primed :: taken)
            | None -> refuse ("argument " ^ position ^ " applies something other than a quotient projection"))
        | _ ->
            refuse ("argument " ^ position ^ " is neither a quantified variable nor a quotient projection of one"))
      ([], taken) written
  in
  let variable_of = function Plain v -> v | Projected p -> p.variable in
  let used = List.map variable_of arguments in
  List.iteri (fun i v ->
      if List.exists (alpha_equal v) (List.filteri (fun j _ -> j < i) used) then
        refuse ("the variable " ^ fst (destruct_variable v) ^ " is used by more than one argument"))
    used;
  List.iter (fun v ->
      if not (List.exists (alpha_equal v) used) then
        refuse ("the quantified variable " ^ fst (destruct_variable v) ^ " is not an argument"))
    variables;
  let projected = List.filter_map (function Projected p -> Some p | Plain _ -> None) arguments in
  if projected = [] then refuse "no argument is a quotient projection";
  let priming = List.map (fun p -> (p.primed, to_variable p.variable)) projected in
  let result' = substitute priming result in
  (* A result in a quotient is compared by that quotient's relation, which
     is what respecting it means; any other result by equality. *)
  (* Only an application has a projection. *)
  let[@warning "-4"] result_laws = match result with Application (projection, _, _) -> laws_at lookup projection | _ -> None in
  let conclusion =
    match result_laws with
    | Some laws -> related laws (operand result) (operand result')
    | None -> make_equation (result, result')
  in
  let binders = List.concat_map (function Plain v -> [ v ] | Projected p -> [ p.variable; p.primed ]) arguments in
  let premises = List.map (fun p -> related p.laws p.variable p.primed) projected in
  let obligation = make_iterated_forall (binders, List.fold_right (fun premise body -> make_implication (premise, body)) premises conclusion) in
  let justify respect =
    (* One fresh element of each quotient stands for a projected argument. *)
    let targets =
      List.fold_left
        (fun acc p ->
          let ty = snd (destruct_function_type (type_of p.projection)) in
          acc @ [ variant (taken @ List.map (fun p -> p.primed) projected @ acc) (make_variable ("z", ty)) ])
        [] projected
    in
    let pairs = List.combine projected targets in
    let points = List.map (fun (p, z) -> make_equation (make_application (p.projection, p.primed), z)) pairs in
    let located = make_conjunctions points in
    let primes = List.map (fun p -> p.primed) projected in
    let value = variant (taken @ primes @ targets) (make_variable ("y", type_of result)) in
    (* [Φ z y]: every choice of representatives of [z] computes [y]. *)
    let phi y = make_iterated_forall (primes, make_implication (located, make_equation (y, result'))) in
    let respected premises =
      let instance = specialise_list binders respect in
      let related = List.fold_left modus_ponens instance premises in
      match result_laws with
      | Some laws -> equality_modus_ponens (sym (related_law laws (operand result) (operand result'))) related
      | None -> related
    in
    (* With representatives [x] of [z] fixed, [Φ z] holds of [r x] alone. *)
    let fixed = List.map (fun (p, z) -> assumption (make_equation (make_application (p.projection, p.variable), z))) pairs in
    let computes =
      let chosen = conj_parts (List.length projected) (assumption located) in
      let premises =
        List.map2
          (fun (p, _) (at, other) -> equality_modus_ponens (related_law p.laws p.variable p.primed) (transitivity at (sym other)))
          pairs (List.combine fixed chosen)
      in
      generalise_list primes (discharge located (respected premises))
    in
    let existence = exists (make_exists (value, phi value)) result computes in
    let uniqueness =
      let first = variant (value :: taken @ primes @ targets) (make_variable ("y", type_of result)) in
      let second = variant (first :: value :: taken @ primes @ targets) (make_variable ("y", type_of result)) in
      let both = make_conjunction (phi first, phi second) in
      let one, other = conjunct_pair (assumption both) in
      let at th = modus_ponens (specialise_list (List.map (fun p -> p.variable) projected) th) (list_conj fixed) in
      generalise_list [ first; second ] (discharge both (transitivity (at one) (sym (at other))))
    in
    let unique = uexists_intro existence uniqueness in
    let unique =
      List.fold_right
        (fun (p, z) th ->
          choose p.variable (specialise z p.laws.represented) th)
        pairs unique
    in
    let parameters = List.map (function Plain v -> v | Projected p -> List.assq p pairs) arguments in
    let skolem = Schemas.unique_skolem parameters (generalise_list parameters unique) in
    (* The Skolem function's characterisation is the goal's, pointwise. *)
    let g = variant (taken @ primes @ targets) specified in
    let characterised = make_iterated_forall (parameters, substitute [ (make_applications (g, parameters), to_variable value) ] (phi value)) in
    let stated = make_iterated_forall (variables, substitute [ (g, to_variable specified) ] equation) in
    let forward =
      let assumed = assumption characterised in
      let at_points = specialise_list (List.map (function Plain v -> v | Projected p -> make_application (p.projection, p.variable)) arguments) assumed in
      let reflexive = list_conj (List.map (fun p -> reflexive (make_application (p.projection, p.variable))) projected) in
      let equation = modus_ponens (specialise_list (List.map (fun p -> p.variable) projected) at_points) reflexive in
      discharge characterised (generalise_list variables equation)
    in
    let backward =
      let assumed = assumption stated in
      let chosen = conj_parts (List.length projected) (assumption located) in
      let renamed = specialise_list (List.map (fun v -> substitute priming v) variables) assumed in
      let equal_arguments =
        List.fold_left
          (fun (acc, chosen) argument ->
            match argument, chosen with
            | Plain v, _ -> (application_congruence acc (reflexive v), chosen)
            | Projected _, at :: rest -> (application_congruence acc at, rest)
            | Projected _, [] -> refuse "internal: a projected argument has no representative")
          (reflexive g, chosen) arguments
        |> fst
      in
      let pointwise = transitivity (sym equal_arguments) renamed in
      discharge stated (generalise_list parameters (generalise_list primes (discharge located pointwise)))
    in
    let predicates = abstraction_congruence g (implication_antisymmetry_rule forward backward) in
    let transferred = equality_modus_ponens (apply_to_term (operator goal') predicates) skolem in
    equality_modus_ponens (sym normal) transferred
  in
  (obligation, justify)

(** {1 Declaration} *)

let define environment (spec : Quotient_spec.t) proof =
  Environment.transaction environment (fun () ->
      let obligation = Quotient_spec.obligation spec in
      let signature () = Environment.signature environment in
      let rep_name = Generated_name.sibling "rep" spec.name in
      (match Kernel.type_arity_opt (signature ()) (Ident.to_string spec.name) with
       | Some _ -> refuse ("the type " ^ Ident.to_string spec.name ^ " is already declared")
       | None -> ());
      if Ident.to_string rep_name = Ident.to_string spec.projection then
        refuse ("the projection cannot be named " ^ Ident.to_string rep_name ^ ", the representation's name");
      List.iter
        (fun (name, role) ->
          if declares_constant (signature ()) (Ident.to_string name) then
            refuse ("the constant " ^ Ident.to_string name ^ " (" ^ role ^ ") is already declared"))
        [ (rep_name, "the representation generated for the quotient"); (spec.projection, "the projection") ];
      (* The proof is checked against the obligation exactly as a
         specification's is, then read with the relation applied as
         written. *)
      let proof =
        let goal = Tactics.mk_goal ~bound:(Kernel.grade proof) obligation in
        Proof_state.certify (signature ()) goal ~operation:"quotient" proof
      in
      let relation = spec.relation in
      let raw = Quotient_spec.statement relation in
      let equivalence = equality_modus_ponens (sym (beta_normalise_conversion raw)) proof in
      let reflexive, symmetric, transitive =
        match conj_parts 3 equivalence with
        | [ r; s; t ] -> (r, s, t)
        | _ -> refuse "internal: the equivalence has three parts"
      in
      let host = Quotient_spec.host spec in
      let class_ty = make_function_type (host, prop_type) in
      let a = make_variable ("a", host) and b = make_variable ("b", host) in
      let applied x = make_application (relation, x) in
      let related x y = make_applications (relation, [ x; y ]) in

      (* The type of classes.  No inhabitant is claimed: an empty host gives
         an empty quotient. *)
      let carrier =
        let c = make_variable ("c", class_ty) in
        Environment.declare environment (fun signature ->
            Subtype.define signature
              {
                Subtype_spec.name = spec.name;
                representation = rep_name;
                parameters = spec.parameters;
                predicate = make_abstraction (c, make_exists (a, make_equation (c, applied a)));
              })
      in
      let rep = carrier.Subtype.rep and ty = carrier.Subtype.ty in

      (* The projection, by unique specification.  Its obligation uses the
         range and injectivity laws only, never the equivalence proof, so
         the projection's support is that of the relation. *)
      let specification =
        let membership = left_side (conclusion (Subtype.range_at carrier (applied a))) in
        let member = exists membership a (Conversion.reflexive (applied a)) in
        let one = Subtype.unique_element carrier (applied a) member in
        let obligation = Schemas.unique_skolem [ a ] (generalise a one) in
        let bound, body = destruct_unique_exists (conclusion obligation) in
        Specification.define environment
          { Specification_spec.name = spec.projection; context = []; predicate = make_abstraction (bound, body) }
          obligation
      in
      let projection = make_constant (signature ()) (Ident.to_string spec.projection, []) in
      if not (type_equal (type_of projection) (make_function_type (host, ty))) then
        refuse "internal: the projection's type is not the quotient's";
      (* [⊢ rep (q x) = R x], with [R x] as written. *)
      let classify x =
        let law = Logic.specialise x specification in
        transitivity law (sym (beta_normalise_conversion (applied x)))
      in
      let project x = make_application (projection, x) in

      (* Equality of projections is the relation: effectiveness. *)
      let eq_iff =
        let forward =
          let equal = make_equation (project a, project b) in
          let classes = transitivity (sym (classify a)) (transitivity (apply_to_term rep (assumption equal)) (classify b)) in
          let at_b = apply_to_theorem classes b in
          discharge equal (equality_modus_ponens (sym at_b) (Logic.specialise b reflexive))
        in
        let backward =
          let premise = related a b in
          let holds = assumption premise in
          let c = make_variable ("c", host) in
          let into =
            let h = related a c in
            let back = modus_ponens (specialise_list [ a; b ] symmetric) holds in
            discharge h (modus_ponens (modus_ponens (specialise_list [ b; a; c ] transitive) back) (assumption h))
          in
          let out_of =
            let h = related b c in
            discharge h (modus_ponens (modus_ponens (specialise_list [ a; b; c ] transitive) holds) (assumption h))
          in
          let pointwise = abstraction_congruence c (implication_antisymmetry_rule into out_of) in
          let classes =
            transitivity (sym (Schemas.eta (applied a))) (transitivity pointwise (Schemas.eta (applied b)))
          in
          let representations = transitivity (classify a) (transitivity classes (sym (classify b))) in
          discharge premise (modus_ponens (specialise_list [ project a; project b ] carrier.Subtype.injective) representations)
        in
        conversion_rule beta_normalise_conversion (generalise_list [ a; b ] (implication_antisymmetry_rule forward backward))
      in

      (* Every element is the class of something: [rep z] is a class, and
         the projection of any representative has the same class. *)
      let z = make_variable ("z", ty) in
      let representative target =
        let witness = variant [ z ] a in
        let hypothesis = make_equation (make_application (rep, z), applied witness) in
        let equal =
          modus_ponens
            (specialise_list [ z; project witness ] carrier.Subtype.injective)
            (transitivity (assumption hypothesis) (sym (classify witness)))
        in
        let body = target witness equal in
        generalise z (choose witness (Subtype.member_rep carrier z) body)
      in
      let represented =
        representative (fun witness equal ->
            exists (make_exists (a, make_equation (project a, z))) witness (sym equal))
      in
      let cases =
        representative (fun witness equal -> exists (make_exists (a, make_equation (z, project a))) witness equal)
      in
      let induct =
        let p = make_variable ("P", make_function_type (ty, prop_type)) in
        let premise = make_forall (a, make_application (p, project a)) in
        let witness = variant [ z; p ] a in
        let hypothesis = make_equation (project witness, z) in
        let holds = equality_modus_ponens (apply_to_term p (assumption hypothesis)) (Logic.specialise witness (assumption premise)) in
        let each = choose witness (Logic.specialise z represented) holds in
        generalise p (discharge premise (generalise z each))
      in
      let laws = { eq_iff; represented } in
      let lift =
        let fresh =
          let rec pick i =
            let name = Notation.type_variable i in
            if List.mem name spec.parameters then pick (i + 1) else make_type_variable name
          in
          pick 0
        in
        let f = make_variable ("f", make_function_type (host, fresh)) in
        let g = make_variable ("g", make_function_type (ty, fresh)) in
        let goal = make_unique_exists (g, make_forall (a, make_equation (make_application (g, project a), make_application (f, a)))) in
        let lookup constant =
          if is_constant constant && fst (destruct_constant constant) = Ident.to_string spec.projection then Some laws else None
        in
        let obligation, justify = respectful ~avoid:[ f ] lookup goal in
        generalise f (discharge obligation (justify (assumption obligation)))
      in
      {
        name = spec.name;
        ty;
        rep;
        projection;
        relation;
        eq_iff;
        represented;
        cases;
        induct;
        lift;
      })
