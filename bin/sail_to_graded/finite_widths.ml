open Libsail
open Ast
open Ast_util

let same_id a b = Ast_compare.Id.compare a b = 0

let instances_of (model : Saved_model.model) name =
  let id = mk_id name in
  let reject reason = failwith ("finite width specialization of " ^ name ^ ": " ^ reason) in
  let source =
    List.find_map (function
      | DEF_aux (DEF_fundef body, annotation), path when same_id (id_of_fundef body) id ->
          Some (body, annotation, path)
      | _ -> None) model.definitions in
  let fundef, annotation, path = match source with
    | Some source -> source
    | None -> reject "missing function body" in
  let loc = id_loc (id_of_fundef fundef) in
  let quantifier, typ = Type_check.Env.get_val_spec id model.environment in
  let parameters, constraints = quant_split quantifier in
  let expand = Type_check.Env.expand_constraint_synonyms model.environment in
  let domain = List.map (mk_qi_kopt ~loc) parameters
    @ List.map (fun constraint_ -> mk_qi_nc ~loc (expand constraint_)) constraints in
  let finite = List.filter_map (fun parameter ->
    if unaux_kind (kopt_kind parameter) <> K_int then None else
    let kid = kopt_kid parameter in
    Option.map (fun values -> kid, List.sort_uniq Big_int.compare values)
      (Functions.finite_values domain kid)) parameters in
  let variable, values = match finite with
    | [variable, values] when values <> [] && List.length values <= 32 -> variable, values
    | _ -> reject ("expected one numeric parameter with an explicit domain of at most 32 values in "
                   ^ string_of_typschm (mk_typschm quantifier typ)) in
  let quantifiers = List.filter_map (fun parameter ->
    if Ast_compare.Kid.compare variable (kopt_kid parameter) = 0 then None
    else Some (mk_qi_kopt parameter)) parameters in
  (* A refinement can describe a result even of an expression that does
     not terminate. Only erase tests built from total primitive operations
     and local values. *)
  let rec total ~assertion (E_aux (aux, _) as exp) =
    let env = Type_check.env_of exp in
    match aux with
    | E_lit _ | E_constraint _ | E_sizeof _ -> true
    | E_id id -> (match Type_check.Env.lookup_id id env with Local _ -> true | _ -> false)
    | E_typ (_, exp) -> total ~assertion exp
    | E_app (id, arguments) ->
        let binding = match string_of_id id with
          | "eq_int" -> Some ("lem", "eq")
          | "bitvector_length" -> Some ("lem", "length")
          | name when assertion ->
              (match name with
               | "add_atom" -> Some ("lem", "integerAdd")
               | "sub_atom" -> Some ("lem", "integerMinus")
               | "mult_atom" -> Some ("lem", "integerMult")
               | "__id" -> Some ("systemverilog", "id")
               | "lteq_int" -> Some ("lem", "lteq")
               | "gteq_int" -> Some ("lem", "gteq")
               | "lt_int" -> Some ("lem", "lt")
               | "gt_int" -> Some ("lem", "gt")
               | "not_bool" -> Some ("lem", "not")
               | "and_bool" -> Some ("lem", "and_bool")
               | "or_bool" -> Some ("lem", "or_bool")
               | _ -> None)
          | _ -> None in
        Option.fold ~none:false ~some:(fun (target, binding) ->
          Type_check.Env.is_pure_extern id env && Type_check.Env.is_extern id env target
          && Type_check.Env.get_extern id env target = binding
          && List.for_all (total ~assertion) arguments) binding
    | _ -> false in
  let fold value =
    let equality = nc_eq (nvar variable) (nconstant value) in
    let prove ~assertion proposition test =
      let env = Type_check.env_of test in
      total ~assertion test
      && Ast_compare.KBindings.mem variable (Type_check.Env.get_typ_vars env)
      && Option.fold ~none:false ~some:(fun condition ->
           let env = Type_check.Env.add_constraint equality env in
           Numeric_proof.prove __POS__ env (proposition condition))
           (Type_check.destruct_atom_bool env (Type_check.typ_of test)) in
    let choose (E_aux (aux, _) as exp) = match aux with
      | E_if (test, yes, _) when prove ~assertion:false Fun.id test -> yes
      | E_if (test, _, no) when prove ~assertion:false nc_not test -> no
      (* Keep ordinary control flow for positive-width instances. The extra
         arithmetic proof is needed to eliminate an unreachable zero word. *)
      | E_assert ((E_aux (_, annotation) as test), message)
        when Big_int.equal value Big_int.zero && prove ~assertion:true nc_not test ->
          (* Keep the failing assertion and its message. Lowering can then
             discard the unreachable continuation even if it uses width zero. *)
          let failure = E_aux (E_lit (L_aux (L_false, exp_loc test)), annotation) in
          let (E_aux (_, annotation)) = exp in
          E_aux (E_assert (failure, message), annotation)
      | _ -> exp in
    Rewriter.fold_exp { Rewriter.id_exp_alg with e_aux = (fun (aux, annot) -> choose (E_aux (aux, annot))) } in
  let recursion, parameter, body = match fundef with
    | FD_aux (FD_function ((Rec_aux ((Rec_nonrec | Rec_measure _), _) as recursion), _, [
        FCL_aux (FCL_funcl (_, Pat_aux (Pat_exp (parameter, body), _)), _)]), _) ->
        recursion, parameter, body
    | _ -> reject "expected one non-recursive or explicitly measured clause" in
  (* Sail's substitution expects the specialised binder not to be
     shadowed by a numeric pattern. *)
  let rec shadows (TP_aux (pattern, _)) =
    match pattern with
    | TP_var kid -> Ast_compare.Kid.compare (Type_check.orig_kid kid) variable = 0
    | TP_app (_, parts) -> List.exists shadows parts
    | TP_wild -> false in
  let alg = Rewriter.pure_exp_alg false ( || ) in
  let pat_alg = { alg.pat_alg with p_var = (fun (found, pattern) -> found || shadows pattern) } in
  let exp_shadows = Rewriter.fold_exp { alg with pat_alg } in
  let pattern_shadows = Rewriter.fold_pat pat_alg in
  let measure_shadows = match recursion with
    | Rec_aux (Rec_measure (p, e), _) -> pattern_shadows p || exp_shadows e
    | _ -> false in
  if pattern_shadows parameter || exp_shadows body || measure_shadows then
    reject "the numeric parameter is rebound in a pattern";
  let add (env, effects, definitions, instances) value =
    let substs = Ast_compare.KBindings.singleton variable (nconstant value) in
    let closed, remaining = List.map (fun constraint_ -> constraint_simp (subst_kids_nc substs constraint_)) constraints
      |> List.partition (fun constraint_ -> Ast_compare.KidSet.is_empty (tyvars_of_constraint constraint_)) in
    if List.exists (fun constraint_ -> Numeric_proof.prove __POS__ env (nc_not constraint_)) closed
    then env, effects, definitions, instances
    else begin
      if not (List.for_all (Numeric_proof.prove __POS__ env) closed) then
        reject ("cannot prove the constraints at " ^ Big_int.to_string value);
      let digits = Big_int.to_string (Big_int.abs value) in
      let suffix = if Big_int.less value Big_int.zero then "_minus_" ^ digits else "_" ^ digits in
      let instance = mk_id (name ^ suffix) in
      if Type_check.Env.has_val_spec instance env then reject ("instance name already exists: " ^ string_of_id instance);
      let spec = mk_typschm (quantifiers @ List.map (mk_qi_nc ~loc) remaining) (subst_kids_typ substs typ) in
      let val_spec = VS_aux (VS_val_spec (spec, instance, None), (loc, empty_uannot)) in
      let specs, env = Type_check.check_val_spec env annotation val_spec in
      let pat_at pat = Type_check.strip_pat (Spec_analysis.nexp_subst_pat substs pat) in
      let exp_at exp = Type_check.strip_exp (Spec_analysis.nexp_subst_exp substs (fold value exp)) in
      (* A binder ascribed an existential synonym can reopen its width even
         when the specialized signature fixes it. The signature already
         supplies the binder's type, so infer it again from that signature. *)
      let parameter = match pat_at parameter with
        | P_aux (P_typ (annotation, (P_aux (P_id _, _) as binder)), _) as pattern ->
            (match Type_check.Env.expand_synonyms env annotation with
             | Typ_aux (Typ_exist _, _) -> binder
             | _ -> pattern)
        | pattern -> pattern in
      let body = exp_at body in
      let pat = Pat_aux (Pat_exp (parameter, body), (loc, empty_uannot)) in
      let funcl = FCL_aux (FCL_funcl (instance, pat), (Type_check.strip_def_annot annotation, empty_uannot)) in
      let recursion = match recursion with
        | Rec_aux (Rec_measure (pattern, measure), loc) ->
            Rec_aux (Rec_measure (pat_at pattern, exp_at measure), loc)
        | Rec_aux (Rec_nonrec, loc) -> Rec_aux (Rec_nonrec, loc)
        | Rec_aux (Rec_rec, _) -> assert false in
      let fundef = FD_aux (FD_function (recursion,
          Typ_annot_opt_aux (Typ_annot_opt_none, loc), [funcl]), (loc, empty_uannot)) in
      let functions, env = Type_check.check_fundef env annotation fundef in
      env, Effects.copy_function_effect id effects instance,
      definitions @ List.map (fun def -> def, path) (specs @ functions), (value, instance) :: instances
    end in
  let env, effects, added, instances = List.fold_left add (model.environment, model.effects, [], []) values in
  if instances = [] then reject "no values satisfy the constraints";
  { model with environment = env; effects }, added, (variable, List.rev instances)

let specialize (model : Saved_model.model) names =
  if names = [] then model, [] else
  let names =
    List.concat_map (fun name ->
      let helper = "#rec#" ^ name in
      if Type_check.Env.has_val_spec (mk_id helper) model.environment then [name; helper] else [name]) names
    |> List.sort_uniq String.compare in
  let model, added, instances =
    List.fold_left (fun (model, added, instances) name ->
      let model, definitions, family = instances_of model name in
      model, definitions @ added, Ast_compare.Bindings.add (mk_id name) family instances)
      (model, [], Ast_compare.Bindings.empty) names in
  let width_at variable exp =
    Ast_compare.KBindings.to_seq (Type_check.instantiation_of exp)
    |> Seq.find_map (fun (kid, A_aux (argument, _)) ->
      match argument with
      | A_nexp width when Ast_compare.Kid.compare (Type_check.orig_kid kid) variable = 0 -> Some width
      | _ -> None) in
  let known_width exp width =
    match get_nexp_constant (nexp_simp width) with
    | Some _ as value -> value
    | None -> Type_check.solve_unique (Type_check.env_of exp) width in
  let dispatch exp callee variable width variants arguments =
    let scope = Type_check.env_of exp in
    let loc = exp_loc exp in
    (* A test may read an immutable width before the other arguments. The
       call evaluates those arguments once, in the selected branch. *)
    let has_width typ =
      Option.fold ~none:false ~some:(fun n -> nexp_identical (nexp_simp n) (nexp_simp width))
        (Type_check.destruct_atom_nexp scope typ) in
    let witness (E_aux (aux, _) as argument) =
      match aux with
      | E_id id ->
          (match Type_check.Env.lookup_id id scope with
           | Local (Immutable, _) -> has_width (Type_check.typ_of argument)
           | _ -> false)
      | _ -> false in
    let witness = match List.find_opt witness arguments with
      | Some argument -> Some (Type_check.strip_exp argument)
      | None ->
          (* A word argument can get its width from an immutable local
             even when the callee takes no numeric argument. *)
          Ast_compare.Bindings.to_seq (Type_check.Env.get_locals scope)
          |> Seq.find_map (fun (id, (mutability, typ)) ->
               if mutability = Immutable && has_width typ then Some (mk_exp ~loc (E_id id)) else None) in
    let equality = mk_id "eq_int" in
    let proves = Numeric_proof.prove __POS__ scope in
    match witness with
    | Some witness when Type_check.Env.is_pure_extern equality scope
      && Type_check.Env.is_extern equality scope "lem"
      && Type_check.Env.get_extern equality scope "lem" = "eq"
      && proves (nc_set width (List.map fst variants)) ->
        let variants = List.filter (fun (n, _) -> not (proves (nc_neq width (nconstant n)))) variants in
        let args = List.map Type_check.strip_exp arguments in
        let call = mk_exp ~loc (E_app (callee, args)) in
        let rec tests = function
          | [] -> raise Exit
          | [_] -> call
          | (n, _) :: rest ->
              let test = mk_exp ~loc (E_app (equality, [witness; mk_lit_exp ~loc (L_num n)])) in
              mk_exp ~loc (E_if (test, call, tests rest)) in
        (* Check the original call in each refined branch. Replace it only
           when Sail establishes the exact width of that branch. *)
        let rec select variants (E_aux (body, annot) as branch) =
          match variants, body with
          | variant :: (_ :: _ as rest), E_if (test, yes, no) ->
              E_aux (E_if (test, select [variant] yes, select rest no), annot)
          | [(n, id)], E_app (original, args) when same_id original callee ->
              (match Option.bind (width_at variable branch) (known_width branch) with
               | Some width when Big_int.equal n width -> E_aux (E_app (id, args), annot)
               | _ -> raise Exit)
          | _ -> raise Exit in
        let checked = Type_check.check_exp scope (tests variants) (Type_check.typ_of exp) in
        Some (select variants checked)
    | _ -> None in
  let dispatch_used = ref false in
  (* If the finite index only refines a numeric argument, the generic
     function has a uniform representation. Its original entry point can
     dispatch to the rechecked bodies, even when the generic body itself
     contains word types that Graded cannot represent. *)
  let wrapper callee parameter body =
    let scope = Type_check.env_of body in
    let loc = exp_loc body in
    let rec binder (P_aux (pattern, _)) =
      match pattern with
      | P_id id -> mk_exp ~loc (E_id id)
      | P_typ (_, inner) -> binder inner
      | _ -> raise Exit in
    let rec arguments (P_aux (pattern, _) as parameter) =
      match pattern with
      | P_tuple parts -> List.map binder parts
      | P_typ (_, inner) -> arguments inner
      | _ -> [binder parameter] in
    try
      let variable, variants = Ast_compare.Bindings.find callee instances in
      let _, signature = Type_check.Env.get_val_spec callee scope in
      let mentions typ =
        let typ = Type_check.Env.expand_synonyms scope typ in
        Ast_compare.KidSet.mem variable (tyvars_of_typ typ) in
      match signature with
      | Typ_aux (Typ_fn (parameters, result), _)
        when not (mentions result)
             && List.for_all (fun typ ->
                  not (mentions typ) ||
                  match Type_check.destruct_atom_nexp scope typ with
                  | Some index -> nexp_identical index (nvar variable)
                  | None -> false) parameters ->
          let call = Type_check.check_exp scope (mk_exp ~loc (E_app (callee, arguments parameter))) result in
          let (E_aux (aux, _)) = call in
          (match aux, width_at variable call with
           | E_app (id, arguments), Some width when same_id id callee ->
               dispatch call callee variable width variants arguments
           | _ -> None)
      | _ -> None
    with Exit | Invalid_argument _ | Type_error.Type_error _ -> None in
  let rewrite_exp rewriters exp =
    match exp with
    | E_aux (E_app (callee, arguments), annot)
      when Ast_compare.Bindings.mem callee instances ->
        let variable, variants = Ast_compare.Bindings.find callee instances in
        let rewritten =
          try
            Option.bind (width_at variable exp) (fun width ->
              match known_width exp width with
              | Some value ->
                  Option.map (fun (_, id) -> E_aux (E_app (id, arguments), annot))
                    (List.find_opt (fun (n, _) -> Big_int.equal n value) variants)
              | None ->
                  Option.map (fun tree -> dispatch_used := true; tree)
                    (dispatch exp callee variable width variants arguments))
          with Exit | Invalid_argument _ | Type_error.Type_error _ -> None in
        Rewriter.rewrite_exp rewriters (Option.value ~default:exp rewritten)
    | _ -> Rewriter.rewrite_exp rewriters exp in
  let rewriters = { Rewriter.rewriters_base with rewrite_exp } in
  let rewrite ~fresh (def, path) =
    dispatch_used := false;
    let def = match def with
      | DEF_aux (DEF_fundef (FD_aux (FD_function (
          (Rec_aux (Rec_nonrec, _) as recursion), typ,
          [FCL_aux (FCL_funcl (callee, Pat_aux (Pat_exp (parameter, body), pat_annot)), clause_annot)]),
          function_annot)), def_annot)
        when Ast_compare.Bindings.mem callee instances ->
          (match wrapper callee parameter body with
           | None -> def
           | Some body ->
               dispatch_used := true;
               let clause = FCL_aux (FCL_funcl (callee, Pat_aux (Pat_exp (parameter, body), pat_annot)), clause_annot) in
               DEF_aux (DEF_fundef (FD_aux (FD_function (recursion, typ, [clause]), function_annot)), def_annot))
      | _ -> def in
    let def = Rewriter.rewrite_def rewriters def in
    let defs = [def] in
    let defs =
      if fresh || !dispatch_used then
        (Effects.rewrite_attach_effects model.effects { Ast_defs.defs; comments = [] }).defs
      else defs in
    List.map (fun def -> def, path) defs in
  let definitions = List.concat_map (rewrite ~fresh:false) model.definitions
    @ List.concat_map (rewrite ~fresh:true) added in
  let roots = Ast_compare.Bindings.bindings instances |> List.map (fun (id, (_, variants)) ->
    string_of_id id, List.map (fun (_, id) -> string_of_id id) variants) in
  { model with definitions }, roots
