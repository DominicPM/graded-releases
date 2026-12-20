open Libsail
open Ast
open Ast_util

let same a b = Ast_compare.Id.compare a b = 0

let ast definitions =
  { Ast_defs.defs = List.map fst definitions; comments = [] }

let rec expression_id (E_aux (aux, _)) =
  match aux with E_typ (_, e) -> expression_id e | E_id id -> Some id | _ -> None

let rec pattern_id (P_aux (aux, _)) =
  match aux with P_typ (_, pat) -> pattern_id pat | P_id id -> Some id | _ -> None

let is_limit = Option.fold ~none:false ~some:(fun id -> string_of_id id = "#reclimit")

(* Locate the match and retain the wrappers needed for the rewritten body.
   An extracted arm also needs Sail's recursion-limit check, since a static
   call used to enter through that check. The original measured dispatcher
   keeps its branches so that the check runs once per source call. *)
let rec body_match ~measured (E_aux (aux, annot)) =
  let through inner rebuild =
    Option.map (fun (scrutinee, arms, replace, protect) ->
      scrutinee, arms, (fun arms -> rebuild (replace arms)), protect)
      (body_match ~measured inner) in
  match aux with
  | E_typ (typ, inner) -> through inner (fun body -> E_aux (E_typ (typ, body), annot))
  | E_internal_return inner -> through inner (fun body -> E_aux (E_internal_return body, annot))
  | E_internal_plet ((P_aux (P_typ (_, P_aux (P_wild, _)), _) as pattern),
      (E_aux (E_assert (condition, E_aux (E_lit (L_aux (L_string "recursion limit reached", _)), _)), _) as guard), inner)
    when measured ->
      let checked = match condition with
        | E_aux (E_app (test, [limit; E_aux (E_lit (L_aux (L_num n, _)), _)]), _) ->
            string_of_id test = "gteq_int" && Big_int.equal n Big_int.zero
            && is_limit (expression_id limit)
        | _ -> false in
      if not checked then None else
      let rebuild body = E_aux (E_internal_plet (pattern, guard, body), annot) in
      Option.map (fun (scrutinee, arms, replace, protect) ->
        scrutinee, arms, (fun arms -> rebuild (replace arms)), (fun branch -> rebuild (protect branch)))
        (body_match ~measured:false inner)
  | E_match (scrutinee, arms) ->
      Some (scrutinee, arms, (fun arms -> E_aux (E_match (scrutinee, arms), annot)), Fun.id)
  | _ -> None

let references id exp =
  let alg = Rewriter.pure_exp_alg false ( || ) in
  Rewriter.fold_exp { alg with Rewriter.e_id = same id; e_ref = same id } exp

let cyclic_components graph =
  List.filter (function
    | [] -> false
    | [id] -> List.exists (same id) (Callgraph.FCG.children graph id)
    | _ -> true) (Callgraph.FCG.scc graph)

let specialize (model : Saved_model.model) name =
  let reject reason = failwith ("enum specialization of " ^ name ^ ": " ^ reason) in
  let id = mk_id name in
  if not (Type_check.Env.has_val_spec id model.environment) then reject "unknown function";
  let graph = Callgraph.function_call_graph (ast model.definitions) in
  let components = cyclic_components graph in
  let component id = Option.map (fun component -> id, component) (List.find_opt (List.exists (same id)) components) in
  let selected = match component id with
    | Some _ as selected -> selected
    | None -> component (mk_id ("#rec#" ^ name)) in
  match selected with
  | None -> model
  | Some (id, component) ->
  let component = Ast_compare.IdSet.of_list component in
  let definitions = model.definitions in
  let definition =
    match List.find_opt (function
      | DEF_aux (DEF_fundef fd, _), _ -> same (id_of_fundef fd) id
      | _ -> false) definitions with
    | Some definition -> definition
    | None -> reject "missing function body" in
  let source, path = definition in
  let DEF_aux (_, def_annot) = source in
  let quantifier, typ = Type_check.Env.get_val_spec id model.environment in
  let enum_members, trailing, result =
    match unaux_typ typ with
    | Typ_fn (typ :: trailing, result)
      when Ast_compare.KidSet.is_empty (tyvars_of_typ typ)
           && Ast_compare.KidSet.is_empty (tyvars_of_typ result) ->
        (match unaux_typ (Type_check.Env.expand_synonyms model.environment typ) with
         | Typ_id owner when Type_check.Env.is_enum owner model.environment ->
             Type_check.Env.get_enum owner model.environment, trailing, result
         | _ -> reject "the argument is not an enumeration")
    | _ -> reject ("expected an enumeration argument and a fixed result, found " ^ string_of_typschm (mk_typschm quantifier typ)) in
  let enum_members = Ast_compare.IdSet.of_list enum_members in
  let constructor_arg exp =
    Option.bind (expression_id exp) (fun ctor ->
      if not (Ast_compare.IdSet.mem ctor enum_members) then None else
      match Type_check.Env.lookup_id ctor (Type_check.env_of exp) with
      | Enum _ -> Some ctor
      | _ -> None) in
  let parameter, recursion, body =
    match source with
    | DEF_aux (DEF_fundef (FD_aux (FD_function (recursion, _,
        [FCL_aux (FCL_funcl (_, Pat_aux (Pat_exp (pattern, body), _)), _)]), _)), _) ->
        pattern, recursion, body
    | _ -> reject "the function needs a single exhaustive match" in
  let argument, tail = match parameter, trailing, recursion with
    | P_aux (P_tuple [first; limit], _), [typ],
      Rec_aux (Rec_measure (_, measure), _)
      when is_limit (pattern_id limit) && is_limit (expression_id measure) ->
        first, Some (limit, typ)
    | first, [], _ when quant_split quantifier = ([], []) -> first, None
    | _ -> reject "expected an enum argument with at most Sail's recursion limit" in
  let argument = match pattern_id argument with
    | Some argument -> argument
    | None -> reject "the function needs a named parameter" in
  let scrutinee, arms, replace, protect = match body_match ~measured:(Option.is_some tail) body with
    | Some matched -> matched
    | None -> reject "the function needs a single exhaustive match" in
  if not (Option.fold ~none:false ~some:(same argument) (expression_id scrutinee)) then
    reject "the match does not scrutinize its parameter";
  let cases = List.map (function
      | Pat_aux (Pat_exp (pattern, body), _) ->
          (match pattern_id pattern with
           | Some ctor when Ast_compare.IdSet.mem ctor enum_members -> ctor, body
           | _ -> reject "the match needs a constructor in every arm")
    | _ -> reject "the match has a guarded arm") arms in
  let constructors = Ast_compare.IdSet.of_list (List.map fst cases) in
  if not (Ast_compare.IdSet.equal enum_members constructors)
     || Ast_compare.IdSet.cardinal constructors <> List.length cases then
    reject "the match must list every constructor exactly once";
  let targets = ref Ast_compare.IdSet.empty in
  let collect (E_aux (aux, _) as exp) = match aux with
    | E_app (callee, arg :: _) when same id callee ->
        (match constructor_arg arg with
         | Some ctor ->
             targets := Ast_compare.IdSet.add ctor !targets
         | _ -> ());
        exp
    | _ -> exp in
  List.iter (function
    | DEF_aux (DEF_fundef fd, _), _ when Ast_compare.IdSet.mem (id_of_fundef fd) component ->
        let alg = Rewriter.id_exp_alg in
        ignore (Rewriter.fold_function { alg with Rewriter.e_aux = (fun (aux, annot) -> collect (E_aux (aux, annot))) } fd)
    | _ -> ()) definitions;
  let cases = List.filter (fun (ctor, _) -> Ast_compare.IdSet.mem ctor !targets) cases in
  if cases = [] then reject "the cycle contains no calls with a fixed constructor";
  let add (env, effects, definitions, helpers) (ctor, body) =
    if references argument body then reject ("the arm for " ^ string_of_id ctor ^ " uses the dispatcher parameter");
    let helper = mk_id (string_of_id id ^ "_case_" ^ string_of_id ctor) in
    if Type_check.Env.has_val_spec helper env then reject ("name is already used: " ^ string_of_id helper);
    let loc = def_loc source in
    let signature = mk_typschm ~loc quantifier
      (mk_typ ~loc (Typ_fn ((if trailing = [] then [unit_typ] else trailing), result))) in
    let val_spec = VS_aux (VS_val_spec (signature, helper, None), (loc, empty_uannot)) in
    let specs, env = Type_check.check_val_spec env def_annot val_spec in
    (* Recheck the moved arm without the dispatcher binder. Keep the
       original checked annotations to retain the effects of its subterms. *)
    let body = protect body in
    let annot = (loc, Type_check.mk_tannot env result) in
    let parameter, scope = match tail with
      | Some (pattern, typ) ->
          let scope = Type_check.Env.add_typquant loc quantifier env in
          Type_check.bind_pat_no_guard scope (Type_check.strip_pat pattern) typ
      | None -> P_aux (P_lit (mk_lit L_unit), (loc, Type_check.mk_tannot env unit_typ)), env in
    ignore (Type_check.check_exp scope (Type_check.strip_exp body) result);
    let clause = FCL_aux (FCL_funcl (helper, Pat_aux (Pat_exp (parameter, body), annot)),
      (Type_check.strip_def_annot def_annot, snd annot)) in
    let fundef = FD_aux (FD_function (Rec_aux (Rec_nonrec, loc),
      Typ_annot_opt_aux (Typ_annot_opt_none, loc), [clause]), annot) in
    let definitions = List.rev_append (List.map (fun def -> def, path) specs)
      ((DEF_aux (DEF_fundef fundef, def_annot), path) :: definitions) in
    env, Effects.copy_function_effect id effects helper, definitions, Ast_compare.Bindings.add ctor helper helpers in
  let env, effects, added, helpers =
    List.fold_left add (model.environment, model.effects, [], Ast_compare.Bindings.empty) cases in
  let call helper arguments (E_aux (_, ((loc, _) as annot))) =
    let unit = E_aux (E_lit (mk_lit L_unit), (loc, Type_check.mk_tannot (Type_check.env_of_annot annot) unit_typ)) in
    E_aux (E_app (helper, (if arguments = [] then [unit] else arguments)), annot) in
  let replace_body =
    List.map (fun (Pat_aux (aux, annot) as arm) ->
      match aux with
      | Pat_exp (pattern, branch) ->
          (match Option.bind (pattern_id pattern) (fun ctor -> Ast_compare.Bindings.find_opt ctor helpers) with
           | Some helper -> Pat_aux (Pat_exp (pattern, call helper [] branch), annot)
           | None -> arm)
      | _ -> arm) in
  let rewrite_exp rewriters (E_aux (aux, _) as exp) = match aux with
    | E_app (callee, arg :: arguments) when same id callee ->
        (match Option.bind (constructor_arg arg) (fun ctor -> Ast_compare.Bindings.find_opt ctor helpers) with
         | Some helper -> call helper (List.map (rewriters.Rewriter.rewrite_exp rewriters) arguments) exp
         | None -> Rewriter.rewrite_exp rewriters exp)
    | _ -> Rewriter.rewrite_exp rewriters exp in
  let rewriters = { Rewriter.rewriters_base with rewrite_exp } in
  let rewrite (definition, path) =
    let definition = match definition with
      | DEF_aux (DEF_fundef (FD_aux (FD_function (recursion, typ,
          [FCL_aux (FCL_funcl (fn, Pat_aux (Pat_exp (parameter, _), arm)), clause)]), fd)), def)
        when same id fn && Option.is_none tail ->
          let body = replace (replace_body arms) in
          let clause = FCL_aux (FCL_funcl (fn, Pat_aux (Pat_exp (parameter, body), arm)), clause) in
          DEF_aux (DEF_fundef (FD_aux (FD_function (recursion, typ, [clause]), fd)), def)
      | definition -> definition in
    Rewriter.rewrite_def rewriters definition, path in
  let definitions = List.map rewrite (definitions @ List.rev added) in
  let graph = Callgraph.function_call_graph (ast definitions) in
  let cyclic = Ast_compare.IdSet.of_list (List.concat (cyclic_components graph)) in
  if Ast_compare.IdSet.mem id cyclic
     || Ast_compare.Bindings.exists (fun _ helper -> Ast_compare.IdSet.mem helper cyclic) helpers then
    reject "the resulting calls still contain a cycle";
  { model with definitions; environment = env; effects }
