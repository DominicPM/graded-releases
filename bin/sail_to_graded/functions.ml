open Libsail
open Ast
open Ast_util
module G = Graded

(* Sail merges multiple clauses by matching one synthetic parameter. For
   a multi-argument signature that parameter represents the whole argument
   list. Keep the curried interface and build its tuple only in the body. *)
let separate_merged_parameters function_id (P_aux (aux, annot) as parameters) body =
  match aux with
  | P_id id when string_of_id id = "merge#var" ->
      let env = Type_check.env_of_annot annot in
      (match Type_check.Env.get_val_spec function_id env, Type_check.typ_of_annot annot with
       | (_, Typ_aux (Typ_fn (_ :: _ :: _ as formals, _), _)), Typ_aux (Typ_tuple types, _)
         when List.length formals = List.length types ->
           let bound = Context.bound_variables body in
           if List.mem (string_of_id id) bound then
             raise (Context.Unsupported "a shadowed merged parameter");
           let occupied = ref (List.map Naming.local bound) in
           let rec fresh index =
             let name = "argument_" ^ string_of_int index in
             if List.mem name !occupied || Naming.global name then fresh (index + 1)
             else (occupied := name :: !occupied; mk_id name) in
           let arguments = List.mapi (fun index typ ->
             let name = fresh (index + 1) in
             let env = Type_check.Env.add_local name (Immutable, typ) env in
             let annotation = (fst annot, Type_check.mk_tannot env typ) in
             P_aux (P_id name, annotation), E_aux (E_id name, annotation)) types in
           let patterns, values = List.split arguments in
           let rewrite_exp rewriters (E_aux (aux, _) as expression) =
             match aux with
             | E_id other when Ast_compare.Id.compare id other = 0 ->
                 E_aux (E_tuple values, annot)
             | _ -> Rewriter.rewrite_exp rewriters expression in
           let rewriters = { Rewriter.rewriters_base with rewrite_exp } in
           P_aux (P_tuple patterns, annot), rewrite_exp rewriters body
       | _ | (exception Type_error.Type_error _) -> parameters, body)
  | _ -> parameters, body

(* A product or a constructor of a one-constructor union can destructure
   a single argument. Give that argument a fresh name and match it in the
   body. The outer tuple of a curried parameter list is kept separate. *)
let destructure_parameters function_id (P_aux (_, annot) as parameters) body =
  let rec compound (P_aux (aux, _)) = match aux with
    | P_app _ | P_tuple (_ :: _) -> true
    | P_typ (_, inner) | P_var (inner, _) -> compound inner
    | _ -> false in
  let single = match Type_check.Env.get_val_spec function_id (Type_check.env_of_annot annot) with
    | _, Typ_aux (Typ_fn ([_], _), _) -> true
    | _ | (exception Type_error.Type_error _) -> false in
  let needs_binding pattern = compound pattern && Terms.irrefutable_pattern pattern in
  let rec needs_in_list (P_aux (aux, _) as pattern) = match aux with
    | P_tuple parts -> List.exists needs_binding parts
    | P_typ (_, (P_aux (P_tuple _, _) as inner)) -> needs_in_list inner
    | _ -> needs_binding pattern in
  if not (if single then needs_binding parameters else needs_in_list parameters) then parameters, body else
  let occupied = ref (List.map Naming.local
      (List.map string_of_id (Spec_analysis.bindings_from_pat parameters) @ Context.bound_variables body)) in
  let fresh () =
    let rec choose index =
      let name = if index = 1 then "argument" else "argument_" ^ string_of_int index in
      if List.mem name !occupied || Naming.global name then choose (index + 1)
      else (occupied := name :: !occupied; mk_id name) in
    choose 1 in
  let bindings = ref [] in
  let prepare (P_aux (_, annot) as pattern) =
    if needs_binding pattern then begin
      let id = fresh () in
      let env = Type_check.Env.add_local id (Immutable, Type_check.typ_of_annot annot) (Type_check.env_of_annot annot) in
      let location, annotation = annot in
      let annotation = Type_check.mk_tannot ~uannot:(Type_check.untyped_annot annotation) env (Type_check.typ_of_annot annot) in
      let annotated = (location, annotation) in
      bindings := (pattern, E_aux (E_id id, annotated)) :: !bindings;
      P_aux (P_id id, annotated)
    end else pattern in
  let rec outer (P_aux (aux, annot) as pattern) = match aux with
    | P_tuple parts -> P_aux (P_tuple (List.map prepare parts), annot)
    | P_typ (typ, (P_aux (P_tuple _, _) as inner)) -> P_aux (P_typ (typ, outer inner), annot)
    | _ -> prepare pattern in
  let parameters = if single then prepare parameters else outer parameters in
  let body = List.fold_left (fun (E_aux (_, annot) as body) (pattern, argument) ->
      E_aux (E_match (argument, [Pat_aux (Pat_exp (pattern, body), annot)]), annot)) body !bindings in
  parameters, body

(* The clause of a function, which the rewrites have merged into one, with
   its exhaustive matches on words completed. *)
let clause (FD_aux (FD_function (_, _, clauses), _)) =
  match clauses with
  | [FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (parameters, body), _)), _)] ->
      let parameters, body = separate_merged_parameters id parameters body in
      let parameters, body = destructure_parameters id parameters body in
      (id, parameters, Terms.complete_tests body)
  | _ -> raise (Context.Unsupported "a function with several clauses or a guard")

let rec parameter_patterns (P_aux (aux, _) as whole) =
  match aux with
  | P_tuple parts -> parts
  | P_lit (L_aux (L_unit, _)) -> []
  | P_typ (_, (P_aux ((P_tuple _ | P_lit (L_aux (L_unit, _))), _) as inner)) -> parameter_patterns inner
  | _ -> [whole]

let rec parameter_id (P_aux (aux, _) as whole) =
  match aux with
  | P_id id -> id
  | P_typ (_, inner) | P_var (inner, _) -> parameter_id inner
  | _ -> raise (Context.Unsupported ("the parameter pattern " ^ string_of_pat whole))

(* The type variables of a width, from left to right. *)
let rec width_kids (Nexp_aux (aux, _)) =
  match aux with
  | Nexp_var kid -> [kid]
  | Nexp_sum (a, b) | Nexp_minus (a, b) | Nexp_times (a, b) -> width_kids a @ width_kids b
  | Nexp_exp a | Nexp_neg a -> width_kids a
  | Nexp_app (_, arguments) -> List.concat_map width_kids arguments
  | Nexp_id _ | Nexp_constant _ | Nexp_if _ -> []

(* The widths of the bit vectors in a type, simplified by default. *)
let rec bit_widths_of_type ~raw (Typ_aux (aux, _)) =
  match aux with
  | Typ_app (id, [A_aux (A_nexp n, _)]) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
      [if raw then n else Types.simplified n]
  | Typ_app (id, arguments) ->
      (match Types.record_widths id arguments with
       | Some widths -> if raw then widths else List.map Types.simplified widths
       | None ->
           List.concat_map (fun (A_aux (arg, _)) -> match arg with
             | A_typ t -> bit_widths_of_type ~raw t
             | A_nexp n when Types.is_indexed_union id -> [if raw then n else Types.simplified n]
             | _ -> []) arguments)
  | Typ_tuple parts -> List.concat_map (bit_widths_of_type ~raw) parts
  | Typ_exist (_, _, body) -> bit_widths_of_type ~raw body
  | _ -> []

let bit_widths = bit_widths_of_type ~raw:false

(* The width variables of a type: the type variables of the widths of its
   bit vectors, which may be sums or products of them. *)
let widths typ = List.concat_map width_kids (bit_widths typ)

(* The widths of the bit vectors in the types of a body's subexpressions
   and patterns, each in the environment of its subexpression or pattern. *)
let rec body_widths ?(ascriptions = false) body =
  let alg = Rewriter.compute_exp_alg [] ( @ ) in
  let of_type annot typ =
    let env = Type_check.env_of_annot annot in
    List.map (fun n -> n, env) (bit_widths_of_type ~raw:ascriptions typ) in
  let of_annot annot = of_type annot (Type_check.typ_of_annot annot) in
  let widths, _ = Rewriter.fold_exp
    { alg with
      Rewriter.e_aux = (fun ((inner, aux), annot) ->
        let exp = E_aux (aux, annot) in
        (* The translation needs writable widths for the result and the
           retained operands. *)
        let inner = match Terms.lowered_word_operands exp with
          | Some operands -> List.concat_map (body_widths ~ascriptions) operands
          | None -> inner in
        let here = match aux with
          | E_typ (typ, _) when ascriptions -> of_type annot typ @ of_annot annot
          | _ -> of_annot annot in
        inner @ here, exp);
      pat_alg = { alg.Rewriter.pat_alg with Rewriter.p_aux = (fun ((inner, aux), annot) ->
        inner @ of_annot annot, P_aux (aux, annot)) } }
    body in
  widths

(* The type variable an integer parameter's type [int('k)] names, or an
   implicit parameter's type [implicit('k)], whose argument Sail infers
   from the other types. *)
let atom_kid env typ =
  let variable n = match nexp_simp n with Nexp_aux (Nexp_var kid, _) -> Some kid | _ -> None in
  match typ with
  | Typ_aux (Typ_app (id, [A_aux (A_nexp n, _)]), _) when string_of_id id = "implicit" -> variable n
  | _ -> Option.bind (Type_check.destruct_atom_nexp env typ) variable

(* Whether a result type has a width or type parameter that no kept
   parameter's type fixes. *)
let open_result ~kept result =
  let rec type_parameters (Typ_aux (shape, _)) =
    match shape with
    | Typ_var kid -> [kid]
    | Typ_app (_, arguments) ->
        List.concat_map (function A_aux (A_typ typ, _) -> type_parameters typ | _ -> []) arguments
    | Typ_tuple parts -> List.concat_map type_parameters parts
    | Typ_exist (_, _, body) -> type_parameters body
    | _ -> [] in
  let parameters typ = widths typ @ type_parameters typ in
  let fixed kid = List.exists (fun typ -> List.exists (fun k -> Ast_compare.Kid.compare k kid = 0) (parameters typ)) kept in
  List.exists (fun kid -> not (fixed kid)) (parameters result)

let is_implicit = function
  | Typ_aux (Typ_app (id, _), _) -> string_of_id id = "implicit"
  | _ -> false

type parameter = { sail : string; aliases : string list; graded : string; typ : typ; kept : bool; kind : Context.kind option }

(* A change of variables in a signature: the width variable [solved] is
   [value], written in the new variable [fresh], which stands for the
   signature's width [stands_for]. *)
type change = { solved : kid; value : nexp; fresh : kid; stands_for : nexp }

type signature = {
  name : string;
  parameters : parameter list;
  width_kids : kid list;
  result : typ;
  computation : bool;
  changes : change list;
  fixed_widths : (kid * nexp) list;
  recursive_widths : kid list;
}

let mentions kid n = Ast_compare.KidSet.mem kid (tyvars_of_nexp n)

(* A signature may constrain a width variable to one value, including a
   width used only in the body. Substitute that value before solving for
   derived widths. Check the equality at every occurrence, since Sail can
   give a later binder the same source name. *)
let fixed_signature_widths constrained quantifier signature_widths body_widths =
  let variables = List.concat_map width_kids (signature_widths @ List.map fst body_widths)
    |> List.sort_uniq Ast_compare.Kid.compare in
  let source_constraints = snd (quant_split quantifier) in
  let constraints = List.concat_map constraint_conj source_constraints in
  let equality kid =
    let is_kid n = nexp_identical (nexp_simp n) (nvar kid) in
    let unique (NC_aux (aux, _)) =
      let constant n = Option.map nconstant (get_nexp_constant (nexp_simp n)) in
      match aux with
      | NC_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) when is_kid a -> constant b
      | NC_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) when is_kid b -> constant a
      | NC_set (n, [value]) when is_kid n -> Some (nconstant value)
      | _ -> None in
    List.find_map unique constraints in
  let proves env equation =
    try Numeric_proof.prove __POS__ env equation with Type_error.Type_error _ -> false in
  List.filter_map (fun kid ->
    Option.bind (equality kid) (fun value ->
      let equation = nc_eq (nvar kid) value in
      if proves constrained equation
         && List.for_all (fun (width, env) -> not (mentions kid width) || proves env equation) body_widths
      then Some (kid, value) else None)) variables

(* The change of variables that solves a width of a signature that is not
   expressible for one of its variables, when Sail's constraints show it
   sound: [div('N, k)] is a new variable ['M] with ['N] = [k * 'M] when
   they show that [k] divides ['N], and a linear width in which a variable
   ['N] has the coefficient 1 or -1 is ['M] with ['N] solved from it when
   they show that the width is not negative, as ['N - 1] is ['M] with ['N]
   = ['M + 1] where ['N >= 1]. As every width, ['M] then stands for a
   positive size, and a call at a width of zero is not translated. *)
let solution env found width =
  (* Sail's constraints are over the signature's own variables, which the
     earlier changes' variables stand for. *)
  let original n = List.fold_right (fun c n -> nexp_subst c.fresh (arg_nexp c.stands_for) n) found n in
  let proves constraint_ = try Numeric_proof.prove __POS__ env constraint_ with Type_error.Type_error _ -> false in
  let fresh = mk_kid ("width_" ^ string_of_int (List.length found)) in
  let change solved value = Some { solved; value = Types.normal value; fresh; stands_for = width } in
  let own solved = List.for_all (fun c -> Ast_compare.Kid.compare c.fresh solved <> 0) found in
  match (width, Types.linear width) with
  | Nexp_aux (Nexp_app (id, [Nexp_aux (Nexp_var solved, _) as numerator; divisor]), _), _
    when string_of_id id = "div" && own solved && not (mentions solved divisor)
         && proves (nc_eq (Nexp_aux (Nexp_app (mk_id "mod", [original numerator; original divisor]), Parse_ast.Unknown)) (nint 0)) ->
      change solved (ntimes divisor (nvar fresh))
  | _, Some form when proves (nc_gteq (original width) (nint 0)) ->
      (* [width] is [c * solved + rest] with [c] 1 or -1, so [solved] is
         [c * (fresh - rest)]. *)
      let unit c = Big_int.equal (Big_int.abs c) (Big_int.of_int 1) in
      (match List.find_opt (fun (kid, c) -> unit c && own kid) form.terms with
       | Some (solved, c) ->
           let rest = { form with terms = List.filter (fun (kid, _) -> Ast_compare.Kid.compare kid solved <> 0) form.terms } in
           let negated (l : Types.linear) = { Types.terms = List.map (fun (kid, d) -> (kid, Big_int.negate d)) l.terms; constant = Big_int.negate l.constant } in
           let value = { (negated rest) with terms = (fresh, Big_int.of_int 1) :: (negated rest).terms } in
           change solved (Types.of_linear (if Big_int.equal c (Big_int.of_int 1) then value else negated value))
       | None -> None)
  | _ -> None

(* The change of variables of a signature's types and of the [extra]
   widths of its body: each width that is not expressible is solved for a
   variable in turn, until all are or one cannot be, which is then left as
   it is. The result is the changes, each solved variable's value written
   without the variables solved for, and the types written in the new
   variables. *)
let changes env ~extra types =
  let rec solve found types extra =
    let unsolved =
      List.find_opt (fun n -> not (Types.expressible n)) (List.map Types.simplified (List.concat_map bit_widths types @ extra)) in
    match Option.bind unsolved (solution env found) with
    | Some change when List.length found < 8 ->
        let substitute n = Types.normal (nexp_subst change.solved (arg_nexp change.value) n) in
        let found = List.map (fun c -> { c with value = substitute c.value }) found @ [change] in
        solve found (List.map (typ_subst change.solved (arg_nexp change.value)) types) (List.map substitute extra)
    | _ -> (found, types) in
  solve [] types extra

let recursive_widths id body widths =
  let changed = ref Ast_compare.KidSet.empty in
  let inspect (aux, annot) =
    let exp = E_aux (aux, annot) in
    (match aux with
     | E_app (callee, _) when Ast_compare.Id.compare callee id = 0 ->
         let bindings = match Type_check.instantiation_of exp with
           | bindings -> bindings
           | exception (Invalid_argument _ | Type_error.Type_error _) -> Ast_compare.KBindings.empty in
         List.iter (fun kid ->
           let original = Type_check.orig_kid kid in
           let bound = Ast_compare.KBindings.fold (fun candidate arg found ->
             if Ast_compare.Kid.compare (Type_check.orig_kid candidate) original = 0 then Some arg else found)
             bindings None in
           let invariant = match bound with
             | Some (A_aux (A_nexp at, _)) ->
                 nexp_identical (nexp_simp at) (nvar kid)
             | _ -> false in
           if not invariant then changed := Ast_compare.KidSet.add kid !changed)
           widths
     | _ -> ());
    exp in
  ignore (Rewriter.fold_exp { Rewriter.id_exp_alg with Rewriter.e_aux = inspect } body);
  List.filter (fun kid -> Ast_compare.KidSet.mem kid !changed) widths

let signature ?(recursive = false) env fundef =
  let id, pattern, body = clause fundef in
  let quantifier, spec = Type_check.Env.get_val_spec id env in
  (* The signature's variables under its own constraints. *)
  let constrained = Type_check.Env.add_typquant Parse_ast.Unknown quantifier env in
  let argument_types, result =
    match spec with
    | Typ_aux (Typ_fn (arguments, result), _) -> (arguments, result)
    | _ -> raise (Context.Unsupported "a function without a function type") in
  let rec ignores_arguments (P_aux (aux, _)) = match aux with
    | P_wild -> true
    | P_typ (_, inner) -> ignores_arguments inner
    | _ -> false in
  (* Sail permits one wildcard to discard an entire argument list. Keep
     each formal argument so that callers still evaluate and pass it. *)
  let patterns =
    if List.length argument_types > 1 && ignores_arguments pattern then
      List.map (fun _ -> pattern) argument_types
    else parameter_patterns pattern in
  let env = Type_check.env_of body in
  let argument_types =
    match (patterns, argument_types) with
    | [], [Typ_aux (Typ_id unit, _)] when string_of_id unit = "unit" -> []
    | _ -> argument_types in
  if List.length patterns <> List.length argument_types then raise (Context.Unsupported "a parameter tuple");
  (* The widths of the body over the signature's own variables that are
     not expressible, as CountLeadingSignBits's [bits('N - 1)] for a
     signature with only [bits('N)], take part in the change of variables,
     so that the body's words are written at their own widths. *)
  let signature_kids = List.concat_map widths (argument_types @ [result]) in
  let own n =
    let kids = Ast_compare.KidSet.elements (tyvars_of_nexp n) in
    kids <> [] && List.for_all (fun kid -> List.exists (fun k -> Ast_compare.Kid.compare k kid = 0) signature_kids) kids in
  (* The widths that the calls of functions with a change of variables
     give to those functions' variables, as ['N - 1] for a call at ['N] of
     a function whose ['N] is solved from ['M + 1]: a caller is changed the
     same way, so that the call is written at a width of its own. *)
  let called_widths =
    let found = ref [] in
    ignore (Rewriter.fold_exp
      { Rewriter.id_exp_alg with
        Rewriter.e_aux = (fun (aux, annot) ->
          let call = E_aux (aux, annot) in
          (match aux with
           | E_app (f, _) ->
               (try
                  found := !found @ List.map (fun n -> (n, Type_check.env_of_annot annot)) (Terms.changed_widths call (string_of_id f))
                with Context.Unsupported _ -> ())
           | _ -> ());
          call) }
      body);
    !found in
  let body_widths = body_widths body in
  let extra =
    List.fold_left (fun found (n, _) ->
      if Types.expressible n || not (own n) || List.exists (nexp_identical n) found then found else found @ [n])
      [] (body_widths @ called_widths) in
  let types = argument_types @ [result] in
  let fixed_widths = fixed_signature_widths constrained quantifier (List.concat_map bit_widths types) body_widths in
  let substitute replace value =
    List.fold_left (fun value (kid, width) -> replace kid (arg_nexp width) value) value fixed_widths in
  let extra = List.map (substitute nexp_subst) extra in
  (* Keep varying indices as values. The invariant part of a recursive
     signature can still need a change of variables, for example when it
     is passed to a helper at a dimension one smaller. *)
  let varying = if recursive then recursive_widths id body signature_kids else [] in
  let extra = List.filter (fun width ->
    List.for_all (fun kid -> not (Ast_compare.KidSet.mem kid (tyvars_of_nexp width))) varying) extra in
  let changes, changed = changes constrained ~extra (List.map (substitute typ_subst) types) in
  if List.exists (fun c -> List.exists (fun kid -> Ast_compare.Kid.compare c.solved kid = 0) varying) changes then
    raise (Context.Unsupported "a changing recursive width eliminated by signature reparameterisation");
  let changed_arguments = List.filteri (fun i _ -> i < List.length argument_types) changed in
  let width_kids =
    List.fold_left (fun found kid -> if List.exists (fun k -> Ast_compare.Kid.compare k kid = 0) found then found else found @ [kid])
      [] (List.concat_map widths changed) in
  (* A numeric argument used as a width is supplied by its signature's
     constant or recovered from the types of the words. *)
  let is_width kid =
    List.exists (fun k -> Ast_compare.Kid.compare k kid = 0)
      (width_kids @ List.map (fun c -> c.solved) changes @ List.map fst fixed_widths) in
  (* A wildcard parameter is still an argument, and may supply a word's
     width even though the body cannot name its value. Give it a fresh local
     name that cannot collide with any source binder after name translation. *)
  let rec names_of_pattern (P_aux (aux, _) as pattern) =
    match aux with
    | P_wild | P_lit (L_aux (L_unit, _)) -> []
    | P_id id -> [string_of_id id]
    | P_as (inner, id) -> string_of_id id :: names_of_pattern inner
    | P_typ (_, inner) | P_var (inner, _) -> names_of_pattern inner
    | _ -> raise (Context.Unsupported ("the parameter pattern " ^ string_of_pat pattern)) in
  let names = List.map names_of_pattern patterns in
  let source_names = List.concat names in
  let occupied = ref (List.map Naming.local (source_names @ Context.bound_variables body)) in
  let fresh () =
    let rec choose index =
      let name = "unused_argument_" ^ string_of_int index in
      let graded = Naming.local name in
      if List.mem graded !occupied || Naming.global graded then choose (index + 1)
      else (occupied := graded :: !occupied; name) in
    choose 1 in
  let pattern_names = List.map (function [] -> [fresh ()] | names -> names) names in
  Context.plan_variables ~parameters:(List.concat pattern_names) body;
  let parameters =
    List.map2 (fun names (typ, changed) ->
      let sail = List.hd names and aliases = List.tl names in
      let integer = Context.kind_of_typ env typ in
      let numeric = is_implicit typ || Type_check.destruct_numeric (Type_check.Env.expand_synonyms env typ) <> None in
      let kept = not (numeric && match atom_kid env typ with Some kid -> is_width kid | None -> false) in
      { sail; aliases; graded = Context.mark (Context.variable_name sail); typ = changed; kept; kind = (if numeric then Some integer else None) })
      pattern_names (List.combine argument_types changed_arguments) in
  { name = Naming.definition (string_of_id id); parameters; width_kids; result = List.nth changed (List.length argument_types);
    computation = Terms.partial_function (string_of_id id) || Terms.effectful body; changes; fixed_widths;
    recursive_widths = List.filter (fun k -> List.exists (fun v -> Ast_compare.Kid.compare k v = 0) varying) width_kids }

let install_widths s =
  List.iter (fun (kid, width) -> Types.change_width kid width) s.fixed_widths;
  List.iter (fun c -> Types.change_width c.solved c.value) s.changes

(* Sail rewrites measured recursion to a decreasing integer limit. Widths
   that recursive calls change must be values in the recursive signature;
   invariant widths can still be ordinary Graded type parameters. *)
let has_recursion_limit s = function
  | FD_aux (FD_function (Rec_aux (Rec_measure (_, E_aux (E_id id, _)), _), _, _), _) ->
      (match List.rev (List.filter (fun p -> p.kept) s.parameters) with
       | parameter :: _ -> string_of_id id = "#reclimit" && parameter.sail = "#reclimit"
           && parameter.kind = Some Context.Integer
       | [] -> false)
  | _ -> false

(* Record the signature of each model-defined function. *)
let declare ?(recursive = false) env fundef =
  match clause fundef with
  | exception Context.Unsupported _ -> ()
  | _ ->
  match signature ~recursive env fundef with
  | s ->
      let id, _, body = clause fundef in
      let result_kind = Context.kind_of_typ (Type_check.env_of body) s.result in
      let recursive_widths =
        if recursive && s.width_kids <> [] && has_recursion_limit s fundef then
          s.recursive_widths
        else [] in
      Naming.declare_global s.name;
      Hashtbl.replace Terms.callees (string_of_id id)
        { Terms.graded_name = s.name; kept = List.map (fun p -> p.kept) s.parameters;
          generic = List.map (fun p -> widths p.typ <> []) s.parameters;
          kinds = List.map (fun p -> p.kind) s.parameters; result_kind; effectful = s.computation;
          open_result = open_result ~kept:(List.filter_map (fun p -> if p.kept then Some p.typ else None) s.parameters) s.result;
          formals = List.map (fun p -> p.typ) s.parameters; formal_result = s.result;
          changes = List.map (fun c -> (c.fresh, c.stands_for)) s.changes;
          width_parameters = s.width_kids; recursive_widths }
  | exception (Context.Unsupported _ | Naming.Unnamed _) -> ()

let declare_inline fundef =
  try
    let id, pattern, body = clause fundef in
    let parameters = List.map parameter_id (parameter_patterns pattern) in
    Hashtbl.replace Terms.inline_bodies (string_of_id id) (parameters, body)
  with Context.Unsupported _ -> ()

let declare_external env ~pure id =
  match Type_check.Env.get_val_spec id env with
  | quantifier, Typ_aux (Typ_fn (arguments, result), _) ->
      let env = Type_check.Env.add_typquant Parse_ast.Unknown quantifier env in
      let arguments = match arguments with [Typ_aux (Typ_id unit, _)] when string_of_id unit = "unit" -> [] | _ -> arguments in
      let width_kids = List.concat_map widths (arguments @ [result]) in
      let is_width kid = List.exists (fun k -> Ast_compare.Kid.compare k kid = 0) width_kids in
      let numeric typ = is_implicit typ || Type_check.destruct_numeric (Type_check.Env.expand_synonyms env typ) <> None in
      let kept typ = not (numeric typ && match atom_kid env typ with Some kid -> is_width kid | None -> false) in
      (match Naming.definition (string_of_id id) with
       | graded_name ->
           Naming.declare_global graded_name;
           Hashtbl.replace Terms.callees (string_of_id id)
             { Terms.graded_name;
               kept = List.map kept arguments;
               generic = List.map (fun typ -> widths typ <> []) arguments;
               kinds = List.map (fun typ -> if numeric typ then Some (Context.kind_of_typ env typ) else None) arguments;
               result_kind = Context.kind_of_typ env result; effectful = not pure;
               open_result = open_result ~kept:(List.filter kept arguments) result;
               formals = arguments; formal_result = result; changes = [];
               width_parameters = List.sort_uniq Ast_compare.Kid.compare width_kids;
               recursive_widths = [] }
       | exception Naming.Unnamed _ -> ())
  | _ -> ()

(* The type of a number of a kind: the prelude's naturals, or the
   library's integers, whose owner is imported. *)
let kind_text = function Context.Natural -> "ℕ" | Context.Integer -> Types.library "integer"

let parenthesise text = if String.contains text ' ' then "(" ^ text ^ ")" else text

let type_text env typ =
  if Type_check.destruct_numeric (Type_check.Env.expand_synonyms env typ) <> None then kind_text (Context.kind_of_typ env typ)
  else Types.typ typ

(* Whether a body is a chain of bindings, which the library writes in
   parentheses when it spans several lines. *)
let is_chain = function G.Let _ | G.Bind _ | G.Sequence _ -> true | _ -> false

let equation ~width head term =
  let prefix = "  " ^ head ^ " = " in
  match Graded.flat_within (width - Graded.length prefix) term with
  | Some text -> prefix ^ text
  | None ->
      let opening = "  " ^ head ^ " =\n" in
      let level = if is_chain term then Graded.atomic else 0 in
      opening ^ "    " ^ String.concat "\n" (Graded.layout ~width ~level ~column:4 term)

(* A decoder can have enough nested alternatives for indentation alone to
   push a short continuation over the margin. Keep the token and line
   boundaries from the equation printer and trim only leading whitespace.
   Leave lines within the library's 120-character advice limit alone. *)
let decoder_equation ~width head term =
  let text = equation ~width head term in
  let fit line =
    let excess = Graded.length line - 120 in
    if excess <= 0 then line
    else
      let length = String.length line in
      let rec indentation i =
        if i < length && line.[i] = ' ' then indentation (i + 1) else i in
      let cut = Int.min excess (Int.max 0 (indentation 0 - 4)) in
      String.sub line cut (length - cut) in
  match String.split_on_char '\n' text with
  | head :: continuation -> String.concat "\n" (head :: List.map fit continuation)
  | [] -> text

(* Name pieces of a long first-success search or ordered test chain so
   each definition can be parsed and checked independently. Only extract a
   continuation independent of the bindings left in the preceding piece. *)
let split_fallbacks name parameters term =
  let absent = "sail constructor None" and present = "sail constructor Some" in
  let optional = function
    | G.Case (tested, [((G.Constructor_pattern (some, [_]), _) as success);
                       ((G.Constructor_pattern (none, []) as failure), tail)])
      when Library.has absent && Library.has present &&
           some = Library.name present && none = Library.name absent ->
        Some ((fun next -> G.Case (tested, [success; failure, next])), tail)
    | _ -> None in
  let conditional = function
    | G.If (test, passed, tail) -> Some ((fun next -> G.If (test, passed, next)), tail)
    | _ -> None in
  let rec prefix step remaining frames bound rest =
    match rest with
    | G.Bind (p, value, body) ->
        prefix step remaining ((fun next -> G.Bind (p, value, next)) :: frames) (Simplify.pattern_names p @ bound) body
    | G.Let (p, value, body) ->
        prefix step remaining ((fun next -> G.Let (p, value, next)) :: frames) (Simplify.pattern_names p @ bound) body
    | _ ->
      match step rest with
      | None -> None
      | Some (frame, tail) ->
        let frames = frame :: frames in
        if remaining <= 1
           && List.for_all (fun name -> Simplify.occurrences name tail = 0) (List.sort_uniq String.compare bound)
        then Some ((fun next -> List.fold_left (fun term frame -> frame term) next frames), bound, tail)
        else prefix step (remaining - 1) frames bound tail in
  let rec split index term =
    let piece = match prefix optional 16 [] [] term with
      | Some _ as piece -> piece
      | None -> prefix conditional 16 [] [] term in
    match piece with
    | None -> term, []
    | Some (head, bound, tail) ->
        let base = name ^ "_fallback_" ^ string_of_int index in
        let rec fresh candidate =
          if Naming.global candidate || List.mem candidate parameters || List.mem candidate bound
          then fresh (candidate ^ "_")
          else candidate in
        let helper = fresh base in
        let tail, helpers = split (index + 1) tail in
        let call = match parameters with
          | [] -> G.Name helper
          | _ -> G.Apply (G.Name helper, List.map (fun p -> G.Name p) parameters) in
        head call, helpers @ [helper, tail] in
  split 1 term

type decoder_part = {
  part_name : string;
  part_text : string;
  references : string list;
}

type definition = {
  graded_name : string;
  text : string;
  decoder_parts : decoder_part list;
  bounded : string option;
  imports : string list;
  equality : kid list;
}

let same_kid a b = Ast_compare.Kid.compare a b = 0

(* The values that a function's constraints allow a type variable, when
   they are finitely many, as [('datasize == 32 | 'datasize == 64)]. *)
let finite_values quantifier kid =
  let _, constraints = quant_split quantifier in
  let is_kid n = match nexp_simp n with Nexp_aux (Nexp_var k, _) -> Ast_compare.Kid.compare k kid = 0 | _ -> false in
  let value (NC_aux (aux, _)) =
    match aux with
    | NC_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) when is_kid a -> Option.map (fun n -> [n]) (get_nexp_constant b)
    | NC_equal (A_aux (A_nexp b, _), A_aux (A_nexp a, _)) when is_kid a -> Option.map (fun n -> [n]) (get_nexp_constant b)
    | NC_set (n, values) when is_kid n -> Some values
    | _ -> None in
  let alternatives conjunct =
    let values = List.map value (constraint_disj conjunct) in
    if List.for_all Option.is_some values then Some (List.concat_map Option.get values) else None in
  List.find_map alternatives (List.concat_map constraint_conj constraints)

(* An estimate for a width constrained by the occurrence's environment.
   These expressions can be sizes bound by a branch, or a derived size
   such as the product of a matrix's dimensions. The estimate only
   proposes a capacity; the caller must prove every width fits. *)
let inferred_width_limit env width =
  let minimum a b = if Big_int.less a b then a else b in
  let maximum a b = if Big_int.greater a b then a else b in
  let choose combine = function
    | [] -> None
    | first :: rest -> Some (List.fold_left combine first rest) in
  let both combine a b =
    Option.bind a (fun a -> Option.map (combine a) b) in
  let constraints = lazy (
    Type_check.Env.get_constraints env
    |> List.concat_map (fun constraint_ ->
      try constraint_conj (Type_check.Env.expand_constraint_synonyms env constraint_)
      with Type_error.Type_error _ -> [])) in
  let rec estimate seen upper (Nexp_aux (aux, _) as width) =
    let same = estimate seen upper in
    match aux with
    | Nexp_constant n -> Some n
    | Nexp_var kid -> variable seen upper kid
    | Nexp_sum (a, b) -> both Big_int.add (same a) (same b)
    | Nexp_minus (a, b) -> both Big_int.sub (same a) (estimate seen (not upper) b)
    | Nexp_neg a -> Option.map Big_int.negate (estimate seen (not upper) a)
    | Nexp_times (a, b) -> product seen upper a b
    | Nexp_exp exponent ->
        (* Only propose a power that fits in a native dimension count.
           This keeps estimation bounded even for arbitrary Sail integers. *)
        Option.bind (same exponent) (fun bound ->
          if Big_int.greater_equal bound Big_int.zero
             && Big_int.less_equal bound (Big_int.of_int (Sys.int_size - 2)) then
            Some (Big_int.of_int (1 lsl Big_int.to_int bound))
          else None)
    | Nexp_if (_, yes, no) -> both (if upper then maximum else minimum) (same yes) (same no)
    | Nexp_app (id, [a; b]) when string_of_id id = "div" ->
        (match same a, estimate seen false b with
         | Some numerator, Some lower when Big_int.greater lower Big_int.zero ->
             (* For a positive divisor, the quotient decreases with the
                divisor for nonnegative dividends and increases otherwise. *)
             let nonnegative = Big_int.greater_equal numerator Big_int.zero in
             let divisor = if upper = nonnegative then Some lower else estimate seen true b in
             Option.map (Big_int.div numerator) divisor
         | _ -> None)
    | _ -> get_nexp_constant (nexp_simp width)
  and product seen upper a b =
    let interval exp = both (fun lo hi -> lo, hi) (estimate seen false exp) (estimate seen true exp) in
    let corners (lo, hi) (low, high) =
      let combine = if upper then maximum else minimum in
      combine (combine (Big_int.mul lo low) (Big_int.mul lo high))
              (combine (Big_int.mul hi low) (Big_int.mul hi high)) in
    both corners (interval a) (interval b)
  and variable seen upper kid =
    if Ast_compare.KidSet.mem kid seen then None else
    let seen = Ast_compare.KidSet.add kid seen in
    let from_constraints evaluate =
      choose (if upper then minimum else maximum)
        (List.filter_map (constraint_limit upper kid evaluate) (Lazy.force constraints)) in
    (match from_constraints (fun n -> get_nexp_constant (nexp_simp n)) with
     | Some _ as limit -> limit
     | None -> from_constraints (estimate seen upper))
  and constraint_limit upper kid bound (NC_aux (aux, _)) =
    let is_kid n = nexp_identical (nexp_simp n) (nvar kid) in
    let inequality lower higher strict =
      let variable, other, offset =
        if upper then lower, higher, -strict else higher, lower, strict in
      if not (is_kid variable) then None else
      Option.map (fun n -> Big_int.add n (Big_int.of_int offset)) (bound other) in
    match aux with
    | NC_set (n, values) when is_kid n -> choose (if upper then maximum else minimum) values
    | NC_le (a, b) -> inequality a b 0
    | NC_ge (a, b) -> inequality b a 0
    | NC_lt (a, b) -> inequality a b 1
    | NC_gt (a, b) -> inequality b a 1
    | NC_equal (A_aux (A_nexp a, _), A_aux (A_nexp b, _)) ->
        if is_kid a then bound b else if is_kid b then bound a else None
    | NC_and (a, b) ->
        choose (if upper then minimum else maximum)
          (List.filter_map (constraint_limit upper kid bound) [a; b])
    | NC_or (a, b) ->
        let limit = constraint_limit upper kid bound in
        both (if upper then maximum else minimum) (limit a) (limit b)
    | _ -> None in
  estimate Ast_compare.KidSet.empty true width

(* The lines of a definition's text at the indentation of the locale's
   body. *)
let indent text =
  String.concat "\n" (List.map (fun line -> if line = "" then line else "  " ^ line) (String.split_on_char '\n' text))

(* The type variables of the existential widths that a body splits into
   one branch for each of their values ({!Terms.existential}). *)
let rec split_kids (E_aux (aux, _)) =
  let all = List.concat_map split_kids in
  match aux with
  | E_let (bound, rhs, rest) | E_internal_plet (bound, rhs, rest) ->
      (match Terms.existential bound rhs with Some (_, kids, _, _) -> kids | None -> []) @ split_kids rhs @ split_kids rest
  | E_block es | E_tuple es | E_app (_, es) | E_vector es | E_list es -> all es
  | E_if (a, b, c) -> all [a; b; c]
  | E_typ (_, e) | E_internal_return e | E_return e | E_field (e, _) | E_assign (_, e) | E_throw e | E_exit e -> split_kids e
  | E_match (e, arms) | E_try (e, arms) ->
      split_kids e
      @ List.concat_map (fun (Pat_aux (arm, _)) -> match arm with Pat_exp (_, e) -> split_kids e | Pat_when (_, g, e) -> all [g; e]) arms
  | E_var (_, a, b) | E_loop (_, _, a, b) | E_vector_append (a, b) | E_cons (a, b) | E_assert (a, b) -> all [a; b]
  | E_for (_, a, b, c, _, d) -> all [a; b; c; d]
  | _ -> []

(* The values that a body binds to type variables by shifting a number
   left, which Sail's types leave as integers: [let 'esize = 1 << len] in
   DecodeBitMasks is ['esize = 1 * 2 ^ 'len], as Sail's own [pow2] says
   of its result. *)
(* A shift equation may be reused only if its type variables have no
   competing binders in this function.  Refuse to infer equations through
   binding forms this scan does not account for. *)
let rec shift_bindings (E_aux (aux, _)) =
  let combine parts =
    List.fold_left (fun (kids, safe) (more, ok) -> (kids @ more, safe && ok)) ([], true) parts in
  let simple_pattern pattern =
    let rec simple (P_aux (aux, _)) = match aux with
      | P_id _ | P_wild | P_lit _ -> true
      | P_typ (_, inner) | P_var (inner, _) -> simple inner
      | _ -> false in
    (Option.to_list (Context.bound_kid pattern), simple pattern) in
  match aux with
  | E_let (bound, rhs, rest) | E_internal_plet (bound, rhs, rest) ->
      combine [simple_pattern bound; shift_bindings rhs; shift_bindings rest]
  | E_block es | E_tuple es | E_app (_, es) | E_vector es | E_list es ->
      combine (List.map shift_bindings es)
  | E_if (a, b, c) -> combine (List.map shift_bindings [a; b; c])
  | E_typ (_, e) | E_internal_return e | E_return e | E_field (e, _)
  | E_throw e | E_exit e | E_internal_assume (_, e) -> shift_bindings e
  | E_vector_append (a, b) | E_cons (a, b) | E_assert (a, b) ->
      combine (List.map shift_bindings [a; b])
  | E_id _ | E_lit _ | E_ref _ | E_sizeof _ | E_constraint _ | E_config _
  | E_undef | E_internal_value _ -> ([], true)
  | _ -> ([], false)

let rec shift_values (E_aux (aux, _)) =
  let all = List.concat_map shift_values in
  let rec strip (E_aux (aux, _) as exp) = match aux with E_typ (_, inner) -> strip inner | _ -> exp in
  let value bound rhs =
    match (Context.bound_kid bound, strip rhs) with
    | Some kid, E_aux (E_app (f, [m; n]), _)
      when List.mem (string_of_id f) ["_shl_int"; "_shl1"; "_shl8"; "_shl32"]
           && not (Hashtbl.mem Terms.defined (string_of_id f))
           && not (Hashtbl.mem Terms.unimplemented_externals (string_of_id f))
           && !Terms.sail_pure f ->
        let atom e = Type_check.destruct_atom_nexp (Type_check.env_of e) (Type_check.typ_of e) in
        (match (atom m, atom n) with
         | Some a, Some b -> [(kid, Ast_compare.KidSet.union (tyvars_of_nexp a) (tyvars_of_nexp b), nc_eq (nvar kid) (ntimes a (npow2 b)))]
         | _ -> [])
    | _ -> [] in
  match aux with
  | E_let (bound, rhs, rest) | E_internal_plet (bound, rhs, rest) -> value bound rhs @ shift_values rhs @ shift_values rest
  | E_block es | E_tuple es | E_app (_, es) | E_vector es | E_list es -> all es
  | E_if (a, b, c) -> all [a; b; c]
  | E_typ (_, e) | E_internal_return e | E_return e | E_field (e, _) | E_assign (_, e) | E_throw e | E_exit e -> shift_values e
  | E_match (e, arms) | E_try (e, arms) ->
      shift_values e
      @ List.concat_map (fun (Pat_aux (arm, _)) -> match arm with Pat_exp (_, e) -> shift_values e | Pat_when (_, g, e) -> all [g; e]) arms
  | E_var (_, a, b) | E_loop (_, _, a, b) | E_vector_append (a, b) | E_cons (a, b) | E_assert (a, b) -> all [a; b]
  | E_for (_, a, b, c, _, d) -> all [a; b; c; d]
  | _ -> []

(* How a function is translated: as it stands; with the widths that only
   its body names bounded at run time, when Sail proves each width that
   names them at most a signature width or a fixed register or body width
   ({!Types.bound_widths});
   or with a subset of its signature widths bounded and passed explicitly
   by the caller ({!Terms.bounded_call}). *)
type mode = Plain | Bounded | Dynamic | Instance of Terms.instance_kind * kid list

(* A function whose body names widths known only at run time, which only
   a translation with them bounded gives types. *)
exception Run_time_widths

(* The fixed widths of the model's registers, narrowest first, as
   [bits(MAX_VL)] is the width of each SVE vector register: a width that
   only a body names and no word of its signature bounds is held in a
   word of the narrowest of them that Sail proves bounds it. *)
let register_width_cache = ref None

let decoder_roots = ref []
let decoder_minimum = ref 16

let configure_decoder_parts ~minimum names =
  decoder_roots := names;
  decoder_minimum := minimum

let reset_model () =
  register_width_cache := None;
  configure_decoder_parts ~minimum:16 []

let register_widths env =
  match !register_width_cache with
  | Some widths -> widths
  | None ->
      let widths =
        Ast_compare.Bindings.fold (fun _ typ all ->
          let typ =
            try Type_check.Env.expand_synonyms env typ
            with Type_error.Type_error _ -> typ in
          bit_widths typ @ all) (Type_check.Env.get_registers env) []
        |> List.filter_map (fun n -> get_nexp_constant (nexp_simp (Types.expand n)))
        |> List.sort_uniq Big_int.compare
        |> List.map nconstant in
      register_width_cache := Some widths;
      widths

(* Every use of the function must be a full call on the constructor's
   immediate tail at the argument being split. A nested binder must not
   let a different value pass for that tail. *)
let rec tail_calls name arity index tail term =
  let check = tail_calls name arity index tail in
  let under pattern body =
    let bound = Simplify.pattern_names pattern in
    List.mem name bound
    || if List.mem tail bound then Simplify.occurrences name body = 0 else check body in
  match term with
  | G.Apply (G.Name f, args) when f = name ->
      List.length args = arity && List.nth_opt args index = Some (G.Name tail)
      && List.for_all check args
  | G.Name f -> f <> name
  | G.Library _ | G.Literal _ -> true
  | G.Apply (f, args) -> check f && List.for_all check args
  | G.Tuple parts | G.List parts -> List.for_all check parts
  | G.Prefix (_, _, t) | G.Ascription (t, _) -> check t
  | G.Infix (_, a, b) | G.Sequence (a, b) | G.Bit_read (a, b)
  | G.Interval (a, b, _) -> check a && check b
  | G.If (a, b, c) | G.Subrange (a, b, c) | G.Bit_update (a, b, c)
  | G.Update (a, b, c) -> check a && check b && check c
  | G.Subrange_update (a, b, c, d) -> check a && check b && check c && check d
  | G.Let (p, v, body) | G.Bind (p, v, body) -> check v && under p body
  | G.Case (scrutinee, arms) ->
      check scrutinee && List.for_all (fun (p, body) -> under p body) arms
  | G.Lambda (parameters, body) -> under (G.Tuple_pattern parameters) body

let list_equations name parameters term =
  let split = function
    | G.Apply (G.Library ("pure_body" | "function_body" as role), [G.Case (scrutinee, arms)]) ->
        Some (scrutinee, List.map (fun (p, body) -> p, G.Apply (G.Library role, [body])) arms)
    | G.Case (scrutinee, arms) -> Some (scrutinee, arms)
    | _ -> None in
  let arity = List.length parameters in
  let equation parameter pattern body =
    List.map (fun p -> if p = parameter then pattern else G.Variable p) parameters, body in
  let equations parameter = function
    | [(G.List_nil_pattern, base);
       (G.List_cons_pattern ((G.Variable _ | G.Wildcard), G.Variable tail) as cons_pattern, step)] ->
        (match List.find_index ((=) parameter) parameters with
         | Some index
           when Simplify.occurrences name base = 0 && Simplify.occurrences name step > 0
             && Simplify.occurrences parameter base = 0 && Simplify.occurrences parameter step = 0
             && tail_calls name arity index tail step ->
             Some [equation parameter G.List_nil_pattern base; equation parameter cons_pattern step]
         | _ -> None)
    | _ -> None in
  match split term with
  | Some (G.Name parameter, ([G.List_nil_pattern, _; _] as arms)) -> equations parameter arms
  | Some (G.Name parameter, [cell; empty]) -> equations parameter [empty; cell]
  | _ -> None

let translate_function ?(recursive = false) ?(named_choice = false) mode env fundef =
  let id, _, body = clause fundef in
  let sail_name = string_of_id id in
  let partial = Terms.partial_function sail_name in
  let restore_terms = Library_terms.save_imports () and restore_types = Types.save_imports () in
  let left_out reason = restore_terms (); restore_types (); Error reason in
  (try
         Types.reset_widths ();
         Terms.begin_definition ();
         Library_terms.restart_imports ();
         Types.restart_imports ();
         let s = signature ~recursive env fundef in
         let measured_recursive = recursive && has_recursion_limit s fundef in
         if recursive && s.width_kids <> [] && not measured_recursive then
           raise (Context.Unsupported "recursive functions with variable word widths are not translated");
         install_widths s;
         let quantifier, spec = Type_check.Env.get_val_spec id env in
         ignore (Types.bind_type_parameters quantifier);
         let letters = List.map Types.width_variable s.width_kids in
         (* The widths of the signature as Sail writes them. *)
         let signature_widths =
           match spec with
           | Typ_aux (Typ_fn (arguments, result), _) ->
               List.fold_left (fun found n -> if List.exists (nexp_identical n) found then found else found @ [n])
                 [] (List.concat_map bit_widths (arguments @ [result]))
           | _ -> [] in
         let parameter_kid p = if p.kept && p.kind <> None then atom_kid (Type_check.env_of body) p.typ else None in
         let names kids n = Ast_compare.KidSet.exists (fun k -> List.exists (same_kid k) kids) (tyvars_of_nexp n) in
         (* Sail proves the bounds of widths knowing the values of the
            shifts it binds ({!shift_values}), where their variables are in
            scope. *)
         let bindings, safe_bindings = shift_bindings body in
         let signature_kids = List.map kopt_kid (fst (quant_split quantifier)) in
         let count kid kids = List.length (List.filter (same_kid kid) kids) in
         let unambiguous kid = count kid bindings + count kid signature_kids <= 1 in
         let values =
           if not safe_bindings then []
           else List.filter (fun (kid, dependencies, _) ->
             count kid bindings = 1 && count kid signature_kids = 0
             && Ast_compare.KidSet.for_all unambiguous dependencies) (shift_values body) in
         let proves env constraint_ =
           let in_scope kid = Ast_compare.KBindings.mem kid (Type_check.Env.get_typ_vars env) in
           let env = List.fold_left (fun env (kid, dependencies, v) ->
             if in_scope kid && Ast_compare.KidSet.for_all in_scope dependencies then
               try Type_check.Env.add_constraint v env with Type_error.Type_error _ -> env
             else env) env values in
           try Numeric_proof.prove __POS__ env constraint_ with Type_error.Type_error _ -> false in
         (* The type variables that the signature or a split of the body
            gives a value. *)
         (* The type variables that a branch of the translation fixes to
            a numeral: an existential width split into one branch per
            value, and a parameter translated once for each value. *)
         let branch_kids =
           split_kids body
           @ List.filter_map (fun p ->
               match parameter_kid p with
               | Some kid when (match finite_values quantifier kid with Some (_ :: _) -> true | _ -> false) -> Some kid
               | _ -> None) s.parameters in
         let excluded =
           List.concat_map (fun n -> Ast_compare.KidSet.elements (tyvars_of_nexp n)) signature_widths
           @ List.map fst s.fixed_widths
           @ List.map (fun c -> c.solved) s.changes
           @ branch_kids in
         let run_time n = Ast_compare.KidSet.exists (fun kid -> not (List.exists (same_kid kid) excluded)) (tyvars_of_nexp n) in
         (* Whether the translation can write a width, asked without
            importing what writing it would need. *)
         let writable n =
           let restore = Types.save_imports () in
           let result = match Types.width_text n with _ -> true | exception Types.Unsupported _ -> false in
           restore ();
           result in
         let same n (m, _) = nexp_identical n m in
         (* A body width may coincide with a signature width or have a
            literal value forced by the branch that uses it. Confirm the
            equality in the checked environment of every occurrence. *)
         let all = body_widths body in
         let equated =
           List.fold_left (fun found (n, _) ->
             if List.exists (same n) found || List.exists (nexp_identical n) signature_widths || not (run_time n || not (writable n))
             then found
             else
               let here = List.filter (same n) all in
               let equal_at_every_use w = List.for_all (fun (_, env) -> proves env (nc_eq n w)) here in
               let replacement =
                 match List.find_opt equal_at_every_use signature_widths with
                 | Some _ as width -> width
                 | None when not (run_time n) && not (writable n) ->
                     let unique (_, env) =
                       try Type_check.solve_unique env n with Type_error.Type_error _ -> None in
                     (match Option.bind (List.nth_opt here 0) unique with
                      | Some value when Big_int.greater value Big_int.zero ->
                          let width = nconstant value in
                          if equal_at_every_use width then Some width else None
                      | _ -> None)
                 | None -> None in
               match replacement with
               | Some w -> found @ [(n, w)]
               | None -> found) [] all in
         Types.equate_widths equated;
         let occurrences = List.filter (fun (n, _) -> not (List.exists (same n) equated)) all in
         let bounds kids bound = List.for_all (fun (n, env) -> not (names kids n) || proves env (nc_lteq n bound)) occurrences in
         (* The type variables of the body's other widths that neither the
            signature nor a split of the body gives a value: widths known
            only at run time. *)
         let body_kids =
           List.fold_left (fun found kid ->
             if List.exists (same_kid kid) found || List.exists (same_kid kid) excluded then found else found @ [kid])
             [] (List.concat_map (fun (n, _) -> Ast_compare.KidSet.elements (tyvars_of_nexp n)) occurrences) in
         (* The widths bounded at run time that the body names, each with
            the width that bounds it. *)
         let bound_body_kids () =
       (* Each variable is held at the first width that bounds every
          width naming it: a signature width, or else a fixed register
          or body width, each narrowest first. When a width names
          variables held at different widths, they are all held at
          the first width that bounds them all. *)
       (* Fixed-width words in the body are also checked carrier
          widths, even when the signature and register types expose
          no word width.  Every dynamic occurrence is still proved
          no wider than the chosen carrier in its own environment. *)
       let body_carriers =
         List.filter_map (fun (n, _) -> get_nexp_constant (nexp_simp (Types.expand n))) all
         |> List.filter (fun n -> Big_int.greater n Big_int.zero)
         |> List.sort_uniq Big_int.compare
         |> List.map nconstant in
       let candidates = signature_widths @ register_widths env @ body_carriers in
       let derived = lazy (List.filter_map (fun (width, env) ->
         if run_time width then Option.map (fun limit -> width, limit) (inferred_width_limit env width) else None)
         occurrences) in
       let find_capacity kids =
         match List.find_opt (bounds kids) candidates with
         | Some _ as bound -> bound
         | None ->
             let capacity = List.fold_left (fun found (width, limit) ->
               if names kids width && Big_int.greater limit found then limit else found)
               Big_int.zero (Lazy.force derived) in
             let bound = nconstant capacity in
             if Big_int.greater capacity Big_int.zero && bounds kids bound then Some bound else None in
       let unbounded kid =
         Context.Unsupported
           ("the width " ^ string_of_kid kid
            ^ ", which only the body's types name and no signature, register or fixed body word bounds") in
       let own kid =
         match find_capacity [kid] with
         | Some bound -> (kid, bound)
         | None -> raise (unbounded kid) in
       let widths = List.map own body_kids in
       let mixed (n, _) =
         let holding =
           List.sort_uniq Stdlib.compare
             (List.filter_map (fun (kid, bound) -> if names [kid] n then Some (string_of_nexp bound) else None) widths) in
         List.length holding > 1 in
       if not (List.exists mixed occurrences) then widths
       else
         (match find_capacity body_kids with
          | Some bound -> List.map (fun kid -> (kid, bound)) body_kids
          | None -> raise (Context.Unsupported "whose widths name variables that no one width bounds")) in
         (* The widths bounded at run time, each with the width that bounds
            it. *)
         let bounded_widths =
           match mode with
           (* A word of a width known only at run time has no type unless
              it is bounded, even where the translation would not write
              its type. *)
           | Plain -> if body_kids = [] then [] else raise Run_time_widths
           | Instance (Terms.Holding, kids) ->
             let selected = Ast_compare.KidSet.of_list kids in
             let bound kid =
               let width =
                 match List.filter (mentions kid) signature_widths with
                 | first :: rest when List.for_all (nexp_identical first) rest
                                      && Ast_compare.KidSet.subset (tyvars_of_nexp first) selected -> first
                 | [] -> raise (Context.Unsupported ("whose signature has no word of width " ^ string_of_kid kid))
                 | _ -> raise (Context.Unsupported ("whose signature uses " ^ string_of_kid kid ^ " in different widths")) in
               if List.exists (fun c -> same_kid c.solved kid) s.changes then
                 raise (Context.Unsupported ("whose signature solves for " ^ string_of_kid kid));
               if not (bounds [kid] width) then
                 raise (Context.Unsupported ("whose body has a word wider than " ^ string_of_kid kid));
               (* Indices of the same signature word share its holding
                  type. Their separate natural arguments still give the
                  effective sizes, including when the width is a product. *)
               let representative = List.find (fun index -> mentions index width) kids in
               kid, nvar representative in
             List.map bound kids @ bound_body_kids ()
           | Bounded -> bound_body_kids ()
           | Dynamic | Instance (Terms.Runtime_bitvector, _) -> [] in
         let dynamic_kids = match mode with
           | Dynamic -> body_kids
           | Instance (Terms.Runtime_bitvector, kids) ->
               if List.exists (fun c -> List.exists (same_kid c.solved) kids) s.changes then
                 raise (Context.Unsupported "whose signature solves for a runtime bitvector index");
               kids @ body_kids
           | _ -> [] in
         let bounded_kids = List.map fst bounded_widths in
         let is_bounded kid = List.exists (same_kid kid) bounded_kids in
         let holding = List.map (fun (kid, bound) -> (kid, Types.width_text bound)) bounded_widths in
         let letters = List.fold_left2 (fun found kid letter ->
           let letter = Option.value ~default:letter (List.find_map (fun (index, held) ->
             if same_kid index kid then Some held else None) holding) in
           if List.exists (same_kid kid) dynamic_kids || List.mem letter found then found
           else found @ [letter]) [] s.width_kids letters in
         let install () =
           Types.bound_widths holding;
           Types.set_dynamic_widths dynamic_kids in
         install ();
         (* Every word of the body is written at its own width, so that
            none is left to inference, which could take it at another
            width, as a resize would make it: a width that cannot be
            written is refused, never coerced. *)
         List.iter (fun (n, _) ->
           if not (names branch_kids n || Types.is_dynamic n || writable n) then
             raise (Context.Unsupported ("the width " ^ string_of_nexp n ^ ", which the translation cannot write")))
           occurrences;
         (* The explicit width parameters of a bounded instance. *)
         let size_parameters =
           match mode with
           | Plain | Bounded | Dynamic -> []
           | Instance (_, kids) ->
             let names = List.map (fun p -> p.graded) s.parameters @
               List.map Context.variable_name (Context.bound_variables body) in
             let choose names kid =
               let variable = string_of_kid kid in
               let plain = Naming.local (String.sub variable 1 (String.length variable - 1)) in
               let taken name = List.mem name names || List.mem (Context.mark name) names in
               match List.find_opt (fun name -> not (taken name)) [plain; "size_" ^ plain] with
               | Some name -> name :: names, (kid, Context.mark name)
               | None -> raise (Context.Unsupported ("whose variables are named " ^ plain ^ " and size_" ^ plain)) in
             snd (List.fold_left_map choose names kids) in
         (* A word parameter whose width is the variable itself gives its
             value; a width variable that is only part of one is the size of
             its type. *)
         let word_parameter kid =
           List.find_opt (fun p ->
             p.kept
             && match p.typ with
                | Typ_aux (Typ_app (id, [A_aux (A_nexp n, _)]), _) when List.mem (string_of_id id) ["bitvector"; "bits"] ->
                    (match nexp_simp n with Nexp_aux (Nexp_var k, _) -> Ast_compare.Kid.compare k kid = 0 | _ -> false)
                | _ -> false) s.parameters in
         let sizes =
           List.map (fun kid ->
             match (List.find_map (fun (size, name) -> if same_kid kid size then Some name else None) size_parameters,
                    word_parameter kid) with
             | Some name, _ -> (kid, fun () -> (G.Name name, Context.Natural))
             | _, Some p -> (kid, fun () -> (Terms.finished (G.Apply (G.Library "width", [G.Name p.graded])), Context.Natural))
             | _, None ->
                 let letter = Types.width_variable kid in
                 (kid, fun () ->
                   Library_terms.use "set";
                   let universe = G.Ascription (G.Library "univ", Library.name "set" ^ " " ^ letter) in
                   (Terms.finished (G.Apply (G.Library "dimension_of", [universe])), Context.Natural)))
             s.width_kids
           (* A natural parameter of type [int('k)] gives ['k], which the
              value of a variable solved for may name, and an integer
              parameter gives the width bounded at run time that it is. *)
           @ List.filter_map (fun p ->
               match (p.kept, p.kind, atom_kid (Type_check.env_of body) p.typ) with
               | true, Some kind, Some kid when is_bounded kid || Types.is_dynamic (nvar kid) ->
                   Some (kid, fun () -> (G.Name p.graded, kind))
               | true, Some Context.Natural, Some kid when s.changes <> [] -> Some (kid, fun () -> (G.Name p.graded, Context.Natural))
               | _ -> None) s.parameters in
         let returns = Terms.result_shape ~computation:s.computation (Type_check.env_of body) s.result in
         let parameter_storage = List.filter_map (fun p ->
           if p.kept then Option.map (fun shape -> p.sail, shape) (Terms.product_storage (Type_check.env_of body) p.typ)
           else None) s.parameters in
         let translate sizes =
           (* A width bounded at run time is never a word's width, which is
              that of the word holding it. *)
           let universal = List.filter (fun kid -> word_parameter kid = None && not (is_bounded kid)) s.width_kids in
           let ctx =
             Context.context ?returns ~universal ~parameter_storage
               ~parameters:(List.filter_map (fun p -> if p.kept then Some (p.sail, p.graded, p.kind) else None) s.parameters)
               ~sizes () in
           let ctx = List.fold_left (fun ctx p ->
             if p.kept then List.fold_left (fun ctx alias -> Context.alias_parameter ctx alias p.graded p.kind) ctx p.aliases else ctx)
             ctx s.parameters in
           let term =
             if named_choice then
               if s.computation then
                 Terms.finished (Library_terms.library "query choice" [G.Name (Naming.constructor_of sail_name)])
               else raise (Context.Unsupported "a named integer choice without a Sail computation")
             else if s.computation && Terms.returns_early body then Terms.finished (Terms.escaping_body ctx body)
             else if s.computation then Terms.computation ctx body
             else if Terms.returns_early body then Terms.finished (Terms.early_body ctx body)
             else Terms.finished (Terms.conform s.result body (Terms.value ctx body)) in
           if partial then Terms.partial_body term else term in
         (* A translation that cannot write a width before the parameters
            that give widths have their values, as a call of
            CountLeadingSignBits at ['datasize - 1], is made again once
            they have them. *)
         let first = try Ok (translate sizes) with (Context.Unsupported _ | Types.Unsupported _) as e -> Error e in
         (* An integer parameter whose value is a width that only the body's
            types use, such as [datasize] of [bits('datasize)] locals, has
            finitely many values by the function's constraints: the body is
            translated once for each, as a test of the parameter. *)
         let value_widths =
           let written = lazy (body_widths ~ascriptions:true body) in
           let body_width kid =
             List.exists (fun (width, _) -> mentions kid (Types.changed width)) (Lazy.force written) in
           List.filter_map (fun p ->
             match atom_kid (Type_check.env_of body) p.typ with
             | Some kid when p.kept && p.kind <> None && not (is_bounded kid || Types.is_dynamic (nvar kid))
                             && (Types.names_width kid || body_width kid) ->
                 (match finite_values quantifier kid with
                  | Some (_ :: _ as values) -> Some (p, kid, values)
                  | _ -> raise (Context.Unsupported ("the width " ^ string_of_kid kid ^ " of a parameter")))
             | _ -> None) s.parameters in
         let term =
           if value_widths = [] then (match first with Ok term -> term | Error e -> raise e)
           else begin
             restore_terms ();
             restore_types ();
             Library_terms.restart_imports ();
             Types.restart_imports ();
             Types.reset_widths ();
             ignore (Types.bind_type_parameters quantifier);
             install_widths s;
             List.iter (fun kid -> ignore (Types.width_variable kid)) s.width_kids;
             install ();
             let rec split sizes = function
               | [] -> translate sizes
               | (p, kid, values) :: rest ->
                   let branch n =
                     let literal = Big_int.to_string n in
                     Types.bind_width kid literal;
                     let kind = if Big_int.less n Big_int.zero then Context.Integer else Context.Natural in
                     split ((kid, fun () -> (G.Literal literal, kind)) :: sizes) rest in
                   let role = if p.kind = Some Context.Natural then "natural equal" else "integer equal" in
                   let test n = Library_terms.infix role G.equal (G.Name p.graded) (G.Literal (Big_int.to_string n)) in
                   (match List.rev values with
                    | last :: earlier ->
                        List.fold_left (fun otherwise n -> G.If (test n, branch n, otherwise)) (branch last) earlier
                    | [] -> assert false) in
             (* The tests of the parameter use the library too: the
                conditional's notation among them. *)
             Terms.finished (split sizes value_widths)
           end in
         (* A width that only the body's types name, such as [bits('len)] of a
            length computed at run time, has no type variable in the
            signature to stand for it. *)
         let signature_kids = List.map string_of_kid s.width_kids in
         (match List.filter (fun kid -> not (List.mem kid signature_kids)) (Types.width_variables_written ()) with
          | [] -> ()
          | kid :: _ -> raise (Context.Unsupported ("the width " ^ kid ^ ", which only the body's types name")));
         let kept = List.filter (fun p -> p.kept) s.parameters in
         let names, term = Terms.resolve_definition (List.map snd size_parameters @ List.map (fun p -> p.graded) kept) term in
         (* Expose the limit assertion as control flow, so the recursive
            definition's termination checker sees its nonnegative premise.
            [assert guard >> body] and this conditional have the same
            failure and state behavior. The generated limit is the last
            argument, hence the final projection of the argument tuple. *)
         let term, termination =
           if not measured_recursive then term, "" else
           let limit = List.hd (List.rev names) in
           let missing () = raise (Context.Unsupported "a recursive function without its leading recursion-limit assertion") in
           let head, body, wrap_test, wrap_body = match term with
             | G.Sequence (test, body) -> test, body, Fun.id, Fun.id
             | G.Apply (G.Library "function_body",
                  [G.Sequence (G.Apply (G.Library "lift_exceptions", [test]), body)]) ->
                 test, body,
                 (fun test -> G.Apply (G.Library "lift_exceptions", [test])),
                 (fun body -> G.Apply (G.Library "function_body", [body]))
             | _ -> missing () in
           (* Consecutive assertions can have been fused. Expose only the
              limit test and still perform the later assertions in its branch. *)
           let rec split_guard = function
             | G.Infix (op, G.Literal "0", G.Name bound) as guard
               when op = G.less_equal && bound = limit -> guard, None
             | G.Infix (op, first, next) when op = G.conjunction ->
                 let guard, remaining = split_guard first in
                 guard, Some (Option.fold ~none:next
                   ~some:(fun rest -> G.Infix (op, rest, next)) remaining)
             | _ -> missing () in
           let guard, remaining = match head with
             | G.Apply (G.Library "assert", [condition]) -> split_guard condition
             | _ -> missing () in
           let body = Option.fold ~none:body ~some:(fun condition ->
             G.Sequence (wrap_test (G.Apply (G.Library "assert", [condition])), body)) remaining in
           let term = Terms.finished (G.If (guard, wrap_body body, G.Apply (G.Library "fail", [G.Literal "()"]))) in
           Library_terms.use "measured recursion";
           Library_terms.use "measured decrease";
           Library_terms.use "product pattern";
           let rewrites = ["comparison true"; "pair second projection";
             "measured well founded"; "subtract less"] in
           let arithmetic = ["less add same left"; "zero less one"] in
           List.iter Library_terms.use (rewrites @ arithmetic);
           let rewrites = String.concat " " (List.map Library.name rewrites) in
           let arithmetic = String.concat " " (List.map Library.name arithmetic) in
           let projection =
             let rec last n value = if n <= 1 then value else last (n - 1)
               ("snd " ^ (if value = "args" then value else "(" ^ value ^ ")")) in
             "(λargs. " ^ last (List.length names) "args" ^ ")" in
           term, "\ntermination relation (" ^ Library.name "measured recursion" ^ " " ^ projection ^ ")\n"
             ^ "by (auto simp only: " ^ rewrites ^ "\n  " ^ arithmetic
             ^ " intro: " ^ Library.name "measured decrease" ^ ")" in
         let name = match mode with
           | Instance (kind, kids) when not recursive ->
               Terms.instance_name kind s.name s.width_kids (List.map string_of_kid kids)
           | Instance _ -> s.name
           | Plain | Bounded | Dynamic -> s.name in
         (* A pure body that returns early is written with the sequencing
            notation of sums, which a context activates, two columns
            further in. *)
         let sequenced = Control_flow.sequences () in
         let depth = if sequenced then 2 else 0 in
         let width = Graded.line_width - depth in
         let previous = Option.value ~default:[] (Hashtbl.find_opt Terms.equality_requirements sail_name) in
         let equality = List.sort_uniq Ast_compare.Kid.compare (Types.required_equalities () @ previous) in
         let classes =
           let dimensions = List.map (fun letter -> Types.library "dimension class" ^ " " ^ letter) letters in
           match dimensions @ List.map Types.equality_constraint equality with
           | [] -> ""
           | [one] -> one ^ " ⇒ "
           | many -> "(" ^ String.concat ", " many ^ ") ⇒ " in
         let env = Type_check.env_of body in
         let value_type = type_text env s.result in
         let result =
           if partial then (Types.use_state_core (); "partial_machine " ^ parenthesise value_type)
           else if s.computation then (Types.use_state_core (); "machine " ^ parenthesise value_type)
           else value_type in
         let arrows = List.map (fun _ -> "ℕ") size_parameters @ List.map (fun p -> type_text env p.typ) kept in
         let typ = classes ^ String.concat " → " (arrows @ [result]) in
         let names, term = match term with
           | G.Apply ((G.Name _ | G.Library _ as callee), arguments)
               when not recursive
                 (* A notation template is written only with its arguments. *)
                 && (match callee with G.Library role -> Option.is_none (Library.template role) | _ -> true)
                 && Graded.flat callee <> name && names <> []
                 (* Prefix Boolean negation must keep its operand. *)
                 && (match callee with
                     | G.Library text -> not (Library.has "notb") || text <> Library.name "notb"
                     | _ -> true)
                 && arguments = List.map (fun name -> G.Name name) names ->
               [], callee
           | _ -> names, term in
         let independent =
           if mode = Plain && s.computation && not (recursive || sequenced || partial)
              && names <> [] && List.mem sail_name !decoder_roots then
             let signature = {Decoder_parts.constraints = classes; parameters = List.combine names arrows;
                              result = value_type} in
             Decoder_parts.split ~minimum:!decoder_minimum ~reserved:Naming.global ~name signature term
           else None in
         let main, fallbacks = match independent with
           | Some split -> split.Decoder_parts.dispatch, []
           | None when recursive || sequenced || names = [] -> term, []
           | None -> split_fallbacks name names term in
         let render name patterns term =
           Terms.use_state_references term;
           let head = String.concat " " (name :: List.map G.argument_pattern patterns) in
           let layout = if Option.is_some independent then decoder_equation else equation in
           layout ~width head term in
         let parameters = List.map (fun name -> G.Variable name) names in
         let body_text =
           if not recursive || measured_recursive then
             render name parameters main
           else
             match list_equations name names term with
             | Some arms -> String.concat " |\n" (List.map (fun (p, body) -> render name p body) arms)
             | None -> raise (Context.Unsupported "recursion without an explicit limit or structural descent on a list") in
         let doc =
           match mode with
           | Instance (Terms.Holding, _) -> Documentation.block ~indent:depth (sail_name ^ ".bounded")
           | Instance (Terms.Runtime_bitvector, _) -> Documentation.block ~indent:depth sail_name
           | Plain when measured_recursive && String.starts_with ~prefix:"#rec#" sail_name ->
               let source = String.sub sail_name 5 (String.length sail_name - 5) in
               Documentation.block ~indent:depth
                 ~detail:"This implementation takes an explicit recursion limit: a negative limit faults; each recursive call decreases it by one."
                 source
           | Plain | Bounded | Dynamic -> Documentation.block ~indent:depth sail_name in
         (* A declaration in a context is indented two columns. *)
         let head_width = if sequenced then Graded.line_width - 2 else Graded.line_width in
         let declaration =
           Graded.declaration_head ~width:head_width (if recursive then "fun" else "def") name typ
           ^ body_text ^ termination in
         let declaration = if sequenced then indent declaration else declaration in
         let text =
           if sequenced then
             let opening = "context includes " ^ Library.name "sum sequencing" ^ " where\n" in
             opening ^ doc ^ declaration ^ "\nend"
           else
             let helper (name, body) =
               "/// Continue the search after the preceding alternatives have failed.\n"
               ^ Graded.declaration_head "def" name typ ^ render name parameters body ^ "\n\n" in
             String.concat "" (List.map helper fallbacks) ^ doc ^ declaration in
         (* The bounded widths by the width that holds them, as ['len
            within 6; 'esize 's within α]. *)
         let bounded =
           (* Sail's existential stamps depend on unrelated type-checking
              work. Number these widths locally in the coverage report. *)
           let anonymous = ref 0 in
           let holding = List.map (fun (kid, carrier) ->
             let name = string_of_kid kid in
             let length = String.length name in
             let name =
               if length > 4 && String.starts_with ~prefix:"'ex" name
                  && String.ends_with ~suffix:"#" name
                  && String.for_all (function '0' .. '9' -> true | _ -> false)
                       (String.sub name 3 (length - 4))
               then (incr anonymous; "'existential" ^ string_of_int !anonymous)
               else name in
             name, carrier) holding in
           let texts = List.fold_left (fun texts (_, text) -> if List.mem text texts then texts else texts @ [text]) [] holding in
           let group text =
             String.concat " " (List.filter_map (fun (name, t) -> if t = text then Some name else None) holding)
             ^ " within " ^ text in
           if texts = [] then None else Some (String.concat "; " (List.map group texts)) in
         let decoder_parts = match independent with
           | None -> []
           | Some split ->
               List.iter Library_terms.use ["sail type option"; "sail constructor Some";
                                            "sail constructor None"; "pure"];
               List.map (fun (part : Decoder_parts.part) ->
                 {part_name = part.name;
                  part_text = "/// Try this group of alternatives in source order.\n"
                    ^ Graded.declaration_head "def" part.name part.typ ^ render part.name parameters part.body;
                  references = part.references}) split.parts in
         let imports = Library_terms.imports_here () @ Types.imports_here () in
         Ok ({ graded_name = name; text; decoder_parts; bounded; imports; equality }, term)
       with
       | Context.Unsupported reason -> left_out reason
       | Types.Unsupported reason -> left_out ("the type " ^ reason)
       | Naming.Unnamed reason -> left_out reason
       | Type_error.Type_error (_, error) -> left_out ("Sail's type checker: " ^ fst (Type_error.string_of_type_error error))
       | Run_time_widths -> restore_terms (); restore_types (); raise Run_time_widths)

let translation ?recursive ?named_choice mode env fundef =
  Types.with_register_references (fun () -> translate_function ?recursive ?named_choice mode env fundef)

type refusal = { reason : string; run_time_widths : bool }

(* Prefer the ordinary and then bounded word representations. A local
   bitvector can carry its width as a value when neither applies. *)
let definition ?(recursive = false) ?(named_choice = false) env fundef =
  let sail = string_of_id (id_of_fundef fundef) in
  let recursive_widths = match Hashtbl.find_opt Terms.callees sail with
    | Some callee -> callee.Terms.recursive_widths
    | None -> [] in
  let translate = translation ~recursive ~named_choice in
  match recursive_widths with
  | _ :: _ ->
      (match translate (Instance (Terms.Runtime_bitvector, recursive_widths)) env fundef with
       | Ok (d, _) -> Ok d
       | Error reason -> Error { reason; run_time_widths = false })
  | [] ->
      (match translate Plain env fundef with
       | Ok (d, _) -> Ok d
       | Error reason -> Error { reason; run_time_widths = false }
       | exception Run_time_widths ->
           (match translate Bounded env fundef with
            | Ok (d, _) -> Ok d
            | Error reason ->
                (match translate Dynamic env fundef with
                 | Ok (d, _) -> Ok d
                 | Error fallback ->
                     Progress.report ("runtime-width fallback for " ^ sail ^ ": " ^ fallback);
                     Error { reason; run_time_widths = true })))

let instance kind env fundef kids =
  let restore_terms = Library_terms.save_imports () and restore_types = Types.save_imports () in
  match translation (Instance (kind, kids)) env fundef with
  | Error reason -> (Terms.Refused reason, None)
  | Ok (d, term) ->
      let s = signature env fundef in
      let derived =
        List.exists (fun n ->
          let variables = tyvars_of_nexp n in
          List.exists (fun kid -> Ast_compare.KidSet.mem kid variables && not (nexp_identical n (nvar kid))) kids)
          (List.concat_map bit_widths (s.result :: List.map (fun p -> p.typ) s.parameters)) in
      let keep_terms = Library_terms.save_imports () and keep_types = Types.save_imports () in
      (match translation Plain env fundef with
       | Ok (original, plain) when kind = Terms.Holding && plain = term && not derived
                                  && original.equality = d.equality ->
           restore_terms (); restore_types (); (Terms.Invariant, None)
       | Ok _ | Error _ | (exception Run_time_widths) ->
           keep_terms (); keep_types ();
           (Terms.Instance (Terms.instance_name kind s.name s.width_kids (List.map string_of_kid kids)), Some d))


let constant_imports : (string, string list) Hashtbl.t = Hashtbl.create 64

let initialization initializers =
  Library_terms.restart_imports ();
  Types.restart_imports ();
  let terms, refused = List.partition_map (fun (id, typ, exp) ->
    Types.reset_widths ();
    Terms.begin_definition ();
    let ctx = Context.context ~parameters:[] ~sizes:[] () in
    let term = try Ok (Terms.register_initialization ctx id typ exp) with
      | Context.Unsupported reason | Naming.Unnamed reason -> Error reason
      | Types.Unsupported reason -> Error ("the type " ^ reason)
      | Type_error.Type_error (_, error) ->
          Error ("Sail's type checker: " ^ fst (Type_error.string_of_type_error error)) in
    match term with Ok term -> Stdlib.Either.Left term | Error reason -> Stdlib.Either.Right (id, reason))
    initializers in
  if refused <> [] then Error refused else
  let rec sequence = function
    | [] -> Library_terms.pure (G.Literal "()")
    | [term] -> term
    | term :: rest -> G.Sequence (term, sequence rest) in
  let body = sequence terms in
  let partial = List.exists (fun role -> List.mem role ["partial call"; "partial while"; "partial until"])
    (G.libraries body) in
  let body = if partial then Terms.partial_body body else body in
  let body = snd (Terms.resolve_definition [] body) in
  let name = "initialize_registers" in
  let carrier = if partial then "partial_machine" else "machine" in
  Types.use_state_core ();
  Terms.use_state_references body;
  Ok ("/// Evaluate the explicit register initializers in Sail declaration order.\n"
      ^ "/// Registers without a source initializer take their values from the incoming state.\n"
      ^ Graded.declaration_head "def" name (carrier ^ " unit")
      ^ equation ~width:Graded.line_width name body,
      Library_terms.imports_here () @ Types.imports_here ())

let constant ~environment pattern body =
  try
    Types.reset_widths ();
    Terms.begin_definition ();
    Library_terms.restart_imports ();
    Types.restart_imports ();
    let id = parameter_id pattern in
    let sail = string_of_id id in
    let name = Naming.definition sail in
    if Terms.effectful body then
      raise (Context.Unsupported "an effectful top-level initializer");
    (* The constant has the type that its uses have: the declared type of
       its pattern, an integer [ℤ] for [let Good : int = 3]. *)
    let declared = Type_check.typ_of_pat pattern in
    let ctx = Context.context ~parameters:[] ~sizes:[] () in
    let term = snd (Terms.resolve_definition [] (Terms.value_at ctx declared body)) in
    let env = Type_check.env_of body in
    let typ =
      if Context.is_integer env declared then begin
        let kind = Context.kind_of_typ env declared in
        Terms.note_constant_width environment id kind;
        kind_text kind
      end else Types.typ declared in
    Terms.note_constant_constructor id declared term;
    Terms.use_state_references term;
    Hashtbl.replace constant_imports sail (Library_terms.imports_here () @ Types.imports_here ());
    Ok (Documentation.block sail ^ Graded.declaration_head "def" name typ
      ^ equation ~width:Graded.line_width name term)
  with
  | Context.Unsupported reason -> Error reason
  | Types.Unsupported reason -> Error ("the type " ^ reason)
  | Naming.Unnamed reason -> Error reason
  | Type_error.Type_error (_, error) -> Error ("Sail's type checker: " ^ fst (Type_error.string_of_type_error error))
