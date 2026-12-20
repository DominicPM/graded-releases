open Typedtree

let unsupported loc reason =
  let p = loc.Location.loc_start in
  failwith (Printf.sprintf "%s:%d:%d: %s" p.pos_fname p.pos_lnum
              (p.pos_cnum - p.pos_bol) reason)

(* Keep applications distinct from atoms so argument parentheses and list
   delimiters are printed consistently for every supported construct. *)
type term = Atom of string | Apply of string * term list | List of term list

let apply name args = Apply (name, args)

let rec render = function
  | Atom s -> s
  | List entries -> "[" ^ String.concat "; " (List.map render entries) ^ "]"
  | Apply (name, args) -> String.concat " " (name :: List.map argument args)
and argument = function
  | Apply _ as t -> "(" ^ render t ^ ")"
  | t -> render t

let string_literal loc s =
  if String.exists (function ' '..'~' as c -> c = '"' || c = '\\' | _ -> true) s
  then unsupported loc "unsupported character in Graded string literal";
  Atom (Printf.sprintf "\"%s\"" s)

let signed digits = Atom (if digits.[0] = '-' then "(" ^ digits ^ ")" else digits)
let integer n = signed (string_of_int n)

let byte_string bytes =
  let printable c = c >= ' ' && c <= '~' && c <> '"' && c <> '\\' in
  if String.for_all printable bytes then
    apply "of_string" [Atom (Printf.sprintf "\"%s\"" bytes)]
  else
    let codes = List.init (String.length bytes) (fun i -> integer (Char.code bytes.[i])) in
    apply "of_list" [List codes]

let location loc =
  let p = loc.Location.loc_start in
  apply "mk_source_location"
    [byte_string p.pos_fname; integer p.pos_lnum; integer (p.pos_cnum - p.pos_bol)]

let constant loc value =
  let literal = match value with
    | Asttypes.Const_int x -> apply "Int" [integer x]
    | Const_int32 x -> apply "Int32" [signed (Int32.to_string x)]
    | Const_int64 x -> apply "Int64" [signed (Int64.to_string x)]
    | Const_nativeint x -> apply "NativeInt" [signed (Nativeint.to_string x)]
    | Const_char c -> apply "Character" [integer (Char.code c)]
    | Const_string (bytes, _, _) -> apply "String" [byte_string bytes]
    | Const_float _ -> unsupported loc "unsupported floating-point literal" in
  apply "constant_expression" [literal]

let local loc env id =
  let name = Ident.name id in
  match List.find_opt (fun x -> Ident.name x = name) env with
  | Some visible when Ident.same visible id -> apply "local_value" [string_literal loc name]
  | _ -> unsupported loc "unresolved or shadowed local identifier"

let label loc = function
  | Asttypes.Nolabel -> Atom "Unlabelled"
  | Labelled name -> apply "Labelled" [string_literal loc name]
  | Optional _ -> unsupported loc "optional parameter"

let unlabelled loc (name, x) =
  if Option.is_some name then unsupported loc "labelled tuple";
  x

let builtin loc desc =
  let path = Data_types.cstr_res_type_path desc in
  match desc.cstr_name, desc.cstr_tag, desc.cstr_arity with
  | "[]", Cstr_constant 0, 0 when Path.same path Predef.path_list -> `Nil
  | "::", Cstr_block 0, 2 when Path.same path Predef.path_list -> `Cons
  | "true", Cstr_constant 1, 0 when Path.same path Predef.path_bool -> `True
  | "false", Cstr_constant 0, 0 when Path.same path Predef.path_bool -> `False
  | _ -> unsupported loc "unsupported resolved constructor"

let rec pattern : type k. k general_pattern -> term = fun p ->
  if p.pat_attributes <> [] || p.pat_extra <> [] then unsupported p.pat_loc "annotated pattern";
  match p.pat_desc with
  | Tpat_any -> Atom "wildcard_pattern"
  | Tpat_var (_, name, _) -> apply "variable_pattern" [string_literal p.pat_loc name.txt]
  | Tpat_value p -> pattern (p :> Typedtree.pattern)
  | Tpat_or (left, right, None) -> apply "or_pattern" [pattern left; pattern right]
  | Tpat_alias (inner, _, name, _, _) ->
      apply "alias_pattern" [pattern inner; string_literal p.pat_loc name.txt]
  | Tpat_tuple ps ->
      apply "tuple_pattern" [List (List.map (fun x -> pattern (unlabelled p.pat_loc x)) ps)]
  | Tpat_construct (_, desc, ps, None) ->
      begin match builtin p.pat_loc desc, ps with
      | `Nil, [] -> Atom "nil_pattern"
      | `Cons, [h; t] -> apply "cons_pattern" [pattern h; pattern t]
      | _ -> unsupported p.pat_loc "unsupported constructor pattern"
      end
  | _ -> unsupported p.pat_loc "unsupported pattern"

let primitive loc field (prim : Primitive.description) =
  match field, prim.prim_name, prim.prim_arity with
  | "ref", "%makemutable", 1 -> "make_reference"
  | "!", "%field0", 1 -> "dereference"
  | "incr", "%incr", 1 -> "increment_reference"
  | "==", "%eq", 2 -> "physical_equal"
  | "=", "%equal", 2 -> "structural_equal"
  | "<", "%lessthan", 2 -> "structural_less"
  | ">", "%greaterthan", 2 -> "structural_greater"
  | "&&", "%sequand", 2 -> "sequential_and"
  | "||", "%sequor", 2 -> "sequential_or"
  | _ -> unsupported loc "unsupported Stdlib primitive"

let plain e =
  if e.exp_attributes <> [] || e.exp_extra <> [] then
    unsupported e.exp_loc "attributed or constrained expression"

let rec expression env e =
  plain e;
  let expr = expression env in
  match e.exp_desc with
  | Texp_constant value -> constant e.exp_loc value
  | Texp_ident (Pident id, _, _) -> local e.exp_loc env id
  | Texp_sequence (first, last) -> apply "sequence" [expr first; expr last]
  | Texp_let (flag, [b], body) -> bind env flag b (fun nested -> expression nested body)
  | Texp_ifthenelse (cond, yes, Some no) -> apply "if_then_else" [expr cond; expr yes; expr no]
  | Texp_tuple entries ->
      apply "unlabelled_tuple" [List (List.map (fun x -> expr (unlabelled e.exp_loc x)) entries)]
  | Texp_construct (_, desc, args) ->
      begin match builtin e.exp_loc desc, args with
      | `Nil, [] -> Atom "nil_expression"
      | `Cons, [h; t] -> apply "cons_expression" [expr h; expr t]
      | `True, [] -> Atom "true_expression"
      | `False, [] -> Atom "false_expression"
      | _ -> unsupported e.exp_loc "constructor arity"
      end
  | Texp_match (scrutinee, cases, [], _) ->
      apply "match_expression" [location e.exp_loc; expr scrutinee; List (List.map (case env) cases)]
  | Texp_function (params, body) -> apply "function_expression" [parameters env params body]
  | Texp_apply (fn, args) ->
      plain fn;
      let supplied = List.map (function
        | lbl, Arg arg -> lbl, expr arg
        | _, Omitted _ -> unsupported e.exp_loc "omitted argument") args in
      begin match fn.exp_desc with
      | Texp_ident (Pdot (Pident root, field), _, {val_kind = Val_prim prim; _})
        when Ident.persistent root && Ident.name root = "Stdlib" ->
          if List.length args <> prim.prim_arity ||
             List.exists (fun (lbl, _) -> lbl <> Asttypes.Nolabel) supplied
          then unsupported e.exp_loc "primitive requires saturated unlabelled operands";
          apply (primitive fn.exp_loc field prim) (List.map snd supplied)
      | _ -> apply "application" [expr fn; List (List.map (fun (lbl, arg) ->
          apply "supplied_argument" [label e.exp_loc lbl; arg]) supplied)]
      end
  | _ -> unsupported e.exp_loc "unsupported expression"
and case : type k. Ident.t list -> k case -> term = fun env c ->
  if c.c_cont <> None || c.c_guard <> None then unsupported c.c_lhs.pat_loc "guarded or effect case";
  apply "match_case" [pattern c.c_lhs; expression (pat_bound_idents c.c_lhs @ env) c.c_rhs]
and parameters env params body =
  match params with
  | [] ->
      begin match body with
      | Tfunction_body body -> apply "function_body" [expression env body]
      | Tfunction_cases {cases; loc; exp_extra = None; attributes = []; _} ->
          apply "function_cases" [location loc; List (List.map (case env) cases)]
      | Tfunction_cases {loc; _} -> unsupported loc "annotated function cases"
      end
  | {fp_kind = Tparam_pat p; fp_newtypes = []; fp_arg_label; fp_loc; _} :: rest ->
      apply "pattern_parameter" [label fp_loc fp_arg_label; location p.pat_loc; pattern p;
        parameters (pat_bound_idents p @ env) rest body]
  | p :: _ -> unsupported p.fp_loc "optional or locally abstract parameter"
and bind env flag b body =
  if b.vb_attributes <> [] then unsupported b.vb_loc "attributed binding";
  let p = pattern b.vb_pat in
  let nested = pat_bound_idents b.vb_pat @ env in
  let loc = location b.vb_pat.pat_loc in
  match flag, b.vb_pat.pat_desc, b.vb_expr.exp_desc with
  | Asttypes.Nonrecursive, _, _ -> apply "let_in" [loc; p; expression env b.vb_expr; body nested]
  | Recursive, Tpat_var (_, name, _), Texp_function _ ->
      apply "let_rec_in" [loc; string_literal b.vb_pat.pat_loc name.txt; expression nested b.vb_expr; body nested]
  | _ -> unsupported b.vb_loc "unsupported recursive binding"

let rec function_structure name env = function
  | [] ->
      begin match List.find_opt (fun id -> Ident.name id = name) env with
      | Some id -> local Location.none env id
      | None -> failwith ("unknown binding " ^ name)
      end
  | {str_desc = Tstr_attribute {attr_name = {txt = ("warning" | "ocaml.text"); _}; _}; _} :: items ->
      function_structure name env items
  | {str_desc = Tstr_value (flag, [({vb_expr = {exp_desc = Texp_function _; _};
                                     vb_pat = {pat_desc = Tpat_var _; _}; _} as b)]); _} :: items ->
      bind env flag b (fun nested -> function_structure name nested items)
  | item :: _ -> unsupported item.str_loc "expected a structure of function declarations"

let structure ~binding s =
  match binding, s.str_items with
  | None, [{str_desc = Tstr_eval (e, []); _}] -> render (expression [] e)
  | None, _ -> failwith "expected one closed evaluation item"
  | Some name, items -> render (function_structure name [] items)
