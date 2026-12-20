open Libsail
open Ast
open Ast_util

(* The interpreter and Lem bindings agree on these pure operations. Only
   the nonnegative indices of integer slices are evaluated here. *)
let bindings =
  [ "get_slice_int", "get_slice_int"; "uint", "uint"; "eq_int", "eq";
    "dec_str", "dec_str"; "concat_str", "stringAppend";
    "sub_int", "integerMinus"; "zeros", "zeros"; "zero_extend", "zero_extend";
    "eq_list", "eq_vec"; "and_vec", "and_vec"; "not_vec", "not_vec";
    "subrange", "subrange_vec_dec"; "append", "concat_vec";
    "gteq", "gteq"; "and_bool", "and_bool" ]

let limit = 4096

let small_index n =
  Big_int.greater_equal n Big_int.zero && Big_int.less_equal n (Big_int.of_int limit)

let small_scalar = function
  | V_int n -> String.length (Big_int.to_string n) <= limit
  | V_bitvector bits -> List.compare_length_with bits limit <= 0
  | V_string text -> String.length text <= limit
  | V_bool _ | V_unit | V_member _ -> true
  | _ -> false

let rec remaining_size budget value =
  if budget <= 0 then 0 else
  let budget = budget - 1 in
  match value with
  | V_record fields ->
      List.fold_left (fun remaining (_, value) -> remaining_size remaining value) budget fields
  | V_ctor (_, fields) | V_tuple fields | V_vector fields | V_list fields ->
      List.fold_left remaining_size budget fields
  | V_bitvector bits -> budget - List.length bits
  | V_string text -> budget - String.length text
  | value -> if small_scalar value then budget else 0

let primops =
  List.fold_left (fun result (interpreter, _) ->
    match Value.StringMap.find_opt interpreter !Value.primops with
    | None -> result
    | Some evaluate ->
        let bounded arguments =
          let safe_indices = match interpreter, arguments with
            | "get_slice_int", [V_int width; V_int _; V_int offset] ->
                small_index width && small_index offset
            | "zeros", [V_int width] -> small_index width
            | "zero_extend", [V_bitvector _; V_int width] -> small_index width
            | "subrange", [V_bitvector _; V_int high; V_int low] ->
                small_index high && small_index low
            | ("get_slice_int" | "zeros" | "zero_extend" | "subrange"), _ -> false
            | _ -> true in
          if not (safe_indices && List.for_all small_scalar arguments) then
            failwith "initializer primitive argument exceeds the static bound";
          let value = evaluate arguments in
          if not (small_scalar value) then failwith "initializer primitive result exceeds the static bound";
          value in
        Value.StringMap.add interpreter bounded result) Value.StringMap.empty bindings

let admits_call env ~pure id =
  let open Type_check.Env in
  if is_outcome id env then false
  else if is_extern id env "interpreter" then
    pure id && is_extern id env "lem"
    && List.mem (get_extern id env "interpreter", get_extern id env "lem") bindings
  else not (is_extern id env "lem")

(* The evaluator bounds each literal before letting Sail interpret it. *)
let admits_literal (L_aux (literal, _)) =
  match literal with
  | L_string text -> small_scalar (V_string text)
  | L_num n -> small_scalar (V_int n)
  | L_bin digits -> List.compare_length_with digits limit <= 0
  | L_hex digits -> List.compare_length_with digits (limit / 4) <= 0
  | L_true | L_false | L_unit -> true
  | _ -> false

let rec admits_pattern (P_aux (pattern, _)) =
  match pattern with
  | P_id _ | P_wild -> true
  | P_lit literal -> admits_literal literal
  | P_typ (_, pattern) -> admits_pattern pattern
  | P_app (_, patterns) | P_tuple patterns -> List.for_all admits_pattern patterns
  | _ -> false

let admits_node ~call (E_aux (aux, _) as exp) =
  let arm (Pat_aux (pattern, _)) =
    match pattern with
    | Pat_exp (pattern, _) | Pat_when (pattern, _, _) -> admits_pattern pattern in
  match aux with
  | E_lit literal -> admits_literal literal
  | E_id id ->
      (match Type_check.Env.lookup_id id (Type_check.env_of exp) with
       | Local _ | Enum _ -> true
       | _ -> false)
  | E_sizeof (Nexp_aux (Nexp_constant n, _)) -> small_index n
  | E_app (id, _) -> call id
  | E_block _ | E_tuple _ | E_vector _ | E_list _
  | E_typ _ | E_internal_return _ | E_return _ | E_field _
  | E_internal_assume _ | E_struct _ | E_struct_update _ | E_assert _ | E_if _ -> true
  | E_match (_, arms) -> List.for_all arm arms
  | E_let (pattern, _, _) | E_internal_plet (pattern, _, _) -> admits_pattern pattern
  | _ -> false

type bitfield_operation = Word | Ranges of (int * int) list

let bitfield_operations bitfields =
  List.fold_left (fun operations (owner, fields) ->
    let operations =
      operations
      |> Ast_compare.Bindings.add (mk_id ("Mk_" ^ owner)) Word
      |> Ast_compare.Bindings.add (mk_id ("_get_" ^ owner ^ "_bits")) Word in
    List.fold_left (fun operations (field, ranges) ->
      Ast_compare.Bindings.add (mk_id ("_get_" ^ owner ^ "_" ^ field)) (Ranges ranges)
        operations) operations fields) Ast_compare.Bindings.empty bitfields

(* The checked rewrites represent bitfields as words. Interpret their
   generated operations using the same source-ordered ranges as emission.
   Bind the operand once even when a field consists of several ranges. *)
let source_expression environment ~pure ~library_ones bitfields =
  let call = admits_call environment ~pure in
  let subrange = mk_id "subrange_bits" and concatenate = mk_id "bitvector_concat" in
  let zeros = mk_id "sail_zeros" and complement = mk_id "not_vec" in
  let primitive id interpreter lem =
    Type_check.Env.is_extern id environment "interpreter"
    && call id
    && Type_check.Env.get_extern id environment "interpreter" = interpreter
    && Type_check.Env.get_extern id environment "lem" = lem in
  let slices = primitive subrange "subrange" "subrange_vec_dec" in
  let concatenation = primitive concatenate "append" "concat_vec" in
  let fill_ones = library_ones && primitive zeros "zeros" "zeros"
    && primitive complement "not_vec" "not_vec" in
  let width exp =
    let env = Type_check.env_of exp in
    let typ = Type_check.Env.expand_synonyms env (Type_check.typ_of exp) in
    Option.bind (Type_check.destruct_bitvector env typ) (fun n ->
      match get_nexp_constant (nexp_simp (Type_check.Env.expand_nexp_synonyms env n)) with
      | Some width when small_index width -> Some (Big_int.to_int width)
      | _ -> None) in
  let layout exp operation word =
    match width word, width exp, operation with
    | Some width, Some result, Word when width = result -> word
    | Some width, Some result, Ranges ((first :: rest) as ranges)
      when slices && (rest = [] || concatenation)
        && List.for_all (fun (high, low) -> 0 <= low && low <= high && high < width) ranges
        && List.fold_left (fun size (high, low) -> size + (high - low + 1)) 0 ranges = result ->
        let E_aux (_, (loc, annotation)) = exp in
        let environment = Type_check.env_of exp in
        let word_type = Type_check.typ_of word in
        let argument = mk_id "graded#bitfield_word" in
        let inner = Type_check.Env.add_local argument (Immutable, word_type) environment in
        let typed typ aux = E_aux (aux, (loc, Type_check.mk_tannot inner typ)) in
        let integer n = typed (atom_typ (nint n)) (E_lit (mk_lit (L_num (Big_int.of_int n)))) in
        let bits n = bitvector_typ (nint n) in
        let slice (high, low) =
          let size = high - low + 1 in
          let term = typed (bits size)
            (E_app (subrange, [typed word_type (E_id argument); integer high; integer low])) in
          size, term in
        let _, body = List.fold_left (fun (size, value) range ->
          let slice_size, slice = slice range in
          let size = size + slice_size in
          size, typed (bits size) (E_app (concatenate, [value; slice]))) (slice first) rest in
        let pattern = P_aux (P_id argument, (loc, Type_check.mk_tannot environment word_type)) in
        E_aux (E_let (pattern, word, body), (loc, annotation))
    | _ -> exp in
  (* Make unsupported operations abort only when reached. An assertion
     failure stops the interpreter before the blocked expression and
     cannot be caught as a Sail exception. The enclosing block preserves
     the type of the original expression. *)
  let stop (E_aux (aux, (loc, annotation)) as exp) =
    let env = Type_check.env_of exp in
    let typed typ aux = E_aux (aux, (loc, Type_check.mk_tannot env typ)) in
    let reason = match aux with
      | E_app (id, _) | E_id id -> "unsupported operation " ^ string_of_id id
      | _ -> "unsupported expression" in
    let test = typed bool_typ (E_lit (mk_lit L_false)) in
    let message = typed string_typ (E_lit (mk_lit (L_string reason))) in
    E_aux (E_block [typed unit_typ (E_assert (test, message)); exp], (loc, annotation)) in
  (* The source interpreter takes ordinary lets in place of the
     sequencing syntax inserted for monadic code generation. *)
  Rewriter.fold_exp { Rewriter.id_exp_alg with
    e_aux = (fun (aux, annot) ->
      let exp = E_aux (aux, annot) in
      if not (admits_node ~call exp) then stop exp else
      match aux with
      | E_internal_plet (pattern, rhs, body) -> E_aux (E_let (pattern, rhs, body), annot)
      | E_internal_return inner -> inner
      | E_app (id, [size]) when fill_ones && string_of_id id = "sail_ones" ->
          (* This library wrapper is absent from the translated model. *)
          E_aux (E_app (complement, [E_aux (E_app (zeros, [size]), annot)]), annot)
      | E_app (id, [word]) ->
          (match Ast_compare.Bindings.find_opt id bitfields with
           | Some operation -> layout exp operation word
           | None -> exp)
      | _ -> exp) }

let rec expression_of_value = function
  | V_member id -> mk_exp (E_id id)
  | V_ctor (id, arguments) -> mk_exp (E_app (id, List.map expression_of_value arguments))
  | V_record fields ->
      let field (id, value) = FE_aux (FE_fexp (id, expression_of_value value), no_annot) in
      mk_exp (E_struct (SN_anon, List.map field fields))
  | V_tuple values -> mk_exp (E_tuple (List.map expression_of_value values))
  | V_vector values -> mk_exp (E_vector (List.map expression_of_value values))
  | V_list values -> mk_exp (E_list (List.map expression_of_value values))
  | scalar -> Constant_fold.exp_of_value scalar

let rec binding (P_aux (pattern, _)) =
  match pattern with
  | P_id id -> Some id
  | P_typ (_, inner) | P_var (inner, _) -> binding inner
  | _ -> None

let prepare environment ~pure ~dependencies ~bitfields ~library_ones functions =
  let ones = mk_id "sail_ones" in
  let library_ones = library_ones
    && not (List.exists (fun f -> Ast_compare.Id.compare (id_of_fundef f) ones = 0) functions) in
  let source_expression =
    source_expression environment ~pure ~library_ones (bitfield_operations bitfields) in
  let state = lazy (
    let defs = List.filter_map (fun (FD_aux (FD_function (recursion, typ, clauses), annotation) as fundef) ->
      let name = string_of_id (id_of_fundef fundef) in
      if String.starts_with ~prefix:"undefined_" name then None else
      if List.for_all (fun (FCL_aux (FCL_funcl (_, Pat_aux (pat, _)), _)) -> match pat with
          | Pat_exp (pattern, _) | Pat_when (pattern, _, _) -> admits_pattern pattern) clauses then begin
        let clauses = List.map (fun (FCL_aux (FCL_funcl (id, Pat_aux (pat, pat_annotation)), annot)) ->
          let pat = match pat with
            | Pat_exp (pattern, body) -> Pat_exp (pattern, source_expression body)
            | Pat_when (pattern, guard, body) ->
                Pat_when (pattern, source_expression guard, source_expression body) in
          FCL_aux (FCL_funcl (id, Pat_aux (pat, pat_annotation)), annot)) clauses in
        let function_ = FD_aux (FD_function (recursion, typ, clauses), annotation) in
        Some (DEF_aux (DEF_fundef function_, mk_def_annot Parse_ast.Unknown environment))
      end
      else None) functions in
    Interpreter.initial_state ~registers:false ~fold_target:"lem"
      { Ast_defs.defs; comments = [] } environment primops) in
  let rec run refusal remaining frame =
    if remaining = 0 then refusal "step limit reached" else
    match frame with
    | Interpreter.Done (_, value) when remaining_size limit value > 0 -> Some value
    | Interpreter.Done _ -> refusal "unsupported or oversized result"
    | Interpreter.Step _ -> run refusal (remaining - 1) (Interpreter.eval_frame frame)
    | Interpreter.Fail (_, _, _, _, reason) -> refusal reason
    | Interpreter.Effect_request _ -> refusal "environment interaction"
    | Interpreter.Break _ -> refusal "interpreter breakpoint" in
  let globals = ref Ast_compare.Bindings.empty in
  let pending = ref [] in
  let evaluate ?name exp =
    let refusal reason =
      if !Progress.enabled then
        Option.iter (fun name -> Progress.report ("static initializer " ^ string_of_id name ^ ": " ^ reason)) name;
      None in
    try
      let locals, initial = Lazy.force state in
      let state = locals, { initial with Interpreter.letbinds = !globals } in
      run refusal limit (Interpreter.Step (lazy "", state, Interpreter.Monad.pure (source_expression exp), []))
    with
    | Failure reason | Invalid_argument reason -> refusal reason
    | Not_found -> refusal "binding unavailable during static evaluation"
    | Type_error.Type_error _ -> refusal "type error during static evaluation" in
  let remember name =
    Option.iter (fun value -> globals := Ast_compare.Bindings.add name value !globals) in
  fun ~reduce pattern exp ->
    (* Interactive mode gives the interpreter access to its own primops. *)
    if !Interactive.opt_interactive then None
    else match binding pattern with
    | None -> None
    | Some name when not reduce ->
        pending := (name, exp) :: !pending;
        None
    | Some name ->
        let needed = dependencies name in
        let earlier, rest = List.partition (fun (name, _) -> Ast_compare.IdSet.mem name needed) !pending in
        pending := rest;
        List.iter (fun (name, exp) -> remember name (evaluate ~name exp)) (List.rev earlier);
        let value = evaluate ~name exp in
        remember name value;
        try Option.map (fun value ->
          Type_check.check_exp (Type_check.env_of exp) (expression_of_value value) (Type_check.typ_of exp))
          value
        with Failure _ | Invalid_argument _ | Not_found | Type_error.Type_error _ -> None
