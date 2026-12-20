open Libsail

open Ast
open Ast_util

let fundef clauses = match mk_fundef clauses with
  | DEF_aux (DEF_fundef f, _) -> f
  | _ -> assert false

let () =
  let name = mk_id "_get_Type_field" and argument = mk_id "value" in
  let body = mk_id_exp argument in
  let good = mk_funcl name (mk_pat (P_id argument)) body in
  let wildcard = mk_funcl name (mk_pat P_wild) body in
  let guard = match good with
    | FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (pat, rhs), _)), ann) ->
        FCL_aux (FCL_funcl (id, mk_pexp (Pat_when (pat, mk_lit_exp L_true, rhs))), ann)
    | _ -> assert false in
  assert (Option.is_some (Bitfield_getter.argument_body (fundef [good])));
  assert (Option.is_none (Bitfield_getter.argument_body (fundef [wildcard])));
  assert (Option.is_none (Bitfield_getter.argument_body (fundef [guard])));
  assert (Option.is_none (Bitfield_getter.argument_body (fundef [good; good])))
