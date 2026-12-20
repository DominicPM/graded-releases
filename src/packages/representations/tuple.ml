[@@@warning "+4"]

(** Right-nested tuples over binary products; see the interface. *)
module type S = Tuple_intf.S

module Make (P : Product_representation.S) = struct
  open Kernel
  open Syntax
  open Conversion

  module Product = P

  (** The kernel identity of a constant term. *)
  let[@warning "-4"] symbol_of = function
    | Constant (symbol, _) -> symbol
    | _ -> Internal_error.violated "Tuple: a product representation's operation is not a constant"

  let product_symbol = match P.prod_ty with
    | Type_application (symbol, _, _) -> symbol
    | Type_variable _ -> Internal_error.violated "Tuple: a product representation's type is a type variable"

  let pair_symbol = symbol_of P.pair_tm

  let fst_symbol = symbol_of P.fst_tm

  let snd_symbol = symbol_of P.snd_tm

  let[@warning "-4"] is_constant symbol = function Constant (other, _) -> symbol_equal symbol other | _ -> false

  let product_type = P.mk_product_type

  (* Only a product type can be taken apart. *)
  let[@warning "-4"] dest_product_type = function
    | Type_application (symbol, [ a; b ], _) when symbol_equal symbol product_symbol -> (a, b)
    | _ -> Refusal.refuse "dest_product_type: the type is not a product"

  let mk_pair = P.mk_pair

  let mk_fst t =
    let a, b = dest_product_type (type_of t) in
    make_application (at_type P.fst_tm (make_function_type (product_type a b, a)), t)

  let mk_snd t =
    let a, b = dest_product_type (type_of t) in
    make_application (at_type P.snd_tm (make_function_type (product_type a b, b)), t)

  let rec tuple_type = function
    | [] -> invalid_arg "tuple_type: no components"
    | [ ty ] -> ty
    | ty :: rest -> product_type ty (tuple_type rest)

  let rec tuple = function
    | [] -> invalid_arg "tuple: no components"
    | [ x ] -> x
    | x :: rest -> mk_pair x (tuple rest)

  let rec project count index t =
    if count < 1 || index < 0 || index >= count then invalid_arg "project: no such component"
    else if count = 1 then t
    else if index = 0 then mk_fst t
    else project (count - 1) (index - 1) (mk_snd t)

  let rec projections count t =
    if count < 1 then invalid_arg "projections: no components"
    else if count = 1 then [ t ]
    else mk_fst t :: projections (count - 1) (mk_snd t)

  let rec tuple_eta count t =
    if count < 1 then invalid_arg "tuple_eta: no components"
    else if count = 1 then reflexive t
    else
      let inner = tuple_eta (count - 1) (mk_snd t) in
      let a, b = dest_product_type (type_of t) in
      let pair_first = make_application (at_type P.pair_tm (make_function_type (a, make_function_type (b, product_type a b))), mk_fst t) in
      transitivity (apply_to_term pair_first inner) (Logic.specialise_matching t P.pair_eta)

  let rec tuple_congr = function
    | [] -> invalid_arg "tuple_congr: no components"
    | [ e ] -> e
    | e :: rest ->
        let rest = tuple_congr rest in
        let x = left_side (conclusion e) and y = left_side (conclusion rest) in
        let a = type_of x and b = type_of y in
        let pair = at_type P.pair_tm (make_function_type (a, make_function_type (b, product_type a b))) in
        application_congruence (apply_to_term pair e) rest

  let rec projection_conversion term =
    (* Only a projection is rewritten. *)
    match[@warning "-4"] term with
    | Application (projection, _, _) when is_constant fst_symbol projection || is_constant snd_symbol projection ->
        let inner = operand_conversion projection_conversion term in
        (match strip_applications (operand (right_side (conclusion inner))) with
         | pair, [ a; b ] when is_constant pair_symbol pair ->
             let law = if is_constant fst_symbol projection then P.fst_pair else P.snd_pair in
             transitivity inner (Logic.specialise_matching_list [ a; b ] law)
         | _ -> inner)
    | _ -> reflexive term

  let rewrites = [ P.fst_pair; P.snd_pair; P.pair_inj_eq ]
end
