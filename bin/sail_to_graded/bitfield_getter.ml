open Libsail

open Ast

let argument_body = function
  | FD_aux (FD_function (_, _, [FCL_aux (FCL_funcl (_, Pat_aux (Pat_exp (P_aux (P_id argument, _), body), _)), _)]), _) ->
      Some (argument, body)
  | _ -> None
