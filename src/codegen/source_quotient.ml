[@@@warning "+4"]

open Graded
open Kernel

type t = {
  declaration : Quotient.t;
  ty : simple_type;
  projection : term;
  relation : term;
  eq_iff : thm;
  represented : thm;
  cases : thm;
  induct : thm;
  lift : thm;
}

let find theory ty = match ty with
  | Type_variable _ -> None
  | Type_application (symbol, _, _) ->
      List.find_map (fun (declaration : Quotient.t) ->
          (* Only a type application can be this quotient. *)
          match[@warning "-4"] declaration.ty with
          | Type_application (declared, _, _) when symbol_equal symbol declared ->
              (try
                 let theta = Syntax.type_match declaration.ty ty [] in
                 let term = instantiate theta and theorem = instantiate_type_variables theta in
                 Some {declaration; ty; projection = term declaration.projection;
                   relation = term declaration.relation; eq_iff = theorem declaration.eq_iff;
                   represented = theorem declaration.represented; cases = theorem declaration.cases;
                   induct = theorem declaration.induct; lift = theorem declaration.lift}
               with Kernel.Refused _ | Refusal.Refused _ -> None)
          | _ -> None) (Theory.quotients theory)


let validate ?(world = World.intuitionistic) theory receipt =
  let refuse reason = Error [Problem.make Problem.QuotientEvidence reason] in
  let laws value = [value.eq_iff; value.represented; value.cases; value.induct; value.lift] in
  match find theory receipt.ty with
  | None -> refuse "the checked quotient declaration is no longer visible"
  | Some current ->
      let signature = Theory.signature theory and bound = world in
      let admitted theorem = Signature.admits signature theorem && List.is_empty (context theorem)
        && List.is_empty (hypotheses theorem) && World.leq (grade theorem) bound in
      if not (term_equal current.projection receipt.projection && term_equal current.relation receipt.relation
          && List.for_all2 Locale.equivalent_theorems (laws current) (laws receipt)) then
        refuse "the quotient's instantiated terms or laws have changed"
      else if not (List.for_all admitted (laws receipt)) then
        refuse "the quotient laws belong to another signature, exceed the selected world, or are not closed"
      else Ok ()

(* Only a constant is registered here. *)
let[@warning "-4"] projection theory constant = match constant with
  | Constant _ ->
      (match type_of constant with
       | Type_application (symbol, [_; quotient], _) when symbol_equal symbol Syntax.function_symbol ->
           Option.bind (find theory quotient) (fun found ->
               if term_equal found.projection constant then Some found else None)
       | _ -> None)
  | _ -> None
