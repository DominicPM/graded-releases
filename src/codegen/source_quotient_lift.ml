[@@@warning "+4"]

open Graded
open Kernel

type input = Projected of Source_quotient.t * term | Direct of term
type t = {source : term; law : thm; inputs : input list; result : term}

let variables lift = List.map (function Projected (_, variable) | Direct variable -> variable) lift.inputs

let find ?(world = World.intuitionistic) ?(dispatch = fun _ -> None) theory source =
  let signature = Theory.signature theory in
  let head, prefix = Syntax.strip_applications source in
  (* Only a constant head can be lifted. *)
  match[@warning "-4"] head with
  | Constant (symbol, _) when List.for_all (fun argument -> List.is_empty (free_variables argument)) prefix ->
      (try
         let recorded = match definition signature symbol.name with Some theorem -> theorem | None -> raise Exit in
         (* A specification records its predicate applied to the constant. *)
         let recorded = match conclusion recorded with
           | Application (Abstraction _, _, _) -> equality_modus_ponens (Conversion.beta_reduction (conclusion recorded)) recorded
           | _ -> recorded in
         let quantified, specialised = Logic.specialise_all_variables [] recorded in
         let left, result = Syntax.destruct_equation (conclusion specialised) in
         let generic, arguments = Syntax.strip_applications left in
         (match generic with Constant (other, _) when symbol_equal symbol other -> () | _ -> raise Exit);
         let theta = Syntax.type_match (type_of generic) (type_of head) [] in
         let specialised = instantiate_type_variables theta specialised in
         let quantified = List.map (instantiate theta) quantified in
         let arguments = List.map (instantiate theta) arguments and result = instantiate theta result in
         if List.length arguments < List.length prefix then raise Exit;
         let fixed = List.filteri (fun index _ -> index < List.length prefix) arguments in
         let rest = List.filteri (fun index _ -> index >= List.length prefix) arguments in
         if not (List.for_all is_variable fixed) then raise Exit;
         let substitution = List.map2 (fun value variable -> value, to_variable variable) prefix fixed in
         let specialised = instantiate_variables substitution specialised in
         let result = substitute substitution result in
         let inputs = List.map (fun argument -> match argument with
             | Application (projection, variable, _) when is_variable variable ->
                 (match Source_quotient.projection theory projection with
                  | Some quotient -> Projected (quotient, variable)
                  | None -> raise Exit)
             | variable when is_variable variable -> Direct variable
             | _ -> raise Exit) rest in
         (* The result computes as its instance operations do, as an
            ordinary definition's body is rewritten before planning. *)
         let specialised, result = match dispatch result with
           | Some conversion -> transitivity specialised conversion, Syntax.right_side (conclusion conversion)
           | None -> specialised, result in
         let lift = {source; law = specialised; inputs; result} in
         let variables = variables lift in
         let distinct = List.sort_uniq term_compare variables in
         let remaining = List.filter (fun variable -> not (List.exists (term_equal variable) fixed)) quantified in
         if List.length distinct <> List.length variables
            || List.length (List.sort_uniq term_compare fixed) <> List.length fixed
            || not (List.equal term_equal distinct (List.sort_uniq term_compare remaining))
            || not (List.exists (function Projected _ -> true | Direct _ -> false) inputs) then raise Exit;
         let law = Logic.generalise_list variables specialised in
         if not (Signature.admits signature law && List.is_empty (hypotheses law) && List.is_empty (context law)
                 && World.leq (grade law) world) then raise Exit;
         Some {lift with law}
       with Exit | Kernel.Refused _ | Refusal.Refused _ -> None)
  | _ -> None
