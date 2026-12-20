[@@@warning "+4"]

(** The handler of [register smtlib_vocabulary]; see the interface. *)

open Kernel

let name = "smtlib_vocabulary"

let roles : Registration_handler.role list = [
  {role = "less"; description = "the decision of <, of type α → α → B"; required = true};
  {role = "less_equal"; description = "the decision of ≤, of type α → α → B"; required = true};
  {role = "equal"; description = "the decision of =, of type α → α → B"; required = true};
  {role = "lift"; description = "the proposition of a truth value, of type B → prop"; required = true};
  {role = "drop"; description = "the classical truth value of a proposition, of type prop → B"; required = true};
]

let decisions = ["less"; "less_equal"; "equal"]

let laws = decisions @ ["lift_true"; "lift_false"; "drop"]

(* What each law states, for a diagnostic. *)
let law_shape = function
  | "less" -> "(less x y = t) ⇔ x < y"
  | "less_equal" -> "(less_equal x y = t) ⇔ x ≤ y"
  | "equal" -> "(equal x y = t) ⇔ x = y"
  | "lift_true" -> "lift t = ⊤"
  | "lift_false" -> "lift f = ⊥"
  | _ -> "lift (drop p) ⇔ p"

let fail message = Refusal.refuse ("register " ^ name ^ ": " ^ message)

(* The constant a term applies, if it applies one. *)
let head term = Option.map fst (Syntax.as_constant (fst (Syntax.strip_applications term)))

(* The truth values' type, after checking each term's type by its role. *)
let truth_values ~show ~show_type terms =
  let term role = List.assoc role terms in
  let arrow = Syntax.as_function_type in
  let refuse role expected =
    fail (Printf.sprintf "%s = %s must have type %s, not %s" role (show (term role)) expected
            (show_type (type_of (term role)))) in
  let truth = match arrow (type_of (term "lift")) with
    | Some (truth, codomain) when type_equal codomain prop_type -> truth
    | Some _ | None -> refuse "lift" "B → prop" in
  (match arrow (type_of (term "drop")) with
   | Some (domain, codomain) when type_equal domain prop_type && type_equal codomain truth -> ()
   | Some _ | None -> refuse "drop" ("prop → " ^ show_type truth));
  List.iter (fun role ->
      match Option.bind (arrow (type_of (term role))) (fun (left, rest) ->
          Option.map (fun (right, codomain) -> left, right, codomain) (arrow rest)) with
      | Some (left, right, codomain) when type_equal left right && type_equal codomain truth -> ()
      | Some _ | None -> refuse role ("α → α → " ^ show_type truth)) decisions;
  truth

(* The two variables a law quantifies that end an application, in order. *)
let last_two bound arguments =
  match List.rev arguments with
  | y :: x :: _ when is_variable x && is_variable y && not (alpha_equal x y)
                     && Syntax.term_member x bound && Syntax.term_member y bound -> Some (x, y)
  | _ -> None

(* The role of a law by the shape of its statement, with the truth value a
   decision's law compares with, or why it has none of the shapes. *)
let place ~show terms theorem =
  let statement = conclusion theorem in
  let bound, body = Syntax.strip_forall statement in
  let is role term = head term = head (List.assoc role terms) in
  let none () =
    Error (Printf.sprintf "the fact %s is none of its laws: %s" (show statement)
             (String.concat "; " (List.map law_shape laws))) in
  match Syntax.as_equation body with
  | None -> none ()
  | Some (left, right) ->
      match Syntax.as_equation left with
      | Some (decided, truth) when type_equal (type_of left) prop_type ->
          let decision, arguments = Syntax.strip_applications decided in
          (match List.find_opt (fun role -> is role decision) decisions,
                 last_two bound arguments with
           | None, _ ->
               Error (Printf.sprintf "the fact %s decides by %s, which is none of the decisions %s"
                        (show statement) (show decision) (String.concat ", " decisions))
           | Some role, None ->
               Error (Printf.sprintf "the law of %s must state %s for variables x and y, not %s" role
                        (law_shape role) (show statement))
           | Some role, Some (x, y) ->
               let related = match role with
                 | "equal" ->
                     (match Syntax.as_equation right with
                      | Some (x', y') -> alpha_equal x x' && alpha_equal y y'
                      | None -> false)
                 | _ ->
                     (match last_two bound (snd (Syntax.strip_applications right)) with
                      | Some (x', y') -> alpha_equal x x' && alpha_equal y y'
                      | None -> false) in
               if related then Ok (role, Some truth)
               else Error (Printf.sprintf "the law of %s must state %s, not %s" role (law_shape role)
                             (show statement)))
      | Some _ | None ->
          match Syntax.strip_applications left with
          | lift, [argument] when is "lift" lift ->
              if alpha_equal right Syntax.truth_term && not (is_variable argument) then Ok ("lift_true", Some argument)
              else if alpha_equal right Syntax.falsity_term && not (is_variable argument) then Ok ("lift_false", None)
              else (match Syntax.strip_applications argument with
                  | drop, [p] when is "drop" drop && is_variable p && alpha_equal p right
                                   && Syntax.term_member p bound -> Ok ("drop", None)
                  | _ -> none ())
          | _ -> none ()

let accept environment ~scope ~parameters:_ ~terms ~facts =
  let syntax = Environment.syntax environment in
  let show term = Printer.string_of_term_in (Printer.options syntax) scope term in
  let show_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
  ignore (truth_values ~show ~show_type terms);
  (* A fact that conjoins laws, as a function's equations do, gives each. *)
  let placed = List.map (fun theorem ->
      match place ~show terms theorem with
      | Ok (role, truth) -> role, truth, theorem
      | Error message -> fail message) (List.concat_map Logic.conjuncts facts) in
  List.iteri (fun index (role, _, _) ->
      if List.exists (fun (other, _, _) -> other = role) (List.filteri (fun earlier _ -> earlier < index) placed) then
        fail (Printf.sprintf "two facts are given for the law %s" role)) placed;
  let law role = match List.find_opt (fun (other, _, _) -> other = role) placed with
    | Some (_, truth, theorem) -> truth, theorem
    | None -> fail (Printf.sprintf "no fact given is the law %s, %s" role (law_shape role)) in
  let truth = match fst (law "lift_true") with
    | Some truth -> truth
    | None -> Internal_error.violated "Smtlib_registration: the law lift_true has its truth value" in
  List.iter (fun role ->
      match fst (law role) with
      | Some compared when alpha_equal compared truth -> ()
      | Some compared ->
          fail (Printf.sprintf "the law of %s compares with %s, not with %s, which lift takes to ⊤" role
                  (show compared) (show truth))
      | None -> Internal_error.violated "Smtlib_registration: a decision's law has its truth value") decisions;
  let ordered = List.map (fun (role : Registration_handler.role) -> role.role, List.assoc role.role terms) roles in
  ({terms = ordered; facts = List.map (fun role -> role, snd (law role)) laws} : Derivation_registry.bindings)
