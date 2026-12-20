[@@@warning "+4"]

open Kernel
open Syntax
open Conversion

type t = { combinator : term; definition : thm; value : term; variable : term; body : term }

(* [⊢ c = λa f. f a] for the constant [c] itself, with distinct binders. *)
let supplies signature world (symbol : constant symbol) =
  match definition signature symbol.name with
  | None -> None
  | Some theorem ->
      let shaped =
        Signature.admits signature theorem && List.is_empty (hypotheses theorem) && List.is_empty (context theorem)
        && World.leq (grade theorem) world
        && is_equation (conclusion theorem)
        (* Only this exact shape is a local-definition combinator. *)
        && match[@warning "-4"] destruct_equation (conclusion theorem) with
        | Constant (defined, _), Abstraction (value, Abstraction (function_, Application (applied, argument, _), _), _) ->
            symbol_equal defined symbol && not (term_equal (var_term value) (var_term function_))
            && term_equal applied (var_term function_) && term_equal argument (var_term value)
        | _ -> false in
      if shaped then Some theorem else None

let recognise ?(world = World.intuitionistic) signature term =
  (* Only this exact shape is a local definition. *)
  match[@warning "-4"] term with
  | Application (Application ((Constant (symbol, _) as combinator), value, _), Abstraction (variable, body, _), _) ->
      Option.map (fun definition -> { combinator; definition; value; variable = var_term variable; body }) (supplies signature world symbol)
  | _ -> None

let term local = make_applications (local.combinator, [ local.value; make_abstraction (local.variable, local.body) ])

(* [⊢ c v (λx. b) = b[v/x]], beta-normal. *)
let step signature term =
  match recognise signature term with
  | None -> Refusal.refuse "not a local definition"
  | Some local ->
      then_conversion (operator_conversion (operator_conversion (Rewrite.top_rewrite_conversion local.definition)))
        beta_normalise_conversion term

let unfold signature = top_depth_conversion (step signature)
