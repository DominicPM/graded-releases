[@@@warning "+4"]

open Graded
open Kernel
open Syntax

type t = {source_type : simple_type; constructors : term list; exhaustion : thm}
let source_type view = view.source_type
let constructors view = view.constructors
let exhaustion view = view.exhaustion

let check ~control ~world theory view =
  Search_control.observe control @@ fun () ->
  let refuse message = Error [Problem.make Problem.ConstructorCoverage message] in
  let signature = Theory.signature theory and bound = world in
  let allowed term = Signature.admits_term signature term && free_variables term = []
    && World.leq (term_support term) bound in
  let rec result_type ty =
    Search_control.step control;
    (* Only a function type has a result to descend into. *)
    match[@warning "-4"] ty with
    | Type_application (symbol, [_; result], _) when symbol_equal symbol function_symbol -> result_type result
    | _ -> ty in
  let theorem = view.exhaustion in
  if not (Signature.admits_type signature view.source_type && World.leq (type_support view.source_type) bound) then
    refuse "source type is unavailable in the selected signature or world"
  else if view.constructors = [] ||
          List.length (List.sort_uniq term_compare view.constructors) <> List.length view.constructors ||
          not (List.for_all (fun c -> is_constant c && allowed c && type_equal (result_type (type_of c)) view.source_type)
                 view.constructors) then
    refuse "constructors must be distinct, closed constants returning the source type"
  else if not (Signature.admits signature theorem && hypotheses theorem = [] && context theorem = [] &&
               World.leq (grade theorem) bound) then
    refuse "exhaustion evidence must be closed and admitted in the selected signature and world"
  else if Constructor_coverage.matches ~control view.source_type view.constructors theorem then Ok ()
  else refuse "exhaustion does not cover exactly the presented constructors"

let make ?control ?(world = World.intuitionistic) theory ~source_type ~constructors ~exhaustion =
  let control = Search_control.resolve control in
  let view = {source_type; constructors; exhaustion} in
  Result.map (fun () -> view) (check ~control ~world theory view)
let validate ?control ?(world = World.intuitionistic) theory view =
  check ~control:(Search_control.resolve control) ~world theory view
