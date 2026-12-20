(** Maximal sharing of terms; see the interface. *)

[@@@warning "+4"]

open Kernel

type t = term Term_table.t

let create () = Term_table.create 64

(** A pending node: an application awaiting its function or its argument,
    or an abstraction awaiting its body, with the parts already shared. *)
type frame =
  | Function of term * term
  | Argument of term * term
  | Binder of term * term
  | Body of term * term

(* A subterm found in the table is replaced whole; one that is not is
   rebuilt from its shared parts, physically unchanged where they are, and
   becomes the canonical node of its structure. The worklist keeps the call
   stack constant however deeply the term nests. *)
let term table root =
  let rec visit tm stack =
    Work_budget.step ();
    match Term_table.find_opt table tm with
    | Some shared -> deliver shared stack
    | None ->
        match tm with
        | Variable _ | Constant _ -> enter tm stack
        | Application (f, x, _) -> visit f (Function (tm, x) :: stack)
        | Abstraction (v, body, _) -> visit (var_term v) (Binder (tm, body) :: stack)
  and enter shared stack =
    Term_table.replace table shared shared;
    deliver shared stack
  and deliver shared = function
    | [] -> shared
    | Function (original, x) :: stack -> visit x (Argument (original, shared) :: stack)
    | Binder (original, body) :: stack -> visit body (Body (original, shared) :: stack)
    | Argument (original, f) :: stack ->
        (match original with
         | Application (f0, x0, _) when f == f0 && shared == x0 -> enter original stack
         | Variable _ | Constant _ | Application _ | Abstraction _ -> enter (make_application (f, shared)) stack)
    | Body (original, v) :: stack ->
        (match original with
         | Abstraction (v0, body0, _) when to_variable v == v0 && shared == body0 -> enter original stack
         | Variable _ | Constant _ | Application _ | Abstraction _ -> enter (make_abstraction (v, shared)) stack) in
  visit root []
