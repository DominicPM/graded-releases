[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module Table = Graded_solvers.Smt_engine.Logic.SMT.Terms.Table
module Operator = Graded_solvers.Smt_engine.Logic.SMT.Terms.Operator

let refuse message = Refusal.refuse ("smt: " ^ message)

let walk ~control ~quotation ~term ~node ~unequal a j result =
  let target = term result and at_index = term j in
  let descriptor at = match Smt_terms.array quotation (type_of (term at)) with
    | Some descriptor -> descriptor
    | None -> refuse "a rewritten read's array has no arrays descriptor" in
  (* [proof] is [⊢ start = read], [read] the read of the array at [at] at
     the index. A store's array lies below it in the table, so the walk
     ends. *)
  let rec down at proof =
    let read = Syntax.right_side (conclusion proof) in
    if alpha_equal read target then proof
    else
      let reached law =
        let proof = transitivity proof law in
        if alpha_equal (Syntax.right_side (conclusion proof)) target then proof
        else refuse "a rewritten read reads another value than its step's result" in
      match[@warning "-4"] node at with
      | {Table.operator = Operator.Store; arguments = [b; i; _]; _} ->
          let b = Smt_terms.index b and i = Smt_terms.index i in
          if i = j then reached (Array_solver.read_same ~control (descriptor at) read)
          else if b >= at then refuse "a rewritten read's store is not below its array"
          else (match unequal i j with
              | Some apart ->
                  let guarded = Array_solver.read_other ~control (descriptor at) read in
                  let passed = Logic.modus_ponens guarded apart in
                  down b (transitivity proof passed)
              | None -> refuse "a rewritten read passes a store at an index not proved different")
      | {Table.operator = Operator.ConstantArray _; arguments = [_]; _} ->
          reached (match term at with
              | Abstraction _ -> Conversion.beta_conversion read
              | Variable _ | Constant _ | Application _ ->
                  Array_solver.read_constant ~control (descriptor at) read)
      | _ -> refuse "a rewritten read stops short of its step's result" in
  down a (reflexivity (make_application (term a, at_index)))
