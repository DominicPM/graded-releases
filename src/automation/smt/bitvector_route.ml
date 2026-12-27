[@@@warning "+4"]

(** The [sat] method's route for registered fixed-width word equations and their zero observations. *)
open Kernel
open Syntax

(* Missing numeral laws must not send a compact arithmetic expression through
   potentially enormous unary source recursion. This is only a conservative
   refusal filter; it supplies no theorem and examines this goal alone. *)
let numeric_expression (environment : Computation.environment) goal term =
  match Evaluation.numerals environment.algebra goal with
  | None -> false
  | Some numerals ->
      let memo = Term_nodes.create 32 in
      let rec read term =
        Search_control.step environment.algebra.control;
        match Term_nodes.find_opt memo term with
        | Some result -> result
        | None ->
            let result =
              if Evaluation.numeral_literal numerals term then true
              else match strip_applications term with
                | Constant ({ name; _ }, _), arguments ->
                    let operands = List.filter (fun term ->
                        not (environment.algebra.is_class (type_of term))) arguments in
                    name = Algebra_laws.operations ^ "one_value" ||
                    (List.mem name Algebra_laws.operation_names && operands <> [] && List.for_all read operands)
                | (Variable _ | Application _ | Abstraction _), _ -> false in
            Term_nodes.add memo term result;
            result in
      read term

let calculate ?limit ?work ?reflect (environment : Computation.environment) (goal : Tactics.goal) =
  Mechanism_usage.(note_engine Bitvector_compilation);
  let operation = "bitvector" in
  let refuse message = Error (operation ^ ": " ^ message) in
  let algebra = environment.algebra in
  Search_control.poll algebra.control;
  Search_control.observe algebra.control @@ fun () ->
  Proof_trace.span Proof_trace.Engine operation ~detail:(fun () -> Trace_printing.summary goal.w) @@ fun () ->
  let certify theorem = Proof_state.certify algebra.signature goal ~operation theorem in
  let converted conversion =
    let equation = conversion goal.w in
    let normalized = right_side (conclusion equation) in
    let proof =
      if alpha_equal normalized truth_term then Logic.from_equals_truth equation
      else match Bitwise.prove algebra {goal with w = normalized} with
        | Ok theorem -> equality_modus_ponens (Conversion.sym equation) theorem
        | Error message -> Refusal.refuse message in
    certify proof in
  let attempt conversion =
    match converted conversion with
    | theorem -> Ok theorem
    | exception Refusal.Refused {origin = Not_applicable | Grade_exceeded; reason = message} -> Error message in
  if not (Signature.admits_term algebra.signature goal.w) then
    refuse "the goal uses declarations outside the current signature"
  else match as_equation goal.w with
    | Some (left, right) when alpha_equal left right -> Ok (certify (Conversion.reflexive left))
    | Some _ when Algebra_laws.operations_in goal.w = [] ->
        (match reflect with
         | Some reflect ->
             (match reflect () with Ok theorem -> Ok (certify theorem) | Error message -> refuse message)
         | None -> refuse "no supported registered calculation occurs in this equation")
    | Some _ ->
        (match Bitwise.prove algebra goal with
         | Ok theorem -> Ok (certify theorem)
         | Error bitwise ->
             match attempt (Evaluation.evaluate_conversion algebra goal) with
             | Ok theorem -> Ok theorem
             | Error evaluation ->
                 let reflected = match reflect with
                   | None -> Error []
                   | Some reflect ->
                       match reflect () with
                       | Ok theorem -> Ok (certify theorem)
                       | Error message -> Error [message] in
                 match reflected with
                 | Ok theorem -> Ok theorem
                 | Error reflection ->
                     let left, right = destruct_equation goal.w in
                     if numeric_expression environment goal left && numeric_expression environment goal right then
                       refuse (String.concat "; " (reflection @ [bitwise; evaluation]))
                     else
                       let limit = match limit with Some limit -> Some limit | None -> work in
                       match attempt (Computation.compute_conversion ?limit environment goal []) with
                       | Ok theorem -> Ok theorem
                       | Error message -> refuse (String.concat "; " (reflection @ [bitwise; evaluation; message])))
    | None -> refuse "expected an equation in the supported word fragment"

let reflect ?limit ?work ~instantiation (environment : Computation.environment) entry goal =
  let control = environment.algebra.control and signature = environment.algebra.signature in
  match Reflective_bitvectors.create ~instantiation ~control ~signature entry with
  | descriptor ->
      let limits = match work with
        | None -> Reflective_bitvectors.default_limits
        | Some work -> {Reflective_bitvectors.default_limits with work} in
      Reflective_bitvectors.prove ~limits ?limit environment descriptor goal
  | exception Reflective_bitvectors.Refused message -> Error message

let observe_zero ?limit ?work (environment : Computation.environment) profiles goal =
  let control = environment.algebra.control and signature = environment.algebra.signature in
  let limits = match work with
    | None -> Reflective_bitvectors.default_limits
    | Some work -> {Reflective_bitvectors.default_limits with work} in
  let rec attempt errors = function
    | [] -> `Refused (List.rev errors)
    | (entry, instantiation) :: rest ->
        match Reflective_bitvectors.create ~instantiation ~control ~signature entry with
        | descriptor ->
            (match Reflective_bitvectors.prove_zero ~limits ?limit environment descriptor goal with
             | Ok theorem -> `Proved theorem
             | Error (Reflective_bitvectors.Candidate_model message) -> `Candidate message
             | Error (Unproved message) -> attempt (message :: errors) rest)
        | exception Reflective_bitvectors.Refused message -> attempt (message :: errors) rest in
  attempt [] profiles

(* The registered word interfaces at the distinct types of the terms of the
   goal and its premises, in the order they are first met. *)
let nested_profiles ~control interfaces (goal : Tactics.goal) =
  if Reflection_registry.reserved_bytes interfaces = 0 then [] else
  let nodes = Term_nodes.create 32 and types = ref [] in
  let rec walk = function
    | [] -> ()
    | term :: pending ->
        Search_control.step control;
        if Term_nodes.mem nodes term then walk pending else begin
          Term_nodes.add nodes term ();
          let ty = type_of term in
          if not (List.exists (type_equal ty) !types) then types := ty :: !types;
          match term with
          | Application (f, x, _) -> walk (f :: x :: pending)
          | Abstraction (binder, x, _) -> walk (var_term binder :: x :: pending)
          | Variable _ | Constant _ -> walk pending
        end in
  walk (goal.w :: List.map (fun (_, fact) -> conclusion fact) goal.asl);
  List.filter_map (fun carrier ->
      Search_control.step control;
      Reflection_registry.select ~control interfaces ~handler:"bitvector" carrier) (List.rev !types)

(* The interface is selected at the carrier of the equation itself. Focused
   word equalities at that carrier join the conclusion as a premise system
   in reflection; no other premise is read. Any other goal is offered as an
   equality of zero observations to the interfaces of its nested carriers. *)
let prove ?limit ?work ?(facts = []) ?(interfaces = Reflection_registry.empty)
    (environment : Computation.environment) (goal : Tactics.goal) =
  let control = environment.algebra.control and signature = environment.algebra.signature in
  let profile = match as_equation goal.w with
    | Some (left, _) -> Reflection_registry.select ~control interfaces ~handler:"bitvector" (type_of left)
    | None -> None in
  let focused = {goal with asl = goal.asl @ List.map (fun fact -> "", fact) facts; ambient = []} in
  match profile with
  | None ->
      (match observe_zero ?limit ?work environment (nested_profiles ~control interfaces focused) focused with
       | `Proved theorem -> Ok (Proof_state.certify signature goal ~operation:"bitvector" theorem)
       | `Candidate message -> Error message
       | `Refused [] ->
           Error ("bitvector reflection: the goal is neither an equation at a registered word carrier "
                  ^ "nor an equality of zero observations of one")
       | `Refused errors -> Error (String.concat "; " errors))
  | Some (entry, instantiation) ->
      let reflect () = reflect ?limit ?work ~instantiation environment entry focused in
      match calculate ?limit ?work ~reflect environment focused with
      | Ok theorem -> Ok (Proof_state.certify signature goal ~operation:"bitvector" theorem)
      | Error message -> Error message

let tactic ?limit ?work ?facts ?interfaces environment goal =
  match prove ?limit ?work ?facts ?interfaces environment goal with
  | Ok theorem -> Tactics.accept_as "sat bitvector" theorem goal
  | Error message -> Refusal.refuse message

let has_equation ~control interfaces (goal : Tactics.goal) =
  let rec visit term =
    Search_control.step control;
    if is_forall term then visit (snd (destruct_forall term))
    else if is_implication term then
      let premise, conclusion = destruct_implication term in
      visit premise || visit conclusion
    else if is_negation term then visit (destruct_negation term)
    else if is_conjunction term then
      let first, second = destruct_conjunction term in
      visit first || visit second
    else
      match as_equation term with
      | Some (left, _) -> Option.is_some
          (Reflection_registry.select ~control interfaces ~handler:"bitvector" (type_of left))
      | None -> false in
  visit goal.w
