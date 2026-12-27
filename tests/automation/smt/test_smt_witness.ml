(** Existential goals for [smt]: the engine's model of the body gives
    closed witnesses, natural numbers at least zero, and the goal follows
    at I by ∃-introduction and a proof of the instance; a body with no
    model, or a witness the instance's proof refuses, sends the goal itself
    to the attempt. The searches of one request share its allowance. The [smt] method
    reports when a goal has no witness. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Integer.Order"; "Arithmetic.Natural.Addition";
     "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison";
     "Order.Linear"] end)

let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Arithmetic.Integer.Basic"; "Arithmetic.Integer.Order"]
let syntax = Theory.syntax theory
let signature = Theory.signature theory
let parse text = Parser.parse_term syntax ~scope:(Theory.scope theory) text
let control () = Search_control.start {Search_control.default with max_steps = 10_000_000}
let environment () =
  Theory.algebra theory ~control:(control ()) ~show:(Printer.string_of_term (Printer.options syntax))
let show = Printer.string_of_term (Printer.options syntax)

let goal text = {Tactics.ctx = Kernel.free_variables (parse text); asl = []; ambient = []; w = parse text;
                 bound = World.intuitionistic}

let witnesses ~search goal =
  Smt_witness.witnesses ~control:(control ()) ~signature ~arithmetic:(environment ()) ~search [] goal

let find goal = witnesses ~search:(Smt_route.engine ~control:(control ()) ()) goal

(* The instance closed by evaluation, as a stand-in for the smt attempt. *)
let evaluated (goal : Tactics.goal) =
  let decided = Evaluation.evaluate_conversion (environment ()) goal goal.w in
  if Kernel.alpha_equal (Syntax.right_side (Kernel.conclusion decided)) Syntax.truth_term then
    Tactics.accept_as "evaluate" (Kernel.equality_modus_ponens (Conversion.sym decided) Logic.truth) goal
  else failwith "the instance does not evaluate to truth"

let () =
  run "the model of 3 ⋅ a + 5 ⋅ b = 8 over ℕ gives witnesses at least zero" (fun () ->
      match find (goal "∃a b : ℕ. 3 ⋅ a + 5 ⋅ b = 8") with
      | Ok [a; b] ->
          check (Printf.sprintf "the witnesses %s and %s are the solution in ℕ" (show a) (show b))
            (Kernel.alpha_equal a (parse "(1 : ℕ)") && Kernel.alpha_equal b (parse "(1 : ℕ)"))
      | Ok _ -> check "two witnesses" false
      | Error reason -> check ("witnesses: " ^ reason) false);
  run "an existential over ℕ follows at I from the instance at its witnesses" (fun () ->
      let target = goal "∃a b : ℕ. 3 ⋅ a + 5 ⋅ b = 8" in
      let theorem = Tactics.prove ~bound:target.bound ~ctx:target.ctx target.w
          (Smt_witness.existential ~find evaluated) in
      check "the conclusion is the goal" (Kernel.alpha_equal (Kernel.conclusion theorem) target.w);
      check "no hypotheses" (Kernel.hypotheses theorem = []);
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "an integer witness may be negative" (fun () ->
      match find (goal "∃x : ℤ. x + 3 = 1") with
      | Ok [x] -> check ("the witness " ^ show x ^ " is -2") (Kernel.alpha_equal x (parse "-(2 : ℤ)"))
      | Ok _ -> check "one witness" false
      | Error reason -> check ("witnesses: " ^ reason) false);
  run "the witness searches of a request draw on its one allowance" (fun () ->
      (* Each search spends steps of the request's allowance, so that,
         repeated, they spend it, and the next is refused unsearched. *)
      let search = Smt_route.engine ~control:(control ()) ~work:50_000 () in
      let target = goal "∃a b : ℕ. 3 ⋅ a + 5 ⋅ b = 8" in
      let rec repeat found =
        if found > 50_000 then found, None
        else match witnesses ~search target with
          | Ok _ -> repeat (found + 1)
          | Error reason -> found, Some reason in
      match repeat 0 with
      | found, Some reason ->
          check (Printf.sprintf "the first search finds witnesses (%d did)" found) (found > 0);
          check ("the request's allowance is spent: " ^ reason)
            (contains reason "the searches of the request spent its allowance of 50000 steps")
      | _, None -> check "the searches spend the request's allowance" false);
  run "a body with no model sends the goal itself to the attempt" (fun () ->
      let attempted = ref [] in
      let attempt (goal : Tactics.goal) = attempted := goal.w :: !attempted; Refusal.refuse "attempt refused" in
      let target = goal "∃a : ℕ. a + 1 = 0" in
      (match Smt_witness.existential ~find attempt target with
       | _ -> check "the attempt fails" false
       | exception Refusal.Refused {reason = message; _} ->
           check ("the failure names both: " ^ message)
             (String.length message > 0 && Kernel.alpha_equal (List.hd !attempted) target.w)));
  run "smt refuses an existential whose body has no model" (fun () ->
      match check_document theory {|theory Unpayable where
example seven_paid_by_threes_and_fives:
    shows ∃a b : ℕ. 3 ⋅ a + 5 ⋅ b = 7
by smt
|} with
      | Ok _ -> check "3 ⋅ a + 5 ⋅ b = 7 is not payable" false
      | Error diagnostic ->
          check ("the refusal says why no witness was found: " ^ diagnostic.Diagnostic.message)
            (contains diagnostic.message "no witness: the engine refutes the body"));
  finish ()
