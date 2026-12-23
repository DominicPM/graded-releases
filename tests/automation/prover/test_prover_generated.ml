(** The searches against decision procedures of their own on generated goals.

    Each goal is drawn from a fixed seed, so every run meets the same goals
    and [GRADED_TEST_SEED] explores others. The oracles are written here,
    over a syntax of their own, and share nothing with the prover. *)

open Graded
open Check

type formula = Atom of int | Truth | Falsity | And of formula * formula | Or of formula * formula | Implies of formula * formula

let atoms = [|"p"; "q"; "r"|]

let rec text ?(names = atoms) formula =
  let binary symbol a b = Printf.sprintf "(%s %s %s)" (text ~names a) symbol (text ~names b) in
  match formula with
  | Atom i -> names.(i)
  | Truth -> "⊤"
  | Falsity -> "⊥"
  | And (Implies (a, b), Implies (b', a')) when a = a' && b = b' -> binary "⇔" a b
  | And (a, b) -> binary "∧" a b
  | Or (a, b) -> binary "∨" a b
  | Implies (a, Falsity) -> Printf.sprintf "(¬%s)" (text ~names a)
  | Implies (a, b) -> binary "⇒" a b

(* {1 Oracles} *)

let rec holds valuation = function
  | Atom i -> valuation.(i)
  | Truth -> true
  | Falsity -> false
  | And (a, b) -> holds valuation a && holds valuation b
  | Or (a, b) -> holds valuation a || holds valuation b
  | Implies (a, b) -> not (holds valuation a) || holds valuation b

let tautology formula =
  let count = Array.length atoms in
  let rec every valuation = valuation = 1 lsl count
                            || (holds (Array.init count (fun i -> valuation land (1 lsl i) <> 0)) formula && every (valuation + 1)) in
  every 0

(* Dyckhoff's contraction-free calculus, each premise of whose rules is
   smaller than their conclusion, so that searching every rule decides. The
   invertible rules are taken as they are met, and the others tried in turn. *)
let rec intuitionistic assumptions goal =
  let rec split before = function
    | [] -> None
    | formula :: after ->
        let rest = List.rev_append before after in
        match formula with
        | Truth -> Some (fun () -> intuitionistic rest goal)
        | Falsity -> Some (fun () -> true)
        | And (a, b) -> Some (fun () -> intuitionistic (a :: b :: rest) goal)
        | Or (a, b) -> Some (fun () -> intuitionistic (a :: rest) goal && intuitionistic (b :: rest) goal)
        | Implies (Truth, b) -> Some (fun () -> intuitionistic (b :: rest) goal)
        | Implies (Falsity, _) -> Some (fun () -> intuitionistic rest goal)
        | Implies (And (a, b), c) -> Some (fun () -> intuitionistic (Implies (a, Implies (b, c)) :: rest) goal)
        | Implies (Or (a, b), c) -> Some (fun () -> intuitionistic (Implies (a, c) :: Implies (b, c) :: rest) goal)
        | Implies (Atom _ as a, b) when List.mem a rest -> Some (fun () -> intuitionistic (b :: rest) goal)
        | Atom _ | Implies ((Atom _ | Implies _), _) -> split (formula :: before) after in
  match goal with
  | Truth -> true
  | And (a, b) -> intuitionistic assumptions a && intuitionistic assumptions b
  | Implies (a, b) -> intuitionistic (a :: assumptions) b
  | Atom _ | Falsity | Or _ ->
      match split [] assumptions with
      | Some premises -> premises ()
      | None ->
          List.mem goal assumptions
          || (match goal with Or (a, b) -> intuitionistic assumptions a || intuitionistic assumptions b | _ -> false)
          || List.exists (function
              | Implies (Implies (a, b), c) as formula ->
                  let rest = List.filter (fun other -> other != formula) assumptions in
                  intuitionistic (a :: Implies (b, c) :: rest) b && intuitionistic (c :: rest) goal
              | _ -> false) assumptions

(* {1 Goals} *)

let rec formula random size =
  let atom () = match Random.State.int random 8 with
    | 0 -> Falsity
    | 1 -> Truth
    | n -> Atom (n mod Array.length atoms) in
  if size <= 1 then atom () else
    let left = 1 + Random.State.int random (size - 1) in
    let a = formula random left and b = formula random (size - left) in
    match Random.State.int random 9 with
    | 0 | 1 -> And (a, b)
    | 2 | 3 | 4 -> Or (a, b)
    | 5 | 6 -> Implies (a, b)
    | 7 -> Implies (a, Falsity)
    | _ -> And (Implies (a, b), Implies (b, a))

let rec mentions atoms = function
  | Atom i -> List.mem i atoms
  | Truth | Falsity -> false
  | And (a, b) | Or (a, b) | Implies (a, b) -> mentions atoms a || mentions atoms b

(* What a search makes of a goal within an allowance of steps: its theorem,
   or none. A goal without a proof often uses the whole allowance. *)
let attempt ~bound search ~steps text =
  let control = Search_control.start {Search_control.default with max_steps = steps} in
  let goal = Parser.parse_prop Logical_syntax.initial text in
  match Tactics.prove ~bound goal (search ~control) with
  | theorem ->
      check ("the theorem is the goal: " ^ text)
        (Kernel.alpha_equal (Kernel.conclusion theorem) goal && List.is_empty (Kernel.hypotheses theorem));
      Some theorem
  | exception (Refusal.Refused _ | Search_control.Resource_limit _) -> None

let iprover = attempt ~bound:World.intuitionistic (fun ~control -> Iprover.iprover ~control [])

let blast = attempt ~bound:World.classical (fun ~control -> Blast.blast ~control [])

let show = function
  | None -> "no proof"
  | Some true -> "a constructive proof"
  | Some false -> "a classical proof"

let agrees search name expected goal =
  let steps = if Option.is_some expected then 100_000 else 2_000 in
  check_eq (name ^ " on " ^ goal) ~show expected (Option.map is_constructive (search ~steps goal))

(* What each search owes a goal that holds in either logic as [formula] does. *)
let decided formula goal =
  let constructive = intuitionistic [] formula in
  agrees iprover "iprover" (if constructive then Some true else None) goal;
  agrees blast "blast" (if constructive then Some true else if tautology formula then Some false else None) goal

let proved goal =
  agrees iprover "iprover" (Some true) goal;
  agrees blast "blast" (Some true) goal

let formulas seed count =
  let random = random_state [|2026; 12; 22; seed|] in
  List.init count (fun _ -> formula random (3 + Random.State.int random 9))

let () =
  run "each search decides a propositional goal, at the grade it needs" (fun () ->
      List.iter (fun formula -> decided formula (text formula)) (formulas 1 250));

  run "an existential over propositions is proved at the value its equation gives" (fun () ->
      List.iter (fun formula ->
          let stated = text formula in
          proved (Printf.sprintf "∃x:prop. x = %s" stated);
          proved (Printf.sprintf "∃x:prop. x ⇔ %s" stated);
          decided formula (Printf.sprintf "∃x:prop. x = ⊤ ∧ %s" stated);
          decided formula (Printf.sprintf "∃x:prop. %s ∧ x = ⊤" stated);
          decided formula (Printf.sprintf "∀y:prop. ∃x:prop. x = y ∧ %s" stated)) (formulas 2 50));

  run "an assumed existential over propositions is opened and restated" (fun () ->
      (* [x] stands for the first atom. A goal must keep another variable of
         type prop: a witness the search leaves open is a variable of the
         goal, and there is no proof without one. *)
      List.iter (fun formula ->
          let body = text ~names:[|"x"; "q"; "r"|] formula in
          proved (Printf.sprintf "%s ⇒ (∃x:prop. %s)" (text formula) body);
          proved (Printf.sprintf "(∃x:prop. %s) ⇒ (∃y:prop. %s)" body (text ~names:[|"y"; "q"; "r"|] formula));
          proved (Printf.sprintf "(∃x:prop. %s) ⇒ (∀x:prop. %s ⇒ thesis) ⇒ thesis" body body))
        (List.filter (mentions [1; 2]) (formulas 3 80)));

  run "the work of a failing search is near-linear in its steps" (fun () ->
      (* Each branch of this unprovable goal closes in many ways, and each
         way is compared with those that failed before it. *)
      let measure steps =
        let control = Search_control.start {Search_control.default with max_steps = steps} in
        let goal = Parser.parse_prop Logical_syntax.initial "∃x:prop. x = p ∧ r" in
        let exhausted, work = work (fun () ->
            match Tactics.prove ~bound:World.classical goal (Blast.blast ~depth:2 ~control []) with
            | _ -> false
            | exception Search_control.Resource_limit _ -> true) in
        check "the search uses its whole budget" exhausted;
        work in
      let small = measure 500 and large = measure 1_000 in
      Check.measure "work: %d for 500 steps, %d for 1,000" small large;
      check (Printf.sprintf "twice the steps do at most five times the work (%d against %d)" large small) (large <= 5 * small));
  finish ()
