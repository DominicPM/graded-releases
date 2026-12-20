(* The protocol of the floating-point hints: what each answer promises, and
   that the work hook bounds and interrupts the method. *)
open Graded_lp

let scoped action = Solver_control.unbudgeted action

let solve problem = scoped (fun () -> solve problem)

let rational n d = Option.get (Graded_rational.make (Z.of_int n) (Graded_rational.natural_of_small d))

let natural = Graded_rational.natural_of_small

(* Beale's example, on which the simplex method with the textbook rule
   cycles: minimise -3/4 x0 + 150 x1 - 1/50 x2 + 6 x3 subject to two rows,
   x2 <= 1 and x >= 0. Its optimum, -1/20 at (1/25, 0, 1, 0), is tight on
   the bound x2 <= 1. *)
let () =
  let rows = [|
    [| (0, 0.25); (1, -60.0); (2, -0.04); (3, 9.0) |];
    [| (0, 0.5); (1, -90.0); (2, -0.02); (3, 3.0) |];
    [| (2, 1.0) |];
    [| (0, -1.0) |]; [| (1, -1.0) |]; [| (2, -1.0) |]; [| (3, -1.0) |] |] in
  let bounds = [| 0.0; 0.0; 1.0; 0.0; 0.0; 0.0; 0.0 |] in
  let cost = [| (0, -0.75); (1, 150.0); (2, -0.02); (3, 6.0) |] in
  match solve { rows; bounds; cost } with
  | Optimal tight -> assert (List.mem 2 tight && List.sort_uniq compare tight = tight)
  | Infeasible _ | Unknown -> failwith "Beale's example was not solved"

(* x >= 1, y >= 1 and x + y <= 1 conflict, among rows that do not matter.
   The rows the answer combines include those three, and their weights
   combine the rows to zero with a negative bound. *)
let () =
  let rows = [| [| (0, 5.0) |]; [| (0, -1.0) |]; [| (1, -1.0) |]; [| (0, 1.0); (1, -1.0) |]; [| (0, 1.0); (1, 1.0) |];
                [| (1, 5.0) |] |] in
  let bounds = [| 25.0; -1.0; -1.0; 3.0; 1.0; 25.0 |] in
  match solve { rows; bounds; cost = [||] } with
  | Infeasible weights ->
      List.iter (fun row -> assert (List.mem_assoc row weights)) [ 1; 2; 4 ];
      let combined = Array.make 2 0.0 and value = ref 0.0 in
      List.iter (fun (row, weight) ->
          assert (weight > 0.0);
          value := !value +. weight *. bounds.(row);
          Array.iter (fun (variable, a) -> combined.(variable) <- combined.(variable) +. weight *. a) rows.(row))
        weights;
      assert (Array.for_all (fun c -> Float.abs c < 1e-9) combined && !value < -0.5)
  | Optimal _ | Unknown -> failwith "a conflict of three rows was not found"

(* The optimum of x + y over x <= 2, y <= 3, x + y <= 4 is tight on the
   last row. *)
let () =
  let rows = [| [| (0, 1.0) |]; [| (1, 1.0) |]; [| (0, 1.0); (1, 1.0) |]; [| (0, -1.0) |]; [| (1, -1.0) |] |] in
  match solve { rows; bounds = [| 2.0; 3.0; 4.0; 0.0; 0.0 |]; cost = [| (0, -1.0); (1, -1.0) |] } with
  | Optimal tight -> assert (List.mem 2 tight && not (List.mem 3 tight && List.mem 4 tight))
  | Infeasible _ | Unknown -> failwith "a bounded programme was not solved"

(* A conflict between two bounds of one variable needs no basis. *)
let () =
  match solve { rows = [| [| (0, 2.0) |]; [| (0, -1.0) |] |]; bounds = [| 2.0; -3.0 |]; cost = [||] } with
  | Infeasible [ (0, a); (1, b) ] -> assert (a = 0.5 && b = 1.0)
  | Infeasible _ | Optimal _ | Unknown -> failwith "conflicting bounds were not refuted"

(* Nothing to solve, and the hint of nothing. *)
let () =
  assert (solve { rows = [||]; bounds = [||]; cost = [||] } = Optimal []);
  assert (scoped (fun () -> hint [] []) = ([], []))

(* The hint rounds its weights to a fixed grid, so the same rows give the
   same rationals; each row of the conflict gets a positive weight. *)
let () =
  let rows = [ ([ (natural 0, rational (-1) 1) ], rational (-1) 1); ([ (natural 1, rational (-1) 1) ], rational (-1) 1);
               ([ (natural 0, rational 1 3); (natural 1, rational 1 3) ], rational 1 3) ] in
  let first = scoped (fun () -> hint rows []) and second = scoped (fun () -> hint rows []) in
  let support, weights = first in
  assert (support = [ true; true; true ]);
  assert (List.length weights = 3 && List.for_all (fun w -> Graded_rational.less Graded_rational.zero w) weights);
  assert (List.equal Graded_rational.equal weights (snd second))

(* The method counts its work through the hook, so an allowance spent
   halfway stops it before it answers. *)
let () =
  let rows = Array.init 40 (fun i -> [| (i, 1.0); ((i + 1) mod 40, 1.0) |]) in
  let problem = { rows; bounds = Array.make 40 1.0; cost = Array.init 40 (fun i -> (i, -1.0)) } in
  let total = ref 0 in
  let answer = Solver_control.with_charge ~charge:(fun n -> total := !total + n) (fun () -> Graded_lp.solve problem) in
  assert (answer <> Unknown && !total > 2 * Solver_control.batch);
  let spent = ref 0 and answered = ref false in
  match Solver_control.with_charge ~charge:(fun n -> spent := !spent + n; if !spent > !total / 2 then raise Exit)
          (fun () -> ignore (Graded_lp.solve problem); answered := true) with
  | () -> failwith "the work hook did not stop the method"
  | exception Exit -> assert (not !answered)

(* Outside a scope the method has no allowance and refuses to run. *)
let () =
  match Graded_lp.solve { rows = [| [| (0, 1.0) |] |]; bounds = [| 1.0 |]; cost = [||] } with
  | _ -> failwith "the method ran without a work-control scope"
  | exception Invalid_argument _ -> ()
