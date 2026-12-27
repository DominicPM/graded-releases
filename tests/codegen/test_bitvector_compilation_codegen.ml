(** Native compilation of word operations to propositional clauses. *)
open Check

(* The layouts and clauses of small compiled terms, observed through the
   checked-in compiler's own entry points, with the arguments the source
   compiler takes. *)
module Probes = struct
  open Graded_solvers.Bitvector_compiler
  module Term = Logic.SMT.BitVector.Syntax
  module Translation = Logic.SMT.BitVector.Compilation.Basic
  let index value = Option.get (Graded_rational.natural_index value)
  let n = Graded_rational.natural_of_small
  let compile widths wire_bound node_bound term =
    translate {wire_limit = wire_bound; node_limit = node_bound} widths term
  let variable i = Term.Variable (n i)
  (* A translation with these output wires, frontier, visits and constraints,
     each constraint of matching operand widths. *)
  let shaped ~wires ~frontier ~visits ~constraints = function
    | None -> false
    | Some (result : Translation.translation) ->
        Stdlib.List.length result.wires = wires && index result.next_wire = frontier
        && index result.visited_nodes = visits && Stdlib.List.length result.pending = constraints
        && Stdlib.List.for_all compatible result.pending
  (* The compiled constraints hold under the valuation. *)
  let holds valuation = function
    | None -> false
    | Some (result : Translation.translation) ->
        Stdlib.List.for_all compatible result.pending && evaluate valuation (encode result.pending)
  let sum first second wire_bound node_bound =
    compile [first; second] wire_bound node_bound (Term.Addition (variable 0, variable 1))
  let layout first second wire_bound node_bound =
    let first' = index first and second' = index second in
    shaped ~wires:first' ~frontier:(first' + second' + first' + 1 + first') ~visits:5 ~constraints:2
      (sum first second wire_bound node_bound)
  let accepts first second wire_bound node_bound valuation =
    holds valuation (sum first second wire_bound node_bound)
  let difference first second wire_bound node_bound =
    compile [first; second] wire_bound node_bound (Term.Subtraction (variable 0, variable 1))
  let difference_layout first second wire_bound node_bound =
    let first' = index first and second' = index second in
    shaped ~wires:first' ~frontier:(1 + first' + second' + 3 * first') ~visits:5 ~constraints:3
      (difference first second wire_bound node_bound)
  let difference_accepts first second wire_bound node_bound valuation =
    holds valuation (difference first second wire_bound node_bound)
  let bindings nested width wire_bound node_bound =
    compile [width] wire_bound node_bound
      (if nested then
         Term.Let (Term.Complement (variable 0),
           Term.Let (Term.ExclusiveDisjunction (variable 0, variable 1),
             Term.Conjunction (variable 1, variable 2)))
       else Term.Let (Term.Complement (variable 0), Term.Conjunction (variable 1, variable 1)))
  let binding_layout nested width wire_bound node_bound =
    shaped ~wires:(index width) ~frontier:((if nested then 4 else 3) * index width)
      ~visits:(if nested then 11 else 7) ~constraints:(if nested then 3 else 2)
      (bindings nested width wire_bound node_bound)
  let binding_accepts nested width valuation =
    holds valuation (bindings nested width (n (4 * index width)) (n 11))
  let binding_refused early width =
    Option.is_none (compile [width] (n (2 * index width)) (n 10)
      (if early then Term.Let (variable 1, variable 0) else Term.Let (variable 0, variable 2)))
  let multiplication_layout width wire_bound node_bound =
    let width' = index width in
    shaped ~wires:width' ~frontier:(if width' = 0 then 0 else 2 * width' + 1 + width' * (3 * width' + 1))
      ~visits:5 ~constraints:(if width' = 0 then 0 else 1 + 3 * width')
      (compile [width; width] wire_bound node_bound (Term.Multiplication (variable 0, variable 1)))
  let variable_shift_layout left masked width amount_width bits wire_bound node_bound =
    let width' = index width and amount_width' = index amount_width in
    let stages = if masked then min (index bits) amount_width' else amount_width' in
    let empty = width' = 0 || stages = 0 in
    let term = match masked, left with
      | true, true -> Term.MaskedShiftLeft (variable 0, variable 1, bits)
      | true, false -> Term.MaskedShiftRight (variable 0, variable 1, bits)
      | false, true -> Term.VariableShiftLeft (variable 0, variable 1)
      | false, false -> Term.VariableShiftRight (variable 0, variable 1) in
    shaped ~wires:width' ~frontier:(width' + amount_width' + if empty then 0 else 1 + width' * stages)
      ~visits:5 ~constraints:(if empty then 0 else 1 + stages)
      (compile [width; amount_width] wire_bound node_bound term)
  let shift left width amount wire_bound node_bound =
    compile [width] wire_bound node_bound
      (if left then Term.ShiftLeft (variable 0, amount) else Term.ShiftRight (variable 0, amount))
  let shift_layout left width amount wire_bound node_bound =
    let width' = index width in
    shaped ~wires:width' ~frontier:(if width' = 0 then 0 else width' + 1) ~visits:3
      ~constraints:(if width' = 0 then 0 else 1) (shift left width amount wire_bound node_bound)
  let shift_wires left width amount wire_bound node_bound =
    match shift left width amount wire_bound node_bound with
    | None -> []
    | Some (result : Translation.translation) -> result.wires
  let system_layout width wire_bound node_bound =
    match compile_system {wire_limit = wire_bound; node_limit = node_bound} [width; width; width]
            [variable 0, variable 1; variable 1, variable 2] (variable 0) (variable 2) with
    | None -> false
    | Some result -> index (system_frontier result) = 6 * index width
                     && Stdlib.List.length (system_clauses result) = 14 * index width + 1
end

open Probes
let bit mask i = mask land (1 lsl i) <> 0
let expected width get =
  let carry = ref false in
  let correct = ref (not (get (3 * width))) in
  for i = 0 to width - 1 do
    let sum = (if get i then 1 else 0) + (if get (width + i) then 1 else 0)
        + (if !carry then 1 else 0) in
    if get (2 * width + i) <> (sum land 1 = 1)
       || get (3 * width + 1 + i) <> (sum >= 2) then correct := false;
    carry := sum >= 2
  done;
  !correct
let compiled width get = accepts (n width) (n width) (n (4 * width + 1)) (n 5)
    (fun value -> get (index value))
let assignment width first second =
  let values = Array.make (4 * width + 1) false in
  let carry = ref 0 in
  for i = 0 to width - 1 do
    values.(i) <- bit first i;
    values.(width + i) <- bit second i;
    let sum = (if values.(i) then 1 else 0) + (if values.(width + i) then 1 else 0)
        + !carry in
    values.(2 * width + i) <- sum land 1 = 1;
    values.(3 * width + 1 + i) <- sum >= 2;
    carry := sum / 2
  done;
  values
let expected_difference width get =
  let carry = ref true and correct = ref (get (4 * width)) in
  for i = 0 to width - 1 do
    let inverted = not (get (width + i)) in
    let sum = (if get i then 1 else 0) + (if inverted then 1 else 0)
        + (if !carry then 1 else 0) in
    if get (2 * width + i) <> inverted
       || get (3 * width + i) <> (sum land 1 = 1)
       || get (4 * width + 1 + i) <> (sum >= 2) then correct := false;
    carry := sum >= 2
  done;
  !correct
let difference_assignment width first second =
  let values = Array.make (5 * width + 1) false in
  values.(4 * width) <- true;
  let carry = ref 1 in
  for i = 0 to width - 1 do
    values.(i) <- bit first i;
    values.(width + i) <- bit second i;
    values.(2 * width + i) <- not values.(width + i);
    let sum = (if values.(i) then 1 else 0) + (if values.(2 * width + i) then 1 else 0) + !carry in
    values.(3 * width + i) <- sum land 1 = 1;
    values.(4 * width + 1 + i) <- sum >= 2;
    carry := sum / 2
  done;
  values
exception Cancelled
let main () =
  List.iter (fun width ->
    let bound = if width = 0 then 0 else 2 * width + 1 + width * (3 * width + 1) in
    assert (multiplication_layout (n width) (n bound) (n 5));
    if bound > 0 then assert (not (multiplication_layout (n width) (n (bound - 1)) (n 5)));
    assert (not (multiplication_layout (n width) (n bound) (n 4)))
  ) [0; 1; 4; 8];
  List.iter (fun (left, masked, width, amount_width, bits) ->
    let stages = if masked then min bits amount_width else amount_width in
    let extra = if width = 0 || stages = 0 then 0 else 1 + width * stages in
    let bound = width + amount_width + extra in
    assert (variable_shift_layout left masked (n width) (n amount_width) (n bits)
        (n bound) (n 5));
    if extra > 0 then
      assert (not (variable_shift_layout left masked (n width) (n amount_width) (n bits)
          (n (bound - 1)) (n 5)));
    assert (not (variable_shift_layout left masked (n width) (n amount_width) (n bits)
        (n bound) (n 4)))
  ) [
    false, false, 0, 0, 0;
    true, false, 8, 3, 0;
    false, false, 16, 5, 0;
    true, true, 32, 8, 5;
    false, true, 8, 3, 8;
    true, true, 8, 0, 3;
  ];
  for width = 0 to 16 do
    assert (system_layout (n width) (n (6 * width)) (n 12));
    if width > 0 then
      assert (not (system_layout (n width) (n (6 * width - 1)) (n 12)));
    assert (not (system_layout (n width) (n (6 * width)) (n 11)))
  done;
  List.iter (fun nested ->
    for width = 0 to 2 do
      let blocks = if nested then 4 else 3 and visits = if nested then 11 else 7 in
      assert (binding_layout nested (n width) (n (blocks * width)) (n visits));
      assert (not (binding_layout nested (n width) (n (blocks * width)) (n (visits - 1))));
      if width > 0 then
        assert (not (binding_layout nested (n width) (n (blocks * width - 1)) (n visits)));
      for mask = 0 to (1 lsl (blocks * width)) - 1 do
        let correct = ref true in
        for i = 0 to width - 1 do
          let original = bit mask i and first = bit mask (width + i) in
          if first <> not original then correct := false;
          if nested then begin
            let second = bit mask (2 * width + i) in
            if second <> (original <> first)
               || bit mask (3 * width + i) <> (first && second) then correct := false
          end else if bit mask (2 * width + i) <> (first && first) then correct := false
        done;
        assert (binding_accepts nested (n width) (fun at -> bit mask (index at)) = !correct)
      done;
      assert (binding_refused true (n width));
      assert (binding_refused false (n width))
    done) [false; true];
  for width = 0 to 2 do
    assert (layout (n width) (n width) (n (4 * width + 1)) (n 5));
    for mask = 0 to (1 lsl (4 * width + 1)) - 1 do
      let get i = bit mask i in
      assert (compiled width get = expected width get)
    done
  done;
  for width = 0 to 2 do
    assert (difference_layout (n width) (n width) (n (5 * width + 1)) (n 5));
    for mask = 0 to (1 lsl (5 * width + 1)) - 1 do
      let get i = bit mask i in
      assert (difference_accepts (n width) (n width) (n (5 * width + 1)) (n 5)
          (fun at -> get (index at)) = expected_difference width get)
    done
  done;
  List.iter (fun (first, second) ->
    let values = difference_assignment 16 first second in
    assert (difference_layout (n 16) (n 16) (n 81) (n 5));
    assert (difference_accepts (n 16) (n 16) (n 81) (n 5)
        (fun at -> values.(index at)));
    values.(48) <- not values.(48);
    assert (not (difference_accepts (n 16) (n 16) (n 81) (n 5)
        (fun at -> values.(index at)))))
    [0, 0; 0, 1; 1, 0; 65535, 1; 32768, 65535; 65535, 65535];
  List.iter (fun (first, second) ->
    let values = assignment 16 first second in
    assert (layout (n 16) (n 16) (n 65) (n 5));
    assert (compiled 16 (Array.get values));
    values.(32) <- not values.(32);
    assert (not (compiled 16 (Array.get values))))
    [0, 0; 65535, 1; 32767, 1; 43690, 21845; 65535, 65535; 256, 511];
  assert (not (layout (n 1) (n 2) (n 100) (n 5)));
  assert (not (accepts (n 1) (n 2) (n 100) (n 5) (fun _ -> false)));
  for width = 0 to 16 do
    assert (not (layout (n width) (n width) (n (4 * width)) (n 5)));
    for budget = 0 to 4 do
      assert (not (layout (n width) (n width) (n (4 * width + 1)) (n budget)))
    done;
    assert (not (difference_layout (n width) (n width) (n (5 * width)) (n 5)));
    for budget = 0 to 4 do
      assert (not (difference_layout (n width) (n width) (n (5 * width + 1)) (n budget)))
    done
  done;
  assert (not (difference_layout (n 1) (n 2) (n 100) (n 5)));
  List.iter (fun left ->
    for width = 0 to 16 do
      for amount = 0 to 24 do
        let bound = if width = 0 then 0 else width + 1 in
        assert (shift_layout left (n width) (n amount) (n bound) (n 3));
        let expected = List.init width (fun i ->
          if left then (if i < amount then width else i - amount)
          else if amount >= width - i then width else i + amount) in
        let actual = List.map index (shift_wires left (n width) (n amount) (n bound) (n 3)) in
        assert (actual = expected);
        for nodes = 0 to 2 do
          assert (not (shift_layout left (n width) (n amount) (n bound) (n nodes)))
        done;
        if width > 0 then
          assert (not (shift_layout left (n width) (n amount) (n width) (n 3)))
      done
    done) [false; true]
let exercise () =
  let polls = ref 0 in
  Solver_control.with_charge ~charge:(fun steps -> polls := !polls + steps) main;
  assert (!polls > 100);
  let early = ref 0 in
  Solver_control.with_charge ~charge:(fun steps -> early := !early + steps;
      if !early >= 1000 then failwith "oversized input escaped the allocation preflight")
    (fun () -> assert (not (layout (n 1000000) (n 1000000) (n 0) (n 5))));
  assert (!early < 1000);
  let large = ref 0 in
  Solver_control.with_charge ~charge:(fun steps -> large := !large + steps;
      if !large > 5000 then failwith "shift amount controls an intermediate allocation")
    (fun () -> List.iter (fun left ->
      assert (shift_layout left (n 8) (n 1000000000) (n 9) (n 3));
      assert (List.map index (shift_wires left (n 8) (n 1000000000) (n 9) (n 3))
          = List.init 8 (fun _ -> 8))) [false; true]);
  let stopped = try Solver_control.with_charge ~charge:(fun _ -> raise Cancelled)
      (fun () -> ignore (layout (n 16) (n 16) (n 65) (n 5))); false
    with Cancelled -> true in
  assert stopped;
  Solver_control.unbudgeted
    (fun () -> assert (layout (n 16) (n 16) (n 65) (n 5)))

let () =
  run "bounded scalar addition compiles to exact native wire clauses" (fun () ->
      succeeds "every assertion of the exercise holds" exercise);
  finish ()
