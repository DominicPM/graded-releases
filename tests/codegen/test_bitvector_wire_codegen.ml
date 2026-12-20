(** The checked-in bit-vector compiler's wire encodings retain exact ripple
    sums, internal carries and shifts, run linked natively. The checked
    source equivalence is independent of these extraction tests. *)
open Check
open Graded_solvers.Bitvector_compiler

let n = Graded_rational.natural_of_small
let accepts valuation constraint_ =
  compatible constraint_ && evaluate valuation (constraint_clauses constraint_)
let addition output left right carry carries : _ Logic.SMT.BitVector.Basic.constraint_type =
  Addition (output, left, right, carry, carries)
let wires first amount = Stdlib.List.init amount (fun i -> n (first + i))
let bit mask index = mask land (1 lsl index) <> 0
let valuation mask index = bit mask (Option.get (Graded_rational.natural_index index))
let number mask first amount =
  let value = ref 0 in
  for i = 0 to amount - 1 do if bit mask (first + i) then value := !value lor (1 lsl i) done;
  !value
let expected width mask =
  let carry = ref (if bit mask (3 * width) then 1 else 0) in
  let correct = ref true in
  for i = 0 to width - 1 do
    let sum = (if bit mask (width + i) then 1 else 0)
        + (if bit mask (2 * width + i) then 1 else 0) + !carry in
    if bit mask i <> (sum land 1 = 1)
       || bit mask (3 * width + 1 + i) <> (sum >= 2) then correct := false;
    carry := sum / 2
  done;
  !correct
let constraint_ width = addition (wires 0 width) (wires width width)
    (wires (2 * width) width) (n (3 * width)) (wires (3 * width + 1) width)
exception Cancelled
exception Excessive_work
let values = Stdlib.List.map (fun value -> Option.get (Graded_rational.natural_index value))
let check_shifts () =
  Solver_control.unbudgeted (fun () ->
    for width = 0 to 5 do
      let input = wires 0 width in
      for amount = 0 to width + 2 do
        let left = Stdlib.List.init width (fun index -> if index < amount then 99 else index - amount) in
        let right = Stdlib.List.init width (fun index ->
            if index + amount < width then index + amount else 99) in
        check "a constant left shift fills its low wires"
          (values (shift_left_wiring (n 99) (n amount) input) = left);
        check "a constant right shift fills its high wires"
          (values (shift_right_wiring (n 99) (n amount) input) = right)
      done
    done);
  let huge = Option.get (Graded_rational.natural_of_decimal
      "1606938044258990275541962092341162602522202993782792835301376") in
  Stdlib.List.iter (fun shift ->
    Stdlib.List.iter (fun amount ->
      Stdlib.List.iter (fun width ->
        let polls = ref 0 in
        let result = Solver_control.with_charge ~charge:(fun steps ->
            polls := !polls + steps; if !polls > 1000 then raise Excessive_work)
            (fun () -> shift (n 99) amount (wires 0 width)) in
        check "an oversized shift is charged and fills every wire"
          (!polls > 0 && values result = Stdlib.List.init width (fun _ -> 99))) [0; 4])
      [n 1_000_000; huge]) [shift_left_wiring; shift_right_wiring]
let main () =
  for width = 0 to 2 do
    let constraint_ = constraint_ width in
    for mask = 0 to (1 lsl (4 * width + 1)) - 1 do
      let accepted = accepts (valuation mask) constraint_ in
      check "the adder's clauses hold exactly on its ripple sums" (accepted = expected width mask);
      if accepted && width > 0 then begin
        let output = number mask 0 width in
        let incoming = if bit mask (3 * width) then 1 else 0 in
        let outgoing = if bit mask (4 * width) then 1 else 0 in
        check "an accepted adder adds its operands and incoming carry"
          (output + (1 lsl width) * outgoing =
           number mask width width + number mask (2 * width) width + incoming)
      end
    done
  done;
  let malformed = addition (wires 0 2) (wires 2 1) (wires 3 2) (n 5) (wires 6 2) in
  for mask = 0 to 255 do
    check "an adder of mismatched widths accepts nothing" (not (accepts (valuation mask) malformed))
  done

let () =
  run "bitvector wire encodings retain ripple sums and bounded native shifts" (fun () ->
      check_shifts ();
      let polls = ref 0 in
      Solver_control.with_charge ~charge:(fun steps -> polls := !polls + steps) main;
      check "the encodings charge their work to the hook" (!polls > 100);
      check "a hook may stop the clause check"
        (try Solver_control.with_charge ~charge:(fun _ -> raise Cancelled)
               (fun () -> ignore (accepts (valuation 0) (constraint_ 2))); false
         with Cancelled -> true);
      check "a hook may stop an oversized shift"
        (try Solver_control.with_charge ~charge:(fun _ -> raise Cancelled)
               (fun () -> ignore (shift_left_wiring (n 99) (n 1_000_000) (wires 0 4))); false
         with Cancelled -> true);
      check_shifts ());
  finish ()
