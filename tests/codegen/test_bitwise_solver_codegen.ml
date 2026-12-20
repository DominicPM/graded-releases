(** Native bitwise comparison and canonical forms. *)
open Check
open Graded_solvers.Bitwise

let n = Graded_rational.natural_of_small
let atom i = BitAtom (n i)

(* The answer and the number of steps the comparison charged. *)
let decide maximum first second =
  let steps = ref 0 in
  let answer = Solver_control.with_charge ~charge:(fun charged -> steps := !steps + charged) (fun () ->
      decide_bitwise (n maximum) first second) in
  answer, !steps

let () =
  run "the bitwise comparison runs natively" (fun () ->
      let left = BitOr (atom 0, BitAnd (atom 1, BitNot (atom 0))) and right = BitOr (atom 0, atom 1) in
      let answer, steps = decide 512 left right in
      check "a ∨ (b ∧ ¬a) is a ∨ b, with a canonical form of three monomials"
        (match answer with BitwiseEquivalent form -> List.length form = 3 | _ -> false);
      check "the comparison charges its work to the hook" (steps > 0);
      check "a ∨ b differs from a ∧ b, with forms of three and one monomials"
        (match fst (decide 512 right (BitAnd (atom 0, atom 1))) with
         | BitwiseDifferent (first, second) -> List.length first = 3 && List.length second = 1
         | _ -> false);
      check "no allowance admits no form"
        (match fst (decide 0 left right) with BitwiseTooLarge -> true | _ -> false);
      check "a ∧ a is a" (match fst (decide 512 (BitAnd (atom 0, atom 0)) (atom 0)) with
        | BitwiseEquivalent form -> List.length form = 1 | _ -> false);
      check "a ⊕ a is zero" (match fst (decide 512 (BitXor (atom 0, atom 0)) BitZero) with
        | BitwiseEquivalent form -> form = [] | _ -> false));
  finish ()
