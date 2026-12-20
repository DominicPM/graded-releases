[@@@warning "+4"]

(** Binary numerals: see the interface. *)

open Kernel
open Syntax
open Conversion

type digits = { one : term; bit0 : term; bit1 : term }

let digits signature =
  let constant name = if Algebra_laws.constant_exists signature name then Some (make_constant signature (name, [])) else None in
  match constant "Prelude.Num.One", constant "Prelude.Num.Bit0", constant "Prelude.Num.Bit1" with
  | Some one, Some bit0, Some bit1 -> Some { one; bit0; bit1 }
  | _ -> None

(* The digits are written innermost last: the numeral of [b :: rest] is the
   digit [b] applied to the numeral of [rest]. *)
let rec of_bits d = function
  | [ true ] -> d.one
  | bit :: rest -> make_application ((if bit then d.bit1 else d.bit0), of_bits d rest)
  | [] -> invalid_arg "Numeral.of_bits: zero has no numeral"

let term d n = of_bits d (Big_natural.bits n)

let rec bits d t =
  if alpha_equal t d.one then Some [ true ]
  else match t with
    | Application (f, k, _) when alpha_equal f d.bit0 -> Option.map (fun rest -> false :: rest) (bits d k)
    | Application (f, k, _) when alpha_equal f d.bit1 -> Option.map (fun rest -> true :: rest) (bits d k)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let value d t = Option.map Big_natural.of_bits (bits d t)

let machine_value ~control d t =
  let rec read depth weight result t =
    Search_control.step control;
    if alpha_equal t d.one then
      if weight <= max_int - result then Some (result + weight) else None
    else match t with
      | Application (f, k, _) when alpha_equal f d.bit0 || alpha_equal f d.bit1 ->
          if depth >= Sys.int_size - 2 then None
          else
            let result = if alpha_equal f d.bit1 then result + weight else result in
            read (depth + 1) (weight * 2) result k
      | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
  read 0 1 0 t

type arithmetic = {
  numeral : Big_natural.t -> term;
  add : Big_natural.t -> Big_natural.t -> thm;
  multiply : Big_natural.t -> Big_natural.t -> thm;
  add_congruence : thm -> thm -> thm;
  multiply_congruence : thm -> thm -> thm;
  multiply_zero : term -> thm;
  zero_add : term -> thm;
}

(* With [c = q m + r]: the product [C(q) ⋅ C(m)] is [C(q m)], and the
   vanishing of [C(m)] makes it [C(q) ⋅ 0 = 0]; when [r] is not zero the
   sum [C(q m) + C(r)] is [C(c)], and its first part is that zero.  Reading
   the equations from [C(c)] gives the residue.  The quotient is at least
   one, since [c ≥ m]. *)
let residue a ~modulus ~vanishing c =
  if Big_natural.compare c modulus < 0 then invalid_arg "Numeral.residue: the numeral is below the modulus";
  let q, r = Big_natural.divmod c modulus in
  let quotient = a.numeral q in
  let product = Big_natural.mul q modulus in
  (* ⊢ C(q m) = 0 *)
  let multiple =
    transitivity (transitivity (sym (a.multiply q modulus)) (a.multiply_congruence (reflexive quotient) vanishing))
      (a.multiply_zero quotient) in
  let th =
    if Big_natural.is_zero r then multiple
    else
      let remainder = a.numeral r in
      (* ⊢ C(c) = C(q m) + C(r) = 0 + C(r) = C(r) *)
      transitivity (transitivity (sym (a.add product r)) (a.add_congruence multiple (reflexive remainder))) (a.zero_add remainder) in
  (* The engine's sums and products are of the numerals it writes, so the
     equation begins at the numeral of [c] exactly; anything else is a
     defect of the engine. *)
  if not (alpha_equal (left_side (conclusion th)) (a.numeral c)) then Internal_error.violated "a residue does not begin at its numeral";
  (th, r)
