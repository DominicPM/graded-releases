type integer = Z.t
type natural = Z.t
type rational = Q.t

exception Limit_exceeded

(* The hooks of the scopes in force, caller's first, as one step, and the
   guard that keeps arithmetic inside any of them from running them again,
   which every scope of a nest shares. *)
type work = { step : unit -> unit; polling : bool ref }
type limits = { bits : int; intermediate_bits : int; work : work }
let active = Domain.DLS.new_key (fun () -> None)

let poll limits =
  let work = limits.work in
  if not !(work.polling) then begin
    work.polling := true;
    match work.step () with
    | () -> work.polling := false
    | exception error ->
        work.polling := false;
        let backtrace = Printexc.get_raw_backtrace () in
        Printexc.raise_with_backtrace error backtrace
  end

let with_limits ~max_bits ~max_intermediate_bits ~step action =
  if max_bits <= 0 || max_intermediate_bits < max_bits then
    invalid_arg "exact arithmetic: invalid coefficient/intermediate bit limits";
  let previous = Domain.DLS.get active in
  let limits = match previous with
    | None -> { bits = max_bits; intermediate_bits = max_intermediate_bits;
        work = { step; polling = ref false } }
    | Some outer -> { bits = min max_bits outer.bits;
        intermediate_bits = min max_intermediate_bits outer.intermediate_bits;
        work = { step = (fun () -> outer.work.step (); step ()); polling = outer.work.polling } } in
  let scope = Some limits in
  match (Domain.DLS.set active scope; action ()) with
  | value -> Domain.DLS.set active previous; value
  | exception error ->
      Domain.DLS.set active previous;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let check bits value = if Z.numbits value > bits then raise Limit_exceeded
let input limits value = poll limits; check limits.bits value
let retain limits value = check limits.bits value; value

(* Estimate a GMP result before allocating it. These upper bounds are
   deliberately conservative; even a result which would fit can be refused
   when its unreduced intermediate cannot be admitted. *)
let intermediate limits operation left right =
  poll limits;
  check limits.intermediate_bits left;
  check limits.intermediate_bits right;
  let value = operation left right in
  poll limits;
  check limits.intermediate_bits value;
  value

let sum limits operation left right =
  let bits = max (Z.numbits left) (Z.numbits right) in
  if not (Z.equal left Z.zero || Z.equal right Z.zero) && bits >= limits.intermediate_bits then
    raise Limit_exceeded;
  intermediate limits operation left right

let product limits left right =
  let left_bits = Z.numbits left and right_bits = Z.numbits right in
  if left_bits <> 0 && right_bits <> 0 && left_bits > limits.intermediate_bits - right_bits then
    raise Limit_exceeded;
  intermediate limits Z.mul left right

let quotient limits left right = intermediate limits Z.divexact left right
let gcd limits left right = intermediate limits Z.gcd left right

(* The work of an unmonitored operation beyond what its program's steps
   stand for, charged to the solver work hook wherever one is installed.
   GMP adds, subtracts, compares and negates in time linear in the wider
   operand's limbs, and multiplies, divides and takes the greatest common
   divisors that reduce every rational in time that grows with the product
   of the operands' limbs; one step is worth about four limb products. So an
   operation charges a quarter of the limbs beyond one, rounded up: of the
   wider operand for the first kind and of the product of the operands'
   limbs for the second. The rounding gives every operation on a larger
   operand at least one step, which its allocation and call already cost.
   An operand of one limb, below 2^64 in magnitude, costs about what a step
   stands for and is charged nothing more; one that Zarith holds unboxed,
   below 2^62, is recognised without asking its size. *)
let unboxed (value : Z.t) = Obj.is_int (Obj.repr value)
let unboxed_rational value = unboxed (Q.num value) && unboxed (Q.den value)
let width value = max (Z.size (Q.num value)) (Z.size (Q.den value))
let quarter limbs = Solver_control.charge ((limbs + 2) / 4)
let charge_size value = if not (unboxed value) then quarter (Z.size value)
let charge_linear left right =
  if not (unboxed left && unboxed right) then quarter (max (Z.size left) (Z.size right))
let charge_product left right =
  if not (unboxed left && unboxed right) then quarter (Z.size left * Z.size right)
let charge_rational value = if not (unboxed_rational value) then quarter (width value)
let charge_rationals_linear left right =
  if not (unboxed_rational left && unboxed_rational right) then quarter (max (width left) (width right))
let charge_rationals left right =
  if not (unboxed_rational left && unboxed_rational right) then quarter (width left * width right)
let charge_floor value = charge_product (Q.num value) (Q.den value)
let free _ = ()

let unary charge operation value = match Domain.DLS.get active with
  | None -> charge value; operation value
  | Some limits ->
      input limits value;
      let result = operation value in
      poll limits;
      retain limits result

let binary charge operation bounded left right = match Domain.DLS.get active with
  | None -> charge left right; operation left right
  | Some limits -> input limits left; input limits right; retain limits (bounded limits left right)

let rational_input limits value =
  poll limits;
  check limits.bits (Q.num value);
  check limits.bits (Q.den value)

let rational_result limits numerator denominator =
  check limits.bits numerator;
  check limits.bits denominator;
  poll limits;
  let value = Q.make numerator denominator in
  poll limits;
  rational_input limits value;
  value

let rational_binary charge operation bounded left right = match Domain.DLS.get active with
  | None -> charge left right; operation left right
  | Some limits -> rational_input limits left; rational_input limits right; bounded limits left right

let rational_sum limits operation left right =
  let n1 = Q.num left and d1 = Q.den left and n2 = Q.num right and d2 = Q.den right in
  let common = gcd limits d1 d2 in
  let a = quotient limits d1 common and b = quotient limits d2 common in
  let numerator = sum limits operation (product limits n1 b) (product limits n2 a) in
  if Z.equal numerator Z.zero then Q.zero else
  let cancelled = gcd limits numerator common in
  rational_result limits (quotient limits numerator cancelled)
    (product limits a (quotient limits d2 cancelled))

let rational_product limits left right =
  let n1 = Q.num left and d1 = Q.den left and n2 = Q.num right and d2 = Q.den right in
  if Z.equal n1 Z.zero || Z.equal n2 Z.zero then Q.zero else
  let first = gcd limits n1 d2 and second = gcd limits n2 d1 in
  rational_result limits
    (product limits (quotient limits n1 first) (quotient limits n2 second))
    (product limits (quotient limits d1 second) (quotient limits d2 first))

let observe_integer value = match Domain.DLS.get active with
  | None -> ()
  | Some limits -> input limits value

let observe_integers charge left right = match Domain.DLS.get active with
  | None -> charge left right
  | Some limits -> input limits left; input limits right

let observe_rational charge value = match Domain.DLS.get active with
  | None -> charge value
  | Some limits -> rational_input limits value

let observe_rationals charge left right = match Domain.DLS.get active with
  | None -> charge left right
  | Some limits -> rational_input limits left; rational_input limits right

let natural_of_integer value =
  observe_integer value;
  if Z.sign value < 0 then None else Some value
let integer_of_natural value = unary free Fun.id value
let zero_natural = Z.zero
let successor_natural value = binary charge_linear Z.add (fun limits -> sum limits Z.add) value Z.one
let predecessor_natural value =
  unary charge_size (fun value -> if Z.equal value Z.zero then Z.zero else Z.pred value) value
let add_natural = binary charge_linear Z.add (fun limits -> sum limits Z.add)
let subtract_natural =
  let subtract left right = if Z.compare left right < 0 then Z.zero else Z.sub left right in
  binary charge_linear subtract (fun limits -> intermediate limits subtract)
let multiply_natural = binary charge_product Z.mul product
let equal_natural left right =
  observe_integers charge_linear left right;
  Z.equal left right
let less_equal_natural left right =
  observe_integers charge_linear left right;
  Z.compare left right <= 0
let divide_remainder_natural left right =
  observe_integers charge_product left right;
  let result = if Z.equal right Z.zero then Z.zero, left else Z.ediv_rem left right in
  (match Domain.DLS.get active with
   | None -> ()
   | Some limits -> poll limits; check limits.bits (fst result); check limits.bits (snd result));
  result
let natural_of_decimal text =
  match Domain.DLS.get active with
  | None ->
      if String.length text = 0 || not (String.for_all (function '0' .. '9' -> true | _ -> false) text) then None
      else Some (Z.of_string_base 10 text)
  | Some limits ->
      let rec read index value =
        if index = String.length text then Some value else
        let digit = text.[index] in
        if index land 63 = 0 then poll limits;
        if digit < '0' || digit > '9' then None else
        let value = if Z.equal value Z.zero then
          retain limits (Z.of_int (Char.code digit - Char.code '0')) else
          retain limits (sum limits Z.add (product limits value (Z.of_int 10))
              (Z.of_int (Char.code digit - Char.code '0'))) in
        read (index + 1) value in
      if String.length text = 0 then None else read 0 Z.zero
let natural_literal text =
  match natural_of_decimal text with Some value -> value | None -> invalid_arg "invalid generated natural literal"
let natural_of_small value =
  if value < 0 then invalid_arg "negative generated natural literal" else unary free Fun.id (Z.of_int value)
let[@inline] natural_is_small (value : natural) = unboxed value
let[@inline] natural_to_small (value : natural) : int = Obj.obj (Obj.repr value)
let natural_low_bits value =
  observe_integer value;
  Z.to_int64 (Z.signed_extract value 0 64)
let natural_index value =
  observe_integer value;
  if Z.fits_int value then Some (Z.to_int value) else None
let natural_slot value =
  observe_integer value;
  if Z.fits_int value then Z.to_int value else max_int
let natural_of_index index =
  if index < 0 then invalid_arg "negative array index" else unary free Fun.id (Z.of_int index)
let digits text = String.length text > 0 && String.for_all (function '0' .. '9' -> true | _ -> false) text
let signed text = if String.length text > 1 && text.[0] = '-' then String.sub text 1 (String.length text - 1) else text
let natural_decimal value = Z.to_string value
let integer_decimal value = Z.to_string value
let integer_of_decimal text =
  if digits (signed text) then Z.of_string text else invalid_arg ("invalid decimal integer " ^ text)
let rational_decimal value =
  if Z.equal (Q.den value) Z.one then Z.to_string (Q.num value)
  else Z.to_string (Q.num value) ^ "/" ^ Z.to_string (Q.den value)
let rational_of_decimal text =
  let invalid () = invalid_arg ("invalid decimal rational " ^ text) in
  match String.index_opt text '/' with
  | None -> Q.of_bigint (integer_of_decimal text)
  | Some slash ->
      let numerator = String.sub text 0 slash and denominator = String.sub text (slash + 1) (String.length text - slash - 1) in
      if not (digits (signed numerator) && digits denominator) then invalid () else
      let denominator = Z.of_string denominator in
      if Z.equal denominator Z.zero then invalid () else Q.make (Z.of_string numerator) denominator
let make numerator denominator = match Domain.DLS.get active with
  | None ->
      if Z.equal denominator Z.zero then None
      else (charge_product numerator denominator; Some (Q.make numerator denominator))
  | Some limits -> input limits numerator; input limits denominator;
      if Z.equal denominator Z.zero then None else Some (rational_result limits numerator denominator)
let from_representative numerator denominator_code = match Domain.DLS.get active with
  | None -> charge_product numerator denominator_code; Q.make numerator (Z.succ denominator_code)
  | Some limits -> input limits numerator; input limits denominator_code;
      let denominator = sum limits Z.add denominator_code Z.one in
      poll limits;
      let value = Q.make numerator denominator in
      rational_input limits value;
      value
let of_representative (numerator, denominator_code) = from_representative numerator denominator_code
let from_integer value =
  match Domain.DLS.get active with
  | None -> Q.of_bigint value
  | Some limits -> input limits value;
      let result = Q.of_bigint value in poll limits; result
let numerator value =
  observe_rational free value;
  Q.num value
let denominator value =
  observe_rational free value;
  Q.den value
let add_integer = binary charge_linear Z.add (fun limits -> sum limits Z.add)
let multiply_integer = binary charge_product Z.mul product
let negate_integer value = unary charge_size Z.neg value
let zero_integer = Z.zero
let one_integer = Z.one
let equal_integer left right =
  observe_integers charge_linear left right;
  Z.equal left right
let magnitude_integer value = unary charge_size Z.abs value
let natural_part_integer value = unary free (fun value -> if Z.sign value < 0 then Z.zero else value) value

let integer_pair operation left right =
  observe_integers charge_product left right;
  let quotient, remainder = operation left right in
  (match Domain.DLS.get active with
   | None -> ()
   | Some limits ->
       poll limits;
       check limits.bits quotient;
       check limits.bits remainder);
  quotient, remainder

let euclidean_division left right =
  if Z.equal right Z.zero then Z.zero, left else
  let quotient, remainder = Z.ediv_rem left (Z.abs right) in
  (if Z.sign right < 0 then Z.neg quotient else quotient), remainder

let floored_division left right =
  if Z.sign right >= 0 then euclidean_division left right else
  let quotient, remainder = euclidean_division (Z.neg left) (Z.neg right) in
  quotient, Z.neg remainder

let euclidean_quotient_integer left right = fst (integer_pair euclidean_division left right)
let euclidean_remainder_integer left right = snd (integer_pair euclidean_division left right)
let floored_quotient_integer left right = fst (integer_pair floored_division left right)
let floored_remainder_integer left right = snd (integer_pair floored_division left right)
let less_equal_integer left right = less_equal_natural left right
let zero = Q.zero
let one = Q.one
let add = rational_binary charge_rationals Q.add (fun limits -> rational_sum limits Z.add)
let multiply = rational_binary charge_rationals Q.mul rational_product
let negate value = match Domain.DLS.get active with
  | None -> charge_rational value; Q.neg value
  | Some limits -> rational_input limits value;
      let result = Q.neg value in poll limits; rational_input limits result; result
let subtract = rational_binary charge_rationals Q.sub (fun limits -> rational_sum limits Z.sub)
let reciprocal value =
  observe_rational charge_rational value;
  let result = if Q.equal value Q.zero then Q.zero else Q.inv value in
  (match Domain.DLS.get active with
   | None -> ()
   | Some limits -> poll limits; rational_input limits result);
  result
let divide left right = multiply left (reciprocal right)
let compare = rational_binary charge_rationals Q.compare (fun limits left right ->
    Z.compare (product limits (Q.num left) (Q.den right))
      (product limits (Q.num right) (Q.den left)))
let equal left right =
  observe_rationals charge_rationals_linear left right;
  Q.equal left right
let less left right = compare left right < 0
let less_equal left right = compare left right <= 0
let floor value =
  observe_rational charge_floor value;
  Z.fdiv (Q.num value) (Q.den value)
let lowest_code value =
  observe_rational charge_rational value;
  Q.num value, Z.pred (Q.den value)
let in_lowest_terms value =
  observe_rational free value;
  value

(* Zarith represents an integer that fits in an [int] as that [int] itself,
   unboxed ([Z.of_int] is the identity), and a larger one as a block. Each
   fast path tests for the unboxed representation and computes with OCaml
   integers, which cannot overflow where it is taken; every other value goes
   to Zarith with the conventions of the monitored operations above. The
   operations of a generated program's inner loops are inlined into it. *)
module Unlimited = struct
  let[@inline] small (value : natural) = natural_is_small value
  let[@inline] small_value (value : natural) : int = natural_to_small value
  let natural_is_small = natural_is_small
  let natural_to_small = natural_to_small

  (* Factors below this bound have a product that fits in an [int]. *)
  let multiply_bound = 1 lsl ((Sys.int_size - 1) / 2)

  let[@inline] successor_natural value =
    if small value && small_value value < max_int then Z.of_int (small_value value + 1)
    else (charge_size value; Z.succ value)

  let[@inline] predecessor_natural value =
    if small value then (if small_value value = 0 then value else Z.of_int (small_value value - 1))
    else (charge_size value; if Z.equal value Z.zero then Z.zero else Z.pred value)

  let[@inline] add_natural left right =
    if small left && small right then
      let sum = small_value left + small_value right in
      if sum >= 0 then Z.of_int sum else Z.add left right
    else (charge_linear left right; Z.add left right)

  let[@inline] subtract_natural left right =
    if small left && small right then
      (if small_value left <= small_value right then Z.zero else Z.of_int (small_value left - small_value right))
    else (charge_linear left right; if Z.compare left right <= 0 then Z.zero else Z.sub left right)

  let[@inline] multiply_natural left right =
    if small left && small right && small_value left < multiply_bound && small_value right < multiply_bound then
      Z.of_int (small_value left * small_value right)
    else (charge_product left right; Z.mul left right)

  let[@inline] equal_natural left right =
    if small left && small right then small_value left = small_value right
    else (charge_linear left right; Z.equal left right)

  let[@inline] less_equal_natural left right =
    if small left && small right then small_value left <= small_value right
    else (charge_linear left right; Z.compare left right <= 0)

  let[@inline] divide_remainder_natural left right =
    if small left && small right then
      (if small_value right = 0 then Z.zero, left
       else Z.of_int (small_value left / small_value right), Z.of_int (small_value left mod small_value right))
    else if Z.equal right Z.zero then Z.zero, left
    else (charge_product left right; Z.ediv_rem left right)

  let natural_literal text =
    if String.length text = 0 || not (String.for_all (function '0' .. '9' -> true | _ -> false) text) then
      invalid_arg "invalid generated natural literal"
    else Z.of_string_base 10 text

  let[@inline] natural_of_small value =
    if value < 0 then invalid_arg "negative generated natural literal" else Z.of_int value

  let natural_low_bits value =
    if small value then Int64.of_int (small_value value) else Z.to_int64 (Z.signed_extract value 0 64)

  let[@inline] natural_index value =
    if small value then Some (small_value value)
    else if Z.fits_int value then Some (Z.to_int value) else None

  let[@inline] natural_slot value =
    if small value then small_value value
    else if Z.fits_int value then Z.to_int value else max_int

  let[@inline] natural_of_index index =
    if index < 0 then invalid_arg "negative array index" else Z.of_int index

  (* An integer fits an [int] exactly when Zarith holds it unboxed; the
     integer fast paths below test both operands, and the overflow of each
     native result, before trusting it. *)
  let[@inline] integer_of_natural (value : natural) : integer = value

  let[@inline] add_integer left right =
    if small left && small right then
      let a = small_value left and b = small_value right in
      let sum = a + b in
      (* Overflow exactly when both operands have one sign and the sum the
         other. *)
      if (sum lxor a) land (sum lxor b) >= 0 then Z.of_int sum else Z.add left right
    else (charge_linear left right; Z.add left right)

  let[@inline] negate_integer value =
    if small value && small_value value <> min_int then Z.of_int (- small_value value)
    else (charge_size value; Z.neg value)

  let[@inline] multiply_integer left right =
    if small left && small right then
      let a = small_value left and b = small_value right in
      if a < multiply_bound && a > - multiply_bound && b < multiply_bound && b > - multiply_bound then
        Z.of_int (a * b)
      else Z.mul left right
    else (charge_product left right; Z.mul left right)

  let[@inline] equal_integer left right =
    if small left && small right then small_value left = small_value right
    else (charge_linear left right; Z.equal left right)

  let[@inline] less_equal_integer left right =
    if small left && small right then small_value left <= small_value right
    else (charge_linear left right; Z.compare left right <= 0)

  let[@inline] magnitude_integer value =
    if small value && small_value value <> min_int then Z.of_int (abs (small_value value))
    else (charge_size value; Z.abs value)

  let[@inline] natural_part_integer value =
    if small value then (if small_value value < 0 then Z.zero else value)
    else if Z.sign value < 0 then Z.zero else value

  (* Native division by a divisor that is neither zero nor [min_int], of a
     dividend that is not [min_int] when the divisor is minus one, cannot
     overflow; truncating division is then corrected to the Euclidean
     remainder in [0, |b|). *)
  let[@inline] native_division left right =
    small left && small right && small_value right <> 0 && small_value right <> min_int
    && not (small_value left = min_int && small_value right = -1)

  let euclidean_pair a b =
    let q = a / b and r = a mod b in
    if r >= 0 then q, r else if b > 0 then q - 1, r + b else q + 1, r - b

  let floored_pair a b =
    let q = a / b and r = a mod b in
    if r <> 0 && (r lxor b) < 0 then q - 1, r + b else q, r

  let[@inline] euclidean_quotient_integer left right =
    if native_division left right then Z.of_int (fst (euclidean_pair (small_value left) (small_value right)))
    else (charge_product left right; fst (euclidean_division left right))

  let[@inline] euclidean_remainder_integer left right =
    if native_division left right then Z.of_int (snd (euclidean_pair (small_value left) (small_value right)))
    else (charge_product left right; snd (euclidean_division left right))

  let[@inline] floored_quotient_integer left right =
    if native_division left right then Z.of_int (fst (floored_pair (small_value left) (small_value right)))
    else (charge_product left right; fst (floored_division left right))

  let[@inline] floored_remainder_integer left right =
    if native_division left right then Z.of_int (snd (floored_pair (small_value left) (small_value right)))
    else (charge_product left right; snd (floored_division left right))


  (* A rational whose numerator and denominator are both below this bound in
     magnitude has cross products, and sums of two of them, that fit in an
     [int]; Zarith holds such a rational's parts unboxed. *)
  let rational_bound = 1 lsl ((Sys.int_size - 3) / 2)

  let[@inline] small_part (value : integer) =
    small value && small_value value < rational_bound && small_value value > - rational_bound

  let[@inline] small_rational (value : rational) =
    small_part value.Q.num && small value.Q.den && small_value value.Q.den > 0 && small_value value.Q.den < rational_bound

  let rec int_gcd a b = if b = 0 then a else int_gcd b (a mod b)

  (* The rational [numerator / denominator] for a positive denominator, both
     fitting an [int], in lowest terms. *)
  let reduced numerator denominator =
    if numerator = 0 then Q.zero else
    let common = int_gcd (abs numerator) denominator in
    if common = 1 then {Q.num = Z.of_int numerator; den = Z.of_int denominator}
    else {Q.num = Z.of_int (numerator / common); den = Z.of_int (denominator / common)}

  let[@inline] add left right =
    if small_rational left && small_rational right then
      let a = small_value left.Q.num and b = small_value left.Q.den
      and c = small_value right.Q.num and d = small_value right.Q.den in
      if b = d then reduced (a + c) b else reduced (a * d + c * b) (b * d)
    else (charge_rationals left right; Q.add left right)

  let[@inline] negate value =
    if small_rational value then {Q.num = Z.of_int (- small_value value.Q.num); den = value.Q.den}
    else (charge_rational value; Q.neg value)

  let[@inline] subtract left right =
    if small_rational left && small_rational right then
      let a = small_value left.Q.num and b = small_value left.Q.den
      and c = small_value right.Q.num and d = small_value right.Q.den in
      if b = d then reduced (a - c) b else reduced (a * d - c * b) (b * d)
    else (charge_rationals left right; Q.sub left right)

  (* Cross-cancelling first keeps the parts reduced: gcd(a, d) and gcd(c, b)
     are the only common factors of the product of two reduced fractions. *)
  let[@inline] multiply left right =
    if small_rational left && small_rational right then
      let a = small_value left.Q.num and b = small_value left.Q.den
      and c = small_value right.Q.num and d = small_value right.Q.den in
      if a = 0 || c = 0 then Q.zero else
      let first = int_gcd (abs a) d and second = int_gcd (abs c) b in
      {Q.num = Z.of_int ((a / first) * (c / second)); den = Z.of_int ((b / second) * (d / first))}
    else (charge_rationals left right; Q.mul left right)

  let[@inline] reciprocal value =
    if small_rational value then
      let a = small_value value.Q.num and b = small_value value.Q.den in
      if a = 0 then Q.zero else if a > 0 then {Q.num = Z.of_int b; den = Z.of_int a}
      else {Q.num = Z.of_int (- b); den = Z.of_int (- a)}
    else (charge_rational value; if Q.equal value Q.zero then Q.zero else Q.inv value)

  let[@inline] divide left right = multiply left (reciprocal right)

  let[@inline] compare left right =
    if small_rational left && small_rational right then
      Int.compare (small_value left.Q.num * small_value right.Q.den) (small_value right.Q.num * small_value left.Q.den)
    else (charge_rationals left right; Q.compare left right)

  let[@inline] equal left right =
    if small_rational left && small_rational right then
      small_value left.Q.num = small_value right.Q.num && small_value left.Q.den = small_value right.Q.den
    else (charge_rationals_linear left right; Q.equal left right)

  let[@inline] less left right = compare left right < 0
  let[@inline] less_equal left right = compare left right <= 0

  let[@inline] floor (value : rational) = floored_quotient_integer value.Q.num value.Q.den
end
