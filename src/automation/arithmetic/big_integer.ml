[@@@warning "+4"]

(** Signed arbitrary-precision integers.  See the interface. *)

(* A value that fits a machine integer, other than [min_int], is [Small];
   any other is [Large], a sign and a magnitude of at least [2 ^ 62].  The
   form is unique, so two equal integers are structurally equal and hash
   alike, and the machine-sized values most polynomials have are computed
   with native arithmetic. *)
type t =
  | Small of int
  | Large of bool * Big_natural.t

let of_natural_signed negative magnitude =
  match Big_natural.to_int magnitude with
  | Some m -> Small (if negative then - m else m)
  | None -> Large (negative, magnitude)

let of_natural n = of_natural_signed false n

let zero = Small 0
let one = Small 1

let of_int n =
  if n = min_int then Large (true, Big_natural.add (Big_natural.of_int max_int) Big_natural.one) else Small n

let to_int = function
  | Small n -> Some n
  | Large (_, _) as a -> if a = of_int min_int then Some min_int else None

let magnitude = function
  | Small n -> Big_natural.of_int (Stdlib.abs n)
  | Large (_, m) -> m

let sign = function
  | Small n -> Int.compare n 0
  | Large (negative, _) -> if negative then -1 else 1

let is_zero = function Small n -> n = 0 | Large (_, _) -> false
let is_one = function Small n -> n = 1 | Large (_, _) -> false
let is_negative a = sign a < 0

let neg = function
  | Small n -> Small (- n)
  | Large (negative, m) -> of_natural_signed (not negative) m

let abs a = if is_negative a then neg a else a

let to_z ~step = function
  | Small n -> step (); Z.of_int n
  | Large (negative, m) -> let z = Big_natural.to_z ~step m in if negative then Z.neg z else z

let of_z ~step value =
  if Z.fits_int value && not (Z.equal value (Z.of_int min_int)) then (step (); Small (Z.to_int value))
  else of_natural_signed (Z.sign value < 0) (Big_natural.of_z ~step (Z.abs value))

let big = function
  | Small n -> (n < 0, Big_natural.of_int (Stdlib.abs n))
  | Large (negative, m) -> (negative, m)

let add_big a b =
  let na, ma = big a and nb, mb = big b in
  if na = nb then of_natural_signed na (Big_natural.add ma mb)
  else
    match Big_natural.compare ma mb with
    | 0 -> zero
    | c when c > 0 -> of_natural_signed na (Big_natural.sub ma mb)
    | _ -> of_natural_signed nb (Big_natural.sub mb ma)

let add a b =
  match a, b with
  | Small x, Small y ->
      let r = x + y in
      (* An overflow shows as a sum whose sign is not that of both summands. *)
      if (x >= 0) = (y >= 0) && (r >= 0) <> (x >= 0) then add_big a b else if r = min_int then add_big a b else Small r
  | (Small _ | Large _), (Small _ | Large _) -> add_big a b

let sub a b = add a (neg b)

let mul a b =
  match a, b with
  (* Below 2 ^ 31 each, the product is below 2 ^ 62, a machine integer. *)
  | Small x, Small y when Stdlib.abs x < 1 lsl 31 && Stdlib.abs y < 1 lsl 31 -> Small (x * y)
  | (Small _ | Large _), (Small _ | Large _) ->
      let na, ma = big a and nb, mb = big b in
      of_natural_signed (na <> nb) (Big_natural.mul ma mb)

let compare a b =
  match a, b with
  | Small x, Small y -> Int.compare x y
  | (Small _ | Large _), (Small _ | Large _) ->
      let na, ma = big a and nb, mb = big b in
      (match na, nb with
       | false, true -> 1
       | true, false -> -1
       | false, false -> Big_natural.compare ma mb
       | true, true -> Big_natural.compare mb ma)

let equal a b =
  match a, b with
  | Small x, Small y -> Int.equal x y
  | Large (negative, m), Large (other, n) -> Bool.equal negative other && Big_natural.compare m n = 0
  | Small _, Large (_, _) | Large (_, _), Small _ -> false

let is_even = function
  | Small n -> n land 1 = 0
  | Large (_, m) -> Big_natural.is_even m

let half = function
  | Small n -> Small (n / 2)
  | Large (negative, m) -> of_natural_signed negative (Big_natural.half m)

let quotient_exact a b =
  if is_zero b then None
  else
    match a, b with
    | Small x, Small y -> if x mod y = 0 then Some (Small (x / y)) else None
    | (Small _ | Large _), (Small _ | Large _) ->
        let na, ma = big a and nb, mb = big b in
        let q, r = Big_natural.divmod ma mb in
        if Big_natural.is_zero r then Some (of_natural_signed (na <> nb) q) else None

let residue a m =
  let negative, ma = big a in
  let _, r = Big_natural.divmod ma m in
  if negative && not (Big_natural.is_zero r) then Big_natural.sub m r else r

let to_string a =
  let negative, m = big a in
  (if negative then "-" else "") ^ Big_natural.to_string m

let hash = function
  | Small n -> n land max_int
  | Large (negative, m) -> (Big_natural.hash m * 2 + Bool.to_int negative) land max_int

let gcd a b = of_natural (Big_natural.gcd (magnitude a) (magnitude b))

(* Floor division by a positive divisor: toward zero, then one lower for a
   negative dividend that leaves a remainder. *)
let floor_div a b =
  if sign b <= 0 then invalid_arg "Big_integer.floor_div: the divisor is not positive";
  match a, b with
  | Small x, Small y -> Small (if x mod y < 0 then x / y - 1 else x / y)
  | (Small _ | Large _), (Small _ | Large _) ->
      let negative, ma = big a in
      let q, r = Big_natural.divmod ma (magnitude b) in
      if not negative then of_natural q
      else neg (of_natural (if Big_natural.is_zero r then q else Big_natural.add q Big_natural.one))

let ceil_div a b = neg (floor_div (neg a) b)

let min a b = if compare a b <= 0 then a else b
let max a b = if compare a b >= 0 then a else b
