[@@@warning "+4"]

(** Certificates of infeasibility for linear constraints.  See the
    interface. *)

module Z = Big_integer

type builder = { mutable count : int }

type cert = { id : int; fact : Linear_form.constraint_; step : step; owner : builder }

and step =
  | Hypothesis of int
  | Combination of (Z.t * cert) list * Z.t
  | Tightened of Z.t * cert

type refutation =
  | Absurd of cert
  | Cases of {
      form : Linear_form.t;
      bound : Z.t;
      below : int;
      above : int;
      if_below : refutation;
      if_above : refutation;
    }

let builder () = { count = 0 }

let node b fact step =
  let belongs c = if c.owner != b then invalid_arg "Linear_certificate.node: a part belongs to another builder" in
  (match step with
   | Hypothesis i ->
       if i < 0 then invalid_arg "Linear_certificate.node: a negative hypothesis number"
   | Combination (parts, slack) ->
       if List.is_empty parts || Z.is_negative slack || List.exists (fun (k, _) -> Z.sign k <= 0) parts then
         invalid_arg "Linear_certificate.node: an invalid combination";
       List.iter (fun (_, part) -> belongs part) parts
   | Tightened (g, part) ->
       belongs part;
       if Z.compare g Z.one <= 0 || part.fact.strict ||
          List.exists (fun (_, coefficient) -> Option.is_none (Z.quotient_exact coefficient g)) part.fact.form.terms then
         invalid_arg "Linear_certificate.node: an invalid tightening");
  if b.count = max_int then invalid_arg "Linear_certificate.node: certificate numbering exhausted";
  b.count <- b.count + 1;
  { id = b.count; fact; step; owner = b }

let hypothesis b i fact = node b fact (Hypothesis i)

let combine b ?(slack = Z.zero) parts =
  if List.is_empty parts then invalid_arg "Linear_certificate.combine: no parts";
  if Z.is_negative slack then invalid_arg "Linear_certificate.combine: a negative slack";
  if List.exists (fun (k, _) -> Z.sign k <= 0) parts then
    invalid_arg "Linear_certificate.combine: a multiplier that is not positive";
  let form = List.fold_left (fun acc (k, (c : cert)) -> Linear_form.add acc (Linear_form.scale k c.fact.form))
      (Linear_form.constant slack) parts in
  let strict = List.exists (fun (_, (c : cert)) -> c.fact.strict) parts in
  node b { form; strict } (Combination (parts, slack))

let tighten b g (c : cert) =
  if Z.compare g Z.one <= 0 then invalid_arg "Linear_certificate.tighten: the divisor is not greater than one";
  if c.fact.strict then invalid_arg "Linear_certificate.tighten: a strict constraint";
  node b { form = Linear_form.divide g c.fact.form; strict = false } (Tightened (g, c))

let real_shadow b x (lower : cert) (upper : cert) =
  let a = Linear_form.coefficient x lower.fact.form and minus_b = Linear_form.coefficient x upper.fact.form in
  if Z.sign a <= 0 || Z.sign minus_b >= 0 then invalid_arg "Linear_certificate.real_shadow: not a lower and an upper bound";
  let b' = Z.neg minus_b in
  let g = Z.gcd a b' in
  let exact k = Internal_error.expected "an exact quotient" (Z.quotient_exact k g) in
  combine b [ (exact b', lower); (exact a, upper) ]
