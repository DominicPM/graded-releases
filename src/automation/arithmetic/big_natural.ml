[@@@warning "+4"]

(** Natural numbers of any size as arrays of limbs in base [2 ^ 30].  See
    the interface.

    Each algorithm is the schoolbook one, on limbs rather than decimal
    digits.  A limb is below [2 ^ 30], so the product of two limbs plus a
    limb and a carry stays below [2 ^ 62], the largest a machine integer
    holds: every step runs on native arithmetic without overflow. *)

type t = int array

let limb_bits = 30
let base = 1 lsl limb_bits
let mask = base - 1

exception Limit_exceeded

type limits = {max_bits : int; step : unit -> unit; mutable polling : bool}
let limits = Domain.DLS.new_key (fun () -> None)

(* Diagnostic callbacks may themselves print a coefficient. Keep their size
   checks active without recursively invoking the same work callback. *)
let poll_policy policy =
  if not policy.polling then (
    policy.polling <- true;
    match policy.step () with
    | () -> policy.polling <- false
    | exception error ->
        policy.polling <- false;
        let backtrace = Printexc.get_raw_backtrace () in
        Printexc.raise_with_backtrace error backtrace)

let with_limits ~max_bits ~step action =
  if max_bits < 1 then invalid_arg "Big_natural.with_limits: nonpositive bit limit";
  let previous = Domain.DLS.get limits in
  let active = match previous with
    | None -> {max_bits; step; polling = false}
    | Some outer -> {max_bits = min max_bits outer.max_bits;
                     step = (fun () -> poll_policy outer; step ()); polling = false} in
  let installed = Some active in
  match (Domain.DLS.set limits installed; action ()) with
  | value -> Domain.DLS.set limits previous; value
  | exception error ->
      Domain.DLS.set limits previous;
      let backtrace = Printexc.get_raw_backtrace () in
      Printexc.raise_with_backtrace error backtrace

let poll () = match Domain.DLS.get limits with None -> () | Some policy -> poll_policy policy
let poll_at index = if index land 63 = 0 then poll ()

let width x =
  let rec go x n = if x = 0 then n else go (x lsr 1) (n + 1) in
  go x 0

let check_size a length =
  match Domain.DLS.get limits with
  | None -> ()
  | Some policy ->
      poll_policy policy;
      if length > 0 then (
        let complete = length - 1 in
        if complete > policy.max_bits / limb_bits
           || complete * limb_bits > policy.max_bits - width a.(complete)
        then raise Limit_exceeded)

let check a = check_size a (Array.length a)

(* A single extra limb permits carries and division normalisation. This is a
   bounded scratch allowance, not permission for a larger returned number. *)
let allocation length extra =
  if extra < 0 || length < 0 || length > Sys.max_array_length - extra then
    invalid_arg "Big_natural: limb allocation exceeds the machine range";
  let count = length + extra in
  (match Domain.DLS.get limits with
   | None -> ()
   | Some policy ->
       poll_policy policy;
       let limbs = (policy.max_bits - 1) / limb_bits + 1 in
       if count > limbs + 1 then raise Limit_exceeded);
  count

(** The array without its leading zero limbs: the unique form. *)
let normalise (a : int array) : t =
  let n = ref (Array.length a) in
  while !n > 0 && a.(!n - 1) = 0 do poll_at !n; decr n done;
  check_size a !n;
  if !n = Array.length a then a else Array.sub a 0 !n

let zero : t = [||]
let one : t = [| 1 |]
let is_zero (a : t) = Array.length a = 0
let is_one (a : t) = Array.length a = 1 && a.(0) = 1
let is_even (a : t) = Array.length a = 0 || a.(0) land 1 = 0

let of_int n =
  if n < 0 then invalid_arg "Big_natural.of_int: negative";
  (match Domain.DLS.get limits with
   | None -> ()
   | Some policy -> poll_policy policy; if width n > policy.max_bits then raise Limit_exceeded);
  let rec limbs n = if n = 0 then [] else (n land mask) :: limbs (n lsr limb_bits) in
  let value = Array.of_list (limbs n) in
  check value; value

(* Three limbs hold 90 bits; a machine integer holds 62 and a sign, so the
   third limb may be at most 3. *)
let to_int (a : t) =
  match Array.length a with
  | 0 -> Some 0
  | 1 -> Some a.(0)
  | 2 -> Some (a.(0) lor (a.(1) lsl limb_bits))
  | 3 when a.(2) < 4 -> Some (a.(0) lor (a.(1) lsl limb_bits) lor (a.(2) lsl (2 * limb_bits)))
  | _ -> None

let bit_length (a : t) =
  let n = Array.length a in
  if n = 0 then 0
  else
    (n - 1) * limb_bits + width a.(n - 1)

let bits (a : t) =
  check a;
  List.init (bit_length a) (fun i -> poll_at i; (a.(i / limb_bits) lsr (i mod limb_bits)) land 1 = 1)

let of_bits digits =
  let policy = Domain.DLS.get limits in
  let n = List.fold_left (fun count _ ->
      poll_at count;
      (match policy with Some policy when count = policy.max_bits -> raise Limit_exceeded | _ -> ());
      if count = max_int then invalid_arg "Big_natural.of_bits: too many digits";
      count + 1) 0 digits in
  let count = if n = 0 then 0 else (n - 1) / limb_bits + 1 in
  let limbs = Array.make (allocation count 0) 0 in
  List.iteri (fun i bit -> poll_at i; if bit then limbs.(i / limb_bits) <- limbs.(i / limb_bits) lor (1 lsl (i mod limb_bits))) digits;
  normalise limbs

(* Zarith reads and writes a magnitude as its bytes, least significant
   first, so each conversion is one pass over the limbs. A limb starts within
   a byte and spans at most five: its first seven bits at most and its own
   thirty. *)
let to_z ~step (a : t) =
  check a;
  let length = bit_length a in
  let bytes = Bytes.make ((length + 7) / 8) '\000' in
  Array.iteri (fun index limb ->
      step ();
      poll_at index;
      let start = index * limb_bits in
      let rec store at rest =
        if rest <> 0 then begin
          Bytes.set bytes at (Char.chr (Char.code (Bytes.get bytes at) lor (rest land 0xff)));
          store (at + 1) (rest lsr 8)
        end in
      store (start / 8) (limb lsl (start mod 8))) a;
  Z.of_bits (Bytes.unsafe_to_string bytes)

let of_z ~step value =
  if Z.sign value < 0 then invalid_arg "Big_natural.of_z: negative";
  let length = Z.numbits value in
  (match Domain.DLS.get limits with
   | Some policy when length > policy.max_bits -> raise Limit_exceeded
   | Some _ | None -> ());
  let bytes = Z.to_bits value in
  let count = (length + limb_bits - 1) / limb_bits in
  let limbs = Array.make (allocation count 0) 0 in
  Array.iteri (fun index _ ->
      step ();
      poll_at index;
      let start = index * limb_bits in
      let rec load offset =
        let at = start / 8 + offset in
        if offset = 5 || at >= String.length bytes then 0
        else (Char.code (String.get bytes at) lsl (8 * offset)) lor load (offset + 1) in
      limbs.(index) <- (load 0 lsr (start mod 8)) land mask) limbs;
  normalise limbs

let compare (a : t) (b : t) =
  check a; check b;
  let la = Array.length a and lb = Array.length b in
  if la <> lb then Int.compare la lb
  else
    let rec from i = if i < 0 then 0 else (poll_at i; match Int.compare a.(i) b.(i) with 0 -> from (i - 1) | c -> c) in
    from (la - 1)

let equal (a : t) (b : t) = compare a b = 0

let hash (a : t) =
  match Domain.DLS.get limits with
  | None -> Array.fold_left (fun acc limb -> (acc * 65599 + limb + 1) land max_int) 17 a
  | Some _ ->
      check a;
      let rec go index result =
        if index = Array.length a then result else (
          poll_at index;
          go (index + 1) ((result * 65599 + a.(index) + 1) land max_int)) in
      go 0 17

let add (a : t) (b : t) =
  check a; check b;
  let a, b = if Array.length a >= Array.length b then (a, b) else (b, a) in
  let la = Array.length a and lb = Array.length b in
  let r = Array.make (allocation la 1) 0 in
  let carry = ref 0 in
  for i = 0 to la - 1 do
    poll_at i;
    let s = a.(i) + (if i < lb then b.(i) else 0) + !carry in
    r.(i) <- s land mask;
    carry := s lsr limb_bits
  done;
  r.(la) <- !carry;
  normalise r

let sub (a : t) (b : t) =
  check a; check b;
  let la = Array.length a and lb = Array.length b in
  if lb > la then invalid_arg "Big_natural.sub";
  let r = Array.make (allocation la 0) 0 in
  let borrow = ref 0 in
  for i = 0 to la - 1 do
    poll_at i;
    let d = a.(i) - (if i < lb then b.(i) else 0) - !borrow in
    if d < 0 then (r.(i) <- d + base; borrow := 1) else (r.(i) <- d; borrow := 0)
  done;
  if !borrow <> 0 then invalid_arg "Big_natural.sub";
  normalise r

let mul (a : t) (b : t) =
  check a; check b;
  let la = Array.length a and lb = Array.length b in
  if la = 0 || lb = 0 then zero
  else begin
    let r = Array.make (allocation la lb) 0 in
    for i = 0 to la - 1 do
      poll ();
      let carry = ref 0 in
      let x = a.(i) in
      for j = 0 to lb - 1 do
        poll_at j;
        let s = r.(i + j) + x * b.(j) + !carry in
        r.(i + j) <- s land mask;
        carry := s lsr limb_bits
      done;
      r.(i + lb) <- !carry
    done;
    normalise r
  end

(** The number shifted left by [k < 30] binary digits, into [extra] more
    limbs than it has. *)
let shift_left_into (a : t) k extra =
  let n = Array.length a in
  let r = Array.make (allocation n extra) 0 in
  let carry = ref 0 in
  for i = 0 to n - 1 do
    poll_at i;
    let s = (a.(i) lsl k) lor !carry in
    r.(i) <- s land mask;
    carry := a.(i) lsr (limb_bits - k)
  done;
  if extra > 0 then r.(n) <- !carry;
  r

(** The limbs shifted right by [k < 30] binary digits. *)
let shift_right (a : int array) k =
  let n = Array.length a in
  let r = Array.make (allocation n 0) 0 in
  for i = 0 to n - 1 do
    poll_at i;
    let high = if i + 1 < n then (a.(i + 1) lsl (limb_bits - k)) land mask else 0 in
    r.(i) <- (a.(i) lsr k) lor high
  done;
  normalise r

let shift (a : t) = check a; if is_zero a then a else normalise (shift_left_into a 1 1)

let half (a : t) = check a; shift_right a 1

(** Division by a single limb [d > 0], from the top limb down: each step
    divides a remainder below [d] followed by the next limb, below
    [d ⋅ 2 ^ 30 ≤ 2 ^ 60]. *)
let divmod_limb (a : t) d =
  let n = Array.length a in
  let q = Array.make (allocation n 0) 0 in
  let r = ref 0 in
  for i = n - 1 downto 0 do
    poll_at i;
    let current = (!r lsl limb_bits) lor a.(i) in
    q.(i) <- current / d;
    r := current mod d
  done;
  (normalise q, of_int !r)

(** Knuth's algorithm D.  The divisor is first shifted so that its top limb
    has its highest digit set; then each digit [q̂] of the quotient, estimated
    from the top two limbs of the running remainder and the top limb of the
    divisor, is at most two too large, and the test against the second limb
    corrects it to at most one too large.  The multiple [q̂ ⋅ v] is
    subtracted, and where that leaves the remainder negative, [v] is added
    back once and [q̂] lowered.  The remainder is shifted back at the end. *)
let divmod_long (a : t) (b : t) =
  let n = Array.length b in
  let m = Array.length a - n in
  let top = b.(n - 1) in
  let rec leading k x = if x land (1 lsl (limb_bits - 1)) <> 0 then k else leading (k + 1) (x lsl 1) in
  let s = leading 0 top in
  let v = shift_left_into b s 0 and u = shift_left_into a s 1 in
  let q = Array.make (allocation m 1) 0 in
  for j = m downto 0 do
    poll ();
    let numerator = (u.(j + n) lsl limb_bits) lor u.(j + n - 1) in
    let qhat = ref (numerator / v.(n - 1)) and rhat = ref (numerator mod v.(n - 1)) in
    let continue = ref true in
    while !continue && (!qhat >= base || !qhat * v.(n - 2) > (!rhat lsl limb_bits) lor u.(j + n - 2)) do
      poll ();
      decr qhat;
      rhat := !rhat + v.(n - 1);
      if !rhat >= base then continue := false
    done;
    (* u[j .. j + n] -= q̂ ⋅ v, with a signed borrow [k]. *)
    let k = ref 0 in
    for i = 0 to n - 1 do
      poll_at i;
      let p = !qhat * v.(i) in
      let t = u.(i + j) - !k - (p land mask) in
      u.(i + j) <- t land mask;
      k := (p lsr limb_bits) - (t asr limb_bits)
    done;
    let t = u.(j + n) - !k in
    if t >= 0 then (u.(j + n) <- t; q.(j) <- !qhat)
    else begin
      (* One too large: add the divisor back, the carry cancelling the
         negative top limb. *)
      q.(j) <- !qhat - 1;
      let carry = ref 0 in
      for i = 0 to n - 1 do
        poll_at i;
        let t = u.(i + j) + v.(i) + !carry in
        u.(i + j) <- t land mask;
        carry := t lsr limb_bits
      done;
      u.(j + n) <- (t + !carry) land mask
    end
  done;
  (normalise q, shift_right (Array.sub u 0 n) s)

let divmod (a : t) (b : t) =
  check a; check b;
  if is_zero b then raise Division_by_zero;
  if compare a b < 0 then (zero, a)
  else if Array.length b = 1 then divmod_limb a b.(0)
  else divmod_long a b

let rec gcd a b = check a; check b; if is_zero b then a else gcd b (snd (divmod a b))

let pow a n =
  if n < 0 then invalid_arg "Big_natural.pow: negative exponent";
  check a;
  let rec go a n acc =
    poll ();
    if n = 0 then acc else go (if n > 1 then mul a a else a) (n lsr 1) (if n land 1 = 1 then mul acc a else acc) in
  go a n one

(** Decimal digits are read and written nine at a time, [10 ^ 9] being below
    a limb. *)
let chunk = 1_000_000_000

let of_string text =
  if String.equal text "" then failwith "Big_natural.of_string: no digits";
  String.iteri (fun i c -> poll_at i; if c < '0' || c > '9' then failwith "Big_natural.of_string: not a decimal digit") text;
  let length = String.length text in
  let first = match length mod 9 with 0 -> 9 | r -> r in
  let rec go acc position =
    if position >= length then acc
    else
      let digits = String.sub text position 9 in
      go (add (mul acc (of_int chunk)) (of_int (int_of_string digits))) (position + 9) in
  go (of_int (int_of_string (String.sub text 0 first))) first

let to_string a =
  check a;
  if is_zero a then "0"
  else
    let rec groups a acc =
      if is_zero a then acc
      else
        let q, r = divmod_limb a chunk in
        groups q (Internal_error.expected "a digit below the base" (to_int r) :: acc) in
    match groups a [] with
    | [] -> "0"
    | first :: rest -> String.concat "" (string_of_int first :: List.map (Printf.sprintf "%09d") rest)
