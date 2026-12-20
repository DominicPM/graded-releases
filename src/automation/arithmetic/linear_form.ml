[@@@warning "+4"]

(** Linear forms over integer unknowns.  See the interface. *)

module Z = Big_integer

module Variable = struct
  type t = int

  let of_int n = if n < 0 then invalid_arg "Linear_form.Variable.of_int: negative" else n
  let to_int v = v
  let compare = Int.compare
  let equal = Int.equal
end

type t = { terms : (Variable.t * Z.t) list; constant : Z.t }

(** Two sorted term lists added, a variable's coefficients summed and a zero
    sum dropped: the merge of two sorted lists. *)
let[@tail_mod_cons] rec merge p q =
  Work_budget.step ();
  match p, q with
  | [], r | r, [] -> r
  | ((v, a) as left) :: p', ((w, b) as right) :: q' ->
      if v < w then left :: merge p' q
      else if w < v then right :: merge p q'
      else
        let s = Z.add a b in
        if Z.is_zero s then merge p' q' else (v, s) :: merge p' q'

let make terms constant =
  let sorted = List.stable_sort (fun (v, _) (w, _) -> Int.compare v w) terms in
  let combined = List.fold_left (fun acc (v, a) ->
      match acc with
      | (w, b) :: rest when w = v -> (v, Z.add a b) :: rest
      | _ -> (v, a) :: acc) [] sorted in
  { terms = List.rev (List.filter (fun (_, a) -> not (Z.is_zero a)) combined); constant }

let constant k = { terms = []; constant = k }
let zero = constant Z.zero
let is_constant f = List.is_empty f.terms

let coefficient v f = match List.assoc_opt v f.terms with Some a -> a | None -> Z.zero

let add f g = { terms = merge f.terms g.terms; constant = Z.add f.constant g.constant }

let scale k f =
  if Z.is_one k then f
  else if Z.is_zero k then zero
  else { terms = List.map (fun (v, a) -> (v, Z.mul k a)) f.terms; constant = Z.mul k f.constant }

let negate f = scale (Z.of_int (-1)) f

let without v f = { f with terms = List.filter (fun (w, _) -> w <> v) f.terms }

let content f = List.fold_left (fun g (_, a) -> Z.gcd g a) Z.zero f.terms

let divide g f =
  if Z.sign g <= 0 then invalid_arg "Linear_form.divide: the divisor is not positive";
  let quotient a = match Z.quotient_exact a g with
    | Some q -> q
    | None -> invalid_arg "Linear_form.divide: the divisor does not divide a coefficient" in
  { terms = List.map (fun (v, a) -> (v, quotient a)) f.terms; constant = Z.floor_div f.constant g }

let equal f g =
  Z.equal f.constant g.constant
  && List.equal (fun (v, a) (w, b) -> v = w && Z.equal a b) f.terms g.terms

let compare f g =
  let rec terms p q = match p, q with
    | [], [] -> 0
    | [], _ -> -1
    | _, [] -> 1
    | (v, a) :: p', (w, b) :: q' ->
        match Int.compare v w with
        | 0 -> (match Z.compare a b with 0 -> terms p' q' | c -> c)
        | c -> c in
  match terms f.terms g.terms with 0 -> Z.compare f.constant g.constant | c -> c

let mix acc value = (acc * 65599 + value) land max_int

let hash_terms terms = List.fold_left (fun acc (v, a) -> mix (mix acc (v + 1)) (Z.hash a)) 17 terms

let hash f = mix (hash_terms f.terms) (Z.hash f.constant)

module Terms = Hashtbl.Make (struct
  type t = (Variable.t * Z.t) list
  let equal = List.equal (fun (v, a) (w, b) -> v = w && Z.equal a b)
  let hash = hash_terms
end)

type constraint_ = { form : t; strict : bool }

let false_constant c =
  is_constant c.form && (Z.is_negative c.form.constant || (c.strict && Z.sign c.form.constant <= 0))

let trivial c = is_constant c.form && not (false_constant c)

let size constraints =
  let bits value = Big_natural.bit_length (Z.magnitude value) in
  Array.fold_left (fun total (row : constraint_) ->
      List.fold_left (fun total (_, coefficient) -> total + 1 + bits coefficient)
        (total + 1 + bits row.form.constant) row.form.terms)
    0 constraints

let stronger c d =
  match Z.compare c.form.constant d.form.constant with
  | 0 -> c.strict || not d.strict
  | order -> order < 0

let to_string c =
  let term (v, a) = Printf.sprintf "%s·x%d" (Z.to_string a) v in
  let parts = List.map term c.form.terms @ [ Z.to_string c.form.constant ] in
  String.concat " + " parts ^ (if c.strict then " > 0" else " ≥ 0")
