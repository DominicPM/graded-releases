[@@@warning "+4"]

(** Ring, semiring and additive group normalisation by proof-producing
    polynomial arithmetic.  See the interface for what is normalised; the comments here
    say how each step is justified. *)

open Kernel
open Syntax
open Conversion
open Logic

module Z = Big_integer

(** Coefficients hashed over all their digits: at a carrier of finite
    characteristic they may be far beyond a machine word. *)
let hash_coefficient = Z.hash

module Coefficients = Hashtbl.Make (struct
  type t = Z.t
  let equal = Z.equal
  let hash = hash_coefficient
end)

module Arithmetic = Hashtbl.Make (struct
  type t = char * Z.t * Z.t
  let equal (o, a, b) (o', a', b') = Char.equal o o' && Z.equal a a' && Z.equal b b'
  let hash (o, a, b) = Algebra_terms.hash_ints [ Char.code o; hash_coefficient a; hash_coefficient b ]
end)

type environment = Algebra_laws.environment

let fail fmt = Printf.ksprintf (fun message -> Refusal.refuse ("ring: " ^ message)) fmt

(** {1 The goal's operations}

    Every operation is held as the constant applied to the dictionaries the
    elaborator would insert at the goal's type, so recognising [x + y] is an
    alpha-equivalence test on [add P] and building it is one application. *)

type law =
  | Add_assoc | Add_comm | Add_left_comm | Add_swap | Add_right_comm | Zero_add | Add_zero
  | Mul_assoc | Mul_comm | Mul_left_comm | Mul_swap | One_mul | Mul_one | Zero_mul | Mul_zero
  | Left_distrib | Right_distrib
  | Num_one | Num_bit0 | Num_bit1
  | Sub | Neg_add | Neg_neg | Neg_zero | Neg_mul | Mul_neg | Add_neg | Cancel_right | Cancel_left
  | Pow_zero | Pow_suc | Pow_add
  | Scale_zero | Scale_suc | Scale_unit | Scale_add | Scale_mul
  | Suc_one | Zero_nat

(** How much of the ring structure the carrier has: a commutative
    semiring, whose monomials are multisets of atoms; a semiring whose
    multiplication need not commute, whose monomials are words, multiplied
    by concatenation; or an additive commutative monoid alone, whose
    monomials are single atoms and whose products are atoms. *)
type mode = Commutative | Noncommutative | Additive

type structure = {
  env : environment;
  mode : mode;
  scope : (string * simple_type) list;  (** the goal's variables, whose dictionaries resolve classes *)
  bound : World.t;  (** the goal's bound, above which no law is used *)
  ty : simple_type;
  natural : bool;  (** the carrier is ℕ, where [Suc] and [Zero] are ring terms too *)
  registered : (string list * thm) list Lazy.t;
      (** The [[algebra]] laws that hold at the carrier, specialised to its
          dictionaries, each with the operations it mentions. *)
  add_f : term;
  mul_f : term option;
  zero : term;
  one : term option;
  neg_f : term option;
  sub_f : term option;
  pow_f : term option;
  numeral_f : term option;
  scale_f : term option;
  nat_add_f : term option;
  nat_mul_f : term option;
  numerals : Numeral.digits option;  (** the binary numerals' constructors *)
  simp : Simp.simpset;  (** the theory's simpset under the request's control *)
  laws : (law, thm) Hashtbl.t;
  schemes : (law * bool, term list * thm) Hashtbl.t;
      (** Each law with its variables free, and reversed when asked: one
          instantiation then replaces them all at once, where specialising
          the quantified law would rebuild the whole instance per variable. *)
  coefficients : term Coefficients.t;
  arithmetic : thm Arithmetic.t;
      (** Numeral facts already proved: the same few coefficients are added
          and multiplied over and over while polynomials multiply out. *)
}

let operations = Algebra_laws.operations

let add_name = operations ^ "add"
let multiply_name = operations ^ "multiply"
let subtract_name = operations ^ "subtract"
let negate_name = operations ^ "negate"
let zero_name = operations ^ "zero_value"
let one_name = operations ^ "one_value"
let pow_name = operations ^ "pow"
let numeral_name = operations ^ "numeral"
let scale_name = operations ^ "scale"

(** The operation [name] at [ty], applied to its first [arity] arguments,
    which are dictionaries, or [None] when one of them does not resolve. *)
let operation (env : environment) scope name arity ty =
  Algebra_laws.operation env.signature ~resolve:env.resolve ~scope name arity ty

let build (env : environment) scope bound ty =
  let op name arity = operation env scope name arity ty in
  let required name arity = match op name arity with
    | Some f -> f
    | None -> fail "%s has no additive commutative monoid structure here: %s does not resolve at it%s"
                (env.show_type ty) name (Algebra_laws.missing_operation env ~scope name arity ty) in
  { env; scope; bound; ty; mode = Commutative;
    natural = type_equal ty nat_type;
    registered = lazy (Algebra_laws.registered ~resolve:env.resolve ~is_class:env.is_class
                         ~dictionaries:env.dictionaries ~scope ty env.laws);
    add_f = required add_name 1;
    mul_f = op multiply_name 1;
    zero = required zero_name 1;
    one = op one_name 1;
    neg_f = op negate_name 1;
    sub_f = op subtract_name 1;
    pow_f = op pow_name 2;
    numeral_f = op numeral_name 2;
    scale_f = op scale_name 2;
    nat_add_f = operation env scope add_name 1 nat_type;
    nat_mul_f = operation env scope multiply_name 1 nat_type;
    numerals = Numeral.digits env.signature;
    simp = Simp.with_control env.simplifier env.control;
    laws = Hashtbl.create 64;
    schemes = Hashtbl.create 64;
    coefficients = Coefficients.create 16;
    arithmetic = Arithmetic.create 64 }

let get what = function Some x -> x | None -> fail "%s is not available here" what

let digits s = get "numerals" s.numerals

let add s a b = make_applications (s.add_f, [ a; b ])
let mul_f s = get "multiplication" s.mul_f
let one s = get "one" s.one
let mul s a b = make_applications (mul_f s, [ a; b ])
let neg s a = make_application (get "negation" s.neg_f, a)
let sub s a b = make_applications (get "subtraction" s.sub_f, [ a; b ])
let pow s a n = make_applications (get "powers" s.pow_f, [ a; n ])
let scale s n a = make_applications (get "natural scaling" s.scale_f, [ n; a ])
let nat_add s m n = make_applications (get "natural addition" s.nat_add_f, [ m; n ])
let nat_mul s m n = make_applications (get "natural multiplication" s.nat_mul_f, [ m; n ])

(** {1 The laws}

    Each law is stated at the goal's operations and proved at most once per
    call by the simplifier: from the prelude's recursive equations, from the
    laws the library registers [[algebra]], specialised to the carrier's
    dictionaries, or from laws already proved here, and generalised over its
    variables.  No law is sought by name: the registered laws offered for one
    are those that mention no operation it does not, and whichever of them
    the simplifier uses, the law proved is the one stated. *)

let facts s name = match s.env.facts name with
  | [] -> fail "the prelude fact %s is not available" name
  | ths -> List.filter_map (Algebra_laws.specialise ~resolve:s.env.resolve ~is_class:s.env.is_class
                              ~dictionaries:s.env.dictionaries ~scope:s.scope s.ty) ths

(** A law is proved from the registered laws about its operations and the
    facts given, from the facts given alone, or by the theory's simpset. *)
type proof = Registered | By of (unit -> thm list) | Evaluated

let rec law s key =
  match Hashtbl.find_opt s.laws key with
  | Some th -> th
  | None ->
      let th = derive s key in
      Hashtbl.add s.laws key th;
      th

and derive s key =
  let vars, l, r, proof = statement s key in
  let statement = make_equation (l, r) in
  let proved = match proof with
    | Registered ->
        Algebra_laws.establish s.env s.simp ~bound:s.bound
          (fun () -> [], Algebra_laws.relevant (Lazy.force s.registered) [ statement ]) statement
    | By rules -> Algebra_laws.establish s.env s.simp ~bound:s.bound (fun () -> rules (), []) statement
    | Evaluated ->
        Algebra_laws.recall s.env ~bound:s.bound statement (fun () ->
            let th = Simp.simp_conversion s.simp statement in
            if alpha_equal (right_side (conclusion th)) truth_term then Some (from_equals_truth th) else None) in
  let proved = match proved, vars with
    | None, [ x; y; z ] when key = Add_left_comm || key = Mul_left_comm ->
        (* x ∘ (y ∘ z) = (x ∘ y) ∘ z = (y ∘ x) ∘ z = y ∘ (x ∘ z), when no
           law registers the exchange itself. *)
        let assoc, comm, op = if key = Add_left_comm then (Add_assoc, Add_comm, s.add_f) else (Mul_assoc, Mul_comm, mul_f s) in
        (match law s assoc, law s comm with
         | assoc, comm ->
             let swapped = apply_to_theorem (apply_to_term op (specialise_list [ x; y ] comm)) z in
             Some (transitivity (transitivity (sym (specialise_list [ x; y; z ] assoc)) swapped) (specialise_list [ y; x; z ] assoc))
         | exception Refusal.Refused _ -> None)
    | (None | Some _), _ -> proved in
  match proved with
  | Some th -> generalise_list vars th
  | None -> fail "cannot establish %s at this type" (show_law s vars statement)

(* A law shown over x, y and z, as the library states it. *)
and show_law s vars statement =
  let plain v =
    let name, ty = destruct_variable v in
    let prefix = "ring_" in
    let short = if String.starts_with ~prefix name then String.sub name (String.length prefix) (String.length name - String.length prefix)
      else name in
    make_variable (short, ty), to_variable v in
  s.env.show (substitute (List.map plain vars) statement)

(** A law's variables, its two sides, and how it is proved: from the
    registered laws about its operations, the prelude facts named, or laws
    already proved, or, for a fact of ℕ itself such as [Suc n = n + 1], by
    the theory's own simpset, which evaluates numerals and additions. *)
and statement s key =
  let v name = make_variable ("ring_" ^ name, s.ty) in
  let x = v "x" and y = v "y" and z = v "z" and w = v "w" in
  let k = make_variable ("ring_k", make_type s.env.signature ("Prelude.Num.num", [])) in
  let m = make_variable ("ring_m", nat_type) and n = make_variable ("ring_n", nat_type) in
  let add = add s and mul = mul s in
  let numeral k = make_application (get "numerals" s.numeral_f, k) in
  let prove vars l r = (vars, l, r, Registered) in
  let prove_with vars l r rules = (vars, l, r, By rules) in
  let evaluated vars l r = (vars, l, r, Evaluated) in
  let named name = facts s name in
  let flipped key =
    let th = law s key in
    let vars, _ = strip_forall (conclusion th) in
    generalise_list vars (sym (specialise_list vars th)) in
  match key with
  | Add_assoc -> prove [ x; y; z ] (add (add x y) z) (add x (add y z))
  | Add_comm -> prove [ x; y ] (add x y) (add y x)
  | Add_left_comm -> prove [ x; y; z ] (add x (add y z)) (add y (add x z))
  | Add_swap -> prove_with [ x; y; z; w ] (add (add x y) (add z w)) (add (add x z) (add y w))
                  (fun () -> [ law s Add_assoc; law s Add_comm; law s Add_left_comm ])
  | Add_right_comm -> prove_with [ x; y; z ] (add (add x y) z) (add (add x z) y)
                        (fun () -> [ law s Add_assoc; law s Add_comm; law s Add_left_comm ])
  | Zero_add -> prove [ x ] (add s.zero x) x
  | Add_zero -> prove [ x ] (add x s.zero) x
  | Mul_assoc -> prove [ x; y; z ] (mul (mul x y) z) (mul x (mul y z))
  | Mul_comm -> prove [ x; y ] (mul x y) (mul y x)
  | Mul_left_comm -> prove [ x; y; z ] (mul x (mul y z)) (mul y (mul x z))
  | Mul_swap -> prove_with [ x; y; z; w ] (mul (mul x y) (mul z w)) (mul (mul x z) (mul y w))
                  (fun () -> [ law s Mul_assoc; law s Mul_comm; law s Mul_left_comm ])
  | One_mul -> prove [ x ] (mul (one s) x) x
  | Mul_one -> prove [ x ] (mul x (one s)) x
  | Zero_mul -> prove [ x ] (mul s.zero x) s.zero
  | Mul_zero -> prove [ x ] (mul x s.zero) s.zero
  | Left_distrib -> prove [ x; y; z ] (mul x (add y z)) (add (mul x y) (mul x z))
  | Right_distrib -> prove [ x; y; z ] (mul (add x y) z) (add (mul x z) (mul y z))
  | Num_one -> prove_with [] (numeral (digits s).one) (one s) (fun () -> named (operations ^ "numeral.simps"))
  | Num_bit0 ->
      let k2 = make_application ((digits s).bit0, k) in
      prove_with [ k ] (numeral k2) (add (numeral k) (numeral k)) (fun () -> named (operations ^ "numeral.simps"))
  | Num_bit1 ->
      let k2 = make_application ((digits s).bit1, k) in
      prove_with [ k ] (numeral k2) (add (add (numeral k) (numeral k)) (one s)) (fun () -> named (operations ^ "numeral.simps"))
  | Sub -> prove [ x; y ] (sub s x y) (add x (neg s y))
  | Neg_add -> prove [ x; y ] (neg s (add x y)) (add (neg s x) (neg s y))
  | Neg_neg -> prove [ x ] (neg s (neg s x)) x
  | Neg_zero -> prove [] (neg s s.zero) s.zero
  | Neg_mul -> prove [ x; y ] (mul (neg s x) y) (neg s (mul x y))
  | Mul_neg -> prove [ x; y ] (mul x (neg s y)) (neg s (mul x y))
  | Add_neg -> prove [ x ] (add x (neg s x)) s.zero
  | Cancel_right -> prove_with [ x; y ] (add (add x y) (neg s y)) x (fun () -> [ law s Add_assoc; law s Add_neg; law s Add_zero ])
  | Cancel_left -> prove_with [ x; y ] (add x (add (neg s x) y)) y (fun () -> [ flipped Add_assoc; law s Add_neg; law s Zero_add ])
  | Pow_zero -> prove_with [ x ] (pow s x zero_term) (one s) (fun () -> named (operations ^ "pow.simps"))
  | Pow_suc -> prove_with [ x; n ] (pow s x (make_successor n)) (mul x (pow s x n)) (fun () -> named (operations ^ "pow.simps"))
  | Pow_add -> prove [ x; m; n ] (pow s x (nat_add s m n)) (mul (pow s x m) (pow s x n))
  | Scale_zero -> prove_with [ x ] (scale s zero_term x) s.zero (fun () -> named (operations ^ "scale.simps"))
  | Scale_suc -> prove_with [ n; x ] (scale s (make_successor n) x) (add x (scale s n x)) (fun () -> named (operations ^ "scale.simps"))
  | Scale_unit -> prove [ n; x ] (scale s n x) (mul (scale s n (one s)) x)
  | Scale_add -> prove [ m; n; x ] (scale s (nat_add s m n) x) (add (scale s m x) (scale s n x))
  | Scale_mul -> prove [ m; n ] (scale s (nat_mul s m n) (one s)) (mul (scale s m (one s)) (scale s n (one s)))
  | Suc_one -> evaluated [ x ] (make_successor x) (add x (one s))
  | Zero_nat -> evaluated [] zero_term s.zero

(** Whether a law can be had: its facts exist and it proves. *)
let available s key = Algebra_terms.available (law s) key

(* The laws of an additive commutative monoid, which every structure has. *)
let additive = [ Add_assoc; Add_comm; Add_left_comm; Zero_add; Add_zero ]

(* The laws a commutative semiring is read by. *)
let commutative = [ Add_assoc; Add_comm; Add_left_comm; Zero_add; Mul_assoc; Mul_comm; Mul_left_comm; One_mul; Zero_mul; Left_distrib ]

(* Who has the law [key] that the carrier lacks here
   ({!Algebra_laws.missing_law}). *)
let missing_law s key =
  let _, l, r, proof = statement s key in
  let fixed = match proof with By rules -> (try rules () with Refusal.Refused _ -> []) | Registered | Evaluated -> [] in
  let sought = make_equation (l, r) in
  Algebra_laws.missing_law s.env ~bound:s.bound ~mentions:(sought :: List.map conclusion fixed) sought
    ~prove:(fun env -> available (build env s.scope s.bound s.ty) key)

(* Who has the first law that the carrier lacks here, for a refusal
   ({!Algebra_laws.missing_law}); [""] when it has them all. *)
let lacking_law s =
  (* The commutative semiring's laws too where the type has a product and
     a unit: a method that needs them, as arith does, is refused for want
     of one of them, however many additive laws are had. *)
  let sought = if Option.is_some s.mul_f && Option.is_some s.one then additive @ commutative else additive in
  match List.find_opt (fun key -> not (available s key)) sought with
  | None -> ""
  | Some key -> missing_law s key

(** The goal type's structure: a commutative semiring when those laws are
    all had; else a semiring whose multiplication need not commute; else an
    additive commutative monoid, whose products, units, numerals and powers
    are atoms. Negation and subtraction are understood when they also
    resolve and obey the additive group's laws; otherwise they are atoms,
    as a truncated subtraction is. *)
(* A structure read as an additive commutative monoid alone, whose
   products, units, numerals and powers are atoms. *)
let additive_reading s = { s with mode = Additive; mul_f = None; one = None; pow_f = None; numeral_f = None }

let structure (env : environment) (goal : Tactics.goal) ty =
  let s = build env (Tactics.goal_scope goal) goal.bound ty in
  let multiplicative = Option.is_some s.mul_f && Option.is_some s.one in
  let s =
    if multiplicative && List.for_all (available s) commutative then s
    else if multiplicative && List.for_all (available s) (additive @ [ Mul_assoc; One_mul; Mul_one; Zero_mul; Mul_zero;
                                                                       Left_distrib; Right_distrib ]) then
      { s with mode = Noncommutative }
    else if List.for_all (available s) additive then additive_reading s
    else
      let reason = List.find_map (fun key -> match law s key with
          | _ -> None | exception Refusal.Refused {reason; _} -> Some reason) additive in
      fail "%s has no additive commutative monoid structure here%s" (env.show_type ty)
        (match reason with Some reason -> ": " ^ reason | None -> "") in
  if Option.is_some s.neg_f && Option.is_some s.sub_f && available s Sub && available s Add_neg then s
  else { s with neg_f = None; sub_f = None }

let lacking (env : environment) (goal : Tactics.goal) ty =
  match build env (Tactics.goal_scope goal) goal.bound ty with
  | s -> lacking_law s
  | exception Refusal.Refused _ -> ""

let lacking_negation (env : environment) (goal : Tactics.goal) ty =
  match build env (Tactics.goal_scope goal) goal.bound ty with
  | exception Refusal.Refused _ -> None
  | { neg_f = None; _ } | { sub_f = None; _ } -> None
  | s ->
      Option.map (fun key ->
          let reason = match law s key with
            | _ -> ""
            | exception Refusal.Refused {reason; _} -> ": " ^ reason in
          Printf.sprintf "%s reads no subtraction here%s%s" (env.show_type ty) reason (missing_law s key))
        (List.find_opt (fun key -> not (available s key)) [ Sub; Add_neg ])

let scheme s key reversed =
  match Hashtbl.find_opt s.schemes (key, reversed) with
  | Some scheme -> scheme
  | None ->
      let th = law s key in
      let vars, _ = strip_forall (conclusion th) in
      let open_th = specialise_list vars th in
      let scheme = (vars, if reversed then sym open_th else open_th) in
      Hashtbl.add s.schemes (key, reversed) scheme;
      scheme

let instantiate s key reversed args = Algebra_terms.instantiate ~engine:"ring" (scheme s key reversed) args

(** The law at the given terms, and the law read backwards. *)
let inst s key args = instantiate s key false args
let inst_rev s key args = instantiate s key true args

(** {1 Polynomials}

    A monomial is the sorted list of its atoms' indices, with repetition, and
    a polynomial the list of its nonzero terms in increasing monomial order.
    Rendering is fixed: a monomial is a right-nested product of its atoms, a
    term with coefficient [c] is the monomial, or [c ⋅ m] for [c ≥ 2], or the
    negation of the positive term, and a polynomial is the right-nested sum
    of its terms, with [0] for none. *)

type monomial = int list

type summand = { c : Z.t; m : monomial }

let compare_monomial a b =
  let c = Int.compare (List.length a) (List.length b) in
  if c <> 0 then c else compare a b

let rec merge a b = match a, b with
  | [], l | l, [] -> l
  | x :: a', y :: b' -> if x <= y then x :: merge a' b else y :: merge a b'

(** The product of two monomials: their atoms merged, or, where the
    multiplication need not commute, the second word after the first. *)
let product s a b = if s.mode = Noncommutative then a @ b else merge a b

(** [big] with the atoms of [small] removed, when [small] divides it. *)
let rec divide big small = match big, small with
  | _, [] -> Some big
  | [], _ :: _ -> None
  | x :: big', y :: small' ->
      if x = y then divide big' small'
      else if x < y then Option.map (fun rest -> x :: rest) (divide big' small)
      else None

(** What remains of [big] once [small] is taken from it, on the left where
    the multiplication need not commute: [big] is [small ⋅ rest]. *)
let quotient s big small =
  if s.mode <> Noncommutative then divide big small
  else
    let rec prefix big small = match big, small with
      | _, [] -> Some big
      | x :: big', y :: small' when x = y -> prefix big' small'
      | _ -> None in
    prefix big small

(** Coefficients are integers of any size.  The one limit is on their
    length, in binary digits: every coefficient is proved digit by digit, and
    a product of this many is far beyond what a proof can be checked at, so
    the method gives up on it rather than exhaust its budget. *)
let maximum_digits = 1 lsl 16

let checked_mul a b =
  let p = Z.mul a b in
  if Big_natural.bit_length (Z.magnitude p) > maximum_digits then
    fail "gave up: a coefficient has more than %d binary digits" maximum_digits
  else p

(** The pure polynomial sum, for reporting a difference. *)
let rec padd p q = match p, q with
  | [], l | l, [] -> l
  | t :: p', u :: q' ->
      let c = compare_monomial t.m u.m in
      if c < 0 then t :: padd p' q
      else if c > 0 then u :: padd p q'
      else let s = Z.add t.c u.c in if Z.is_zero s then padd p' q' else { c = s; m = t.m } :: padd p' q'

(** Polynomials as keys, hashed over their whole length and their whole
    coefficients: the polynomials met while two sums merge share long
    prefixes, which a hash of a bounded part cannot tell apart. *)
module Polynomials = Hashtbl.Make (struct
  type t = summand list
  let equal = ( = )
  let hash p = Algebra_terms.hash_ints (List.concat_map (fun t -> [ hash_coefficient t.c; Algebra_terms.hash_ints t.m ]) p)
end)

(** The characteristic of a carrier, when it is a numeral: see
    {!section-residues}. *)
type modulus = {
  value : Big_natural.t;  (** the modulus, at least two *)
  vanishing : thm;  (** [⊢ C(m) = 0]: the numeral of the modulus at the carrier is zero *)
}

type normaliser = {
  s : structure;
  atoms : Algebra_terms.atoms;
  spellings : (int, term) Hashtbl.t;
      (** [atoms] indexes eta-normal keys; each index retains its first
          spelling for rendering, connected by certified conversions. *)
  monomials : term Algebra_terms.Monomials.t;
  polynomials : term Polynomials.t;
      (** Rendered terms are shared rather than rebuilt: the kernel charges
          for every node it is handed afresh, and the same sums and
          products are named again and again while polynomials merge. *)
  normalised : (thm * summand list) Algebra_terms.Terms.t;
      (** A subterm met again is not normalised again, so a term that
          shares subterms has a proof as small as its DAG. *)
  modulus : modulus option;
      (** The characteristic, when it is a known numeral: every coefficient
          that reaches it is reduced as soon as it arises. *)
  exponents : structure option Lazy.t;
      (** The structure of ℕ, whose numerals are the exponents of powers
          taken by repeated squaring. *)
  multiples : structure option Lazy.t;
      (** At a reading without multiplication, the structure of ℕ when a
          multiple [c ≥ 2] of an atom is written [c • x], [c] a numeral of
          ℕ: where ℕ's numerals and the laws of natural scaling are had
          here.  [None] at any other reading, and where they are not had,
          a multiple then being written as that many copies of its atom. *)
  bodies : term list option;
      (** When the bodies of binder-bearing atoms are normalised (see
          {!section-bodies}), the variables a bound variable opened in one
          must avoid: the goal's free variables and those of its
          assumptions' hypotheses; [None] while such atoms are opaque. *)
}

let atom_index n t =
  let index = Algebra_terms.atom_index n.atoms (Matching.eta_norm t) in
  if not (Hashtbl.mem n.spellings index) then Hashtbl.add n.spellings index t;
  index

let atom n i = Hashtbl.find n.spellings i

(** The numeral of a positive number, from its binary digits. *)
let num_term s (bits : bool list) = Numeral.of_bits (digits s) bits

(** The positive coefficient [c] as a term: [1] or a numeral. *)
let rec coef s c =
  if Z.is_one c then one s
  else Algebra_terms.memo Coefficients.find_opt Coefficients.add s.coefficients c (fun () ->
      make_application (get "numerals" s.numeral_f, binary s c))

(** The binary numeral of [c ≥ 1], its lowest digit outermost, sharing the
    numeral of its half with that half's coefficient: the kernel compares
    shared numerals at once, and the arithmetic below meets every numeral
    with its half. *)
and binary s c =
  let d = digits s in
  if Z.is_one c then d.one
  else
    let half = Z.half c in
    let rest = if Z.is_one half then d.one else match[@warning "-4"] coef s half with
      | Application (_, numeral, _) -> numeral
      | _ -> invalid_arg "ring: a coefficient is not a numeral" in
    make_application ((if Z.is_even c then d.bit0 else d.bit1), rest)


let rec rmono n m =
  Algebra_terms.(memo Monomials.find_opt Monomials.add) n.monomials m (fun () ->
      match m with
      | [] -> invalid_arg "ring: an empty monomial has no product"
      | [ i ] -> atom n i
      | i :: rest -> mul n.s (atom n i) (rmono n rest))

let mono_or_one n m = if List.is_empty m then one n.s else rmono n m

(** Without multiplication a multiple [c ≥ 2] of an atom is [c • x], [c] a
    numeral of ℕ, where the normaliser has [multiples], and otherwise that
    many copies of it, [a + (a + … )]. *)
let rec rpoly n p =
  Algebra_terms.memo Polynomials.find_opt Polynomials.add n.polynomials p (fun () ->
      match p with
      | [] -> n.s.zero
      | [ t ] when Z.is_zero t.c -> invalid_arg "ring: a polynomial has a term with coefficient zero"
      | [ t ] when Z.is_negative t.c -> neg n.s (rpoly n [ { t with c = Z.neg t.c } ])
      | [ { c; m } ] when n.s.mode = Additive ->
          if List.is_empty m then invalid_arg "ring: a constant term without multiplication"
          else if Z.is_one c then rmono n m
          else (match Lazy.force n.multiples with
              | Some nat -> scale n.s (coef nat c) (rmono n m)
              | None -> add n.s (rmono n m) (rpoly n [ { c = Z.sub c Z.one; m } ]))
      | [ { c; m } ] ->
          if List.is_empty m then coef n.s c else if Z.is_one c then rmono n m else mul n.s (coef n.s c) (rmono n m)
      | t :: rest -> add n.s (rpoly n [ t ]) (rpoly n rest))

let rpos n c m = rpoly n [ { c; m } ]

let rterm n t = rpoly n [ t ]

(** {1 Proof-producing arithmetic}

    Each numeral fact below is proved by recursion on the binary digits of
    its numbers, and each level of the recursion is charged to the search
    control as one step, so that a coefficient of many digits costs its
    length in the request's budget and is cancelled like any other work. *)

let ( >> ) = transitivity

let cong2 f th1 th2 = application_congruence (apply_to_term f th1) th2

let add_c s = cong2 s.add_f
let mul_c s = cong2 (mul_f s)
let neg_c s th = apply_to_term (get "negation" s.neg_f) th

let remember s key prove =
  Algebra_terms.memo Arithmetic.find_opt Arithmetic.add s.arithmetic key prove

let two = Z.of_int 2

(** [⊢ C(c) = D(c)] for [c ≥ 2]: a numeral is the sum of two copies of its
    half, plus one when odd, with the numeral one written [1]. *)
let expand s c = remember s ('e', c, Z.zero) @@ fun () ->
  Search_control.step s.env.control;
  let h = Z.half c in
  let even = Z.is_even c in
  let th = inst s (if even then Num_bit0 else Num_bit1) [ binary s h ] in
  if Z.compare h Z.one > 0 then th
  else
    let num_one = law s Num_one in
    if even then th >> add_c s num_one num_one else th >> add_c s (add_c s num_one num_one) (reflexive (one s))

(** [⊢ C(a) + 1 = C(a + 1)]. *)
let rec succ s a = remember s ('s', a, Z.zero) @@ fun () ->
  Search_control.step s.env.control;
  let a1 = Z.add a Z.one in
  if Z.is_one a then sym (expand s two)
  else if Z.is_even a then add_c s (expand s a) (reflexive (one s)) >> sym (expand s a1)
  else
    let x = coef s (Z.half a) in
    let w = succ s (Z.half a) in
    add_c s (expand s a) (reflexive (one s))
    >> inst s Add_assoc [ add s x x; (one s); (one s) ]
    >> inst s Add_swap [ x; x; (one s); (one s) ]
    >> add_c s w w
    >> sym (expand s a1)

(** [⊢ C(a) + C(b) = C(a + b)]. *)
let rec add_num s a b = remember s ('a', a, b) @@ fun () ->
  Search_control.step s.env.control;
  if Z.is_one b then succ s a
  else if Z.is_one a then inst s Add_comm [ (one s); coef s b ] >> succ s b
  else
    let ha = Z.half a and hb = Z.half b in
    let x = coef s ha and y = coef s hb in
    let z = add_num s ha hb in
    let zz = coef s (Z.add ha hb) in
    let halves = inst s Add_swap [ x; x; y; y ] >> add_c s z z in
    let base = add_c s (expand s a) (expand s b) in
    let close = sym (expand s (Z.add a b)) in
    match Z.is_even a, Z.is_even b with
    | true, true -> base >> halves >> close
    | false, true -> base >> inst s Add_right_comm [ add s x x; (one s); add s y y ] >> add_c s halves (reflexive (one s)) >> close
    | true, false -> base >> inst_rev s Add_assoc [ add s x x; add s y y; (one s) ] >> add_c s halves (reflexive (one s)) >> close
    | false, false ->
        let w = succ s (Z.add ha hb) in
        base
        >> inst s Add_swap [ add s x x; (one s); add s y y; (one s) ]
        >> add_c s halves (reflexive (add s (one s) (one s)))
        >> inst s Add_swap [ zz; zz; (one s); (one s) ]
        >> add_c s w w
        >> close

(* The cost of multiplying by recursion on the digits of [a]: a digit is a
   step, and a one digit also an addition as long as the product. *)
let multiplier_cost a =
  let digits = Big_natural.bits (Z.magnitude a) in
  List.length (List.filter Fun.id digits), List.length digits

(** [⊢ C(a) ⋅ C(b) = C(a b)], by recursion on the digits of [a], or of [b]
    where they have fewer ones, or as many ones and fewer digits, and the
    multiplication commutes. Doubling a product is the expansion of its
    double, one step whatever its length. *)
let rec mul_num s a b = remember s ('m', a, b) @@ fun () ->
  Search_control.step s.env.control;
  if Z.is_one a then inst s One_mul [ coef s b ]
  else if Z.is_one b then inst s Mul_one [ coef s a ]
  else if s.mode = Commutative && compare (multiplier_cost b) (multiplier_cost a) < 0 then
    inst s Mul_comm [ coef s a; coef s b ] >> mul_num s b a
  else
    let h = Z.half a in
    let x = coef s h and cb = coef s b in
    let p = mul_num s h b in
    let hb = checked_mul h b in
    let doubled = inst s Right_distrib [ x; x; cb ] >> add_c s p p >> sym (expand s (Z.mul two hb)) in
    let start = mul_c s (expand s a) (reflexive cb) in
    if Z.is_even a then start >> doubled
    else
      start
      >> inst s Right_distrib [ add s x x; (one s); cb ]
      >> add_c s doubled (inst s One_mul [ cb ])
      >> add_num s (Z.mul two hb) b

(** [⊢ P(c, m) = C(c) ⋅ M] with [M] the monomial, or [1] when it is empty. *)
let view n c m =
  let s = n.s in
  if List.is_empty m && Z.is_one c then inst_rev s One_mul [ (one s) ]
  else if List.is_empty m then inst_rev s Mul_one [ coef s c ]
  else if Z.is_one c then inst_rev s One_mul [ rmono n m ]
  else reflexive (rpos n c m)

let unview n c m = sym (view n c m)

(** [⊢ C(c) ⋅ x = x ⋅ C(c)]: a numeral commutes with everything, as the
    sum of copies of [1] it is, by distributing on both sides of [x] over
    its halves. *)
let rec central s c x =
  if Z.is_one c then inst s One_mul [ x ] >> inst_rev s Mul_one [ x ]
  else
    let e = expand s c in
    let rec across t = match t with
      | Application (Application (f, p, _), q, _) when alpha_equal f s.add_f -> inst s Right_distrib [ p; q; x ] >> add_c s (across p) (across q) >> inst_rev s Left_distrib [ x; p; q ]
      | Variable _ | Constant _ | Application _ | Abstraction _ -> central s (if alpha_equal t (one s) then Z.one else Z.half c) x in
    mul_c s e (reflexive x) >> across (right_side (conclusion e)) >> mul_c s (reflexive x) (sym e)

(** [⊢ Suc 0 = 1] at ℕ. *)
let successor_of_zero nat =
  inst nat Suc_one [ zero_term ] >> add_c nat (law nat Zero_nat) (reflexive (one nat)) >> inst nat Zero_add [ one nat ]

(** [⊢ k • x = k' • x] from [⊢ k = k'] at ℕ. *)
let scale_c s th x = apply_to_theorem (apply_to_term (get "natural scaling" s.scale_f) th) x

(** [⊢ P(c, m) = C(c) • M] at a reading without multiplication whose
    multiples are written by natural scaling, [C(c)] the numeral of ℕ: [M]
    itself is [1 • M]. *)
let as_multiple n nat c m =
  let s = n.s in
  let x = rmono n m in
  if not (Z.is_one c) then reflexive (rpos n c m)
  else
    sym (scale_c s (sym (successor_of_zero nat)) x
         >> inst s Scale_suc [ zero_term; x ]
         >> add_c s (reflexive x) (inst s Scale_zero [ x ])
         >> inst s Add_zero [ x ])

(** [⊢ P(a, m) + P(b, m) = P(a + b, m)] for positive coefficients: without
    multiplication, by natural scaling and the numerals of ℕ, or as a sum
    of copies of an atom where they are not had. *)
let rec add_pos_like n a b m =
  let s = n.s in
  if s.mode = Additive then
    match Lazy.force n.multiples with
    | Some nat ->
        let x = rmono n m in
        add_c s (as_multiple n nat a m) (as_multiple n nat b m)
        >> inst_rev s Scale_add [ coef nat a; coef nat b; x ]
        >> scale_c s (add_num nat a b) x
    | None ->
        (* Each copy moved is a step, as each digit of a numeral is. *)
        Search_control.step s.env.control;
        let atom = rmono n m in
        if Z.is_one a then reflexive (add s atom (rpos n b m))
        else
          let a' = Z.sub a Z.one in
          inst s Add_assoc [ atom; rpos n a' m; rpos n b m ] >> add_c s (reflexive atom) (add_pos_like n a' b m)
  else if List.is_empty m then add_num s a b
  else
    let mono = rmono n m in
    add_c s (view n a m) (view n b m)
    >> inst_rev s Right_distrib [ coef s a; coef s b; mono ]
    >> mul_c s (add_num s a b) (reflexive mono)

(** [⊢ T + U = R] for two terms of one monomial, [R] their sum or [0]. *)
let rec add_like n t u =
  let s = n.s in
  let m = t.m in
  let result = let c = Z.add t.c u.c in if Z.is_zero c then None else Some { c; m } in
  let th =
    if Z.sign t.c > 0 && Z.sign u.c > 0 then add_pos_like n t.c u.c m
    else if Z.sign t.c < 0 && Z.sign u.c < 0 then
      let a = Z.neg t.c and b = Z.neg u.c in
      inst_rev s Neg_add [ rpos n a m; rpos n b m ] >> neg_c s (add_pos_like n a b m)
    else if Z.sign t.c > 0 then
      let a = t.c and b = Z.neg u.c in
      let pa = rpos n a m in
      if Z.equal a b then inst s Add_neg [ pa ]
      else if Z.compare a b > 0 then
        add_c s (sym (add_pos_like n (Z.sub a b) b m)) (reflexive (neg s (rpos n b m)))
        >> inst s Cancel_right [ rpos n (Z.sub a b) m; rpos n b m ]
      else
        let rest = rpos n (Z.sub b a) m in
        add_c s (reflexive pa) (neg_c s (sym (add_pos_like n a (Z.sub b a) m)))
        >> add_c s (reflexive pa) (inst s Neg_add [ pa; rest ])
        >> inst s Cancel_left [ pa; neg s rest ]
    else inst s Add_comm [ rterm n t; rterm n u ] >> fst (add_like n u t) in
  (th, result)

let opt = function None -> [] | Some t -> [ t ]

(** The polynomial a theorem [⊢ A = R(p)] proves its left side equal to:
    its rendering, read off the theorem rather than rendered again. *)
let rendered th = right_side (conclusion th)

(** The rendering of the first term of a polynomial of at least two terms,
    and that of the rest: the two sides of the sum that renders it.  The
    arithmetic below walks a polynomial along its rendering, so that each
    step reads its parts in constant time, where rendering each suffix
    afresh hashed it whole, for a cost quadratic in the length. *)
let split_sum rp = match[@warning "-4"] rp with
  | Application (Application (_, first, _), rest, _) -> (first, rest)
  | _ -> invalid_arg "ring: the rendering of a polynomial of several terms is not a sum"

(** From [⊢ A = R(s)] and [⊢ B = R(rest)], [⊢ A + B = R(s :: rest)], dropping
    a zero on either side. *)
let join n th_s s th_rest rest =
  let th = add_c n.s th_s th_rest in
  match s, rest with
  | None, _ -> th >> inst n.s Zero_add [ rendered th_rest ]
  | Some _, [] -> th >> inst n.s Add_zero [ rendered th_s ]
  | Some _, _ -> th

(** [⊢ T + X = R(t :: rest)] from [⊢ X = R(rest)], [rt] the rendering of [T]. *)
let cons n rt th rest =
  let th = add_c n.s (reflexive rt) th in
  if List.is_empty rest then th >> inst n.s Add_zero [ rt ] else th

(** [⊢ R(p) + R(q) = R(p + q)], given [rp] and [rq], the renderings of [p]
    and [q]. *)
let rec add_rendered n p rp q rq =
  let s = n.s in
  match p, q with
  | [], _ -> (inst s Zero_add [ rq ], q)
  | _, [] -> (inst s Add_zero [ rp ], p)
  | t :: p', u :: q' ->
      let rt, rp' = if List.is_empty p' then (rp, s.zero) else split_sum rp in
      let ru, rq' = if List.is_empty q' then (rq, s.zero) else split_sum rq in
      let order = compare_monomial t.m u.m in
      if order < 0 then
        if List.is_empty p' then (reflexive (add s rt rq), t :: q)
        else
          let th, r = add_rendered n p' rp' q rq in
          (inst s Add_assoc [ rt; rp'; rq ] >> cons n rt th r, t :: r)
      else if order > 0 then
        if List.is_empty q' then (inst s Add_comm [ rp; ru ], u :: p)
        else
          let th, r = add_rendered n p rp q' rq' in
          (inst s Add_left_comm [ rp; ru; rq' ] >> cons n ru th r, u :: r)
      else
        let th_s, sum = add_like n t u in
        match p', q' with
        | [], [] -> (th_s, opt sum)
        | [], _ ->
            (inst_rev s Add_assoc [ rt; ru; rq' ] >> join n th_s sum (reflexive rq') q', opt sum @ q')
        | _, [] ->
            (inst s Add_right_comm [ rt; rp'; ru ] >> join n th_s sum (reflexive rp') p', opt sum @ p')
        | _ ->
            let th_r, r = add_rendered n p' rp' q' rq' in
            (inst s Add_swap [ rt; rp'; ru; rq' ] >> join n th_s sum th_r r, opt sum @ r)

let neg_term n t =
  if Z.sign t.c > 0 then reflexive (neg n.s (rterm n t)) else inst n.s Neg_neg [ rpos n (Z.neg t.c) t.m ]

let negate p = List.map (fun t -> { t with c = Z.neg t.c }) p

(** [⊢ -R(p) = R(-p)], given [rp], the rendering of [p]. *)
let rec neg_rendered n p rp =
  match p with
  | [] -> law n.s Neg_zero
  | [ t ] -> neg_term n t
  | t :: rest ->
      let rt, rrest = split_sum rp in
      inst n.s Neg_add [ rt; rrest ] >> add_c n.s (neg_term n t) (neg_rendered n rest rrest)

(** [⊢ M1 ⋅ M2 = M] for nonempty monomials, merging their atoms, or
    reassociating the words where the multiplication need not commute. *)
let rec mono_merge n m1 m2 =
  let s = n.s in
  match m1, m2 with
  | [ a ], _ :: _ when s.mode = Noncommutative -> reflexive (mul s (atom n a) (rmono n m2))
  | a :: r1, _ :: _ when s.mode = Noncommutative ->
      inst s Mul_assoc [ atom n a; rmono n r1; rmono n m2 ] >> mul_c s (reflexive (atom n a)) (mono_merge n r1 m2)
  | a :: r1, b :: r2 ->
      if a <= b then
        if List.is_empty r1 then reflexive (mul s (atom n a) (rmono n m2))
        else inst s Mul_assoc [ atom n a; rmono n r1; rmono n m2 ] >> mul_c s (reflexive (atom n a)) (mono_merge n r1 m2)
      else if List.is_empty r2 then inst s Mul_comm [ rmono n m1; atom n b ]
      else inst s Mul_left_comm [ rmono n m1; atom n b; rmono n r2 ] >> mul_c s (reflexive (atom n b)) (mono_merge n m1 r2)
  | _ -> invalid_arg "ring: merging an empty monomial"

let mono_mul n m1 m2 =
  if List.is_empty m1 then inst n.s One_mul [ mono_or_one n m2 ]
  else if List.is_empty m2 then inst n.s Mul_one [ rmono n m1 ]
  else mono_merge n m1 m2

(** [⊢ P(a, m1) ⋅ P(b, m2) = P(a b, m1 m2)]: the coefficients are brought
    together, past the first monomial by commutativity, or, where the
    multiplication need not commute, because a numeral commutes with it. *)
let mul_pos n a m1 b m2 =
  let s = n.s in
  let m = product s m1 m2 in
  let c = checked_mul a b in
  let ca = coef s a and cb = coef s b and x1 = mono_or_one n m1 and x2 = mono_or_one n m2 in
  let together =
    if s.mode = Commutative then inst s Mul_swap [ ca; x1; cb; x2 ]
    else
      inst s Mul_assoc [ ca; x1; mul s cb x2 ]
      >> mul_c s (reflexive ca)
        (inst_rev s Mul_assoc [ x1; cb; x2 ] >> mul_c s (sym (central s b x1)) (reflexive x2) >> inst s Mul_assoc [ cb; x1; x2 ])
      >> inst_rev s Mul_assoc [ ca; cb; mul s x1 x2 ] in
  mul_c s (view n a m1) (view n b m2)
  >> together
  >> mul_c s (mul_num s a b) (mono_mul n m1 m2)
  >> unview n c m

(** [⊢ T ⋅ U = R(t u)]. *)
let mul_term n t u =
  let s = n.s in
  let a = Z.abs t.c and b = Z.abs u.c in
  let product = { c = checked_mul t.c u.c; m = product s t.m u.m } in
  let positive = mul_pos n a t.m b u.m in
  let th =
    match Z.sign t.c > 0, Z.sign u.c > 0 with
    | true, true -> positive
    | false, true -> inst s Neg_mul [ rpos n a t.m; rterm n u ] >> neg_c s positive
    | true, false -> inst s Mul_neg [ rterm n t; rpos n b u.m ] >> neg_c s positive
    | false, false ->
        let p1 = rpos n a t.m and p2 = rpos n b u.m in
        inst s Neg_mul [ p1; neg s p2 ] >> neg_c s (inst s Mul_neg [ p1; p2 ]) >> inst s Neg_neg [ mul s p1 p2 ] >> positive in
  (th, product)

(** [⊢ T ⋅ R(q) = R(t q)], given [rt] and [rq], the renderings of [T] and
    of [q]. *)
let rec mul_term_rendered n t rt q rq =
  let s = n.s in
  match q with
  | [] -> (inst s Mul_zero [ rt ], [])
  | [ u ] -> let th, r = mul_term n t u in (th, [ r ])
  | u :: q' ->
      let ru, rq' = split_sum rq in
      let th1, tu = mul_term n t u in
      let th2, r2 = mul_term_rendered n t rt q' rq' in
      let th3, r = add_rendered n [ tu ] (rendered th1) r2 (rendered th2) in
      (inst s Left_distrib [ rt; ru; rq' ] >> add_c s th1 th2 >> th3, r)

(** [⊢ R(p) ⋅ R(q) = R(p q)], given [rp] and [rq], the renderings of [p]
    and [q]. *)
let rec mul_rendered n p rp q rq =
  let s = n.s in
  match p with
  | [] -> (inst s Zero_mul [ rq ], [])
  | [ t ] -> mul_term_rendered n t rp q rq
  | t :: p' ->
      let rt, rp' = split_sum rp in
      let th1, r1 = mul_term_rendered n t rt q rq in
      let th2, r2 = mul_rendered n p' rp' q rq in
      let th3, r = add_rendered n r1 (rendered th1) r2 (rendered th2) in
      (inst s Right_distrib [ rt; rp'; rq ] >> add_c s th1 th2 >> th3, r)

(** {1:residues Residues}

    A carrier with a law [m • 1 = 0], for a positive number [m] that
    evaluates to a numeral, is a ring of integers modulo [m] or a quotient of
    one, and its polynomials are read there.  Each coefficient is brought
    into [(-m, m)] as soon as an operation takes it outside, its sign kept,
    so that a product of many factors never holds coefficients far larger
    than the modulus; once both sides are normalised, each coefficient is
    replaced by its residue in [\[0, m)], and the two sides are equal exactly
    when the residues agree.

    The replacement of a coefficient [c = q m + r] is justified by the law
    alone.  It gives [⊢ C(m) = 0] for the numeral of the modulus, since
    [m • 1] is that numeral; the numeral [C(c)] is [C(q) ⋅ C(m) + C(r)], by
    the same numeral arithmetic that adds and multiplies coefficients, which
    is [C(q) ⋅ 0 + C(r) = C(r)].  A negative coefficient is brought to its
    residue too, by [C(r) + C(m - r) = C(m) = 0], so that [-C(r) = C(m - r)].
    Each residue is proved once, wherever the coefficient occurs. *)

(** [⊢ C(c) = C(r)] for a numeral [c] above the modulus, [r] its remainder,
    or [⊢ C(c) = 0] when the remainder is zero. *)
let reduce_numeral n md c = remember n.s ('r', c, Z.zero) @@ fun () ->
  Search_control.step n.s.env.control;
  let s = n.s in
  let arithmetic = {
    Numeral.numeral = (fun k -> coef s (Z.of_natural k));
    add = (fun a b -> add_num s (Z.of_natural a) (Z.of_natural b));
    multiply = (fun a b -> mul_num s (Z.of_natural a) (Z.of_natural b));
    add_congruence = add_c s;
    multiply_congruence = mul_c s;
    multiply_zero = (fun x -> inst s Mul_zero [ x ]);
    zero_add = (fun x -> inst s Zero_add [ x ]) } in
  fst (Numeral.residue arithmetic ~modulus:md.value ~vanishing:md.vanishing (Z.magnitude c))

(** [⊢ -C(r) = C(m - r)] for a remainder [r] between zero and the modulus. *)
let negated_residue n md r =
  let s = n.s in
  let complement = Z.sub (Z.of_natural md.value) r in
  let cr = coef s r and cc = coef s complement in
  let together = inst s Add_comm [ cc; cr ] >> add_num s r complement >> md.vanishing in
  let cancelled = add_c s together (reflexive (neg s cr)) in
  sym (inst s Zero_add [ neg s cr ]) >> sym cancelled >> inst s Cancel_right [ cc; cr ]

(** [⊢ P(a, m) = P(r, m)] for the positive term with coefficient [a], [r]
    the remainder, or [⊢ P(a, m) = 0] when it is zero, with [r]. *)
let reduce_positive n md a m =
  let s = n.s in
  if Z.compare a (Z.of_natural md.value) < 0 then (reflexive (rpos n a m), a)
  else
    let r = Z.of_natural (snd (Big_natural.divmod (Z.magnitude a) md.value)) in
    let th = reduce_numeral n md a in
    if List.is_empty m then (th, r)
    else
      let x = rmono n m in
      (view n a m >> mul_c s th (reflexive x) >> (if Z.is_zero r then inst s Zero_mul [ x ] else unview n r m), r)

(** [⊢ T = R(t')] for a term [T] of the polynomial and [t'] its coefficient
    reduced, or [⊢ T = 0] when the residue is zero. *)
let reduce_summand n md t =
  let s = n.s in
  Search_control.step s.env.control;
  let some r = if Z.is_zero r then None else Some { t with c = r } in
  if Z.sign t.c > 0 then
    let th, r = reduce_positive n md t.c t.m in
    (th, some r)
  else
    let a = Z.neg t.c in
    let th, r = reduce_positive n md a t.m in
    let negated = neg_c s th in
    if Z.is_zero r then (negated >> law s Neg_zero, None)
    else
      let flipped = negated_residue n md r in
      let complement = Z.sub (Z.of_natural md.value) r in
      if List.is_empty t.m then (negated >> flipped, some complement)
      else
        let x = rmono n t.m in
        (negated
         >> neg_c s (view n r t.m)
         >> inst_rev s Neg_mul [ coef s r; x ]
         >> mul_c s flipped (reflexive x)
         >> unview n complement t.m,
         some complement)

(** [⊢ R(p) = R(p')] with every coefficient of [p] reduced. *)
let rec reduce_terms n md p =
  match p with
  | [] -> (reflexive n.s.zero, [])
  | [ t ] -> let th, t' = reduce_summand n md t in (th, opt t')
  | t :: rest ->
      let th_t, t' = reduce_summand n md t in
      let th_rest, rest' = reduce_terms n md rest in
      (join n th_t t' th_rest rest', opt t' @ rest')

(** Rewrite [⊢ side = R(p)] to the polynomial with residues for coefficients. *)
let modular n md th p =
  let th', p' = reduce_terms n md p in
  (th >> th', p')

(** [⊢ T = R(t')] for a term [T] whose coefficient is at least the modulus
    in size, [t'] the term with the coefficient's remainder of the same sign,
    or [⊢ T = 0] when the remainder is zero; any other term is left. *)
let reduce_large_summand n md t =
  let a = Z.abs t.c in
  if Z.compare a (Z.of_natural md.value) < 0 then (reflexive (rterm n t), Some t)
  else begin
    Search_control.step n.s.env.control;
    let th, r = reduce_positive n md a t.m in
    if Z.sign t.c > 0 then (th, if Z.is_zero r then None else Some { t with c = r })
    else if Z.is_zero r then (neg_c n.s th >> law n.s Neg_zero, None)
    else (neg_c n.s th, Some { t with c = Z.neg r })
  end

(** Rewrite [⊢ side = R(p)] so that no coefficient reaches the modulus in
    size, when the normaliser has one; a polynomial within it is left as it
    is, without a step of proof. *)
let within n (th, p) =
  match n.modulus with
  | Some md when List.exists (fun t -> Z.compare (Z.abs t.c) (Z.of_natural md.value) >= 0) p ->
      let rec go = function
        | [] -> (reflexive n.s.zero, [])
        | [ t ] -> let th, t' = reduce_large_summand n md t in (th, opt t')
        | t :: rest ->
            let th_t, t' = reduce_large_summand n md t in
            let th_rest, rest' = go rest in
            (join n th_t t' th_rest rest', opt t' @ rest') in
      let th', p' = go p in
      (th >> th', p')
  | _ -> (th, p)

(** {1:bodies Bodies of big operators}

    A finite sum [Σi ∈ s. f i], a list sum, a product over a set, and every
    other application with an abstraction argument whose body is at the
    carrier, is an atom, compared as it is written.  Two such atoms whose
    bodies are equal as polynomials, such as [Σi ∈ s. a ⋅ f i] and
    [Σi ∈ s. f i ⋅ a], are identified once their bodies are normalised: each
    bound variable is replaced by a canonical variable, the body is
    normalised by the same normaliser, at the goal's own structure, laws and
    bound, and the abstraction of its normal form takes the body's place.
    From [⊢ b = R(p)] the congruence of abstraction gives
    [⊢ (λx. b) = (λx. R(p))], and the congruence of application
    [⊢ F (λx. b) s = F (λx. R(p)) s], so the identification is a kernel
    proof like every other step.  The canonical variable avoids the goal's
    variables and those free in the abstraction alone, so the corresponding
    bodies of the two sides are opened at one variable and their atoms are
    numbered alike; nested big operators are read in turn.

    Reading bodies costs a normalisation of each, so a goal is first read
    with bodies as they are written, and read again with bodies normalised
    only when it is refused and the difference of its sides has a contested
    atom: one with a body argument, beside another atom met that applies the
    same operator to the same arguments but at a body, as a sum of another
    function over the same set.  A goal proved by the first reading is
    proved as before, and the second reading is the only extra work. *)

(** Whether a term of this type stands where a big operator takes its body:
    a function whose values, under all its arguments, are at the carrier. *)
let rec body_type s ty =
  match as_function_type ty with
  | Some (_, codomain) -> type_equal codomain s.ty || body_type s codomain
  | None -> false

(** Whether an atom has an abstraction as a body argument. *)
let binder_bearing s t =
  List.exists (fun a -> is_abstraction a && body_type s (type_of a)) (snd (strip_applications t))

(** Whether two atoms apply the same operator to the same arguments, but
    perhaps at their bodies. *)
let same_operator s t u =
  let f, xs = strip_applications t and g, ys = strip_applications u in
  alpha_equal f g && List.compare_lengths xs ys = 0
  && List.for_all2 (fun x y -> alpha_equal x y || (body_type s (type_of x) && type_equal (type_of x) (type_of y))) xs ys

(** {1 Reading terms} *)

type shape =
  | Sum of term * term
  | Product of term * term
  | Negation of term
  | Difference of term * term
  | Zero_value
  | One_value
  | Numeral of Z.t
  | Power of term * term
  | Scaled of term * term
  | Successor of term
  | Nat_zero
  | Atom

let app1 = Algebra_terms.app1o
let app2 = Algebra_terms.app2o

(** The binary digits of a numeral, the outermost constructor, its lowest
    digit, first. *)
let num_bits s k = Option.bind s.numerals (fun d -> Numeral.bits d k)

(** The value of a numeral. *)
let num_value s k = Option.map (fun bits -> Z.of_natural (Big_natural.of_bits bits)) (num_bits s k)

let is_suc = Algebra_terms.is_suc
let is_zero_nat t = alpha_equal t zero_term

let shape s t =
  if alpha_equal t s.zero then Zero_value
  else if (match s.one with Some one -> alpha_equal t one | None -> false) then One_value
  else match app2 (Some s.add_f) t with
    | Some (a, b) -> Sum (a, b)
    | None -> match app2 s.mul_f t with
      | Some (a, b) -> Product (a, b)
      | None -> match app1 s.neg_f t with
        | Some a -> Negation a
        | None -> match app2 s.sub_f t with
          | Some (a, b) -> Difference (a, b)
          | None -> match app2 s.pow_f t with
            | Some (a, e) -> Power (a, e)
            | None -> match app2 s.scale_f t with
              | Some (k, a) -> Scaled (k, a)
              | None -> match Option.bind (app1 s.numeral_f t) (num_value s) with
                | Some v -> Numeral v
                | None ->
                    if s.natural && is_suc t then Successor (operand t)
                    else if s.natural && is_zero_nat t then Nat_zero
                    else Atom

(** A natural number already built by [Suc] and [Zero] at its head, or one
    the theory's simplifier rewrites to such a head, as it evaluates a closed
    numeral. *)
let evaluate_nat s e =
  if is_suc e || is_zero_nat e then None
  else match Simp.simp_conversion s.simp e with
    | th when is_suc (right_side (conclusion th)) || is_zero_nat (right_side (conclusion th)) -> Some th
    | _ -> None
    | exception Refusal.Refused _ -> None

let rec norm n t =
  match Algebra_terms.Terms.find_opt n.normalised t with
  | Some result -> result
  | None ->
      let result = within n (norm_shape n t) in
      Algebra_terms.Terms.add n.normalised t result;
      result

and norm_shape n t =
  Search_control.step n.s.env.control;
  let s = n.s in
  match shape s t with
  | Sum (a, b) ->
      let ta, pa = norm n a and tb, pb = norm n b in
      let th, r = add_rendered n pa (rendered ta) pb (rendered tb) in
      (add_c s ta tb >> th, r)
  | Product (a, b) ->
      let ta, pa = norm n a and tb, pb = norm n b in
      let th, r = mul_rendered n pa (rendered ta) pb (rendered tb) in
      (mul_c s ta tb >> th, r)
  | Negation a ->
      let ta, pa = norm n a in
      (neg_c s ta >> neg_rendered n pa (rendered ta), negate pa)
  | Difference (a, b) -> via n (inst s Sub [ a; b ])
  | Zero_value -> (reflexive t, [])
  | One_value -> (reflexive t, [ { c = Z.one; m = [] } ])
  | Numeral v when Z.is_one v -> (law s Num_one, [ { c = Z.one; m = [] } ])
  | Numeral v -> (reflexive t, [ { c = v; m = [] } ])
  | Power (x, e) -> norm_power n t x e
  | Scaled (k, x) when s.mode = Additive -> norm_multiple n t k x
  | Scaled (k, x) when alpha_equal x (one s) -> norm_count n t k
  | Scaled (k, x) -> (match inst s Scale_unit [ k; x ] with
      | th -> via n th
      | exception Refusal.Refused _ -> as_atom n t)
  | Successor k -> via n (inst s Suc_one [ k ])
  | Nat_zero -> (law s Zero_nat, [])
  | Atom -> as_atom n t

(** An atom whose argument in the carrier is a numeral expression reads it
    as the numeral it evaluates to, as a sum of numerals is read at the top:
    [(1 + 1)⁻¹] is the atom [2⁻¹], and [(1 + 1) ^ n] is [2 ^ n].  An
    argument with atoms of its own is left as it is written.  Where the
    normaliser reads bodies, an abstraction argument whose body is at the
    carrier is replaced by the abstraction of its normal form
    ({!section-bodies}). *)
and as_atom n t =
  let head, arguments = strip_applications t in
  let evaluated a =
    if is_abstraction a then
      match n.bodies with
      | Some avoid -> normalised_abstraction n avoid a
      | None -> None
    else if not (type_equal (type_of a) n.s.ty) then None
    else match norm n a with
      | th, p when List.for_all (fun summand -> List.is_empty summand.m) p
                   && not (alpha_equal (right_side (conclusion th)) a) -> Some th
      | _ -> None
      | exception Refusal.Refused _ -> None in
  let evaluations = List.map evaluated arguments in
  let th = if List.for_all Option.is_none evaluations then reflexive t
    else List.fold_left2 (fun th a evaluation -> application_congruence th (Option.value evaluation ~default:(reflexive a)))
        (reflexive head) arguments evaluations in
  let value = right_side (conclusion th) in
  let index = atom_index n value in
  let representative = atom n index in
  let th = if alpha_equal value representative then th
    else th >> Matching.eta_conversion value >> sym (Matching.eta_conversion representative) in
  (th, [ { c = Z.one; m = [ index ] } ])

(** [⊢ a = λv. R(p)] for an abstraction [a] whose body, under all its
    binders, is at the carrier, when the normal form differs from [a]. *)
and normalised_abstraction n avoid a =
  match abstraction_normal_form n avoid a with
  | Some th when not (alpha_equal (right_side (conclusion th)) a) -> Some th
  | Some _ | None -> None
  | exception Refusal.Refused _ -> None

(** The body of [λv. b] is opened at a canonical variable [x], free in no
    term to avoid nor in the abstraction, normalised, and closed again by
    the congruence of abstraction; the normal form is then written with
    the binder [v] the source used, as an alpha-equivalent term. *)
and abstraction_normal_form n avoid a =
  let v, b = destruct_abstraction a in
  let x = variant (a :: avoid) (make_variable ("bound", type_of v)) in
  let opened = substitute [ (x, to_variable v) ] b in
  let normal =
    if is_abstraction opened then abstraction_normal_form n avoid opened
    else if type_equal (type_of opened) n.s.ty then Some (fst (norm n opened))
    else None in
  Option.map (fun th ->
      let th = abstraction_congruence x th in
      let r = body (right_side (conclusion th)) in
      if is_free_in v r then th
      else th >> alpha (make_abstraction (x, r)) (make_abstraction (v, substitute [ (v, to_variable x) ] r))) normal

(** Normalise the right side of [⊢ t = t'], giving [⊢ t = R(p)]. *)
and via n th =
  let th', p = norm n (right_side (conclusion th)) in
  (th >> th', p)

(** A power with an exponent [Suc (Suc ... e)] is a product of that many
    copies of its base and the power at [e]; the base is normalised once. *)
and norm_power n t x e =
  let s = n.s in
  if is_zero_nat e then via n (inst s Pow_zero [ x ])
  else if is_suc e then
    let rec unfold e =
      if is_suc e then
        let e' = operand e in
        let th, rest = unfold e' in
        (inst s Pow_suc [ x; e' ] >> mul_c s (reflexive x) th, rest + 1)
      else (reflexive (pow s x e), 0) in
    let th, copies = unfold e in
    let rec innermost tm k = if k = 0 then tm else innermost (operand tm) (k - 1) in
    let tail = innermost (right_side (conclusion th)) copies in
    let th_tail, p_tail = norm n tail in
    let tx, px = norm n x in
    let rec build k =
      if k = 0 then (th_tail, p_tail)
      else
        let th_in, p_in = build (k - 1) in
        let th_mul, p = mul_rendered n px (rendered tx) p_in (rendered th_in) in
        within n (mul_c s tx th_in >> th_mul, p) in
    let th_body, p = build copies in
    (th >> th_body, p)
  else
    match app2 s.nat_add_f e, available s Pow_add with
    | Some (e1, e2), true -> via n (inst s Pow_add [ x; e1; e2 ])
    | _, addable ->
        match (if addable then halved n e else None) with
        | Some halving -> via n (apply_to_term (make_application (get "powers" s.pow_f, x)) halving)
        | None ->
        match evaluate_nat s e with
        | Some th -> let th = apply_to_term (make_application (get "powers" s.pow_f, x)) th in
            let th', p = norm_power n (right_side (conclusion th)) x (operand (right_side (conclusion th))) in
            (th >> th', p)
        | None -> as_atom n t

(** [⊢ e = e'] for a numeral exponent [e], one binary digit taken off:
    [numeral (Bit0 k) = numeral k + numeral k], and [Bit1] with one more,
    and [numeral One] is [Suc 0].  Powers at a sum multiply, so [x ^ e] is
    found by squaring, with as many products as [e] has digits, twice over at
    most, each power met again being normalised once. *)
and halved n e =
  match Lazy.force n.exponents with
  | None -> None
  | Some nat ->
      let one_nat = Option.map (fun one -> alpha_equal e one) nat.one = Some true in
      let digits = Option.bind (app1 nat.numeral_f e) (fun k -> Option.map (fun bits -> (k, bits)) (num_bits nat k)) in
      try
        if one_nat then Some (sym (successor_of_zero nat))
        else match digits with
          | Some (_, [ true ]) -> Some (law nat Num_one >> sym (successor_of_zero nat))
          | Some (k, bit :: _) -> Some (inst nat (if bit then Num_bit1 else Num_bit0) [ operand k ])
          | _ -> None
      with Refusal.Refused _ -> None

(** [n • x] without multiplication: [n] copies of [x], unfolded while [n]
    is built by [Suc], [Zero] and natural addition, is a numeral, which is
    halved along its binary digits as an exponent is, or evaluates to such a
    head. *)
and norm_multiple n t k x =
  let s = n.s in
  let scaled th = via n (apply_to_theorem (apply_to_term (get "natural scaling" s.scale_f) th) x) in
  if is_zero_nat k then via n (inst s Scale_zero [ x ])
  else if is_suc k then via n (inst s Scale_suc [ operand k; x ])
  else
    match app2 s.nat_add_f k with
    | Some (a, b) when available s Scale_add -> via n (inst s Scale_add [ a; b; x ])
    | _ ->
        match halved n k with
        | Some halving when available s Scale_add -> scaled halving
        | _ ->
        match evaluate_nat s k with
        | Some th -> scaled th
        | None -> as_atom n t

(** [n • 1], read as the image of the natural number [n] in the ring. *)
and norm_count n t k =
  let s = n.s in
  if is_zero_nat k then via n (inst s Scale_zero [ one s ])
  else if is_suc k then via n (inst s Scale_suc [ operand k; one s ])
  else
    match app2 s.nat_add_f k, app2 s.nat_mul_f k with
    | Some (a, b), _ when available s Scale_add -> via n (inst s Scale_add [ a; b; (one s) ])
    | _, Some (a, b) when available s Scale_mul -> via n (inst s Scale_mul [ a; b ])
    | _ ->
        match evaluate_nat s k with
        | Some th -> via n (apply_to_theorem (apply_to_term (get "natural scaling" s.scale_f) th) (one s))
        | None -> as_atom n t

(** {1 Equational assumptions} *)

(** An equational assumption read as a rewrite: its [left] side, whose
    polynomial is the [pattern], is replaced by the other side. *)
type rewrite = { pattern : summand list; left : term; equation : thm }

let single_monomial = function [ { c; m } ] -> Z.is_one c && not (List.is_empty m) | _ -> false

let has_atoms p = List.exists (fun t -> not (List.is_empty t.m)) p

(** A side that is a monomial is preferred, then any side with an atom in
    it, left before right: a side of constants alone would divide every
    term. *)
let rewrite_of n th =
  let l, r = destruct_equation (conclusion th) in
  let pl = snd (norm n l) and pr = snd (norm n r) in
  let forwards = { pattern = pl; left = l; equation = th }
  and backwards = { pattern = pr; left = r; equation = sym th } in
  if single_monomial pl then Some forwards
  else if single_monomial pr then Some backwards
  else if has_atoms pl then Some forwards
  else if has_atoms pr then Some backwards
  else None

(** Where the term [t] of [p] lies in a multiple of the pattern: a cofactor
    whose product with the pattern has each of its terms in [p] with the
    same sign and at least its size, and the remainder of [p] beyond that
    product. The remainder cancels nothing, so a semiring without negation
    rewrites as a ring does, and a monomial pattern always fits a term it
    divides, leaving the other terms. Where the multiplication need not
    commute the cofactor is on the right, and without multiplication there
    is none. *)
let occurrence s rw p t =
  List.find_map (fun l ->
      match quotient s t.m l.m, Z.quotient_exact t.c l.c with
      | Some m', Some factor when s.mode <> Additive || (List.is_empty m' && Z.equal t.c l.c) ->
          let cofactor = { c = factor; m = m' } in
          let product = List.sort (fun a b -> compare_monomial a.m b.m)
              (List.map (fun u -> { c = checked_mul cofactor.c u.c; m = product s u.m m' }) rw.pattern) in
          let within u = List.exists (fun v ->
              v.m = u.m && (if Z.sign u.c > 0 then Z.compare v.c u.c >= 0 else Z.compare v.c u.c <= 0)) p in
          if List.for_all within product then Some (cofactor, padd p (negate product)) else None
      | _ -> None) rw.pattern

(** [⊢ a = R(x)] and [⊢ b = R(x)] from [⊢ a = R(p)] and [⊢ b = R(q)], for
    the same polynomial [x]: [p] itself when the two agree, else, at a
    carrier with a modulus, their residues when those agree.  The normaliser
    reduces a coefficient only once it reaches the modulus, so two
    polynomials equal modulo it may differ term by term. *)
let agree n (th_a, p) (th_b, q) =
  if p = q then Some (th_a, th_b)
  else match n.modulus with
    | Some md ->
        let th_a, p = modular n md th_a p and th_b, q = modular n md th_b q in
        if p = q then Some (th_a, th_b) else None
    | None -> None

(** Rewrite [⊢ side = R(p)] with the assumptions: the part of [p] that is an
    assumption's pattern times a cofactor is written as that assumption's
    side times the cofactor, beside the remainder, which normalises to the
    same polynomial, and the side is then replaced. *)
let rec reduce n rewrites th p fuel =
  let s = n.s in
  (* A candidate whose product would pass the coefficient limit, or whose
     rewritten side does not normalise back to [p], is passed over for the
     next. *)
  let attempt (rw, (cofactor, rest)) =
    let alone = List.is_empty cofactor.m && Z.is_one cofactor.c in
    let first = if alone then rw.left else mul s rw.left (rterm n cofactor) in
    let q = if List.is_empty rest then first else add s first (rpoly n rest) in
    match agree n (th, p) (norm n q) with
    | Some (th, tq) ->
        let replaced = if alone then rw.equation else mul_c s rw.equation (reflexive (rterm n cofactor)) in
        let replaced = if List.is_empty rest then replaced else add_c s replaced (reflexive (rpoly n rest)) in
        let th', p' = norm n (right_side (conclusion replaced)) in
        Some (th >> sym tq >> replaced >> th', p')
    | None -> None
    | exception Refusal.Refused _ -> None in
  let candidates = Seq.concat_map (fun rw ->
      Seq.filter_map (fun t ->
          match occurrence s rw p t with
          | Some found -> Some (rw, found)
          | None -> None
          | exception Refusal.Refused _ -> None) (List.to_seq p)) (List.to_seq rewrites) in
  if fuel = 0 then (th, p)
  else match Seq.find_map attempt candidates with
    | None -> (th, p)
    | Some (th, p) -> reduce n rewrites th p (fuel - 1)

(** {1 Finite characteristic}

    The modulus is the smallest numeral [m] of a law [m • 1 = 0] at the
    carrier, registered or assumed by the goal; see {!section-residues} for
    how it is used. *)

(** The structure of ℕ by which a reading without multiplication writes its
    multiples, when ℕ's numerals, their arithmetic and the laws of natural
    scaling are all had here (see [multiples]). *)
let multiples_of s exponents =
  if s.mode <> Additive || Option.is_none s.scale_f then None
  else
    match Lazy.force exponents with
    | Some nat when Option.is_some nat.numeral_f && Option.is_some nat.numerals ->
        let had = List.for_all (available s) [ Scale_add; Scale_suc; Scale_zero; Add_zero ]
                  && List.for_all (available nat)
                    [ Num_one; Num_bit0; Num_bit1; Suc_one; Zero_nat; Zero_add; Add_assoc; Add_comm; Add_right_comm; Add_swap ] in
        if had then Some nat else None
    | Some _ | None -> None

(** A normaliser at the structure, reducing modulo [modulus] when given,
    with [exponents] the structure of ℕ when it can be had, and reading the
    bodies of big operators, avoiding the variables [bodies], when given. *)
let make_normaliser ?modulus ?bodies ~exponents s =
  { s; atoms = Algebra_terms.atoms (); spellings = Hashtbl.create 16; monomials = Algebra_terms.Monomials.create 64;
    polynomials = Polynomials.create 256; normalised = Algebra_terms.Terms.create 64;
    modulus; exponents; multiples = lazy (multiples_of s exponents); bodies }

(** The structure of ℕ for the exponents of the goal's powers, when its
    operations resolve.  An exponent is only added and read in binary, by
    laws proved as they are needed, so ℕ's structure is not required to be
    a semiring, or visible from the goal at all, as in a theory of rings
    that does not import the natural numbers. *)
let exponents_of env goal s =
  if s.natural then Lazy.from_val (Some s)
  else lazy (match build env (Tactics.goal_scope goal) goal.bound nat_type with nat -> Some nat | exception Refusal.Refused _ -> None)

(** [⊢ m = C(k)] at ℕ for a closed count that has the value [k ≥ 2], and that
    value.  The count is normalised by the same procedure, at ℕ: [2 ^ n] for
    a numeral or closed [n] is the numeral of its value. *)
let count_value nat m =
  let n = make_normaliser ~exponents:(Lazy.from_val (Some nat)) nat in
  match norm n m with
  | th, [ { c; m = [] } ] when Z.compare c two >= 0 -> Some (Z.magnitude c, th)
  | _ -> None
  | exception Refusal.Refused _ -> None

(** [⊢ n • 1 = C(k)] for the numeral [k] of ℕ whose binary digits, lowest
    first, are given: the multiple of one by a numeral is the numeral, by
    recursion on its digits.  A numeral is twice its half, plus one when it
    is odd, in ℕ and at the carrier; the multiple of one by a sum is the sum
    of the multiples, and by one is one. *)
let scale_numeral s nat bits =
  let scale_f = get "natural scaling" s.scale_f in
  let scaled count = apply_to_theorem (apply_to_term scale_f count) (one s) in
  let numeral_nat k = make_application (get "numerals" nat.numeral_f, k) in
  (* ⊢ 1 • 1 = 1, the count being [Suc Zero] *)
  let unit_count =
    scaled (sym (successor_of_zero nat))
    >> inst s Scale_suc [ zero_term; one s ]
    >> add_c s (reflexive (one s)) (inst s Scale_zero [ one s ])
    >> inst s Add_zero [ one s ] in
  let rec go = function
    | [] -> invalid_arg "ring: zero has no numeral"
    | [ true ] -> scaled (law nat Num_one) >> unit_count >> sym (law s Num_one)
    | bit :: rest ->
        let k = num_term s rest in
        let half = numeral_nat (num_term nat rest) in
        let ih = go rest in
        let twice = inst s Scale_add [ half; half; one s ] >> add_c s ih ih in
        if bit then
          scaled (inst nat Num_bit1 [ num_term nat rest ])
          >> inst s Scale_add [ nat_add s half half; one nat; one s ]
          >> add_c s twice unit_count
          >> sym (inst s Num_bit1 [ k ])
        else scaled (inst nat Num_bit0 [ num_term nat rest ]) >> twice >> sym (inst s Num_bit0 [ k ]) in
  go (Big_natural.bits bits)

(** [⊢ C(m) = 0] from [⊢ m • 1 = 0] and [⊢ m = C(m)] at ℕ. *)
let vanishing_numeral s nat th th_count value =
  let count = apply_to_theorem (apply_to_term (get "natural scaling" s.scale_f) th_count) (one s) in
  sym (scale_numeral s nat value) >> sym count >> th

(** What a carrier's laws and the goal's assumptions say of its characteristic:
    the smallest modulus among those with a numeral count; the laws, of a
    count that is not a numeral, which are used as rewrites; and the
    assumptions the modulus was taken from, which are not. *)
type characteristic = { modulus : modulus option; symbolic : thm list; consumed : thm list }

let characteristic (env : environment) (goal : Tactics.goal) s canonical =
  let none = { modulus = None; symbolic = []; consumed = [] } in
  if s.mode = Additive || s.natural || Option.is_none s.scale_f || Option.is_none s.numeral_f || Option.is_none s.one
then none
  else
    let candidates = Modulus.statements env goal ~scope:s.scope s.ty ~assumptions:true in
    (* The count is closed numeral arithmetic at ℕ, which the ancestry's
       laws certify as they do the evaluator's: a theory of words at a
       concrete width need not import the natural numbers for its modulus
       [2 ^ 8] to be the numeral [256]. *)
    let nat = lazy (structure (Algebra_laws.with_ancestry env) goal nat_type) in
    let classify (original, source) =
      let assumed = source = Modulus.Assumed in
      try
        let th = conversion_rule canonical original in
        match Modulus.count ~scale:(get "natural scaling" s.scale_f) ~one:(one s) ~zero:s.zero th with
        | None -> None
        | Some m ->
            (match count_value (Lazy.force nat) m with
             | Some (value, th_count) ->
                 (match vanishing_numeral s (Lazy.force nat) th th_count value with
                  | vanishing -> Some (`Numeral ({ value; vanishing }, original, assumed))
                  | exception Refusal.Refused _ -> None)
             | None -> Some (`Symbolic (th, assumed)))
      with Refusal.Refused _ -> None in
    let classified = List.filter_map classify candidates in
    let numeral = List.filter_map (function `Numeral found -> Some found | `Symbolic _ -> None) classified in
    let smallest = Modulus.smallest (fun (md, _, _) -> md.value) numeral in
    { modulus = Option.map (fun (md, _, _) -> md) smallest;
      symbolic = List.filter_map (function `Symbolic (th, false) -> Some th | _ -> None) classified;
      consumed = List.filter_map (fun (_, th, assumed) -> if assumed then Some th else None) numeral }

(** A difference of two reduced polynomials as a refusal prints it: each
    coefficient a residue, as a signed one nearest zero when the carrier has
    negation. *)
let display_residues s md d =
  let modulus = Z.of_natural md.value in
  List.filter_map (fun t ->
      let r = Z.of_natural (Z.residue t.c md.value) in
      let r = if Option.is_some s.neg_f && Z.compare (Z.mul two r) modulus > 0 then Z.sub r modulus else r in
      if Z.is_zero r then None else Some { t with c = r }) d

(** {1 The tactic} *)

(** The difference of the two sides as a refusal prints it: its first
    monomials in the goal's own notation, with a count of the rest. Without
    negation it is printed as the terms each side has beyond the other. *)
let difference (env : environment) n p =
  let shown = 8 in
  if List.length p <= shown then env.show (rpoly n p)
  else
    Printf.sprintf "%s + … (%d more monomials)"
      (env.show (rpoly n (List.filteri (fun index _ -> index < shown) p))) (List.length p - shown)

(** For a refusal whose difference has a power with a numeral exponent or
    one built by natural addition, which is read by [x ^ (m + n) = x ^ m ⋅
    x ^ n] and stays an atom where that law cannot be had: the law, and who
    registers it ({!Algebra_laws.missing_law}); [""] otherwise. *)
let unread_powers n d =
  let s = n.s in
  let unread i = match app2 s.pow_f (atom n i) with
    | Some (_, e) -> Option.is_some (app2 s.nat_add_f e) || Option.is_some (halved n e)
    | None -> false in
  if not (List.exists (fun t -> List.exists unread t.m) d) || available s Pow_add then ""
  else
    let vars, l, r, _ = statement s Pow_add in
    let sought = make_equation (l, r) in
    Printf.sprintf "; a power with a numeral exponent is read by %s, which cannot be established at this type%s"
      (show_law s vars sought)
      (Algebra_laws.missing_law s.env ~bound:s.bound ~mentions:[ sought ] sought
         ~prove:(fun env -> available (build env s.scope s.bound s.ty) Pow_add))

(** Whether a refused difference has a contested atom ({!section-bodies}):
    an atom with a body argument beside another atom met that applies the
    same operator to the same arguments, but perhaps at a body. *)
let contested n d =
  let s = n.s in
  let met = Hashtbl.fold (fun _ t met -> t :: met) n.spellings [] in
  List.exists (fun summand ->
      List.exists (fun i ->
          let t = atom n i in
          binder_bearing s t && List.exists (fun u -> not (alpha_equal t u) && same_operator s t u) met) summand.m) d

(** The variables a bound variable opened in a body must avoid: those of the
    goal, and those of the hypotheses of its facts, which a proof under the
    binder may use. *)
let goal_variables (goal : Tactics.goal) =
  let facts = List.map snd (goal.asl @ goal.ambient) in
  goal.ctx @ free_variables_each (goal.w :: List.concat_map hypotheses facts)

(** The equations among [facts] at the normaliser's carrier, read as
    rewrites. A fact whose sides cannot be normalised, as one with a
    coefficient past the limit, is no rewrite, and the others still are. *)
let assumed_rewrites n canonical facts =
  List.filter_map (fun th ->
      match as_equation (conclusion th) with
      | Some (a, _) when type_equal (type_of a) n.s.ty ->
          (try rewrite_of n (conversion_rule canonical th) with Refusal.Refused _ -> None)
      | Some _ -> None
      | None -> None) facts

let prove (env : environment) (goal : Tactics.goal) =
  Mechanism_usage.(note_engine Ring_normaliser);
  let ty = match as_equation goal.w with
    | Some (l, _) when not (type_equal (type_of l) prop_type) -> type_of l
    | _ -> fail "the goal is not an equation between ring elements" in
  let s = try structure env goal ty with Refusal.Refused {origin; reason = message} -> Refusal.refuse_as origin (message ^ lacking env goal ty) in
  (* Unfolding a class-generic operation at a concrete type leaves the
     instance's superclass projections. Reduce those by their certified
     instance equations too, so they match the elaborated operations the
     normaliser uses, without unfolding arithmetic operations. *)
  let canonical = Rewrite.ground_dictionaries_conversion env.dictionaries in
  let chr = characteristic env goal s canonical in
  let exponents = exponents_of env goal s in
  let w_th = canonical goal.w in
  let l, r = destruct_equation (right_side (conclusion w_th)) in
  (* [Ok] the proof of the canonical equation from the sides as [n] reads
     them, or [Error] the difference of their normal forms. *)
  let read n =
    let tl, pl = norm n l and tr, pr = norm n r in
    if pl = pr then Ok (tl >> sym tr)
    else
      let modulo (th, p) = match chr.modulus with Some md -> modular n md th p | None -> (th, p) in
      let (tl, pl), (tr, pr) = modulo (tl, pl), modulo (tr, pr) in
      if pl = pr then Ok (tl >> sym tr)
      else
        let usable = List.filter (fun th -> not (List.memq th chr.consumed)) (List.map snd goal.asl) in
        let rewrites = assumed_rewrites n canonical (usable @ chr.symbolic) in
        let tl, pl = modulo (reduce n rewrites tl pl 64) and tr, pr = modulo (reduce n rewrites tr pr 64) in
        if pl = pr then Ok (tl >> sym tr) else Error (padd pl (negate pr)) in
  let refuse n d =
    let d, modulus = match chr.modulus with
      | Some md -> (display_residues s md d, " modulo " ^ Big_natural.to_string md.value)
      | None -> (d, "") in
    let powers = unread_powers n d in
    if Option.is_some s.neg_f then fail "the two sides differ by %s%s%s" (difference env n d) modulus powers
    else
      fail "the two sides differ, leaving %s against %s%s%s" (difference env n (List.filter (fun t -> Z.sign t.c > 0) d))
        (difference env n (negate (List.filter (fun t -> Z.sign t.c < 0) d))) modulus powers in
  let proved th = Tactics.accept_as "ring" (equality_modus_ponens (sym w_th) th) goal in
  let n = make_normaliser ?modulus:chr.modulus ~exponents s in
  match read n with
  | Ok th -> proved th
  | Error d when contested n d ->
      let n = make_normaliser ?modulus:chr.modulus ~bodies:(goal_variables goal) ~exponents s in
      (match read n with
       | Ok th -> proved th
       | Error d -> refuse n d)
  | Error d -> refuse n d

let ring_tactic env goal =
  Proof_trace.span Proof_trace.Engine "ring" ~detail:(fun () -> Trace_printing.summary goal.Tactics.w) @@ fun () ->
  Replay_fault.confine ~procedure:"ring" @@ fun () ->
  prove env goal

(** {1 The normaliser for other methods} *)

type mterm = summand = { c : Z.t; m : int list }

type polynomial = mterm list

let of_summands (p : summand list) : polynomial = p

let to_summands (p : polynomial) : summand list = p

let polynomial terms =
  let sorted = List.stable_sort (fun t u -> compare_monomial t.m u.m)
      (List.map (fun t -> { t with m = List.sort Int.compare t.m }) terms) in
  let rec gather = function
    | t :: u :: rest when compare_monomial t.m u.m = 0 -> gather ({ t with c = Z.add t.c u.c } :: rest)
    | t :: rest -> if Z.is_zero t.c then gather rest else t :: gather rest
    | [] -> [] in
  of_summands (gather sorted)

let zero : polynomial = []

let normaliser (env : environment) (goal : Tactics.goal) ty =
  let s = structure env goal ty in
  if s.mode <> Commutative then fail "%s has no commutative semiring structure here" (env.show_type ty);
  make_normaliser ~exponents:(exponents_of env goal s) s

let additive_normaliser (env : environment) (goal : Tactics.goal) ty =
  let s = additive_reading (structure env goal ty) in
  make_normaliser ~exponents:(exponents_of env goal s) s

let additive n = n.s.mode = Additive

let normalise n t =
  Mechanism_usage.(note_engine Ring_normaliser);
  let th, p = norm n t in
  (th, of_summands p)

let identity_by_assumptions (env : environment) (goal : Tactics.goal) n a b =
  Mechanism_usage.(note_engine Ring_normaliser);
  let ta, pa = norm n a and tb, pb = norm n b in
  if pa = pb then Some (ta >> sym tb)
  else
    let canonical = Rewrite.ground_dictionaries_conversion env.dictionaries in
    let rewrites = assumed_rewrites n canonical (List.map snd goal.asl) in
    let ta, pa = reduce n rewrites ta pa 64 and tb, pb = reduce n rewrites tb pb 64 in
    if pa = pb then Some (ta >> sym tb) else None

let render n p = rpoly n (to_summands p)

let atom_term n i = atom n i

let sum p q = of_summands (padd (to_summands p) (to_summands q))

let difference_of p q = of_summands (padd (to_summands p) (negate (to_summands q)))

let plus n a b = add n.s a b

let natural n = n.s.natural

let negation n = match n.s.neg_f, n.s.sub_f with
  | Some negate, Some subtract -> Some (negate, subtract)
  | None, _ | Some _, None -> None
