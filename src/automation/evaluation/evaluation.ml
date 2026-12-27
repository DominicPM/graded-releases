[@@@warning "+4"]

(** Proof-producing evaluation of closed numeral arithmetic.  See the
    interface for what is evaluated; the comments here say how each step is
    justified. *)

open Kernel
open Syntax
open Conversion
open Logic

type environment = Algebra_laws.environment

let fail fmt = Printf.ksprintf (fun message -> Refusal.refuse ("evaluate: " ^ message)) fmt

(* A state the evaluator's own invariants rule out: a defect, never a
   refusal that a tactic alternative may take for a miss. *)
let violated fmt = Printf.ksprintf (fun message -> Internal_error.violated ("evaluate: " ^ message)) fmt

(** Raised on a term outside the evaluated language, which is then left as
    it is and its subterms tried instead. *)
exception Not_evaluable

(** {1 Natural numbers of any size}

    Binary digits, least significant first, with no leading zero: the digits
    of the [Prelude.Num] numeral the number is written with.  Only comparisons,
    differences, quotients and greatest common divisors are computed here,
    to choose the certificate a proof then checks; every sum and product in
    a result is computed by the kernel on the numeral itself. *)
module Big = Big_natural

(** {1 Values}

    A rational number with its sign apart, in lowest terms; an integer has
    denominator one. *)
type value = { negative : bool; num : Big.t; den : Big.t }

(** A term evaluated: [⊢ t = R] for the normal form [R] of its value. *)
type ev = { th : thm; v : value }

let integer negative num = { negative = negative && not (Big.is_zero num); num; den = Big.one }
let v_zero = integer false Big.zero
let v_one = integer false Big.one
let is_zero v = Big.is_zero v.num

let reduce negative num den =
  if Big.is_zero num then v_zero
  else
    let g = Big.gcd num den in
    { negative; num = fst (Big.divmod num g); den = fst (Big.divmod den g) }

let v_neg a = if is_zero a then a else { a with negative = not a.negative }

let v_add a b =
  let n1 = Big.mul a.num b.den and n2 = Big.mul b.num a.den and d = Big.mul a.den b.den in
  if a.negative = b.negative then reduce a.negative (Big.add n1 n2) d
  else
    match Big.compare n1 n2 with
    | 0 -> v_zero
    | c when c > 0 -> reduce a.negative (Big.sub n1 n2) d
    | _ -> reduce b.negative (Big.sub n2 n1) d

let v_sub a b = v_add a (v_neg b)
let v_mul a b = reduce (a.negative <> b.negative) (Big.mul a.num b.num) (Big.mul a.den b.den)

let v_compare a b =
  let d = v_sub a b in
  if is_zero d then 0 else if d.negative then -1 else 1

(** {1 Carriers and their laws} *)

type kind = Natural | Ring | Field

type bit_operation = And | Or | Xor

type direction = Shift_left | Shift_right

type law =
  | Num_one | Num_add | Num_mul
  | Zero_add | Add_zero | Zero_mul | Mul_zero | Add_comm | Mul_comm | One_mul
  | Neg_zero | Neg_neg | Neg_add | Neg_mul | Mul_neg | Add_neg | Cancel_sum | Cancel_negated_sum | Neg_one_mul
  | Sub
  | Pow_zero | Pow_one | Pow_bit0 | Pow_bit1
  | Scale_unit | Scale_zero | Scale_num
  | Less_add | Num_pos | Frac_pos
  | Less_le | Le_refl | Less_irrefl | Le_not_less | Less_not_le | Less_ne
  | Zero_nat | Suc_add | Suc_num | One_suc
  | Nat_sub_add | Nat_sub_le | Div_zero | Mod_zero | Div_mod | Div_mod_positive | Div_mod_negative
  | Num_nonzero | Frac_add | Frac_mul | Frac_inverse | Frac_cancel | Frac_one | Frac_eq | Inv_zero | Inv_neg
  | Cast_zero | Cast_num | Cast_neg
  | And_split | And_zero_left | And_zero_right | And_self
  | Xor_split | Xor_zero_left | Xor_zero_right | Xor_self
  | Or_def | Shift_left_eq | Shift_right_eq

(** How a law is proved: from the named prelude facts and the registered
    laws about its operations, trying each as a direct instance before
    simplifying with them; from the laws given, likewise; or as a
    polynomial identity by the ring normaliser. *)
type proof = Facts of string list | Given of thm list | Identity

(** The simplifier's laws of a Boolean test [r x y]: [same], [⊢ r x x = c],
    if any, and the [decisive] laws [⊢ P ⇒ r x y = c] whose premise [P] is a
    comparison of [x] and [y] or its negation, as [equal_other] and
    [compare_le] state them. *)
type test_laws = { same : thm option; decisive : thm list }

(** A comparison of a carrier's values. *)
type relation = Less | Less_eq | Equal

(** A decisive law of a Boolean test, specialised to one head [r] of the
    test over the variables [x] and [y] of {!prepared_test}: [rule] is
    [Q = v ⊢ r x y = c], where [Q] is the law's premise [P] with its
    dictionaries grounded, the carrier's comparison [relation] of
    [x] and [y], or of [y] and [x] where [swapped], and [v] is [⊤], or [⊥]
    where the premise is the negation [¬P].  A law whose premise is not
    such a comparison is [Unprepared], and tried as it is. *)
type prepared_law =
  | Prepared of { rule : thm; relation : term; compared : relation; swapped : bool; negated : bool }
  | Unprepared of thm

(** The laws of a Boolean test at one head [r], made once from its
    {!test_laws}: [same_rule] is the law of equal values at [r x x], and
    [prepared] the decisive laws, in their order. *)
type prepared_test = { x : term; y : term; same_rule : thm option; prepared : prepared_law list }

(** {2 Memos of terms}

    One numeral environment can serve a whole computation, which meets a
    great many operations on large numerals, most of them once.  A memo
    holding every term met, with its value and theorem, would keep them all
    for as long as the environment lives.  So a memo of the terms evaluated
    ({!Memo}) holds the entries of the keys still reachable from
    outside it, as a subterm of a term being evaluated or a value still in
    use is, and a bounded number of the latest entries whatever their keys'
    lifetimes, so that an operation built afresh soon after an equal one
    was discarded, as a computation rebuilds the same sum of the same
    values, is found again.  The operations of a finished part of a
    computation are then collected with it, beyond the bounded layer.  A
    memo whose keys are built afresh for each lookup, which nothing else
    reaches, keeps the bounded layer alone ({!Memo.Recent}).  Keys are
    compared as {!Algebra_terms.Terms} compares them. *)
module Memo = Term_memo.Make (struct let equal = term_equal end)

(** What a memo of terms knows of a term: that its value is being sought,
    so that meeting it again is a cycle; that it has none; or its value. A
    search that an exception other than {!Not_evaluable} stops, such as an
    exhausted budget or a refusal a caller recovers from, leaves its terms
    [Abandoned], sought again in full when next met, so that what a later
    search finds does not depend on where an earlier one was stopped. *)
type 'a entry = Sought | Unevaluable | Value of 'a | Abandoned

(** [seek table t ~cycle find]: the value [find ()] gives [t], recorded in
    [table] with [t] marked {!Sought} meanwhile. A term met again while it
    is sought, or recorded {!Unevaluable}, is [cycle ()]. *)
let seek table t ~cycle find =
  match Memo.find_opt table t with
  | Some (Value value) -> value
  | Some (Sought | Unevaluable) -> cycle ()
  | Some Abandoned | None ->
      Memo.replace table t Sought;
      match find () with
      | value -> Memo.replace table t (Value value); value
      | exception Not_evaluable -> Memo.replace table t Unevaluable; raise Not_evaluable
      | exception stopped ->
          let backtrace = Printexc.get_raw_backtrace () in
          Memo.replace table t Abandoned;
          Printexc.raise_with_backtrace stopped backtrace

(** The slots of the latest views of natural numerals and verdicts. *)
let latest_count = 1024

type state = {
  env : environment;
  goal : Tactics.goal;
  scope : (string * simple_type) list;
  simp : Simp.simpset;
      (** The simpset that proves the laws of the carriers. *)
  atoms : Simp.simpset;
      (** The simpset that rewrites a closed natural term the evaluator does
          not know ({!simplified}): the theory's own, whose rules the imports
          make visible, even where the laws are read from the ancestry. *)
  digits : Numeral.digits;
  succ_c : term;
  nadd_c : term;
  nmul_c : term;
  num_eqs : (string, term list * thm) Hashtbl.t;
  blocks : (int, block option) Hashtbl.t;
      (** The sums of blocks of low digits derived so far ({!block_sum}), by
          their carry and digits, and [None] for a block whose generic sum
          does not have the expected shape. *)
  mutable carriers : (simple_type * carrier option) list;
  casts : cast option Algebra_terms.Terms.t;
      (** The cast that each map asked about is, or [None]. *)
  cast_heads : (string, thm list option) Hashtbl.t;
      (** For each head constant of a map asked about, the laws about it
          when one has the shape [f (numeral k) = numeral k], and [None]
          when none has, so that no map it heads is a cast. *)
  recursions : (string, thm list) Hashtbl.t;
  instances : (string, unit) Hashtbl.t;
      (** The instances whose equations have been read ({!read_instance}). *)
  instance_equations : (string, thm list) Hashtbl.t;
      (** The equations of the instances read, by their head constants: a
          class operation's at the instance, and the instance's own
          functions'. *)
  inspected : (string * int, bool array) Hashtbl.t;
      (** For each head and arity of a call met, the arguments that some
          equation's pattern inspects ({!inspected_positions}). *)
  mutable simplify_atoms : bool;
      (** Closed natural terms the evaluator does not know are left to the
          simplifier: set while the right side of a library law is evaluated,
          which may name the library's own constants, never for the goal's. *)
  mutable digitwise : bool;
      (** Set while the digits of a bit operation on two numerals are taken
          one level at a time ({!natural_bitwise}): each level is the same
          few terms on halved numerals, so it is work within the operation,
          charged to the {!Work_budget} rather than as search steps. *)
  evaluated : ev entry Memo.t;
  folded : ev entry Memo.t;
      (** The terms evaluated recently or still in use, and those that are
          not evaluable, without and with [simplify_atoms] ({!seek}): a
          closed term met again, as the operand of an operation that is not
          evaluable, as a subterm repeated, or as an operation rebuilt on
          the same values, is evaluated once while it is remembered. *)
  natural_views : thm Memo.Recent.t;
      (** The latest views of natural numerals ({!natural_view}). *)
  tests : (string, test_laws option) Hashtbl.t;
      (** The laws of each Boolean test that a comparison decides, by its
          head constant, once looked for ({!test_laws}). *)
  verdicts : thm Memo.Recent.t;
      (** The latest comparisons and Boolean tests of values decided, as
          [⊢ r x y = c] for the numerals [x] and [y]: a list walk or a
          deduplication compares the same few values over and over.  Each
          test builds its key afresh, so the verdicts are bounded, not held
          for as long as their keys. *)
  prepared_tests : prepared_test Algebra_terms.Terms.t;
      (** The laws of each Boolean test head met, specialised to it once
          ({!prepare_test}), so that deciding the test at values
          instantiates one of them rather than matching its law again. *)
  values : thm entry Memo.t;
  folded_values : thm entry Memo.t;
      (** The values of data found for the terms met recently or still in
          use ({!value}), and those whose value is being sought, without and
          with [simplify_atoms] ({!seek}). *)
  mutable data : bool;
      (** Whether a closed term at no carrier is evaluated as data where
          the goal states it ({!walk}): set by the evaluation of a goal, not
          by the folding of a law's instance, whose atoms must still match
          the goal's. *)
  reflections : (string, thm list) Hashtbl.t Shared_lazy.t;
      (** The simplifier's laws [(r x y = c) ⇔ P], by the head constant
          of [r] ({!reflections_of}), read when a test is first met. *)
}

(** The sum of two numerals' lowest {!block_digits} digits with a carry
    in, as a lemma over variables [m], [n] and [z] for the higher digits of
    the two operands and of the result:
    [{high = z} ⊢ low = F z], where [low] is [sum (D m) (E n)], or
    [succ (sum (D m) (E n))] with a carry in, for the digits [D] and [E] of
    the block, [F] are the digits of the result's block, and [high] is
    [sum m n], or [succ (sum m n)] with a carry out. *)
and block = { lemma : thm; carry_out : bool }

and carrier = {
  st : state;
  ty : simple_type;
  kind : kind;
  ordered : bool;
  commutative : bool;
  (** Whether multiplication commutes, which a ring need not. *)
  add_f : term;
  mul_f : term;
  zero : term;
  one : term;
  numeral_f : term;
  neg_f : term option;
  sub_f : term option;
  pow_f : term option;
  inv_f : term option;
  frac_f : term option;  (** division [x / y], which the prelude defines as [x ⋅ y⁻¹] *)
  le_f : term option;
  less_f : term option;
  scale_f : term option;
  div_f : term option;
  mod_f : term option;
  and_f : term option;
  or_f : term option;
  xor_f : term option;
  not_f : term option;
  shl_f : term option;
  shr_f : term option;
  mutable modulus : modulus option option;
      (** The characteristic of the carrier, once looked for. *)
  mutable transport : transport option option;
      (** The map to the naturals that decides the bit operations, once looked for. *)
  laws : (law, (term list * thm) option) Hashtbl.t;
      (** The laws proved so far, and those that cannot be. *)
  converses : (law, term list * thm) Hashtbl.t;
      (** The laws read from right to left so far ({!converse}). *)
  registered : (string list * thm) list Shared_lazy.t;
      (** The [[algebra]] laws that hold at the carrier, specialised to its
          dictionaries, each with the operations it mentions. *)
}

(** The modulus of a carrier of finite characteristic: [C(m) = 0] for the
    numeral of [m ≥ 2], from a registered law [m • 1 = 0]. *)
and modulus = { size : Big.t; vanishing : thm }

(** A map [f] from a carrier to the naturals whose laws are registered: its
    value at [0] and at a numeral, at each bit operation, and that it is
    injective.  A bit operation on numerals is then evaluated by evaluating
    its image at the naturals and reading the numeral of the same image
    back. *)
and transport = {
  map : term;
  zero_law : thm;  (** [f 0 = e] *)
  numeral_law : thm;  (** [f (numeral k) = e] *)
  injective : thm;  (** [f x = f y ⇒ x = y] *)
  image_laws : thm list;  (** the equations whose left side is [f] of an operation *)
}

(** A numeral-preserving map [f : A → B] between carriers, with the laws
    found to be about it. *)
and cast = {
  source : carrier;
  target : carrier;
  f : term;
  about : thm list;
  cast_laws : (law, (term list * thm) option) Hashtbl.t;
}

let operations = Algebra_laws.operations

let constant_exists = Algebra_laws.constant_exists

(** The operation [name] at [ty], applied to its first [arity] arguments,
    which are dictionaries, or [None] when one of them does not resolve. *)
let operation st name arity ty =
  Algebra_laws.operation st.env.signature ~resolve:st.env.resolve ~scope:st.scope name arity ty

(** The carrier's operations, with every optional one that resolves; which
    structure they carry is then read off the laws that hold
    ({!classify}). *)
let make_carrier st ty =
  let op name arity = operation st name arity ty in
  let natural = type_equal ty nat_type in
  match op (operations ^ "add") 1, op (operations ^ "multiply") 1, op (operations ^ "zero_value") 1,
        op (operations ^ "one_value") 1, op (operations ^ "numeral") 2 with
  | Some add_f, Some mul_f, Some zero, Some one, Some numeral_f ->
      Some { st; ty; kind = (if natural then Natural else Field); ordered = true; commutative = natural;
             add_f; mul_f; zero; one; numeral_f;
             neg_f = (if natural then None else op (operations ^ "negate") 1);
             sub_f = op (operations ^ "subtract") 1;
             pow_f = op (operations ^ "pow") 2;
             inv_f = (if natural then None else op (operations ^ "invert") 1);
             frac_f = (if natural then None else op (operations ^ "fraction") 2);
             le_f = op (Algebra_laws.order ^ "le") 1;
             less_f = op (Algebra_laws.order ^ "less") 1;
             scale_f = op (operations ^ "scale") 2;
             div_f = op (operations ^ "quotient") 1;
             mod_f = op (operations ^ "remainder") 1;
             and_f = op (operations ^ "bitwise_and") 1;
             or_f = op (operations ^ "bitwise_or") 1;
             xor_f = op (operations ^ "bitwise_xor") 1;
             not_f = op (operations ^ "bitwise_not") 1;
             shl_f = op (operations ^ "shift_left") 1;
             shr_f = op (operations ^ "shift_right") 1;
             modulus = None; transport = None;
             laws = Hashtbl.create 64; converses = Hashtbl.create 8;
             registered = Shared_lazy.make (fun () ->
                 Algebra_laws.registered ~resolve:st.env.resolve ~is_class:st.env.is_class
                   ~dictionaries:st.env.dictionaries ~scope:st.scope ty st.env.laws) }
  | _ -> None

let get = function Some x -> x | None -> raise Not_evaluable

let add c a b = make_applications (c.add_f, [ a; b ])
let mul c a b = make_applications (c.mul_f, [ a; b ])
let neg c a = make_application (get c.neg_f, a)
let inv c a = make_application (get c.inv_f, a)
let numeral c k = make_application (c.numeral_f, k)
let less c a b = make_applications (get c.less_f, [ a; b ])
let le c a b = make_applications (get c.le_f, [ a; b ])

(** {2 Proving the laws}

    Each law is stated at the carrier's own operations, with its variables
    free, and proved at most once per call.  A law the library does not
    provide, or does not prove, makes the term that needs it
    {!Not_evaluable}: it is left as it is, and the rest evaluated. *)

(** What a table holds at a key, proved the first time it is asked for.
    That it cannot be proved is remembered too, so that each term needing
    it does not try again. *)
let remember table key prove =
  match Hashtbl.find_opt table key with
  | Some (Some l) -> l
  | Some None -> raise Not_evaluable
  | None ->
      match prove () with
      | l -> Hashtbl.add table key (Some l); l
      | exception (Not_evaluable | Refusal.Refused _) -> Hashtbl.add table key None; raise Not_evaluable

let facts c name = match c.st.env.facts name with
  | [] -> raise Not_evaluable
  | ths -> List.filter_map (Algebra_laws.specialise ~resolve:c.st.env.resolve ~is_class:c.st.env.is_class
                              ~dictionaries:c.st.env.dictionaries ~scope:c.st.scope c.ty) ths

let by_facts c names statement =
  let laws () =
    (* Function equations are published in conjunction bundles. Match their
       individual clauses before introducing unrelated arithmetic rewrites. *)
    let fixed = List.concat_map (fun name -> List.concat_map Logic.conjuncts (facts c name)) names in
    fixed, Algebra_laws.relevant (Shared_lazy.force c.registered) (statement :: List.map conclusion fixed) in
  match Algebra_laws.establish c.st.env c.st.simp ~bound:c.st.goal.bound laws statement with
  | Some th -> th
  | None -> raise Not_evaluable

let prove_law c (vars, statement, proof) =
  let st = c.st in
  let th = try match proof with
    | Facts names -> by_facts c names statement
    | Given laws ->
        (match Algebra_laws.establish st.env st.simp ~bound:st.goal.bound (fun () -> [], laws) statement with
         | Some th -> th
         | None -> raise Not_evaluable)
    | Identity ->
        let laws () = [], Algebra_laws.relevant (Shared_lazy.force c.registered) [statement] in
        (match Algebra_laws.establish st.env st.simp ~bound:st.goal.bound laws statement with
         | Some th -> th
         | None ->
             Internal_error.expected "a recalled law" (Algebra_laws.recall st.env ~bound:st.goal.bound statement (fun () ->
                 Some (Tactics.prove ~bound:st.goal.bound ~ctx:(variable_set (free_variables statement)) statement
                         (Ring.ring_tactic st.env)))))
    with Refusal.Refused _ -> raise Not_evaluable in
  (vars, th)

let num_ty st = type_of st.digits.one

(** The carrier at a type, made once per call: its operations, and which
    structure they carry, read off the laws that hold there. *)
let rec carrier_of st ty =
  match List.find_opt (fun (t, _) -> type_equal t ty) st.carriers with
  | Some (_, c) -> c
  | None ->
      let c = try Option.bind (make_carrier st ty) classify with Refusal.Refused _ | Not_evaluable -> None in
      st.carriers <- (ty, c) :: st.carriers;
      c

and natural_carrier st = match carrier_of st nat_type with
  | Some c -> c
  | None -> raise Not_evaluable

(** A law's variables, its statement, and how it is proved. *)
and statement c key =
  let st = c.st in
  let v name = make_variable ("evaluate_" ^ name, c.ty) in
  let x = v "x" and y = v "y" and z = v "z" and w = v "w" in
  let k = make_variable ("evaluate_k", num_ty st) and m = make_variable ("evaluate_m", num_ty st) in
  let n = make_variable ("evaluate_n", nat_type) in
  let eq l r = make_equation (l, r) in
  let identity vars l r = (vars, eq l r, Identity) in
  let by vars p names = (vars, p, Facts names) in
  let numeral_simps = operations ^ "numeral.simps" in
  (* Only the laws of powers and of scaling mention the naturals: a
     carrier's other laws are stated, and its values compared, where the
     naturals are no carrier, as where their multiplication is not
     imported. *)
  let nat = lazy (natural_carrier st) in
  let pow a e = make_applications (get c.pow_f, [ a; e ]) in
  let scale e a = make_applications (get c.scale_f, [ e; a ]) in
  let order name = Algebra_laws.order ^ name in
  match key with
  | Num_one -> by [] (eq (numeral c st.digits.one) c.one) [ numeral_simps ]
  | Num_add -> by [ k; m ] (eq (numeral c (make_applications (st.nadd_c, [ k; m ]))) (add c (numeral c k) (numeral c m)))
                 []
  | Num_mul -> by [ k; m ] (eq (numeral c (make_applications (st.nmul_c, [ k; m ]))) (mul c (numeral c k) (numeral c m)))
                 []
  | Zero_add -> identity [ x ] (add c c.zero x) x
  | Add_zero -> identity [ x ] (add c x c.zero) x
  | Zero_mul -> identity [ x ] (mul c c.zero x) c.zero
  | Mul_zero -> identity [ x ] (mul c x c.zero) c.zero
  | Add_comm -> identity [ x; y ] (add c x y) (add c y x)
  | Mul_comm -> identity [ x; y ] (mul c x y) (mul c y x)
  | One_mul -> identity [ x ] (mul c c.one x) x
  | Neg_zero -> identity [] (neg c c.zero) c.zero
  | Neg_neg -> identity [ x ] (neg c (neg c x)) x
  | Neg_add -> identity [ x; y ] (neg c (add c x y)) (add c (neg c x) (neg c y))
  | Neg_mul -> identity [ x; y ] (mul c (neg c x) y) (neg c (mul c x y))
  | Mul_neg -> identity [ x; y ] (mul c x (neg c y)) (neg c (mul c x y))
  | Add_neg -> identity [ x ] (add c x (neg c x)) c.zero
  | Cancel_sum -> identity [ x; y ] (add c (add c x y) (neg c x)) y
  | Cancel_negated_sum -> identity [ x; y ] (add c x (neg c (add c x y))) (neg c y)
  | Neg_one_mul -> identity [ x ] (mul c (neg c c.one) x) (neg c x)
  | Sub -> identity [ x; y ] (make_applications (get c.sub_f, [ x; y ])) (add c x (neg c y))
  | Pow_zero -> by [ x ] (eq (pow x (Lazy.force nat).zero) c.one) [ operations ^ "pow.simps" ]
  | Pow_one -> by [ x ] (eq (pow x (numeral (Lazy.force nat) st.digits.one)) x)
                 [ numeral_simps ]
  | Pow_bit0 ->
      let nat = Lazy.force nat in
      by [ x; k ] (eq (pow x (numeral nat (make_application (st.digits.bit0, k)))) (mul c (pow x (numeral nat k)) (pow x (numeral nat k))))
        []
  | Pow_bit1 ->
      let nat = Lazy.force nat in
      by [ x; k ] (eq (pow x (numeral nat (make_application (st.digits.bit1, k))))
                     (mul c (mul c (pow x (numeral nat k)) (pow x (numeral nat k))) x))
        []
  | Scale_unit -> identity [ n; x ] (scale n x) (mul c (scale n c.one) x)
  | Scale_zero -> by [] (eq (scale (Lazy.force nat).zero c.one) c.zero) [ operations ^ "scale.simps" ]
  | Scale_num -> by [ k ] (eq (scale (numeral (Lazy.force nat) k) c.one) (numeral c k)) []
  | Less_add -> by [ x; y ] (make_implication (less c c.zero y, less c x (add c x y))) []
  | Num_pos -> by [ k ] (less c c.zero (numeral c k)) []
  | Frac_pos -> by [ k; m ] (less c c.zero (mul c (numeral c k) (inv c (numeral c m)))) []
  | Less_le -> by [ x; y ] (make_implication (less c x y, le c x y)) [ order "less_le" ]
  | Le_refl -> by [ x ] (le c x x) [ order "le_refl" ]
  | Less_irrefl -> by [ x ] (make_negation (less c x x)) [ order "less_irrefl" ]
  | Le_not_less -> by [ x; y ] (make_implication (le c y x, make_negation (less c x y))) [ order "le_not_less" ]
  | Less_not_le -> by [ x; y ] (make_implication (less c y x, make_negation (le c x y))) [ order "less_not_le" ]
  | Less_ne -> by [ x; y ] (make_implication (less c x y, make_negation (eq x y))) [ order "less_ne" ]
  | Zero_nat -> by [] (eq zero_term c.zero) []
  | Suc_add -> identity [ x ] (make_successor x) (add c x c.one)
  | Suc_num -> by [ k ] (eq (numeral c (make_application (st.succ_c, k))) (make_successor (numeral c k)))
                 []
  | One_suc -> by [] (eq (numeral c st.digits.one) (make_successor c.zero)) [ numeral_simps ]
  | Nat_sub_add -> by [ x; y ] (eq (make_applications (get c.sub_f, [ add c x y; x ])) y)
                     []
  | Nat_sub_le -> by [ x; y ] (make_implication (le c x y, eq (make_applications (get c.sub_f, [ x; y ])) c.zero))
                    []
  | Div_zero -> by [ x ] (eq (make_applications (get c.div_f, [ x; c.zero ])) c.zero)
                  []
  | Mod_zero -> by [ x ] (eq (make_applications (get c.mod_f, [ x; c.zero ])) x)
                  []
  | Div_mod ->
      (* d ⋅ q + r = n ⇒ r < d ⇒ n div d = q ∧ n mod d = r *)
      by [ x; y; z; w ]
        (make_implication (eq (add c (mul c x y) z) w,
                 make_implication (less c z x,
                         make_conjunction (eq (make_applications (get c.div_f, [ w; x ])) y,
                                  eq (make_applications (get c.mod_f, [ w; x ])) z))))
        []
  | Div_mod_positive | Div_mod_negative ->
      (* Euclidean division in an ordered ring, whose remainder is not
         negative and lies below the divisor's magnitude:
         d ⋅ q + r = n ⇒ 0 ≤ r ⇒ r < d ⇒ n div d = q ∧ n mod d = r,
         and the same with r < -d for a negative divisor. *)
      let magnitude = if key = Div_mod_positive then x else neg c x in
      by [ x; y; z; w ]
        (make_implication (eq (add c (mul c x y) z) w,
                 make_implication (le c c.zero z,
                         make_implication (less c z magnitude,
                                 make_conjunction (eq (make_applications (get c.div_f, [ w; x ])) y,
                                          eq (make_applications (get c.mod_f, [ w; x ])) z)))))
        []
  | Num_nonzero -> by [ k ] (make_negation (eq (numeral c k) c.zero)) []
  | Frac_add ->
      by [ x; y; z; w ]
        (make_implication (make_negation (eq y c.zero), make_implication (make_negation (eq w c.zero),
          eq (add c (mul c x (inv c y)) (mul c z (inv c w)))
            (mul c (add c (mul c x w) (mul c z y)) (inv c (mul c y w))))))
        []
  | Frac_mul ->
      by [ x; y; z; w ] (eq (mul c (mul c x (inv c y)) (mul c z (inv c w))) (mul c (mul c x z) (inv c (mul c y w))))
        []
  | Frac_inverse -> by [ x; y ] (eq (inv c (mul c x (inv c y))) (mul c y (inv c x))) []
  | Frac_cancel ->
      by [ x; y; z ] (make_implication (make_negation (eq z c.zero), eq (mul c (mul c z x) (inv c (mul c z y))) (mul c x (inv c y))))
        []
  | Frac_one -> by [ x ] (eq (mul c x (inv c (numeral c st.digits.one))) x)
                  [ numeral_simps ]
  | Inv_zero -> by [] (eq (inv c c.zero) c.zero) []
  | Frac_eq -> by [ x; y ] (eq (make_applications (get c.frac_f, [ x; y ])) (mul c x (inv c y)))
                 [ operations ^ "fraction_eq" ]
  | Inv_neg -> by [ x; y ] (eq (mul c x (inv c (neg c y))) (mul c (neg c x) (inv c y)))
                 []
  | And_split | And_zero_left | And_zero_right | And_self | Xor_split | Xor_zero_left | Xor_zero_right | Xor_self
  | Or_def | Shift_left_eq | Shift_right_eq ->
      let op name f = make_applications (get f, name) in
      let and_ a b = op [ a; b ] c.and_f and xor_ a b = op [ a; b ] c.xor_f and or_ a b = op [ a; b ] c.or_f in
      let two = numeral c (make_application (st.digits.bit0, st.digits.one)) in
      let mod_two a = make_applications (get c.mod_f, [ a; two ]) and div_two a = make_applications (get c.div_f, [ a; two ]) in
      (* A number is its lowest digit and twice its half, and the digit
         functions act on the two parts alike. *)
      let split digit =
        eq (digit x y) (add c (digit (mod_two x) (mod_two y)) (mul c two (digit (div_two x) (div_two y)))) in
      let power_of_two = make_applications (get c.pow_f, [ two; n ]) in
      (* The enclosing case admits only the bitwise laws. *)
      (match[@warning "-4"] key with
       | And_split -> by [ x; y ] (split and_) []
       | And_zero_left -> by [ y ] (eq (and_ c.zero y) c.zero) []
       | And_zero_right -> by [ x ] (eq (and_ x c.zero) c.zero) []
       | And_self -> by [ x ] (eq (and_ x x) x) []
       | Xor_split -> by [ x; y ] (split xor_) []
       | Xor_zero_left -> by [ y ] (eq (xor_ c.zero y) y) []
       | Xor_zero_right -> by [ x ] (eq (xor_ x c.zero) x) []
       | Xor_self -> by [ x ] (eq (xor_ x x) c.zero) []
       | Or_def -> by [ x; y ] (eq (or_ x y) (xor_ (xor_ x y) (and_ x y))) []
       | Shift_left_eq -> by [ x; n ] (eq (make_applications (get c.shl_f, [ x; n ])) (mul c x power_of_two)) []
       | _ -> by [ x; n ] (eq (make_applications (get c.shr_f, [ x; n ])) (make_applications (get c.div_f, [ x; power_of_two ]))) [])
  | Cast_zero | Cast_num | Cast_neg -> invalid_arg "evaluate: a cast law stated at a carrier"

(** A law from the table, proved the first time it is asked for. *)
and law c key = remember c.laws key (fun () -> prove_law c (statement c key))

(* A carrier other than ℕ is evaluated in when it is a ring: its negation
   obeys the ring laws. Its multiplication need not commute, and numerals
   are then multiplied in the order written.  It is ordered when numerals are
   positive and sums grow with a positive summand, and a field when it is
   also ordered and its inverse obeys the laws of fractions.  Each is
   decided by whether the registered laws prove it at the carrier. *)
and classify c =
  if c.kind = Natural then Some c
  else
    let available key = match law c key with _ -> true | exception (Refusal.Refused _ | Not_evaluable) -> false in
    if not (Option.is_some c.neg_f && available Add_neg && available Neg_mul) then None
    else
      let ordered = Option.is_some c.le_f && Option.is_some c.less_f
                    && available Less_add && available Num_pos && available Less_le in
      let field = ordered && Option.is_some c.inv_f && available Frac_mul && available Inv_zero in
      Some { c with kind = (if field then Field else Ring); ordered; commutative = available Mul_comm;
                    inv_f = (if field then c.inv_f else None); frac_f = (if field then c.frac_f else None) }

let instantiate law args = Algebra_terms.instantiate ~engine:"evaluate" law args

let inst c key args = instantiate (law c key) args

(** [⊢ r = l] for the instance [⊢ l = r] of a law at [args]: the law read
    from right to left is derived from it once, so that an instance is one
    instantiation, with no symmetry inferred for each. *)
let converse c key args =
  let reversed = match Hashtbl.find_opt c.converses key with
    | Some reversed -> reversed
    | None ->
        let vars, th = law c key in
        let reversed = (vars, sym th) in
        Hashtbl.replace c.converses key reversed;
        reversed in
  instantiate reversed args

(** {1 Binary numerals}

    Sums and products of the numbers themselves, by the digit equations of
    [Prelude.Num], one equation per digit, each charged to the search
    control as one step: a number of many digits costs its length in the
    request's budget and is cancelled like any other work. *)

let ( >> ) = transitivity

(** A digit equation with the variables of its left side, in the order its
    arguments hold them: instantiating it is one substitution, with no
    matching. *)
let num_eq st name =
  match Hashtbl.find_opt st.num_eqs name with
  | Some eq -> eq
  | None -> fail "the digit equation %s is not available" name

let rewrite_with (vars, th) args = instantiate_theorem (List.combine args (List.map to_variable vars)) th

let is_c c t = alpha_equal c t

type digit = D_one | D_bit0 of term | D_bit1 of term

let digit_opt st t =
  if is_c st.digits.one t then Some D_one
  else match t with
    | Application (f, x, _) when is_c st.digits.bit0 f -> Some (D_bit0 x)
    | Application (f, x, _) when is_c st.digits.bit1 f -> Some (D_bit1 x)
    | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let digit st t = match digit_opt st t with Some d -> d | None -> raise Not_evaluable

let num_bits st t = match Numeral.bits st.digits t with Some bits -> bits | None -> raise Not_evaluable

let num_term st (n : Big.t) = Numeral.term st.digits n

(** The digit functions evaluate as far as the digits go: a numeral may end
    in a variable standing for its higher digits, and the sum or successor
    reaching it is left there.  [None] is a term left as it is.  They charge
    each digit to the {!Work_budget}, as the kernel charges its inferences:
    the digits of a numeral bound the work, and an operation on numerals is
    one search step of the evaluation that asks for it, however long they
    are. *)

let or_refl t = function Some th -> th | None -> reflexive t

(** [⊢ succ n = r]. *)
let rec succ_p st n =
  Work_budget.step ();
  match digit_opt st n with
  | Some D_one -> Some (rewrite_with (num_eq st "succ_one") [])
  | Some (D_bit0 m) -> Some (rewrite_with (num_eq st "succ_bit0") [ m ])
  | Some (D_bit1 m) ->
      Some (rewrite_with (num_eq st "succ_bit1") [ m ] >> apply_to_term st.digits.bit0 (or_refl (make_application (st.succ_c, m)) (succ_p st m)))
  | None -> None

(** [⊢ add a b = r], one digit of each at a time. *)
let rec add_p st a b =
  Work_budget.step ();
  let continue_add m n = or_refl (make_applications (st.nadd_c, [ m; n ])) (add_p st m n) in
  let continue_succ m = or_refl (make_application (st.succ_c, m)) (succ_p st m) in
  match digit_opt st a, digit_opt st b with
  | Some D_one, Some _ -> Some (rewrite_with (num_eq st "sum_one") [ b ] >> continue_succ b)
  | Some (D_bit0 m), Some D_one -> Some (rewrite_with (num_eq st "sum_bit0_one") [ m ])
  | Some (D_bit0 m), Some (D_bit0 n) -> Some (rewrite_with (num_eq st "sum_bit0_bit0") [ m; n ] >> apply_to_term st.digits.bit0 (continue_add m n))
  | Some (D_bit0 m), Some (D_bit1 n) -> Some (rewrite_with (num_eq st "sum_bit0_bit1") [ m; n ] >> apply_to_term st.digits.bit1 (continue_add m n))
  | Some (D_bit1 m), Some D_one -> Some (rewrite_with (num_eq st "sum_bit1_one") [ m ] >> apply_to_term st.digits.bit0 (continue_succ m))
  | Some (D_bit1 m), Some (D_bit0 n) -> Some (rewrite_with (num_eq st "sum_bit1_bit0") [ m; n ] >> apply_to_term st.digits.bit1 (continue_add m n))
  | Some (D_bit1 m), Some (D_bit1 n) ->
      let s = continue_add m n in
      Some (rewrite_with (num_eq st "sum_bit1_bit1") [ m; n ]
            >> apply_to_term st.digits.bit0 (apply_to_term st.succ_c s >> continue_succ (right_side (conclusion s))))
  | None, _ | Some _, None -> None

(** {2 Sums by blocks of digits}

    A sum of long numerals is taken [block_digits] digits at a time.  The
    sum of one block of each operand, with or without a carry in, is
    derived once from the digit equations, over variables for the higher
    digits ({!block}), and remembered in the state; a sum then costs, per
    block, one instantiation of that lemma and the two inferences that
    discharge its hypothesis by the sum of the higher digits, rather than
    a few inferences per digit.  There are [2 ⋅ 4^block_digits] blocks, each
    derived at most once in an evaluation, by the digit equations alone. *)

let block_digits = 4

(** The variables [m], [n] and [z] of every {!block} lemma. *)
let block_variables st =
  let ty = type_of st.digits.one in
  (make_variable ("evaluate_high_a", ty), make_variable ("evaluate_high_b", ty), make_variable ("evaluate_high_sum", ty))

(** The lowest [block_digits] digits of a numeral as a number, the lowest
    the least significant bit, and the numeral of the higher digits; [None]
    when the numeral has no more than [block_digits] digits. *)
let split_block st t =
  let rec go t k bits =
    if k = block_digits then (match digit_opt st t with Some _ -> Some (bits, t) | None -> None)
    else match digit_opt st t with
      | Some (D_bit0 x) -> go x (k + 1) bits
      | Some (D_bit1 x) -> go x (k + 1) (bits lor (1 lsl k))
      | Some D_one | None -> None in
  go t 0 0

(** The digits of a block, [bits] lowest first, above the term [tail]. *)
let block_term st bits tail =
  let rec go k =
    if k = block_digits then tail
    else make_application ((if bits land (1 lsl k) = 0 then st.digits.bit0 else st.digits.bit1), go (k + 1)) in
  go 0

(** [⊢ sum a b = r], or [⊢ succ (sum a b) = r] with a [carry], one digit
    at a time. *)
let digitwise_sum st carry a b =
  let sum = Internal_error.expected "a sum of positive numerals" (add_p st a b) in
  if carry then
    apply_to_term st.succ_c sum >> or_refl (make_application (st.succ_c, right_side (conclusion sum))) (succ_p st (right_side (conclusion sum)))
  else sum

(** The {!block} for a carry and the digits [da] and [db] of the two
    operands' blocks: the digit equations sum the block over variables,
    leaving [sum m n] or [succ (sum m n)] above the result's digits, which
    the assumption [high = z] then replaces by [z]. *)
let block_sum st carry da db =
  let key = (if carry then 1 lsl (2 * block_digits) else 0) lor (da lsl block_digits) lor db in
  match Hashtbl.find_opt st.blocks key with
  | Some block -> block
  | None ->
      let m, n, z = block_variables st in
      let low = digitwise_sum st carry (block_term st da m) (block_term st db n) in
      let rec layers k t acc =
        if k = 0 then Some (acc, t)
        else match t with
          | Application (f, x, _) when is_c st.digits.bit0 f || is_c st.digits.bit1 f -> layers (k - 1) x (f :: acc)
          | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
      let plain = make_applications (st.nadd_c, [ m; n ]) in
      let block = match layers block_digits (right_side (conclusion low)) [] with
        | Some (digits, high) when alpha_equal high plain || alpha_equal high (make_application (st.succ_c, plain)) ->
            let carry_out = not (alpha_equal high plain) in
            let assumed = assumption (make_equation (high, z)) in
            let lemma = low >> List.fold_left (fun th digit -> apply_to_term digit th) assumed digits in
            Some { lemma; carry_out }
        | Some _ | None -> None in
      Hashtbl.replace st.blocks key block;
      block

(** [⊢ sum a b = r], or [⊢ succ (sum a b) = r] with a [carry], for
    numerals: block by block while both operands have digits above a
    block, the higher blocks first, then digit by digit. *)
let rec blocked_sum st carry a b =
  Work_budget.step ();
  match split_block st a, split_block st b with
  | Some (da, ha), Some (db, hb) ->
      (match block_sum st carry da db with
       | Some { lemma; carry_out } ->
           let high = blocked_sum st carry_out ha hb in
           let m, n, z = block_variables st in
           let instance = instantiate_theorem
               [ (ha, to_variable m); (hb, to_variable n); (right_side (conclusion high), to_variable z) ] lemma in
           equality_modus_ponens (deduction_antisymmetry high instance) high
       | None -> digitwise_sum st carry a b)
  | (Some _ | None), _ -> digitwise_sum st carry a b

(** [⊢ add a b = r] for numerals. *)
let add_n st a b = blocked_sum st false a b

(** [⊢ succ n = r] for a numeral. *)
let succ_n st n = Internal_error.expected "a successor of a positive numeral" (succ_p st n)

(** [⊢ mul a b = r], by one addition per digit of [a]. *)
let rec mul_n st a b =
  Work_budget.step ();
  match digit st a with
  | D_one -> rewrite_with (num_eq st "mul_one") [ b ]
  | D_bit0 m -> rewrite_with (num_eq st "mul_bit0") [ m; b ] >> apply_to_term st.digits.bit0 (mul_n st m b)
  | D_bit1 m ->
      let p = mul_n st m b in
      let r = make_application (st.digits.bit0, right_side (conclusion p)) in
      rewrite_with (num_eq st "mul_bit1") [ m; b ] >> apply_to_theorem (apply_to_term st.nadd_c (apply_to_term st.digits.bit0 p)) b >> add_n st r b

(** {1 Arithmetic on normal forms}

    An integer is [0], [numeral k] or [-(numeral k)], with [1] written
    [numeral One] until the result is displayed.  In a field every value
    but zero is a fraction [p ⋅ (numeral d)⁻¹] in lowest terms, with [p] an
    integer and [d] possibly [One]. *)

let result e = right_side (conclusion e.th)

let cong2 f th1 th2 = application_congruence (apply_to_term f th1) th2

let int_term c v =
  if is_zero v then c.zero
  else
    let p = numeral c (num_term c.st v.num) in
    if v.negative then neg c p else p

let nf c v =
  match c.kind with
  | Field when not (is_zero v) -> mul c (int_term c { v with den = Big.one }) (inv c (numeral c (num_term c.st v.den)))
  | Natural | Ring | Field -> int_term c v

(** The binary numeral of a positive normal form [numeral k], or of the
    [k] negated in [-(numeral k)]. *)
let numeral_arg c t = match t with
  | Application (f, k, _) when alpha_equal f c.numeral_f -> k
  | Variable _ | Constant _ | Application _ | Abstraction _ -> violated "%s is not a numeral" (c.st.env.show t)

let negated c t = match c.neg_f, t with
  | Some f, Application (g, a, _) when alpha_equal f g -> a
  | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> violated "%s is not a negation" (c.st.env.show t)

(** [⊢ numeral a + numeral b = numeral (a + b)]. *)
let pos_add c a b =
  converse c Num_add [ a; b ] >> apply_to_term c.numeral_f (add_n c.st a b)

(** The work of {!mul_n} recursing on [a] with the numeral [b]: one digit
    equation for each digit of [a], and for each one digit of [a] an
    addition of [b], a block of digits at a time. *)
let multiplication_cost st a b =
  let digits = num_bits st a in
  let ones = List.length (List.filter Fun.id digits) in
  List.length digits + ones * (List.length (num_bits st b) / block_digits + 2)

(** [⊢ numeral a ⋅ numeral b = numeral (a b)], recursing on the factor that
    costs less where multiplication commutes: the shorter of two dense
    factors, and a power of two, or another factor of few one digits, even
    when it is the longer, so that a product by [2^k] shifts the other
    factor's digits by [k] digit equations and adds nothing. *)
let pos_mul c a b =
  let st = c.st in
  let direct a b = converse c Num_mul [ a; b ] >> apply_to_term c.numeral_f (mul_n st a b) in
  if c.commutative && multiplication_cost st b a < multiplication_cost st a b then
    inst c Mul_comm [ numeral c a; numeral c b ] >> direct b a
  else direct a b

let check_result c what th expected =
  if not (alpha_equal (right_side (conclusion th)) expected) then
    violated "%s gave %s, not %s" what (c.st.env.show (right_side (conclusion th))) (c.st.env.show expected)

(** [⊢ x + y = R] for integers. *)
let int_add c (x, vx) (y, vy) =
  if is_zero vx then inst c Zero_add [ y ]
  else if is_zero vy then inst c Add_zero [ x ]
  else
    (* numeral a + -(numeral b), by the difference of a and b *)
    let mixed x b_term va vb =
      let big_b = numeral c b_term in
      match Big.compare va.num vb.num with
      | 0 -> inst c Add_neg [ x ]
      | cmp when cmp > 0 ->
          let d = num_term c.st (Big.sub va.num vb.num) in
          let e = pos_add c b_term d in
          check_result c "a difference" e x;
          cong2 c.add_f (sym e) (reflexive (neg c big_b)) >> inst c Cancel_sum [ big_b; numeral c d ]
      | _ ->
          let d = num_term c.st (Big.sub vb.num va.num) in
          let e = pos_add c (numeral_arg c x) d in
          check_result c "a difference" e big_b;
          cong2 c.add_f (reflexive x) (apply_to_term (get c.neg_f) (sym e)) >> inst c Cancel_negated_sum [ x; numeral c d ] in
    match vx.negative, vy.negative with
    | false, false -> pos_add c (numeral_arg c x) (numeral_arg c y)
    | true, true ->
        let a = negated c x and b = negated c y in
        converse c Neg_add [ a; b ] >> apply_to_term (get c.neg_f) (pos_add c (numeral_arg c a) (numeral_arg c b))
    | false, true -> mixed x (numeral_arg c (negated c y)) vx vy
    | true, false -> inst c Add_comm [ x; y ] >> mixed y (numeral_arg c (negated c x)) vy vx

(** [⊢ -x = R] for an integer. *)
let int_neg c (x, vx) =
  if is_zero vx then inst c Neg_zero []
  else if vx.negative then inst c Neg_neg [ negated c x ]
  else reflexive (neg c x)

(** [⊢ x ⋅ y = R] for integers. *)
let int_mul c (x, vx) (y, vy) =
  if is_zero vx then inst c Zero_mul [ y ]
  else if is_zero vy then inst c Mul_zero [ x ]
  else
    let negate th = apply_to_term (get c.neg_f) th in
    match vx.negative, vy.negative with
    | false, false -> pos_mul c (numeral_arg c x) (numeral_arg c y)
    | true, false ->
        let a = negated c x in
        inst c Neg_mul [ a; y ] >> negate (pos_mul c (numeral_arg c a) (numeral_arg c y))
    | false, true ->
        let b = negated c y in
        inst c Mul_neg [ x; b ] >> negate (pos_mul c (numeral_arg c x) (numeral_arg c b))
    | true, true ->
        let a = negated c x and b = negated c y in
        inst c Neg_mul [ a; y ] >> negate (inst c Mul_neg [ a; b ]) >> inst c Neg_neg [ mul c a b ]
        >> pos_mul c (numeral_arg c a) (numeral_arg c b)

(** The numerator and the denominator's digits of a nonzero fraction. *)
let fraction c t = match t with
  | Application (Application (_, p, _), Application (_, d, _), _) -> (p, numeral_arg c d)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> violated "%s is not a fraction" (c.st.env.show t)

let numerator v = { v with den = Big.one }
let denominator v = integer false v.den

let nonzero c d = inst c Num_nonzero [ d ]

(** [⊢ N ⋅ (numeral d)⁻¹ = R] with [R] in lowest terms, for the integer [N]
    of value [vn], by cancelling the greatest common factor. *)
let lowest c (n, vn) d vd =
  let st = c.st in
  let denominator_term = numeral c d in
  if is_zero vn then inst c Zero_mul [ inv c denominator_term ]
  else
    let g = Big.gcd vn.num vd in
    if Big.is_one g then reflexive (mul c n (inv c denominator_term))
    else
      let n' = integer vn.negative (fst (Big.divmod vn.num g)) and d' = fst (Big.divmod vd g) in
      let gt = num_term st g in
      let big_g = numeral c gt and n_term = int_term c n' in
      let en = int_mul c (big_g, integer false g) (n_term, n') in
      check_result c "a cancellation" en n;
      let ed = pos_mul c gt (num_term st d') in
      check_result c "a cancellation" ed denominator_term;
      cong2 c.mul_f (sym en) (apply_to_term (get c.inv_f) (sym ed))
      >> modus_ponens (inst c Frac_cancel [ n_term; numeral c (num_term st d'); big_g ]) (nonzero c gt)

let frac_add c (x, vx) (y, vy) =
  if is_zero vx then inst c Zero_add [ y ]
  else if is_zero vy then inst c Add_zero [ x ]
  else
    let p1, d1 = fraction c x and p2, d2 = fraction c y in
    let big_d1 = numeral c d1 and big_d2 = numeral c d2 in
    let th = modus_ponens (modus_ponens (inst c Frac_add [ p1; big_d1; p2; big_d2 ]) (nonzero c d1)) (nonzero c d2) in
    let e1 = int_mul c (p1, numerator vx) (big_d2, denominator vy) in
    let e2 = int_mul c (p2, numerator vy) (big_d1, denominator vx) in
    let v1 = v_mul (numerator vx) (denominator vy) and v2 = v_mul (numerator vy) (denominator vx) in
    let s = int_add c (right_side (conclusion e1), v1) (right_side (conclusion e2), v2) in
    let den = pos_mul c d1 d2 in
    th >> cong2 c.mul_f (cong2 c.add_f e1 e2 >> s) (apply_to_term (get c.inv_f) den)
    >> lowest c (right_side (conclusion s), v_add v1 v2) (numeral_arg c (right_side (conclusion den))) (Big.mul vx.den vy.den)

let frac_mul c (x, vx) (y, vy) =
  if is_zero vx then inst c Zero_mul [ y ]
  else if is_zero vy then inst c Mul_zero [ x ]
  else
    let p1, d1 = fraction c x and p2, d2 = fraction c y in
    let th = inst c Frac_mul [ p1; numeral c d1; p2; numeral c d2 ] in
    let e = int_mul c (p1, numerator vx) (p2, numerator vy) in
    let den = pos_mul c d1 d2 in
    th >> cong2 c.mul_f e (apply_to_term (get c.inv_f) den)
    >> lowest c (right_side (conclusion e), v_mul (numerator vx) (numerator vy)) (numeral_arg c (right_side (conclusion den))) (Big.mul vx.den vy.den)

let frac_neg c (x, vx) =
  if is_zero vx then inst c Neg_zero []
  else
    let p, d = fraction c x in
    let dinv = inv c (numeral c d) in
    converse c Neg_mul [ p; dinv ] >> cong2 c.mul_f (int_neg c (p, numerator vx)) (reflexive dinv)

let frac_inv c (x, vx) =
  if is_zero vx then inst c Inv_zero []
  else
    let p, d = fraction c x in
    let th = inst c Frac_inverse [ p; numeral c d ] in
    if vx.negative then th >> inst c Inv_neg [ numeral c d; negated c p ] else th

(** Whether the carrier writes the value [vx] as a fraction, which a
    numeral [x] then becomes by [x = x / 1]. *)
let fraction_written c vx = c.kind = Field && not (is_zero vx)

let embed c (x, vx) =
  if fraction_written c vx then converse c Frac_one [ x ] else reflexive x

(** [⊢ t = x'] from [⊢ t = x], with [x'] the value [vx] of [x] as the
    carrier writes it ({!embed}): the theorem itself where that is [x]. *)
let embedded c th vx =
  if fraction_written c vx then th >> embed c (right_side (conclusion th), vx) else th

let value_add c = match c.kind with Field -> frac_add c | Natural | Ring -> int_add c
let value_mul c = match c.kind with Field -> frac_mul c | Natural | Ring -> int_mul c
let value_neg c = match c.kind with Field -> frac_neg c | Natural | Ring -> int_neg c

let e_add c a b = { th = value_add c (result a, a.v) (result b, b.v); v = v_add a.v b.v }
let e_mul c a b = { th = value_mul c (result a, a.v) (result b, b.v); v = v_mul a.v b.v }

(** {2 Comparison certificates} *)

(** [⊢ 0 < D] for a positive normal form. *)
let positive c d =
  match c.kind with
  | Field -> let p, m = fraction c d in inst c Frac_pos [ numeral_arg c p; m ]
  | Natural | Ring -> inst c Num_pos [ numeral_arg c d ]

(** [⊢ x < y] for normal forms of values [vx < vy]: [x + d = y] with
    [d = vy - vx] positive. *)
let less_cert c (x, vx) (y, vy) =
  if not c.ordered then raise Not_evaluable;
  let dv = v_sub vy vx in
  let d = nf c dv in
  let e = value_add c (x, vx) (d, dv) in
  check_result c "a comparison" e y;
  let lt = modus_ponens (inst c Less_add [ x; d ]) (positive c d) in
  equality_modus_ponens (apply_to_term (make_application (get c.less_f, x)) e) lt

(** [⊢ ¬(x = y)] from [⊢ ¬(y = x)]. *)
let ne_sym th =
  match destruct_negation (conclusion th) with
  | e ->
      let l, r = destruct_equation e in
      let assumed = assumption (make_equation (r, l)) in
      not_intro (discharge (make_equation (r, l)) (modus_ponens (not_elim th) (sym assumed)))

(** {1 Evaluation} *)

let app1 = Algebra_terms.app1
let app2 = Algebra_terms.app2
let app1o = Algebra_terms.app1o
let app2o = Algebra_terms.app2o
let is_suc = Algebra_terms.is_suc

let cast_law k key =
  remember k.cast_laws key (fun () ->
      let s = k.source and t = k.target in
      let x = make_variable ("evaluate_x", s.ty) and n = make_variable ("evaluate_k", num_ty s.st) in
      let at_zero zero = ([], make_equation (make_application (k.f, zero), t.zero), Given k.about) in
      (* Its callers ask only for the three cast laws. *)
      match[@warning "-4"] key with
      | Cast_zero when s.kind = Natural ->
          (* A cast from the naturals may be stated at the constructor
             [Zero], which is the literal [0] by the naturals' own law. *)
          (try prove_law s (at_zero s.zero) with Not_evaluable ->
             let _, at_constructor = prove_law s (at_zero zero_term) in
             let _, zero = law s Zero_nat in
             ([], transitivity (apply_to_term k.f (sym zero)) at_constructor))
      | Cast_zero -> prove_law s (at_zero s.zero)
      | Cast_num -> prove_law s ([ n ], make_equation (make_application (k.f, numeral s n), numeral t n), Given k.about)
      | Cast_neg ->
          prove_law s ([ x ], make_equation (make_application (k.f, neg s x), neg t (make_application (k.f, x))), Given k.about)
      | _ -> invalid_arg "evaluate: not a cast law")

(** The laws about the head constant [name] of a map, among the
    simplifier's rules about it and the laws registered [[algebra]], when one
    of them has the shape [f (numeral k) = numeral k], and [None] when none
    has, so that no map it heads is a cast.  It is read once for each
    constant: {!numeral_operation} asks {!cast_of} about every application
    between carriers, and most heads, such as a compiler's functions of
    naturals, have no such law. *)
let cast_head st name =
  match Hashtbl.find_opt st.cast_heads name with
  | Some found -> found
  | None ->
      let about th = match strip_applications (left_side (snd (strip_forall (conclusion th)))) with
        | Constant ({ name = head; _ }, _), _ -> head = name
        | (Variable _ | Application _ | Abstraction _), _ | exception Refusal.Refused _ -> false in
      (* Only a map with a law of the shape [f (numeral k) = numeral k] is
         tried, so a function such as the factorial is not. *)
      let numeral t = match strip_applications t with
        | Constant ({ name; _ }, _), _ :: _ -> name = operations ^ "numeral"
        | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false in
      let preserving th = match as_equation (snd (strip_forall (conclusion th))) with
        | Some (Application (_, argument, _), image) -> numeral argument && numeral image
        | Some ((Variable _ | Constant _ | Abstraction _), _) | None -> false in
      let found = match Simp.rules_for st.env.simplifier name @ List.filter about st.env.laws with
        | laws when List.exists preserving laws -> Some laws
        | _ -> None
        | exception Refusal.Refused _ -> None in
      Hashtbl.add st.cast_heads name found;
      found

(** A unary map [f] between carriers is a cast when its laws say what it is
    at zero and at a numeral, [f 0 = 0] and [f (numeral k) = numeral k], and
    where its source has negation, [f (-x) = -(f x)].  Its laws are found by
    their statements, whatever they are named ({!cast_head}); [f] is its
    head constant applied to any arguments before the last, such as the
    dictionaries a cast into every ring takes, and is a cast at those. *)
let cast_of st f =
  match Algebra_terms.Terms.find_opt st.casts f with
  | Some found -> found
  | None ->
      let found = match strip_applications f with
        | Constant ({ name; _ }, _), _ ->
            (match cast_head st name, destruct_function_type (type_of f) with
             | None, _ -> None
             | Some about, (domain, range) ->
                 (match carrier_of st domain, carrier_of st range with
                  | Some source, Some target when source.kind <> Field ->
                      let k = { source; target; f; about; cast_laws = Hashtbl.create 4 } in
                      (match cast_law k Cast_zero, cast_law k Cast_num with
                       | _ -> Some k
                       | exception Not_evaluable -> None)
                  | _ -> None)
             | exception Refusal.Refused _ -> None)
        | (Variable _ | Application _ | Abstraction _), _ -> None in
      Algebra_terms.Terms.replace st.casts f found;
      found

(** Constructor equations and explicitly registered computation equations.
    Definitions remain opaque unless their checked equation is registered as
    an algebra law. Only equations headed by the function being evaluated are
    candidates, and their proof must fit the goal's foundational bound.  An
    equation may hold under premises, as [code (char_of n) = n] holds for a
    scalar value [n]: it applies where its premises at the call evaluate to
    [⊤] ({!established}). *)
let equations st name =
  match Hashtbl.find_opt st.recursions name with
  | Some eqs -> eqs
  | None ->
      let registered = List.filter_map (fun th ->
          match as_equation (snd (strip_implications (conclusion (Logic.specialise_all th)))) with
          | Some (left, right) when not (alpha_equal left right) ->
              (match strip_applications left with
               | Constant ({ name = head; _ }, _), _ when head = name -> Some th
               | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None)
          | _ -> None)
          (* A law of several equations under one quantifier, as a
             specification of [abs] by its two cases states, gives each. *)
          (List.concat_map (fun th ->
               match conjuncts (Logic.specialise_all th) with
               | [ _ ] -> [ th ]
               | parts -> List.map Logic.generalise_all parts) st.env.laws) in
      let own = if Option.is_some (Ident.of_string_opt (name ^ ".simps")) then st.env.facts (name ^ ".simps") else [] in
      let eqs = own @ registered
                |> List.filter (fun th -> World.leq (grade th) st.goal.bound)
                |> List.concat_map conjuncts in
      Hashtbl.add st.recursions name eqs;
      eqs

(** The simplifier's laws that reflect a test into a proposition,
    [(r x y = c) ⇔ P], such as [compare_less_true] and
    [compare_less_false] for [x <? y], read as the decisive laws
    [P ⇒ r x y = c] ({!reflected}) when the test is met, by the head
    constant of [r].  A test whose laws are stated so, rather than as
    conditional rewrites of the test itself, is decided by them as
    {!test_laws} decides any other: in whichever direction the values
    compare, so long as a law of each verdict is stated.  The simplifier
    keeps them among its rules about equations, which are scanned once for
    each evaluation, when a test with no decisive rewrite of its own is
    first met; only the laws of a test met are turned into decisive laws.
    The scan takes well under a millisecond in a context such as the
    decimal reading of floats, so it is not kept across evaluations. *)
let reflections_of simplifier =
  let equality = head_name (make_equation (truth_term, truth_term)) in
  let found = Hashtbl.create 8 in
  List.iter (fun th ->
      if hypotheses th = [] then
        match as_equation (snd (strip_forall (conclusion th))) with
        | Some (tested, _) when is_equation tested && type_equal (type_of tested) prop_type ->
            (match as_equation tested with
             | Some (test, verdict) when free_variables verdict = [] && not (type_equal (type_of test) prop_type) ->
                 (match head_name test with
                  | "" -> ()
                  | name -> Hashtbl.replace found name (th :: Option.value ~default:[] (Hashtbl.find_opt found name)))
             | _ -> ())
        | _ -> ()) (Simp.rules_for simplifier equality);
  Hashtbl.filter_map_inplace (fun _ laws -> Some (List.rev laws)) found;
  found

(** [⊢ P ⇒ r x y = c] from [⊢ (r x y = c) ⇔ P]. *)
let reflected th =
  let th = Logic.specialise_all th in
  let premise = right_side (conclusion th) in
  discharge premise (equality_modus_ponens (sym th) (assumption premise))

(** The laws of the test whose head is the constant [name] among the
    simplifier's rules, with the [reflections] of {!reflections_of}, read
    only for a test with no decisive rule of its own, or [None] when it
    holds no decisive law for it. *)
let test_rules ~reflections simplifier name =
  (* A law's premise, if any, and the arguments it tests: the last two
     of its left side, the leading ones being dictionaries. *)
  let shape th =
    let body = snd (strip_forall (conclusion th)) in
    let premise, equation =
      if is_implication body then (let p, q = destruct_implication body in Some p, q) else None, body in
    match as_equation equation with
    | Some (left, right) when free_variables right = [] ->
        (match List.rev (snd (strip_applications left)) with
         | y :: x :: _ when is_variable x && is_variable y -> Some (premise, x, y)
         | _ -> None)
    | _ -> None in
  let same th = match shape th with
    | Some (None, x, y) -> alpha_equal x y
    | _ -> false in
  (* A premise relating the two arguments, or its negation.  Only a
     comparison at a carrier decides a premise, and it relates two values
     of the carrier's one type: a law relating arguments of two types, as
     [contains x xs = True ⇔ x ∈ xs] does an element and a list, can never
     be decided, and would only make every call of its head an attempt. *)
  let decisive th = match shape th with
    | Some (Some premise, x, y) when not (alpha_equal x y) && type_equal (type_of x) (type_of y) ->
        let compared = match as_negation premise with Some shape -> shape | None -> premise in
        (match compared with
         | Application (Application (_, a, _), b, _) ->
             let argument t = alpha_equal t x || alpha_equal t y in
             argument a && argument b && not (alpha_equal a b)
         | Variable _ | Constant _ | Application _ | Abstraction _ -> false)
    | _ -> false in
  let rules = List.filter (fun th -> hypotheses th = []) (Simp.rules_for simplifier name) in
  (* The laws reflecting the test are read only for a test that has no
     decisive rewrite of its own, such as [x <? y]. *)
  let stated = match List.filter decisive rules with
    | [] -> List.filter decisive (List.map reflected (Option.value ~default:[] (Hashtbl.find_opt (Shared_lazy.force reflections) name)))
    | stated -> stated in
  match stated with
  | [] -> None
  | decisive -> Some { same = List.find_opt same rules; decisive }

let boolean_test_laws simplifier =
  let reflections = Shared_lazy.make (fun () -> reflections_of simplifier) in
  fun name -> match test_rules ~reflections simplifier name with
    | Some laws -> laws.decisive
    | None -> []

(** For each of the [arity] arguments of a call of [name], whether some
    equation of [name] of at most that arity has a pattern there that is
    not a variable: a constructor, such as the [True] of [bool.case]'s equations
    or the [Suc n] of a recursion on the naturals, a numeral, or another
    rigid term.  Only those arguments are evaluated before an equation is
    chosen ({!recursion}).  Read once for each head and arity. *)
let inspected_positions st name eqs arity =
  match Hashtbl.find_opt st.inspected (name, arity) with
  | Some positions -> positions
  | None ->
      let positions = Array.make arity false in
      List.iter (fun eq ->
          match strip_applications (left_side (snd (strip_implications (conclusion (Logic.specialise_all eq))))) with
          | _, patterns when List.length patterns <= arity ->
              List.iteri (fun i p -> if not (is_variable p) then positions.(i) <- true) patterns
          | _ | exception Refusal.Refused _ -> ()) eqs;
      Hashtbl.add st.inspected (name, arity) positions;
      positions

let rec eval c t : ev =
  let st = c.st in
  let table = if st.simplify_atoms then st.folded else st.evaluated in
  (* A registered equation may form a cycle with another equation. The term
     is marked before descending, so a repeated active term is refused.
     Nonrepeating expansion is still charged to the shared search budget. *)
  seek table t ~cycle:(fun () -> raise Not_evaluable) (fun () -> reduce c (eval_exact c t))

(** The value of a term at its carrier, exactly: at a carrier of finite
    characteristic {!reduce} then brings it below the modulus. *)
and eval_exact c t : ev =
  let st = c.st in
  if st.digitwise then Work_budget.step () else Search_control.step st.env.control;
  let natural = c.kind = Natural in
  (* Evaluate the right side of [⊢ t = t'], giving [⊢ t = R]. *)
  let via th = let e = eval c (right_side (conclusion th)) in { e with th = th >> e.th } in
  let leaf th v = { th = embedded c th v; v } in
  let binary f a b combine =
    let ea = eval c a and eb = eval c b in
    let e = combine ea eb in
    { e with th = cong2 f ea.th eb.th >> e.th } in
  let unary f a combine =
    let ea = eval c a in
    let e = combine ea in
    { e with th = apply_to_term f ea.th >> e.th } in
  if alpha_equal t c.zero then { th = reflexive t; v = v_zero }
  else if natural && alpha_equal t zero_term then { th = inst c Zero_nat []; v = v_zero }
  else if alpha_equal t c.one then leaf (converse c Num_one []) v_one
  else match app1 c.numeral_f t with
    | Some k -> let v = integer false (Big.of_bits (num_bits st k)) in { th = embed c (t, v); v }
    | None ->
  if natural && is_suc t then via (inst c Suc_add [ operand t ])
  else match app2 c.add_f t with
    | Some (a, b) -> binary c.add_f a b (e_add c)
    | None ->
  match app2 c.mul_f t with
    | Some (a, b) -> binary c.mul_f a b (e_mul c)
    | None ->
  match app2o c.sub_f t with
    | Some (a, b) when natural -> binary (get c.sub_f) a b (nat_sub c)
    | Some (a, b) when Option.is_some c.neg_f -> via (inst c Sub [ a; b ])
    | Some _ -> raise Not_evaluable
    | None ->
  match app1o c.neg_f t with
    | Some a -> unary (get c.neg_f) a (fun e -> { th = value_neg c (result e, e.v); v = v_neg e.v })
    | None ->
  match app1o c.inv_f t with
    | Some a -> unary (get c.inv_f) a (fun e -> { th = frac_inv c (result e, e.v); v = v_inverse e.v })
    | None ->
  (* A fraction [x / y] is [x ⋅ y⁻¹] by the prelude's definition, whatever
     laws the field registers. *)
  match app2o c.frac_f t with
    | Some (a, b) -> via (inst c Frac_eq [ a; b ])
    | None ->
  match app2o c.pow_f t with
    | Some (a, n) ->
        let ea = eval c a and en = eval (natural_carrier st) n in
        let e = power c (result ea, ea.v) (result en, en.v) in
        { e with th = cong2 (get c.pow_f) ea.th en.th >> e.th }
    | None ->
  match app2o c.scale_f t with
    | Some (n, a) -> scaled c t n a
    | None ->
  (* Elsewhere than at the naturals, a quotient that Euclidean division
     does not give, as in a ring with a modulus, may still have registered
     equations of its own. *)
  let divided quotient f a b =
    try binary f a b (divide c quotient) with Not_evaluable when c.kind <> Natural -> bitwise c t in
  match app2o c.div_f t, app2o c.mod_f t with
    | Some (a, b), _ -> divided true (get c.div_f) a b
    | _, Some (a, b) -> divided false (get c.mod_f) a b
    | None, None -> bitwise c t

and v_inverse v = if is_zero v then v else { v with num = v.den; den = v.num }

(** [⊢ t = Suc m] for a numeral [t] at ℕ of the positive value [v], with
    [m] the numeral of [v - 1], or [0]: the view a [Suc] pattern meets it
    by.  The laws [numeral One = Suc 0] and [numeral (succ k) = Suc
    (numeral k)] give it where they hold. Otherwise it is the fold that
    makes a numeral of a successor, read backwards: [Suc m = m + 1], whose
    sum evaluates to [t]. A theory whose laws fold successors into numerals
    can therefore always read them back. *)
and successor_view n t v =
  let st = n.st in
  let by_laws () =
    if Big.is_one v then inst n One_suc []
    else
      let p = num_term st (Big.sub v Big.one) in
      let read = inst n Suc_num [ p ] in
      let s = succ_n st p in
      check_result n "a predecessor" s (numeral_arg n t);
      sym (apply_to_term n.numeral_f s) >> read in
  match by_laws () with
  | view -> view
  | exception Not_evaluable ->
      let m = if Big.is_one v then n.zero else make_application (n.numeral_f, num_term st (Big.sub v Big.one)) in
      let folded = inst n Suc_add [ m ] in
      let sum = eval n (right_side (conclusion folded)) in
      let written = eval n t in
      if not (alpha_equal (right_side (conclusion sum.th)) (right_side (conclusion written.th))) then raise Not_evaluable;
      written.th >> sym (folded >> sum.th)

(** Truncated subtraction: [(y + d) - y = d] above, and zero at or below. *)
and nat_sub c ex ey =
  let x = result ex and y = result ey in
  match v_compare ex.v ey.v with
  | cmp when cmp > 0 ->
      let dv = v_sub ex.v ey.v in
      let d = nf c dv in
      let e = int_add c (y, ey.v) (d, dv) in
      check_result c "a difference" e x;
      { th = cong2 (get c.sub_f) (sym e) (reflexive y) >> inst c Nat_sub_add [ y; d ]; v = dv }
  | cmp ->
      let le_th = if cmp = 0 then inst c Le_refl [ x ] else modus_ponens (inst c Less_le [ x; y ]) (less_cert c (x, ex.v) (y, ey.v)) in
      { th = modus_ponens (inst c Nat_sub_le [ x; y ]) le_th; v = v_zero }

(** Quotient and remainder, characterised by [d ⋅ q + r = n] with [r < d]
    at the naturals, and in any other ordered ring that is not a field by
    Euclidean division, with [0 ≤ r] below the magnitude of [d]. *)
and divide c quotient en ed =
  let n = result en and d = result ed in
  if is_zero ed.v then
    if quotient then { th = inst c Div_zero [ n ]; v = v_zero } else { th = inst c Mod_zero [ n ]; v = en.v }
  else if c.kind <> Natural then euclidean c quotient en ed
  else
    let q, r = Big.divmod en.v.num ed.v.num in
    let vq = integer false q and vr = integer false r in
    let tq = nf c vq and tr = nf c vr in
    let sum = eval c (add c (mul c d tq) tr) in
    check_result c "a division" sum.th n;
    let bound = less_cert c (tr, vr) (d, ed.v) in
    let both = modus_ponens (modus_ponens (inst c Div_mod [ d; tq; tr; n ]) sum.th) bound in
    if quotient then { th = left_conjunct both; v = vq } else { th = right_conjunct both; v = vr }

and euclidean c quotient en ed =
  if c.kind <> Ring || not c.ordered || Option.is_some (modulus_of c) then raise Not_evaluable;
  let n = result en and d = result ed in
  (* |n| = |d| q + r with 0 ≤ r < |d|; for a negative n with a remainder,
     n = |d| (-(q + 1)) + (|d| - r). The quotient by d is the quotient by
     |d|, negated when d is negative. *)
  let q, r = Big.divmod en.v.num ed.v.num in
  let q, r =
    if not en.v.negative then integer false q, integer false r
    else if Big.is_zero r then integer true q, v_zero
    else integer true (Big.add q Big.one), integer false (Big.sub ed.v.num r) in
  let vq = if ed.v.negative then v_neg q else q and vr = r in
  let tq = nf c vq and tr = nf c vr in
  let sum = eval c (add c (mul c d tq) tr) in
  check_result c "a division" sum.th n;
  let nonnegative =
    if is_zero vr then inst c Le_refl [ tr ]
    else modus_ponens (inst c Less_le [ c.zero; tr ]) (less_cert c (c.zero, v_zero) (tr, vr)) in
  let below, key =
    if not ed.v.negative then less_cert c (tr, vr) (d, ed.v), Div_mod_positive
    else
      let magnitude = eval c (neg c d) in
      let lt = less_cert c (tr, vr) (result magnitude, magnitude.v) in
      equality_modus_ponens (apply_to_term (make_application (get c.less_f, tr)) (sym magnitude.th)) lt, Div_mod_negative in
  let both = List.fold_left modus_ponens (inst c key [ d; tq; tr; n ]) [ sum.th; nonnegative; below ] in
  if quotient then { th = left_conjunct both; v = vq } else { th = right_conjunct both; v = vr }

(** [x ^ n] by squaring along the binary digits of the exponent. *)
and power c (x, vx) (n, vn) =
  let st = c.st in
  if is_zero vn then
    let e = eval c c.one in
    { th = inst c Pow_zero [ x ] >> e.th; v = e.v }
  else
    let nat = natural_carrier st in
    let rec go k =
      Work_budget.step ();
      match digit st k with
      | D_one -> { th = inst c Pow_one [ x ]; v = vx }
      | D_bit0 k' ->
          let h = go k' in
          let e = reduce c (e_mul c h h) in
          { th = inst c Pow_bit0 [ x; k' ] >> cong2 c.mul_f h.th h.th >> e.th; v = e.v }
      | D_bit1 k' ->
          let h = go k' in
          let sq = reduce c (e_mul c h h) in
          let whole = reduce c (e_mul c sq { th = reflexive x; v = vx }) in
          { th = inst c Pow_bit1 [ x; k' ] >> cong2 c.mul_f (cong2 c.mul_f h.th h.th >> sq.th) (reflexive x) >> whole.th;
            v = whole.v } in
    go (numeral_arg nat n)

(** [n • x], as the image [n • 1] of the natural [n] times [x]. *)
and scaled c t n a =
  let st = c.st in
  let unit_th, a_is_one = if alpha_equal a c.one then (reflexive t, true) else (inst c Scale_unit [ n; a ], false) in
  let en = eval (natural_carrier st) n in
  let scale_f = get c.scale_f in
  let image =
    let th = apply_to_theorem (apply_to_term scale_f en.th) c.one in
    let m = result en in
    if is_zero en.v then th >> inst c Scale_zero []
    else th >> inst c Scale_num [ numeral_arg (natural_carrier st) m ] in
  let image = { th = embedded c image en.v; v = en.v } in
  if a_is_one then { image with th = unit_th >> image.th }
  else
    let ea = eval c a in
    let e = e_mul c image ea in
    { th = unit_th >> cong2 c.mul_f image.th ea.th >> e.th; v = e.v }

(** A cast, a function defined by recursion on [Zero] and [Suc], or, at a
    carrier with a map to the naturals, a call read back from its image. *)
and applied c t =
  let st = c.st in
  let cast = match t with
    | Application (f, x, _) -> Option.map (fun k -> (k, x)) (cast_of st f)
    | Variable _ | Constant _ | Abstraction _ -> None in
  match cast, strip_applications t with
  | Some (k, x), _ ->
      if not (type_equal k.target.ty c.ty) then raise Not_evaluable;
      let ex = eval k.source x in
      let s = result ex in
      let image =
        if is_zero ex.v then instantiate (cast_law k Cast_zero) []
        else if ex.v.negative then
          let a = negated k.source s in
          instantiate (cast_law k Cast_neg) [ a ] >> apply_to_term (get c.neg_f) (instantiate (cast_law k Cast_num) [ numeral_arg k.source a ])
        else instantiate (cast_law k Cast_num) [ numeral_arg k.source s ] in
      let image = embedded c image ex.v in
      { th = apply_to_term k.f ex.th >> image; v = ex.v }
  | None, (Constant ({ name; _ }, _), (_ :: _ as args)) ->
      (try recursion c t name args with Not_evaluable when c.kind <> Natural -> imaged c t)
  | None, (Abstraction _, _ :: _) ->
      let th = list_beta_conversion t in
      let e = eval c (right_side (conclusion th)) in
      { e with th = th >> e.th }
  | None, ((Variable _ | Constant _ | Application _ | Abstraction _), _) -> raise Not_evaluable

(** [⊢ t = v] for a call at a carrier by one of its equations, [v] the
    value of the equation's right side. *)
and recursion c t name args =
  match call c.st c.ty t name args with
  | rebuilt, Some th ->
      let e = eval_law c (right_side (conclusion th)) in
      { e with th = rebuilt >> th >> e.th }
  | _, None -> raise Not_evaluable

(** The equations of the instance a dictionary [d] is built from, its
    [unfoldings]: [m d = m_d] for each operation [m] of its class and the
    definition [m_d = …] of the instance's own function, kept by their head
    constants ({!field-instance_equations}), so that a class operation at an
    instance computes by the instance's function.  The instances of the
    dictionaries it is built from, as a superclass's, are read too; each
    instance is read once for each evaluation. *)
and read_instance st d =
  match strip_applications d with
  | Constant ({ name; _ }, _), args when not (Hashtbl.mem st.instances name) ->
      Hashtbl.replace st.instances name ();
      let unfoldings =
        if Option.is_some (Ident.of_string_opt (name ^ ".unfoldings")) then st.env.facts (name ^ ".unfoldings") else [] in
      List.iter (fun th ->
          if World.leq (grade th) st.goal.bound && hypotheses th = [] then
            match as_equation (conclusion (Logic.specialise_all th)) with
            | Some (left, right) when not (alpha_equal left right) ->
                (match head_name left with
                 | "" -> ()
                 | head ->
                     Hashtbl.replace st.instance_equations head
                       (Option.value ~default:[] (Hashtbl.find_opt st.instance_equations head) @ [ th ]))
            | _ -> ()) (List.concat_map conjuncts unfoldings);
      List.iter (fun a -> if st.env.is_class (type_of a) then read_instance st a) args
  | Constant _, _ | (Variable _ | Application _ | Abstraction _), _ -> ()

(** [⊢ p] for a closed proposition [p] that evaluates to [⊤], such as the
    premise [is_scalar_value 48] of a conditional equation: it is evaluated
    as a goal is ({!walk}), a call of a predicate with registered
    equations, as [is_scalar_value] is with its definition registered,
    unfolded, and its comparisons and tests decided, and then its
    connectives are simplified.  [None] where it does not evaluate to
    [⊤]. *)
and established st p =
  if free_variables p <> [] then None
  else
    let decided = Option.value ~default:(reflexive p) (walk st ~closed:true p) in
    let tidied = match Simp.simp_conversion (Simp.with_control Simp.basic_ss st.env.control) (right_side (conclusion decided)) with
      | tidy -> decided >> tidy
      | exception Refusal.Refused _ -> decided in
    if alpha_equal (right_side (conclusion tidied)) truth_term then Some (from_equals_truth tidied) else None

(** A call [t] of the constant [name] at the arguments [args], of the type
    [ty], with its inspected arguments evaluated, [⊢ t = f a'], and the
    instance [⊢ f a' = r] of the first of its equations that fits them, or
    [None] where none does; [Not_evaluable] when it has no equations or an
    inspected natural argument does not evaluate. *)
and call st ty t name args =
  List.iter (fun a -> if st.env.is_class (type_of a) then read_instance st a) args;
  let eqs = equations st name @ Option.value ~default:[] (Hashtbl.find_opt st.instance_equations name) in
  if List.is_empty eqs then raise Not_evaluable;
  let nat = lazy (natural_carrier st) in
  (* Only the arguments that some equation's pattern inspects are evaluated
     before an equation is chosen, as a match evaluates its scrutinee: those
     in a position where an equation has a constructor, a numeral or another
     rigid pattern rather than a variable ({!inspected_positions}).  Such an
     argument at ℕ is evaluated to the value that [Zero] or [Suc n] fits; at
     another carrier, such as the words of a width, to its numeral; and
     otherwise, as the test of a conditional or the subject of a case
     analysis, to its value ({!value}).  A dictionary is never evaluated.
     The other arguments, such as the branches of a conditional, are
     substituted as written and evaluated
     only where the chosen right side needs them: a branch not taken is
     never evaluated, so a recursion through a conditional ends. *)
  let inspected = inspected_positions st name eqs (List.length args) in
  let evaluated = List.mapi (fun i a ->
      let ty = type_of a in
      let unevaluated = (reflexive a, None) in
      if not inspected.(i) || st.env.is_class ty then unevaluated
      else if type_equal ty nat_type then
        let e = eval (Lazy.force nat) a in (e.th, Some e.v)
      else match carrier_of st ty with
        | Some carrier ->
            (match eval carrier a with
             | e -> (e.th, None)
             | exception Not_evaluable -> unevaluated)
        | None -> (value st a, None)) args in
  let rebuilt = List.fold_left (fun th (a, _) -> application_congruence th a) (reflexive (fst (strip_applications t))) evaluated in
  let values = List.map snd evaluated in
  let normal = List.map (fun (th, _) -> right_side (conclusion th)) evaluated in
  (* The argument written to fit a pattern: [0 = Zero], or
     [numeral k = Suc (numeral (k - 1))], whether the pattern is the
     argument's own or lies among the arguments of a call within it, as the
     [Zero] of [(a, Zero)] meets the value [(2, 0)] of a pair.  [value] is
     the argument's evaluation at ℕ, [⊢ arg = n] and the value of [n], read
     only where such a pattern asks for it. *)
  let rec fit pattern arg value =
    if is_variable pattern then reflexive arg
    else if alpha_equal pattern zero_term then
      if alpha_equal arg zero_term then reflexive arg
      else match Lazy.force value with
        | Some (th, v) when is_zero v -> th >> converse (Lazy.force nat) Zero_nat []
        | Some _ | None -> reflexive arg
    else if is_suc pattern && is_variable (operand pattern) then
      if is_suc arg then reflexive arg
      else match Lazy.force value with
        | Some (th, v) when not (is_zero v) -> th >> successor_view (Lazy.force nat) (right_side (conclusion th)) v.num
        | Some _ | None -> reflexive arg
    else within pattern arg
  (* The arguments of a call fitted to those of a pattern calling the same
     constant, as a pair's components are, whose value {!constructed} gives
     argument by argument. Other rigid patterns, such as False or univ at a
     fixed type, are left intact: the checked rewrite must still match the
     whole call. *)
  and within pattern arg =
    match strip_applications pattern, strip_applications arg with
    | (Constant ({ name = called; _ }, _), patterns), ((Constant ({ name; _ }, _) as head), parts)
      when name = called && patterns <> [] && List.compare_lengths patterns parts = 0 ->
        let fitted = List.map2 (fun p a -> fit p a (lazy (natural_value a))) patterns parts in
        if List.for_all2 (fun th a -> alpha_equal (right_side (conclusion th)) a) fitted parts then reflexive arg
        else List.fold_left application_congruence (reflexive head) fitted
    | ((Variable _ | Constant _ | Application _ | Abstraction _), _),
      ((Variable _ | Constant _ | Application _ | Abstraction _), _) -> reflexive arg
  and natural_value a =
    if not (type_equal (type_of a) nat_type) then None
    else match eval (Lazy.force nat) a with
      | e -> Some (e.th, e.v)
      | exception Not_evaluable -> None in
  let attempt_specialised eq =
    let eq = Logic.specialise_all eq in
    let l, _ = destruct_equation (snd (strip_implications (conclusion eq))) in
    let _, patterns = strip_applications l in
    let arity = List.length patterns in
    if arity > List.length args then None
    else
      (* An equation of fewer arguments than the call, as a definition
         [f = λx. …] or an instance's [m d = m_d] has, rewrites the call's
         leading arguments, and the rest are applied to its right side. *)
      let rest = List.filteri (fun i _ -> i >= arity) normal in
      let leading l = List.filteri (fun i _ -> i < arity) l in
      let fits = List.map2 (fun p (a, v) -> fit p a (Lazy.from_val (Option.map (fun v -> (reflexive a, v)) v))) patterns (List.combine (leading normal) (leading values)) in
      let applied th = List.fold_left (fun th a -> application_congruence th (reflexive a)) th rest in
      let th = List.fold_left application_congruence (reflexive (fst (strip_applications t))) fits in
      let target = right_side (conclusion th) in
      let protected = free_variables_of_list (hypotheses eq) in
      match Dictionary_matching.term_match_opt
        ~fixed:(Rewrite.hypothesis_types eq) ~dictionaries:st.env.dictionaries protected l target with
      | None -> None
      | Some substitution ->
          (* Each premise of the instance, closed now, is discharged by
             its evaluation to [⊤]. *)
          let rec discharged instance =
            if not (is_implication (conclusion instance)) then Some instance
            else
              let premise = fst (destruct_implication (conclusion instance)) in
              Option.bind (established st premise) (fun holds -> discharged (modus_ponens instance holds)) in
          Option.bind (discharged (instantiate_substitution substitution eq)) (fun instance ->
              match Rewrite.dictionaries_equal st.env.dictionaries target (left_side (conclusion instance)) with
              | None -> None
              | Some bridge when World.leq (grade bridge) st.goal.bound -> Some (applied (th >> bridge >> instance))
              | Some _ -> None) in
  let attempt eq =
    (* A computation may return a natural while reading a word, as unsigned
       does. Settle class dictionaries at both result and argument carriers
       before matching; the result carrier alone need not fix every type.
       A law spanning two carriers, such as the value of a subrange of a
       word of one width at another, is had at the types of the call. *)
    let carriers = ty :: List.map type_of args in
    let within = function
      | Some specialised when World.leq (grade specialised) st.goal.bound -> attempt_specialised specialised
      | _ -> None in
    let resolve = st.env.resolve and is_class = st.env.is_class and dictionaries = st.env.dictionaries and scope = st.scope in
    match List.find_map (fun ty -> within (Algebra_laws.about ~resolve ~is_class ~dictionaries ~scope ty eq)) carriers with
    | Some _ as found -> found
    | None -> within (Algebra_laws.at_term ~resolve ~is_class ~dictionaries ~scope t eq) in
  (rebuilt, List.find_map attempt eqs)

(** {2 Bit operations}

    On the naturals a conjunction or exclusive disjunction is its lowest digit
    followed by that of the halves, by the digit-splitting law, so the
    operation on numerals recurses on the digits, each level a certified
    equation: it ends where an argument is zero or the two are equal, by the
    laws of those cases.  A disjunction is the exclusive disjunction of the
    exclusive disjunction and the conjunction, and a shift multiplies or
    divides by a power of two.  At any other carrier the operation is decided
    at the naturals, through a map [f] to them that the registered laws
    give: the image of the operation is read off its law and evaluated
    there, and the numeral of that value has the same image, so the two words
    are equal because [f] is injective. *)

and via c th =
  let e = eval c (right_side (conclusion th)) in
  { e with th = th >> e.th }

(** The evaluation of a term the goal does not state, such as the right side
    of a library law, which may name the library's own constants. *)
and eval_law c t =
  let st = c.st in
  let saved = st.simplify_atoms in
  st.simplify_atoms <- true;
  match eval c t with
  | e -> st.simplify_atoms <- saved; e
  | exception exn -> st.simplify_atoms <- saved; raise exn

(** A closed natural term the evaluator does not know, by the theory's
    simplifier: [dimension_of univ] is a numeral for an index type.  A term
    with free variables, such as a law's right side at symbolic operands, is
    no numeral, and the simplifier is not asked to make it one: the
    ancestry's simp rules may rewrite it without end. *)
and simplified c t =
  if free_variables t <> [] then raise Not_evaluable;
  (* A call with equations of its own that none fits, as a conditional on a
     test left undecided, is no atom: its equations, not the simplifier,
     say what it is. A call whose inspected arguments are all values, as
     [magnitude 7] is beside a registered law [magnitude 0 = 0], is one
     its equations do not cover, and the simplifier may know it. *)
  (match strip_applications t with
   | Constant ({ name; _ }, _), (_ :: _ as args) when equations c.st name <> [] && not (uncovered c.st name args) ->
       raise Not_evaluable
   | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> ());
  match Simp.simp_conversion c.st.atoms t with
  | th when not (alpha_equal (right_side (conclusion th)) t) ->
      let e = eval c (right_side (conclusion th)) in
      { e with th = th >> e.th }
  | _ | exception Refusal.Refused _ -> raise Not_evaluable

(** Whether a call of [name] with no equation that fits is outside its
    equations: every argument an equation inspects
    ({!inspected_positions}) has a value at its carrier, so that no
    evaluation of an argument could make an equation fit. *)
and uncovered st name args =
  let inspected = inspected_positions st name (equations st name) (List.length args) in
  List.for_all Fun.id (List.mapi (fun i a ->
      not inspected.(i)
      || match carrier_of st (type_of a) with
         | Some carrier -> (match eval carrier a with _ -> true | exception Not_evaluable -> false)
         | None -> false) args)

and bitwise c t =
  let st = c.st in
  let binary op f a b =
    let ea = eval c a and eb = eval c b in
    let e = if c.kind = Natural then natural_bitwise c op ea eb else transported c f ea eb in
    { e with th = cong2 f ea.th eb.th >> e.th } in
  match app2o c.and_f t, app2o c.xor_f t, app2o c.or_f t with
  | Some (a, b), _, _ -> binary And (get c.and_f) a b
  | _, Some (a, b), _ -> binary Xor (get c.xor_f) a b
  | _, _, Some (a, b) -> binary Or (get c.or_f) a b
  | None, None, None ->
  match app1o c.not_f t with
  | Some a ->
      let ea = eval c a in
      let e = complemented c ea in
      { e with th = apply_to_term (get c.not_f) ea.th >> e.th }
  | None ->
  match app2o c.shl_f t, app2o c.shr_f t with
  | Some (a, k), _ -> shifted c Shift_left a k
  | _, Some (a, k) -> shifted c Shift_right a k
  | None, None ->
      (try applied c t with Not_evaluable when st.simplify_atoms && c.kind = Natural -> simplified c t)

(** [⊢ x op y = R] for numerals at the naturals. *)
and natural_bitwise c op ea eb =
  let x = result ea and y = result eb in
  let leaf key args v = { th = inst c key args; v } in
  match op with
  | Or -> via c (inst c Or_def [ x; y ])
  | And ->
      if is_zero ea.v then leaf And_zero_left [ y ] v_zero
      else if is_zero eb.v then leaf And_zero_right [ x ] v_zero
      else if v_compare ea.v eb.v = 0 then leaf And_self [ x ] ea.v
      else by_digits c (inst c And_split [ x; y ])
  | Xor ->
      if is_zero ea.v then leaf Xor_zero_left [ y ] eb.v
      else if is_zero eb.v then leaf Xor_zero_right [ x ] ea.v
      else if v_compare ea.v eb.v = 0 then leaf Xor_self [ x ] v_zero
      else by_digits c (inst c Xor_split [ x; y ])

(** [via c th] for a law splitting a bit operation on two numerals into its
    lowest digits and its halves, whose levels are charged to the
    {!Work_budget}: they end with the digits of the smaller numeral. *)
and by_digits c th =
  let st = c.st in
  let saved = st.digitwise in
  st.digitwise <- true;
  match via c th with
  | e -> st.digitwise <- saved; e
  | exception exn -> st.digitwise <- saved; raise exn

and shifted c direction a k =
  let st = c.st in
  let nat = natural_carrier st in
  if c.kind = Natural then
    via c (inst c (match direction with Shift_left -> Shift_left_eq | Shift_right -> Shift_right_eq) [ a; k ])
  else
    let ea = eval c a and ek = eval nat k in
    let f = get (match direction with Shift_left -> c.shl_f | Shift_right -> c.shr_f) in
    let shape arg = match app2 f arg with Some (x, n) when is_variable x && is_variable n -> Some [ x; n ] | _ -> None in
    let e = transport_image c shape [ result ea; result ek ] [ result ea ] in
    { e with th = cong2 f ea.th ek.th >> e.th }

and complemented c ea =
  let f = get c.not_f in
  let shape arg = match app1 f arg with Some x when is_variable x -> Some [ x ] | _ -> None in
  transport_image c shape [ result ea ] [ result ea ]

and transported c f ea eb =
  let shape arg = match app2 f arg with Some (x, y) when is_variable x && is_variable y -> Some [ x; y ] | _ -> None in
  transport_image c shape [ result ea; result eb ] [ result ea; result eb ]

(** [⊢ X op Y = R] for the operation whose law [f (X op Y) = …] the shape
    reads, its arguments given, of which the [words] have images to be read:
    the image is evaluated at the naturals, and the numeral [R] of the value
    is checked to have that image. *)
and transport_image c shape arguments words =
  let st = c.st in
  let nat = natural_carrier st in
  let tr = match transport_of c with Some tr -> tr | None -> raise Not_evaluable in
  let variables, law = match List.find_map (fun th ->
      match as_equation (conclusion th) with
      | Some (Application (g, arg, _), _) when alpha_equal g tr.map -> Option.map (fun vs -> (vs, th)) (shape arg)
      | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None) tr.image_laws with
    | Some found -> found
    | None -> raise Not_evaluable in
  if List.length variables <> List.length arguments then raise Not_evaluable;
  let th = instantiate_theorem (List.combine arguments (List.map to_variable variables)) law in
  let images = List.map (fun w -> (image_value c tr w).th) words in
  let rewritten = try Rewrite.pure_rewrite_conversion images (right_side (conclusion th)) with Refusal.Refused _ -> reflexive (right_side (conclusion th)) in
  let value = eval_law nat (right_side (conclusion rewritten)) in
  read_back c tr { th = th >> rewritten >> value.th; v = value.v }

(** [⊢ a = R] from the evaluation [⊢ f a = N] of the image of [a] at the
    naturals: the normal form [R] of the value has the image [N] too, and
    [f] is injective. *)
and read_back c tr image =
  let numeral_r = nf c image.v in
  let back = image_value c tr numeral_r in
  if not (alpha_equal (right_side (conclusion back.th)) (right_side (conclusion image.th))) then raise Not_evaluable;
  let word = operand (left_side (conclusion image.th)) in
  let premise, _ = destruct_implication (conclusion tr.injective) in
  let l, rr = destruct_equation premise in
  let equal = image.th >> sym back.th in
  let injective = instantiate_theorem [ (word, to_variable (operand l)); (numeral_r, to_variable (operand rr)) ] tr.injective in
  { th = modus_ponens injective equal; v = image.v }

(** [⊢ g … = R] for a call with no computation equation of its own at a
    carrier with a map [f] to the naturals, read back from the evaluation of
    its image [f (g …)] there, by the registered laws about [f]: the value
    of a subrange of a word at another width, for one. *)
and imaged c t =
  let tr = match transport_of c with Some tr -> tr | None -> raise Not_evaluable in
  read_back c tr (eval_law (natural_carrier c.st) (make_application (tr.map, t)))

(** [⊢ f a = N] for a normal form [a]: zero or a numeral. *)
and image_value c tr a =
  let nat = natural_carrier c.st in
  let th =
    if alpha_equal a c.zero then tr.zero_law
    else match app1 c.numeral_f a with
      | Some k ->
          let arg = operand (left_side (conclusion tr.numeral_law)) in
          instantiate_theorem [ (k, to_variable (operand arg)) ] tr.numeral_law
      | None -> raise Not_evaluable in
  let e = eval_law nat (right_side (conclusion th)) in
  { th = th >> e.th; v = e.v }

and transport_of c =
  match c.transport with
  | Some found -> found
  | None ->
      let found = find_transport c in
      c.transport <- Some found;
      found

(** The laws that give a map from the carrier to the naturals: its value at
    zero and at a numeral, injectivity, and its image of each operation. *)
and find_transport c =
  let st = c.st in
  let laws = List.filter_map (fun th ->
      if not (World.leq (grade th) st.goal.bound) then None
      else
        match Algebra_laws.about ~resolve:st.env.resolve ~is_class:st.env.is_class ~dictionaries:st.env.dictionaries
                ~scope:st.scope c.ty th with
        | Some th -> (try Some (Logic.specialise_all th) with Refusal.Refused _ -> None)
        | None -> None
        | exception Refusal.Refused _ -> None) st.env.laws in
  let is_map f = match as_function_type (type_of f) with
    | Some (domain, range) -> type_equal domain c.ty && type_equal range nat_type
    | None -> false in
  let image th = match as_equation (conclusion th) with
    | Some (Application (f, arg, _), _) when is_map f -> Some (f, arg)
    | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None in
  let injective th = match as_implication (conclusion th) with
    | Some (p, q) ->
        (match as_equation p, as_equation q with
         | Some (Application (f, x, _), Application (g, y, _)), Some (x', y')
           when is_map f && alpha_equal f g && is_variable x && is_variable y && alpha_equal x x' && alpha_equal y y' -> Some f
         | Some ((Variable _ | Constant _ | Application _ | Abstraction _), (Variable _ | Constant _ | Application _ | Abstraction _)), Some _ | (Some _ | None), None | None, Some _ -> None)
    | None -> None in
  List.find_map (fun th ->
      match injective th with
      | None -> None
      | Some f ->
          let mine = List.filter (fun law -> match image law with Some (g, _) -> alpha_equal f g | None -> false) laws in
          let at_argument test = List.find_opt (fun law ->
              match image law with Some (_, arg) -> test arg | None -> false) mine in
          let zero = at_argument (fun arg -> alpha_equal arg c.zero) in
          let numeral = at_argument (fun arg -> match app1 c.numeral_f arg with Some k -> is_variable k | None -> false) in
          match zero, numeral with
          | Some zero_law, Some numeral_law -> Some { map = f; zero_law; numeral_law; injective = th; image_laws = mine }
          | _ -> None) laws

(** The modulus of a carrier of finite characteristic, from a registered
    law [m • 1 = 0] with [m] evaluating to a numeral of at least two: the
    numeral is then zero, since it is [m • 1]. *)
and modulus_of c =
  match c.modulus with
  | Some found -> found
  | None ->
      let found = if c.kind = Ring then find_modulus c else None in
      c.modulus <- Some found;
      found

and find_modulus c =
  let st = c.st in
  (* The registered laws alone: a value is the term's in the theory, never
     one resting on the goal's assumptions (see {!Modulus.statements}). *)
  let candidates = Modulus.statements st.env st.goal ~scope:st.scope c.ty ~assumptions:false in
  let read (th, _) =
    match Option.bind c.scale_f (fun scale -> Modulus.count ~scale ~one:c.one ~zero:c.zero th) with
    | Some m ->
        (try
           (* The naturals are needed only to read a candidate's count. *)
           let nat = natural_carrier st in
           let e = eval_law nat m in
           if Big.compare e.v.num (Big.of_int 2) < 0 then None
           else
             let k = numeral_arg nat (result e) in
             let scaled = apply_to_theorem (apply_to_term (get c.scale_f) e.th) c.one in
             Some { size = e.v.num; vanishing = converse c Scale_num [ k ] >> sym scaled >> th }
         with Not_evaluable | Refusal.Refused _ -> None)
    | _ -> None
    | exception Refusal.Refused _ -> None in
  Modulus.smallest (fun md -> md.size) (List.filter_map read candidates)

(** [⊢ C(a) = R] for the numeral of [a] and its residue [R] below the
    modulus, zero or a numeral, with the residue: [a = q m + r], and
    [C(q m + r) = C(q) ⋅ C(m) + C(r) = C(r)] by the numeral arithmetic and
    the vanishing of [C(m)]. *)
and residue c md a =
  let st = c.st in
  if Big.compare a md.size < 0 then (reflexive (numeral c (num_term st a)), a)
  else begin
    Search_control.step st.env.control;
    let arithmetic = {
      Numeral.numeral = (fun k -> numeral c (num_term st k));
      add = (fun a b -> pos_add c (num_term st a) (num_term st b));
      multiply = (fun a b -> pos_mul c (num_term st a) (num_term st b));
      add_congruence = cong2 c.add_f;
      multiply_congruence = cong2 c.mul_f;
      multiply_zero = (fun x -> inst c Mul_zero [ x ]);
      zero_add = (fun x -> inst c Zero_add [ x ]) } in
    Numeral.residue arithmetic ~modulus:md.size ~vanishing:md.vanishing a
  end

(** The value brought below the modulus, when the carrier has one. *)
and reduce c e =
  match if c.kind = Ring then modulus_of c else None with
  | None -> e
  | Some md ->
      let st = c.st in
      if is_zero e.v || ((not e.v.negative) && Big.compare e.v.num md.size < 0) then e
      else
        let th, r = residue c md e.v.num in
        if not e.v.negative then { th = e.th >> th; v = integer false r }
        else
          let negated = apply_to_term (get c.neg_f) th in
          if Big.is_zero r then { th = e.th >> negated >> inst c Neg_zero []; v = v_zero }
          else
            (* -C(r) = C(m - r), since C(m - r) + C(r) = C(m) = 0 *)
            let complement = Big.sub md.size r in
            let ct = numeral c (num_term st complement) and rt = numeral c (num_term st r) in
            let together = pos_add c (num_term st complement) (num_term st r) >> md.vanishing in
            let flipped =
              converse c Cancel_negated_sum [ ct; rt ]
              >> cong2 c.add_f (reflexive ct) (apply_to_term (get c.neg_f) together >> inst c Neg_zero [])
              >> inst c Add_zero [ ct ] in
            { th = e.th >> negated >> flipped; v = integer false complement }

(** {1 Display}

    [numeral One] is written [1], and a fraction with denominator one as
    its numerator, one over a numeral as the numeral's inverse. *)

and display c e =
  let t = result e in
  let one_th = lazy (inst c Num_one []) in
  let int_display t v =
    if is_zero v || not (Big.is_one v.num) then reflexive t
    else if v.negative then apply_to_term (get c.neg_f) (Lazy.force one_th)
    else Lazy.force one_th in
  let th =
    if c.kind <> Field || is_zero e.v then int_display t e.v
    else
      let p, d = fraction c t in
      if Big.is_one e.v.den then inst c Frac_one [ p ] >> int_display p e.v
      else if Big.is_one e.v.num then
        let dinv = inv c (numeral c d) in
        let unit = cong2 c.mul_f (int_display p (numerator e.v)) (reflexive dinv) in
        if e.v.negative then unit >> inst c Neg_one_mul [ dinv ] else unit >> inst c One_mul [ dinv ]
      else reflexive t in
  e.th >> th

(** {1 Comparisons} *)

and comparison st t =
  let classify c rel = match rel with
    | Equal when c.kind = Ring -> Some c
    | Less | Less_eq | Equal when not c.ordered -> None
    | Less | Less_eq | Equal -> Some c in
  match t with
  | Application (Application (r, x, _), y, _) when not (type_equal (type_of x) prop_type) ->
      (match carrier_of st (type_of x) with
       | None -> None
       | Some c ->
           let rel =
             if is_equation t then Some Equal
             else if Option.fold ~none:false ~some:(alpha_equal r) c.less_f then Some Less
             else if Option.fold ~none:false ~some:(alpha_equal r) c.le_f then Some Less_eq
             else None in
           Option.bind rel (fun rel -> Option.map (fun c -> (c, rel, r, x, y)) (classify c rel)))
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** [⊢ (x = y) = ⊥] for the different residues [x] and [y] of a carrier that
    is not ordered: their images at the naturals, by the carrier's map to
    them, differ, and equal terms have equal images. *)
and distinct c x y =
  let tr = match transport_of c with Some tr -> tr | None -> raise Not_evaluable in
  let ix = image_value c tr x and iy = image_value c tr y in
  let nat = natural_carrier c.st in
  let nx = result ix and ny = result iy in
  if v_compare ix.v iy.v = 0 then raise Not_evaluable;
  let apart =
    if v_compare ix.v iy.v < 0 then modus_ponens (inst nat Less_ne [ nx; ny ]) (less_cert nat (nx, ix.v) (ny, iy.v))
    else ne_sym (modus_ponens (inst nat Less_ne [ ny; nx ]) (less_cert nat (ny, iy.v) (nx, ix.v))) in
  let same = transitivity (sym ix.th) (transitivity (apply_to_term tr.map (assumption (make_equation (x, y)))) iy.th) in
  to_equals_falsity (not_intro (discharge (make_equation (x, y)) (modus_ponens (not_elim apart) same)))

(** The verdict [⊢ r x y = c] on the values [x] and [y] that [decided]
    proves, reused while it is among the latest verdicts ({!Memo.Recent}): a hit
    is a step of work, as a natural view's is. A comparison that is not
    decided keeps nothing. *)
and remembered st tested decided =
  Work_budget.step ();
  match Memo.Recent.find_opt st.verdicts tested with
  | Some verdict -> verdict
  | None ->
      let verdict = decided () in
      Memo.Recent.replace st.verdicts tested verdict;
      verdict

(** [⊢ (x R y) = ⊤] or [⊢ (x R y) = ⊥] for the normal forms [x] and [y]
    of the values [vx] and [vy]. *)
and decide_values c rel r (nx, vx) (ny, vy) =
  remembered c.st (make_applications (r, [ nx; ny ])) @@ fun () ->
  let cmp = v_compare vx vy in
  let lt () = less_cert c (nx, vx) (ny, vy) and gt () = less_cert c (ny, vy) (nx, vx) in
  let verdict = match rel, cmp with
    | Equal, 0 -> to_equals_truth (reflexive nx)
    | Equal, _ when not c.ordered -> distinct c nx ny
    | Equal, c' when c' < 0 -> to_equals_falsity (modus_ponens (inst c Less_ne [ nx; ny ]) (lt ()))
    | Equal, _ -> to_equals_falsity (ne_sym (modus_ponens (inst c Less_ne [ ny; nx ]) (gt ())))
    | Less_eq, 0 -> to_equals_truth (inst c Le_refl [ nx ])
    | Less_eq, c' when c' < 0 -> to_equals_truth (modus_ponens (inst c Less_le [ nx; ny ]) (lt ()))
    | Less_eq, _ -> to_equals_falsity (modus_ponens (inst c Less_not_le [ nx; ny ]) (gt ()))
    | Less, 0 -> to_equals_falsity (inst c Less_irrefl [ nx ])
    | Less, c' when c' < 0 -> to_equals_truth (lt ())
    | Less, _ -> to_equals_falsity (modus_ponens (inst c Le_not_less [ nx; ny ]) (modus_ponens (inst c Less_le [ ny; nx ]) (gt ()))) in
  verdict

(** [⊢ (x R y) = ⊤] or [⊢ (x R y) = ⊥]. *)
and decide c rel r x y =
  let ex = eval c x and ey = eval c y in
  cong2 r ex.th ey.th >> decide_values c rel r (result ex, ex.v) (result ey, ey.v)

(** Whether the comparison [compared] holds of values that compare as [cmp]. *)
and holds compared cmp = match compared with
  | Equal -> cmp = 0
  | Less -> cmp < 0
  | Less_eq -> cmp <= 0

(** {1 Boolean tests}

    A Boolean test such as [x == y] or [x ≤? y] is decided at closed values
    of a carrier by the simplifier's laws for it ({!test_laws}): a law
    [⊢ r x x = c] for values that are the same numeral, and the laws
    [⊢ P ⇒ r x y = c] whose premise [P] compares [x] and [y], as
    [equal_other] does for the class [eq] and [compare_le] and
    [compare_not_le] do for a decidable order.  Each premise is a
    comparison of the values, decided as {!decide} decides one, so a test
    of numerals costs what its comparison costs, never a recursion along
    their values. *)

(** The laws of the test whose head is the constant [name], or [None] when
    the simplifier holds no decisive law for it. *)
and test_laws st name =
  match Hashtbl.find_opt st.tests name with
  | Some laws -> laws
  | None ->
      let laws = test_rules ~reflections:st.reflections st.env.simplifier name in
      Hashtbl.add st.tests name laws;
      laws

(** A test [r x y] with its laws, at the carrier of [x] and [y]. *)
and test st t = match t with
  | Application (Application (r, x, _), y, _) when not (type_equal (type_of x) prop_type) ->
      (match strip_applications r with
       | (Constant ({ name; _ }, _)), _ ->
           (match test_laws st name with
            | Some laws -> Option.map (fun c -> (c, laws, r, x, y)) (carrier_of st (type_of x))
            | None -> None)
       | (Variable _ | Application _ | Abstraction _), _ -> None)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** [⊢ r x y = c] from an instance [⊢ P ⇒ r x y = c] of a decisive law at
    values, when its premise holds; [None] when it fails or is not a
    comparison decided here.  The premise reaches the carrier's order
    through coercions of the test's own dictionary, as [compare_le] reaches
    [≤] from the decidable order; written with the instances they come to,
    it is the carrier's comparison. *)
and premise_holds st law =
  let premise = fst (destruct_implication (conclusion law)) in
  let negated, compared = match as_negation premise with
    | Some compared -> true, compared
    | None -> false, premise in
  try
    let grounded = Rewrite.ground_dictionaries_conversion st.env.dictionaries compared in
    match comparison st (right_side (conclusion grounded)) with
    | None -> None
    | Some (c, rel, relation, a, b) ->
        let decided = grounded >> decide c rel relation a b in
        let value = right_side (conclusion decided) in
        if negated && alpha_equal value falsity_term then Some (modus_ponens law (from_equals_falsity decided))
        else if (not negated) && alpha_equal value truth_term then Some (modus_ponens law (from_equals_truth decided))
        else None
  with Not_evaluable | Refusal.Refused _ -> None

(** A decisive law specialised to the head [r] at the variables [x] and
    [y]: its premise, with its dictionaries grounded, is a comparison of
    [x] and [y] at the test's own carrier [c], or [Unprepared] where it is
    not.  The premise becomes the hypothesis [Q = ⊤], or [Q = ⊥] for a
    negated one, which a decided comparison at values then discharges. *)
and prepare_law c r x y law =
  let st = c.st in
  try
    let instance = Rewrite.part_match (fun body -> left_side (snd (destruct_implication body))) law
        (make_applications (r, [ x; y ])) in
    let premise = fst (destruct_implication (conclusion instance)) in
    let negated, compared = match as_negation premise with
      | Some compared -> true, compared
      | None -> false, premise in
    let grounded = Rewrite.ground_dictionaries_conversion st.env.dictionaries compared in
    let q = right_side (conclusion grounded) in
    match comparison st q with
    | Some (carrier, rel, relation, a, b)
      when carrier == c && (alpha_equal a x && alpha_equal b y || alpha_equal a y && alpha_equal b x) ->
        let hypothesis = make_equation (q, if negated then falsity_term else truth_term) in
        let assumed = assumption hypothesis in
        let holding =
          if negated then equality_modus_ponens (sym (apply_to_term (operator premise) grounded)) (from_equals_falsity assumed)
          else equality_modus_ponens (sym grounded) (from_equals_truth assumed) in
        Prepared { rule = modus_ponens instance holding; relation; compared = rel; swapped = not (alpha_equal a x); negated }
    | Some _ | None -> Unprepared law
  with Not_evaluable | Refusal.Refused _ -> Unprepared law

(** The laws of the test whose head is [r], at the carrier [c], specialised
    to it the first time it is decided. *)
and prepare_test c laws r =
  match Algebra_terms.Terms.find_opt c.st.prepared_tests r with
  | Some prepared -> prepared
  | None ->
      let x = make_variable ("evaluate_test_x", c.ty) and y = make_variable ("evaluate_test_y", c.ty) in
      let same_rule = match laws.same with
        | Some same -> (try Some (Rewrite.part_match left_side same (make_applications (r, [ x; x ]))) with Refusal.Refused _ -> None)
        | None -> None in
      let prepared = { x; y; same_rule; prepared = List.map (prepare_law c r x y) laws.decisive } in
      Algebra_terms.Terms.replace c.st.prepared_tests r prepared;
      prepared

(** [⊢ r x y = c] by the test's law of equal values when [x] and [y] have
    the same numeral, and otherwise by the first decisive law whose premise
    the values satisfy.  Each law is specialised to the test's head once
    ({!prepare_test}): the law of equal values is then one instantiation,
    and a decisive law whose premise is a comparison is chosen by the values
    themselves, instantiated, and discharged by deciding that comparison.
    A law whose premise is not one is instantiated and its premise decided
    as it is met. *)
and decide_test c laws r x y =
  let ex = eval c x and ey = eval c y in
  let nx = result ex and ny = result ey in
  let tested = make_applications (r, [ nx; ny ]) in
  cong2 r ex.th ey.th >> remembered c.st tested @@ fun () ->
  let p = prepare_test c laws r in
  let instance part law = try Rewrite.part_match part law tested with Refusal.Refused _ -> raise Not_evaluable in
  let at_values rule = instantiate_theorem [ (nx, to_variable p.x); (ny, to_variable p.y) ] rule in
  let verdict = match laws.same, p.same_rule with
    | Some _, Some rule when v_compare ex.v ey.v = 0 && alpha_equal nx ny ->
        instantiate_theorem [ (nx, to_variable p.x) ] rule
    | Some same, None when v_compare ex.v ey.v = 0 && alpha_equal nx ny -> instance left_side same
    | _ ->
        let conclusion_side body = left_side (snd (destruct_implication body)) in
        let decided law = match law with
          | Unprepared law -> premise_holds c.st (instance conclusion_side law)
          | Prepared { rule; relation; compared; swapped; negated } ->
              let (a, va), (b, vb) = if swapped then (ny, ey.v), (nx, ex.v) else (nx, ex.v), (ny, ey.v) in
              if holds compared (v_compare va vb) = negated then None
              else
                match cut_hypothesis (decide_values c compared relation (a, va) (b, vb)) (at_values rule) with
                | verdict when hypotheses verdict = [] -> Some verdict
                | _ -> None
                | exception (Not_evaluable | Refusal.Refused _) -> None in
        let rec first = function
          | [] -> raise Not_evaluable
          | law :: rest ->
              match decided law with
              | Some verdict -> verdict
              | None -> first rest in
        first p.prepared in
  verdict

(** {1 The conversion} *)

(** Whether a term has no free variables but dictionaries: the terms of a
    carrier fixed by a class, such as [(2 : α) + 3], mention its dictionary. *)
and closed st t =
  List.for_all (fun v ->
      match st.env.resolve ~scope:st.scope (type_of v) with
      | Some _ -> true
      | None -> false
      | exception Refusal.Refused _ -> false) (free_variables t)

(** The subterms of a closed term are closed, so closedness is decided once
    on the way down, until a binder. *)
and walk st ~closed:known t : thm option =
  let closed = known || closed st t in
  let decided = if not closed then None else match comparison st t with
    | Some (c, rel, r, x, y) -> (try Some (decide c rel r x y) with Not_evaluable -> None)
    | None ->
        match test st t with
        | Some (c, laws, r, x, y) -> (try Some (decide_test c laws r x y) with Not_evaluable -> None)
        | None -> None in
  match decided with
  | Some th -> Some th
  | None ->
      let evaluated =
        if not closed then None
        else match carrier_of st (type_of t) with
          | Some c ->
              (match display c (eval c t) with
               | th -> if alpha_equal (right_side (conclusion th)) t then None else Some th
               | exception Not_evaluable -> None)
          | None when st.data && closed && is_equation t ->
              let l, r = destruct_equation t in
              if predicate (type_of l) || st.env.is_class (type_of l) || Option.is_some (carrier_of st (type_of l)) then None
              else
                let th = data_equation st (value st l) (value st r) in
                if alpha_equal (right_side (conclusion th)) t then None else Some th
          | None when st.data && closed && (match t with Application _ -> true | Variable _ | Constant _ | Abstraction _ -> false) ->
              let th = value st t in
              if alpha_equal (right_side (conclusion th)) t then None else Some th
          | None -> None in
      match evaluated with
      | Some th -> Some th
      | None ->
          match (if closed && type_equal (type_of t) prop_type then unfolded st t else None) with
          | Some th ->
              let rest = right_side (conclusion th) in
              Some (match walk st ~closed:true rest with Some decided -> th >> decided | None -> th)
          | None -> descend st ~closed t

(** [⊢ p = q] for a closed proposition [p] that is a call, [q] the right
    side of the first of its head's equations that fits, as a [let] at the
    head of a goal is unfolded by [let_in a f = f a] once that law is
    registered, or [q] the reduct where its head is an abstraction.  [None]
    where none fits or the head has no equations. *)
and unfolded st p =
  match strip_applications p with
  | Abstraction _, _ :: _ -> Some (list_beta_conversion p)
  | Constant ({ name; _ }, _), (_ :: _ as args) when equations st name <> [] ->
      (match call st prop_type p name args with
       | rebuilt, Some th -> Some (rebuilt >> th)
       | _, None -> None
       | exception Not_evaluable -> None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(** {1 Values of data}

    A closed term of a type that is no carrier, such as a float, which is a
    structure over a word, or the result of a rounding, a datatype of a
    float and flags, is evaluated by the equations of the constants it
    calls, as a call at a carrier is ({!call}): its inspected arguments are
    evaluated first, the first equation that fits is applied, and its right
    side is evaluated in turn.  A case analysis, a selector of a structure
    and a conditional are calls of their eliminators, whose equations
    inspect the subject.  A call of a constant with no equations, such as a
    constructor, is a value once its arguments are, so that the projection
    of a computed constructor, as [case round x of Quantised f o u i ⇒ f]
    takes it, reads a value; the arguments of a call whose equations do not
    fit are left as they are.  A term at a carrier is evaluated there, and
    a comparison or a test is decided. *)

(** Whether a type is that of functions, whose values evaluation of data
    leaves as they are: a function is applied where it is called. *)
and is_function_type ty =
  match as_function_type ty with
  | Some _ -> true
  | None -> false

(** Whether values of a type are propositions or predicates, which evaluation
    of data leaves to the logical structure. *)
and predicate ty =
  type_equal ty prop_type
  || match as_function_type ty with
     | Some (_, range) -> predicate range
     | None -> false

(** [⊢ t = v] for a closed term [t] and its value [v] as far as evaluation
    takes it, [v] being [t] itself where nothing evaluates.  Each term is
    evaluated once for each evaluation; a term met again while its own
    value is sought, as a cycle of equations meets it, is left as it is. *)
and value st t =
  let table = if st.simplify_atoms then st.folded_values else st.values in
  seek table t ~cycle:(fun () -> reflexive t) (fun () -> value_of st t)

and value_of st t =
  Search_control.step st.env.control;
  let ty = type_of t in
  if predicate ty || st.env.is_class ty || is_function_type ty then reflexive t
  else
    (* A test of values that its laws do not decide is left as it is, not
       computed by its instance's function, which may recur along the
       values. *)
    let decided = match test st t with
      | Some (c, laws, r, x, y) -> Some (try decide_test c laws r x y with Not_evaluable -> reflexive t)
      | None -> None in
    match decided, carrier_of st ty with
    | Some th, _ -> th
    | None, Some c -> (try display c (eval_law c t) with Not_evaluable -> reflexive t)
    | None, None ->
        match strip_applications t with
        | Abstraction _, _ :: _ ->
            let th = list_beta_conversion t in
            th >> value st (right_side (conclusion th))
        | (Constant ({ name; _ }, _) as head), (_ :: _ as args) ->
            settled st t (match call st ty t name args with
             | rebuilt, Some th -> rebuilt >> th >> value st (right_side (conclusion th))
             | rebuilt, None -> rebuilt
             | exception Not_evaluable -> constructed st head args)
        | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> reflexive t

(** Whether a term is a constructor applied to arguments, a value of data
    however far its arguments are evaluated. *)
and is_constructed st v =
  match strip_applications v with
  | Constant ({ name; _ }, _), _ -> st.env.is_constructor name
  | (Variable _ | Application _ | Abstraction _), _ -> false

(** [⊢ t = v] from the evaluation [⊢ t = u] of a call [t] by its
    equations.  Where [u] is no constructor, as a test the equations of a
    definition leave undecided is not, and closed atoms are simplified
    ({!field-simplify_atoms}), as for the right side of a library law, the
    theory's simplifier is asked about [t], as it is about a natural that
    evaluation does not know ({!simplified}): [v] is the value of what it
    rewrites [t] to, where that is a constructor.  Otherwise [v] is [u]. *)
and settled st t th =
  if not st.simplify_atoms || is_constructed st (right_side (conclusion th)) || free_variables t <> [] then th
  else match Simp.simp_conversion st.atoms t with
    | rewritten when not (alpha_equal (right_side (conclusion rewritten)) t) ->
        let other = rewritten >> value st (right_side (conclusion rewritten)) in
        if is_constructed st (right_side (conclusion other)) then other else th
    | _ | exception Refusal.Refused _ -> th

(** [⊢ (l = r) = d] from the values [⊢ l = vl] and [⊢ r = vr] of data,
    where [d] is [⊤] for the same value and otherwise what the constructors
    say: [⊥] for two different constructors, and for one constructor the
    equations of the arguments, as its injectivity gives them, decided in
    turn.  The constructors' laws are read by the theory's simplifier at
    variables standing for the arguments, so that it never rewrites the
    arguments themselves, such as a long numeral.  Where that does not
    decide it, the result is the equation of the two values. *)
and data_equation st el er =
  let vl = right_side (conclusion el) and vr = right_side (conclusion er) in
  let values = cong2 (operator (operator (make_equation (vl, vr)))) el er in
  if alpha_equal vl vr then values >> to_equals_truth (reflexive vl)
  else
    (* A constructor applied to its arguments, each but a dictionary
       replaced by a variable named after the side and the position. *)
    let abstracted side v = match strip_applications v with
      | (Constant ({ name; _ }, _) as head), args when st.env.is_constructor name ->
          let bound = List.mapi (fun i a ->
              if st.env.is_class (type_of a) then (a, None)
              else
                let x = make_variable (Printf.sprintf "evaluate_%s_%d" side i, type_of a) in
                (x, Some (a, to_variable x))) args in
          Some (make_applications (head, List.map fst bound), List.filter_map snd bound)
      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
    let decided th = let d = right_side (conclusion th) in alpha_equal d truth_term || alpha_equal d falsity_term in
    match abstracted "left" vl, abstracted "right" vr with
    | Some (pl, bl), Some (pr, br) ->
        (match Simp.simp_conversion st.atoms (make_equation (pl, pr)) with
         | laws ->
             let by_laws = instantiate_theorem (bl @ br) laws in
             let parts = right_side (conclusion by_laws) in
             let parts_decided = match walk st ~closed:true parts with
               | Some th -> th
               | None -> reflexive parts in
             let tidy = Simp.simp_conversion (Simp.with_control Simp.basic_ss st.env.control) (right_side (conclusion parts_decided)) in
             let verdict = by_laws >> parts_decided >> tidy in
             if decided verdict then values >> verdict else values
         | exception Refusal.Refused _ -> values)
    | _ -> values

(** [⊢ c a = c v] for a call of a constant [c] with no equations, such as a
    constructor, [v] the values of its arguments but the dictionaries. *)
and constructed st head args =
  List.fold_left (fun th a ->
      application_congruence th (if st.env.is_class (type_of a) then reflexive a else value st a))
    (reflexive head) args

and descend st ~closed t =
  match t with
  | Application (f, x, _) ->
      (match walk st ~closed f, walk st ~closed x with
       | None, None -> None
       | a, b ->
           let default th u = match th with Some th -> th | None -> reflexive u in
           Some (application_congruence (default a f) (default b x)))
  | Abstraction _ ->
      let changed = ref false in
      let th = abstraction_conversion (fun body -> match walk st ~closed:false body with
          | Some th -> changed := true; th
          | None -> reflexive body) t in
      if !changed then Some th else None
  | Variable _ | Constant _ -> None

let state ?(atoms : Simp.simpset option) (env : environment) (goal : Tactics.goal) =
  let signature = env.signature in
  let constant name =
    if constant_exists signature name then make_constant signature (name, [])
    else fail "the binary numerals of the prelude are not available here" in
  let num_eqs = Hashtbl.create 16 in
  let first_matching name pattern =
    List.concat_map conjuncts (env.facts name)
    |> List.map Logic.specialise_all
    |> List.find_opt (fun th -> pattern (left_side (conclusion th))) in
  let st = {
    env; goal;
    scope = Tactics.goal_scope goal;
    simp = Simp.with_control env.simplifier env.control;
    atoms = Simp.with_control (Option.value ~default:env.simplifier atoms) env.control;
    digits = { one = constant "Prelude.Num.One"; bit0 = constant "Prelude.Num.Bit0"; bit1 = constant "Prelude.Num.Bit1" };
    succ_c = constant "Prelude.Num.succ";
    nadd_c = constant "Prelude.Num.sum";
    nmul_c = constant "Prelude.Num.mul";
    num_eqs;
    blocks = Hashtbl.create 64;
    carriers = [];
    casts = Algebra_terms.Terms.create 16;
    cast_heads = Hashtbl.create 16;
    recursions = Hashtbl.create 8;
    inspected = Hashtbl.create 8;
    instances = Hashtbl.create 8; instance_equations = Hashtbl.create 8;
    simplify_atoms = false;
    digitwise = false;
    evaluated = Memo.create ();
    folded = Memo.create ();
    natural_views = Memo.Recent.create latest_count;
    tests = Hashtbl.create 8; verdicts = Memo.Recent.create latest_count;
    prepared_tests = Algebra_terms.Terms.create 8;
    reflections = Shared_lazy.make (fun () -> reflections_of env.simplifier);
    values = Memo.create (); folded_values = Memo.create (); data = false } in
  let first_arg l = match strip_applications l with _, a :: _ -> Some a | _ -> None in
  let head_is c l = match first_arg l with
    | Some (Application (f, _, _)) -> alpha_equal f c
    | Some ((Variable _ | Constant _ | Abstraction _) as a) -> alpha_equal a c && c == st.digits.one
    | None -> false in
  (* The variables of a digit equation's left side, argument by argument. *)
  let variables th =
    let _, args = strip_applications (left_side (conclusion th)) in
    List.filter_map (fun a -> match a with
        | Variable _ -> Some a
        | Application (_, (Variable _ as x), _) -> Some x
        | Constant _ | Application _ | Abstraction _ -> None) args in
  let register key name pattern =
    match first_matching name pattern with
    | Some th -> Hashtbl.replace num_eqs key (variables th, th)
    | None -> () in
  register "succ_one" "Prelude.Num.succ.simps" (head_is st.digits.one);
  register "succ_bit0" "Prelude.Num.succ.simps" (head_is st.digits.bit0);
  register "succ_bit1" "Prelude.Num.succ.simps" (head_is st.digits.bit1);
  register "sum_one" "Prelude.Num.sum.simps" (head_is st.digits.one);
  register "mul_one" "Prelude.Num.mul.simps" (head_is st.digits.one);
  register "mul_bit0" "Prelude.Num.mul.simps" (head_is st.digits.bit0);
  register "mul_bit1" "Prelude.Num.mul.simps" (head_is st.digits.bit1);
  (* Addition matches both digits in its source equations. Select their
     checked computation laws by constructor shape, as for successor and
     multiplication, without maintaining a parallel family of named laws. *)
  let digit_head c = function
    | Application (f, _, _) -> alpha_equal f c
    | (Variable _ | Constant _ | Abstraction _) as t -> alpha_equal t c in
  let sum_digits a b l = match strip_applications l with
    | _, [x; y] -> digit_head a x && digit_head b y
    | _ -> false in
  List.iter (fun (key, a, b) ->
      register key "Prelude.Num.sum.simps" (sum_digits a b))
    [ "sum_bit0_one", st.digits.bit0, st.digits.one;
      "sum_bit0_bit0", st.digits.bit0, st.digits.bit0;
      "sum_bit0_bit1", st.digits.bit0, st.digits.bit1;
      "sum_bit1_one", st.digits.bit1, st.digits.one;
      "sum_bit1_bit0", st.digits.bit1, st.digits.bit0;
      "sum_bit1_bit1", st.digits.bit1, st.digits.bit1 ];
  st

let decided st t =
  let env = st.env in
  st.data <- true;
  let canonical = Dictionary_matching.canonical_dictionaries_conversion env.dictionaries t in
  match walk st ~closed:false (right_side (conclusion canonical)) with
  | None -> None
  | Some th ->
      let th = canonical >> th in
      let tidy = Simp.simp_conversion (Simp.with_control Simp.basic_ss env.control) (right_side (conclusion th)) in
      Some (th >> tidy)

let decide_conversion (env : environment) goal t =
  Mechanism_usage.(note_engine Numeral_evaluation);
  match decided (state env goal) t with
  | None -> fail "nothing here evaluates"
  | Some th -> th

(* Closed arithmetic over literals by its shape, before a carrier is sought
   at its type: [0], [1], a numeral of digits, [Zero], and the sum,
   product, difference, power, quotient, remainder, negation or successor
   of such terms, as rewriting leaves a numeral it has unfolded.  The
   procedures are tried on every term, so this is read off the head
   constants alone. *)
let arithmetic_operations =
  List.map (fun name -> operations ^ name) [ "add"; "multiply"; "subtract"; "pow"; "quotient"; "remainder" ]

let arithmetic st t =
  (* A subterm shared within the term is read once, each node read
     charging a step, so that a sum [x + x] nested many times costs the
     size of its graph. *)
  let read = Term_nodes.create 8 in
  let rec arithmetic t =
    match Term_nodes.find_opt read t with
    | Some known -> known
    | None ->
        Work_budget.step ();
        let known = shape t in
        Term_nodes.add read t known;
        known
  and shape t =
    alpha_equal t zero_term
    || (is_suc t && arithmetic (operand t))
    || match strip_applications t with
       | Constant ({ name; _ }, _), (_ :: _ as args) ->
           (match List.rev args with
            | last :: rest ->
                name = operations ^ "zero_value" || name = operations ^ "one_value"
                || (name = operations ^ "numeral" && Option.is_some (Numeral.bits st.digits last))
                || (name = operations ^ "negate" && arithmetic last)
                || (List.mem name arithmetic_operations
                    && (match rest with first :: _ -> arithmetic first && arithmetic last | [] -> false))
            | [] -> false)
       | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false in
  arithmetic t

(* An operation of closed arithmetic, rather than a literal: what there is
   to evaluate. *)
let operation_of st t =
  arithmetic st t
  && (is_suc t || match strip_applications t with
      | Constant ({ name; _ }, _), _ -> name = operations ^ "negate" || List.mem name arithmetic_operations
      | (Variable _ | Application _ | Abstraction _), _ -> false)

(* The state the simplification procedures share across their calls, made
   when one is first tried, for no goal's variables. Like the evaluation
   methods, they certify literals by the laws of the ancestry, which
   belong to the numerals: a power at ℕ is evaluated where no import makes
   the monoid laws visible, rather than left to the numeral equations to
   unfold into successors. The simpset stays the theory's own, for it says
   which heads are tests and casts and by which laws: a rule of the
   ancestry that no import makes visible, such as [[m ..< m] = []], would
   make the interval a test, decided to [Nil] where the visible rules
   would have rewritten the term around it first. A state that a budget or
   a cancellation stopped while it was being made is made again when next
   wanted ({!Shared_lazy}): the procedures outlive one search, as a nested
   search that runs out of its own allowance is refused and its caller goes
   on. *)
let literal_state env =
  let goal = { Tactics.ctx = []; asl = []; ambient = []; w = truth_term; bound = World.intuitionistic } in
  Shared_lazy.make (fun () ->
      try Some (state { (Algebra_laws.with_ancestry env) with simplifier = env.simplifier } goal) with Refusal.Refused _ -> None)

let literal_comparison_name = "literal_comparison"

let literal_comparison (env : environment) =
  let st = literal_state env in
  fun _ t ->
    match t, Shared_lazy.force st with
    | Application (Application (_, x, _), y, _), Some st when arithmetic st x && arithmetic st y ->
        Mechanism_usage.(note_engine Numeral_evaluation);
        (try
           match comparison st t with
           | Some (c, rel, r, x, y) -> decide c rel r x y
           | None ->
               match test st t with
               | Some (c, laws, r, x, y) -> decide_test c laws r x y
               | None -> raise Simp.Not_applicable
         with Refusal.Refused _ | Not_evaluable -> raise Simp.Not_applicable)
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> raise Simp.Not_applicable

(* Whether a rule of the simpset rewrites a term or any part of it: a value
   the procedure would give that the rules then unfold, as the numeral
   equations unfold a numeral into sums, which the procedure would fold
   again. The part may lie inside the value, as the [2] of [-2] does, for
   the simplifier descends into the value it is given: folding [-(1 + 1)]
   to [-2] only to see the [2] unfolded would never end. *)
let rewritable ss t =
  let left c =
    let body = snd (strip_forall c) in
    left_side (if is_implication body then snd (destruct_implication body) else body) in
  let rewritten t =
    match strip_applications t with
    | Constant ({ name; _ }, _), _ ->
        List.exists (fun rule ->
            match Rewrite.part_match left rule t with
            | _ -> true
            | exception Refusal.Refused _ -> false) (Simp.rules_for ss name)
    | (Variable _ | Application _ | Abstraction _), _ -> false in
  let rec within t =
    rewritten t
    || match t with
       | Application (f, x, _) -> within_arguments f || within x
       | Variable _ | Constant _ | Abstraction _ -> false
  (* The arguments of an application, not the partial applications of its
     head, each of which would be offered to the head's rules again. *)
  and within_arguments = function
    | Application (f, x, _) -> within_arguments f || within x
    | Variable _ | Constant _ | Abstraction _ -> false in
  within t

let literal_arithmetic_name = "literal_arithmetic"

let literal_arithmetic (env : environment) =
  let st = literal_state env in
  fun ss t ->
    match Shared_lazy.force st with
    | Some st when operation_of st t ->
        Mechanism_usage.(note_engine Numeral_evaluation);
        (try
           match carrier_of st (type_of t) with
           | Some c ->
               let th = display c (eval c t) in
               let value = right_side (conclusion th) in
               (* No rule writes a quotient or a remainder, so evaluating
                  one never undoes a rewrite. *)
               let division = match strip_applications t with
                 | Constant ({ name; _ }, _), _ -> name = operations ^ "quotient" || name = operations ^ "remainder"
                 | (Variable _ | Application _ | Abstraction _), _ -> false in
               if alpha_equal value t || (not division && rewritable ss value) then raise Simp.Not_applicable;
               th
           | None -> raise Simp.Not_applicable
         with Refusal.Refused _ | Not_evaluable -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable

(** {1 Numerals for other evaluators}

    A computation over data meets arithmetic on numerals at its leaves.  It
    evaluates the operands itself, since they may be calls of its own
    functions, and asks here for the operation on their values. *)

type numerals = state

let numerals ?atoms env goal =
  try Some (state ?atoms env goal)
  with Refusal.Refused _ | Not_evaluable -> None

let numeral_heads =
  List.map (fun name -> operations ^ name)
    [ "add"; "multiply"; "subtract"; "pow"; "quotient"; "remainder"; "negate"; "invert"; "fraction"; "scale";
      "bitwise_and"; "bitwise_or"; "bitwise_xor"; "bitwise_not"; "shift_left"; "shift_right" ]

let literal_heads = List.map (fun name -> operations ^ name) [ "numeral"; "zero_value"; "one_value" ]

let numeral_literal st t =
  match strip_applications t with
  | Constant ({ name; _ }, _), (_ :: _ as arguments) when name = operations ^ "numeral" ->
      (match List.rev arguments with last :: _ -> Option.is_some (Numeral.bits st.digits last) | [] -> false)
  | Constant ({ name; _ }, _), [ _ ] when name = operations ^ "zero_value" -> true
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> false

let numeral_operation st t =
  let has_carrier ty = Option.is_some (carrier_of st ty) in
  if alpha_equal t zero_term || is_suc t then true
  else match strip_applications t with
    | Constant ({ name; _ }, _), _ :: _ when List.mem name literal_heads || List.mem name numeral_heads ->
        has_carrier (type_of t)
    | Constant _, [ _; _ ] | Constant _, [ _; _; _ ] when (match comparison st t with
        | Some _ -> true
        | None -> Option.is_some (test st t)) -> true
    | (Variable _ | Constant _ | Application _ | Abstraction _), _ ->
        (* A cast between carriers, such as the integer [of_nat n]: once its
           operand is a numeral, its value is the target's numeral by the
           cast's laws, never the representation its definition builds. *)
        match t with
        | Application (f, x, _) ->
            has_carrier (type_of x) && has_carrier (type_of t) && Option.is_some (cast_of st f)
        | Variable _ | Constant _ | Abstraction _ -> false

(* A value of a field as a numeral or the negation of one when its
   denominator is one, as the inverse of a numeral or its negation when its
   numerator is one, and as [p ⋅ d⁻¹] otherwise: every part of such a value
   evaluates to itself, which the working fraction [p ⋅ 1⁻¹] does not, as
   [1⁻¹] is the fraction [1 ⋅ 1⁻¹].  The values of other carriers are
   already numerals or their negations. *)
let value_form c e =
  if c.kind <> Field || is_zero e.v then e.th
  else if Big.is_one e.v.den then e.th >> inst c Frac_one [ fst (fraction c (result e)) ]
  else if Big.is_one e.v.num then display c e
  else e.th

(* A simplification rule can give an operation of a carrier the shape of a
   test, as [n < d ⇒ n div d = 0] does the quotient of the naturals; where
   its laws do not decide the values, as at [n ≥ d], the operation is the
   carrier's, as {!walk} also has it. *)
let numeral_value st t =
  let carried () = match carrier_of st (type_of t) with
    | Some c -> Some (value_form c (eval c t))
    | None -> None in
  try
    match comparison st t with
    | Some (c, rel, r, x, y) -> Some (decide c rel r x y)
    | None ->
        match test st t with
        | Some (c, laws, r, x, y) -> (try Some (decide_test c laws r x y) with Not_evaluable -> carried ())
        | None -> carried ()
  with Not_evaluable | Refusal.Refused _ -> None

let numeral_one st t =
  try
    match carrier_of st (type_of t) with
    | Some c when alpha_equal t (numeral c st.digits.one) -> Some (inst c Num_one [])
    | Some _ | None -> None
  with Not_evaluable | Refusal.Refused _ -> None

let natural_view_uncached st t =
  try
    let nat = natural_carrier st in
    if alpha_equal t nat.zero then Some (converse nat Zero_nat [])
    else
      match app1 nat.numeral_f t with
      | None -> None
      | Some k ->
          Some (successor_view nat t (Big.of_bits (num_bits st k)))
  with Not_evaluable | Refusal.Refused _ -> None

let natural_view st t =
  (* Repeated list/array indexing revisits the same binary predecessors.
     Charge and poll even a cache hit; only successful kernel proofs from
     this fixed numeral environment are retained, never ordinary refusals. *)
  Work_budget.step ();
  Search_control.step st.env.control;
  match Memo.Recent.find_opt st.natural_views t with
  | Some _ as cached -> cached
  | None ->
      match natural_view_uncached st t with
      | None -> None
      | Some proof as view -> Memo.Recent.replace st.natural_views t proof; view

let numeral_successor_name = "numeral_successor"

(* [⊢ t = t'] with [t'] the natural argument [t] written as far as the
   pattern asks: where the pattern is [Zero] or [Suc p] and [t] a literal,
   [t] is read by its {!natural_view}, and below a constructor that both
   share, each argument in turn. [None] where nothing is read. *)
let rec shaped st pattern t =
  if is_variable pattern || alpha_equal pattern t then None
  else
    let wanted = (is_suc pattern && not (is_suc t)) || (alpha_equal pattern zero_term && not (alpha_equal t zero_term)) in
    let view = if wanted && type_equal (type_of t) nat_type && numeral_literal st t then natural_view st t else None in
    let viewed = match view with Some th -> right_side (conclusion th) | None -> t in
    (* Below any other pair of heads nothing is read. *)
    let inner = match[@warning "-4"] strip_applications pattern, strip_applications viewed with
      | (Constant (p, _), (_ :: _ as patterns)), ((Constant (q, _) as head), arguments)
        when symbol_equal p q && List.compare_lengths patterns arguments = 0 ->
          let parts = List.map2 (shaped st) patterns arguments in
          if List.for_all Option.is_none parts then None
          else Some (List.fold_left2 (fun th part a -> application_congruence th (Option.value part ~default:(reflexive a)))
                       (reflexive head) parts arguments)
      | _ -> None in
    match view, inner with
    | None, None -> None
    | (Some _ as only), None | None, (Some _ as only) -> only
    | Some view, Some inner -> Some (view >> inner)

let numeral_successor (env : environment) =
  let st = literal_state env in
  (* A constant's own unconditional equations, each with the rules the
     simplifier makes of it, read once for each constant. *)
  let own = Hashtbl.create 16 in
  let own_equations st name =
    match Hashtbl.find_opt own name with
    | Some equations -> equations
    | None ->
        let theorems = if Option.is_some (Ident.of_string_opt (name ^ ".simps")) then st.env.facts (name ^ ".simps") else [] in
        let equations = List.filter_map (fun th ->
            if is_equation (snd (strip_forall (conclusion th))) then Some (th, Simp.made_rules th) else None)
            (List.concat_map conjuncts theorems) in
        Hashtbl.add own name equations;
        equations in
  fun ss t ->
    (* Only a constant's call can meet its own equations. *)
    match[@warning "-4"] Shared_lazy.force st, strip_applications t with
    | Some st, ((Constant ({ name; _ }, _) as head), (_ :: _ as arguments))
      when List.exists (fun a -> type_equal (type_of a) nat_type && numeral_literal st a) arguments ->
        Mechanism_usage.(note_engine Numeral_evaluation);
        let held = List.map conclusion (Simp.rules_for ss name) in
        let attempt (equation, rules) =
          if not (List.exists (fun rule -> List.exists (alpha_equal rule) held) rules) then None
          else
            let _, patterns = strip_applications (left_side (snd (strip_forall (conclusion equation)))) in
            if List.compare_lengths patterns arguments <> 0 then None
            else
              let parts = List.map2 (shaped st) patterns arguments in
              if List.for_all Option.is_none parts then None
              else
                let bridge = List.fold_left2 (fun th part a -> application_congruence th (Option.value part ~default:(reflexive a)))
                    (reflexive head) parts arguments in
                Option.map (fun step -> bridge >> step) (Rewrite.top_rewrite equation (right_side (conclusion bridge))) in
        (match List.find_map attempt (own_equations st name) with
         | Some th -> th
         | None -> raise Simp.Not_applicable
         | exception (Refusal.Refused _ | Not_evaluable) -> raise Simp.Not_applicable)
    | _ -> raise Simp.Not_applicable

let natural_machine_value st t =
  if not (type_equal (type_of t) nat_type) then None else
  try
    let nat = natural_carrier st in
    if alpha_equal t zero_term || alpha_equal t nat.zero then Some 0
    else if alpha_equal t nat.one then Some 1
    else Option.bind (app1 nat.numeral_f t) (Numeral.machine_value ~control:st.env.control st.digits)
  with Not_evaluable | Refusal.Refused _ -> None

let natural_machine_term_opt st value =
  if value < 0 then invalid_arg "Evaluation.natural_machine_term: negative value";
  try
    let nat = natural_carrier st in
    Some (if value = 0 then nat.zero else numeral nat (num_term st (Big.of_int value)))
  with Not_evaluable -> None

let natural_machine_term st value =
  match natural_machine_term_opt st value with
  | Some term -> term
  | None -> fail "natural numeral construction laws are unavailable"

(* A decimal: digits, after a minus sign when negative, then a slash and the
   digits of a positive denominator for a fraction, reduced here. *)
let decimal_value text =
  let negative = String.length text > 1 && text.[0] = '-' in
  let body = if negative then String.sub text 1 (String.length text - 1) else text in
  let digits part = part <> "" && String.for_all (function '0' .. '9' -> true | _ -> false) part in
  let numerator, denominator = match String.index_opt body '/' with
    | None -> body, "1"
    | Some slash -> String.sub body 0 slash, String.sub body (slash + 1) (String.length body - slash - 1) in
  if not (digits numerator && digits denominator) then None
  else
    let num = Big.of_string numerator and den = Big.of_string denominator in
    if Big.is_zero den then None
    else if Big.is_zero num then Some v_zero
    else
      let common = Big.gcd num den in
      Some { negative; num = fst (Big.divmod num common); den = fst (Big.divmod den common) }

let numeral_term st ty text =
  try
    match carrier_of st ty, decimal_value text with
    | Some c, Some v when (Big.is_one v.den || c.kind = Field) && (not v.negative || Option.is_some c.neg_f) ->
        let positive n = numeral c (num_term st n) in
        let integer v = if is_zero v then c.zero else if v.negative then neg c (positive v.num) else positive v.num in
        if Big.is_one v.den then Some (integer v)
        else
          let reciprocal = inv c (numeral c (num_term st v.den)) in
          if not (Big.is_one v.num) then Some (mul c (integer { v with den = Big.one }) reciprocal)
          else if v.negative then Some (neg c reciprocal)
          else Some reciprocal
    | _ -> None
  with Not_evaluable -> None

let numeral_decimal st t =
  try
    match carrier_of st (type_of t) with
    | None -> None
    | Some c ->
        let positive t =
          if alpha_equal t c.one then Some Big.one
          else Option.bind (app1 c.numeral_f t) (fun k -> Option.map Big.of_bits (Numeral.bits st.digits k)) in
        let applied f t = match f, t with
          | Some f, Application (g, x, _) when alpha_equal f g -> Some x
          | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> None in
        let negated t = Option.bind (applied c.neg_f t) positive in
        let integer t =
          if alpha_equal t c.zero || (c.kind = Natural && alpha_equal t zero_term) then Some v_zero
          else match positive t with
            | Some num -> Some (integer false num)
            | None -> Option.map (integer true) (negated t) in
        let reciprocal t = Option.bind (applied c.inv_f t) positive in
        let value = match integer t with
          | Some v -> Some v
          | None ->
              match reciprocal t, Option.bind (applied c.neg_f t) reciprocal with
              | Some den, _ -> Some { negative = false; num = Big.one; den }
              | None, Some den -> Some { negative = true; num = Big.one; den }
              | None, None ->
                  match t with
                  | Application (Application (f, p, _), d, _) when alpha_equal f c.mul_f ->
                      (match integer p, reciprocal d with
                       | Some v, Some den when not (is_zero v) -> Some { v with den }
                       | _ -> None)
                  | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
        Option.map (fun v -> (if v.negative then "-" else "") ^ Big.to_string v.num ^
                             (if Big.is_one v.den then "" else "/" ^ Big.to_string v.den)) value
  with Not_evaluable | Refusal.Refused _ -> None

let fold_conversion env goal =
  let st = Shared_lazy.make (fun () -> let st = state env goal in st.simplify_atoms <- true; st) in
  fun t ->
    Mechanism_usage.(note_engine Numeral_evaluation);
    match walk (Shared_lazy.force st) ~closed:false t with
    | None -> fail "nothing here evaluates"
    | Some th -> th

(* The definitions applied in a term that evaluation leaves opaque: the
   constants with a [def]'s equation and no equation that evaluation
   computes them by, neither a [fun]'s nor a registered law. They are
   sought through the right sides of the equations of the registered
   definitions among them, so that one stuck on a definition that is not
   registered is named for the one that blocks it. A dictionary, such as the [one_nat]
   and [plus_nat] that a numeral at ℕ takes, is an instance's evidence,
   which evaluation reads through the class's laws, so none of its
   constants is named. *)
let opaque_definitions st t =
  (* A symbol such as [=] names no fact, and is not asked about: the
     callback's refusal of a name that is none would not stop here. *)
  let defined name =
    Option.is_some (Ident.of_string_opt (name ^ ".def")) && st.env.facts (name ^ ".def") <> [] in
  let seen = Hashtbl.create 16 in
  let rec visit found t =
    if st.env.is_class (type_of t) then found
    else match t with
      | Application (f, x, _) -> visit (visit found f) x
      | Abstraction (_, body, _) -> visit found body
      | Constant ({ name; _ }, _) ->
          if Hashtbl.mem seen name then found
          else begin
            Hashtbl.add seen name ();
            if not (defined name) then found
            else match equations st name with
            | [] -> name :: found
            | laws ->
                List.fold_left (fun found law ->
                    match as_equation (snd (strip_implications (snd (strip_forall (conclusion law))))) with
                    | Some (_, right) -> visit found right
                    | None -> found) found laws
          end
      | Variable _ -> found in
  List.rev_map Ident.short_spelling (visit [] t)

let evaluate_conversion (env : environment) goal t =
  Mechanism_usage.(note_engine Numeral_evaluation);
  let st = state ~atoms:env.simplifier (Algebra_laws.with_ancestry env) goal in
  let th = match decided st t with
    | Some th -> th
    | None ->
        match opaque_definitions st t with
        | [] -> fail "nothing here evaluates"
        | [name] ->
            fail "nothing here evaluates; %s is a definition, which evaluation leaves opaque unless its equation is registered as an algebra law, as `declare %s.def [algebra]` registers it"
              name name
        | first :: _ as names ->
            fail "nothing here evaluates; %s are definitions, which evaluation leaves opaque unless their equations are registered as algebra laws, as `declare %s.def [algebra]` registers the first"
              (String.concat ", " names) first in
  if alpha_equal (right_side (conclusion th)) falsity_term then fail "the goal evaluates to false";
  th

(* The goal's own refusals, of a grade above its bound or of hypotheses it
   does not make, are the method's.  A kernel refusal here is a defect of the
   evaluator, not an answer about the goal, and says so under the method's
   name. *)
let evaluate_tactic env goal =
  Proof_trace.span Proof_trace.Engine "evaluate" ~detail:(fun () -> Trace_printing.summary goal.Tactics.w) @@ fun () ->
  try Tactics.conv_as "evaluate" (evaluate_conversion env goal) goal with
  | Refusal.Refused {origin = Kernel_condition; reason} ->
      Refusal.refuse_as Fault ("evaluate: internal inference failed: " ^ reason)
