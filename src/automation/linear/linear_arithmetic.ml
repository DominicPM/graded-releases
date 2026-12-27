[@@@warning "+4"]

(** Linear arithmetic by elimination and simplex certificates.  See the
    interface for what is decided; the comments here say how each step is
    justified. *)

open Kernel
open Syntax
open Conversion
open Logic

module Z = Big_integer

type environment = Algebra_laws.environment

let fail fmt = Printf.ksprintf (fun message -> Refusal.refuse ("arith: " ^ message)) fmt

(** A rejection of the procedure's own certificate or replay, which no other
    method stands in for ({!Replay_fault}). It is refused under [arith]'s name
    where an entry point is left. *)
let internal fmt = Replay_fault.fault ~source:"arith" ("internal: " ^^ fmt)

(** {1 Carriers and their laws} *)

type rel = Le | Lt

type law =
  | Cancel | Cancel_strict | Split | Discrete
  | Zero_le | Sub_le | Sub_add | Le_witness | Zero_le_one | Zero_less_one
  | Le_refl | Le_trans | Le_less_trans | Less_le_trans | Less_trans | Less_le | Antisym
  | Less_irrefl | Less_not_le | Le_not_less | Less_ne | Less_def | Le_not_less_iff | Order_less_def
  | Div_mod | Mod_less | Mod_nonneg | Mod_less_negative | Mod_nonneg_negative
  | Mul_inverse | Inverse_zero | Fraction_eq | Mul_pos

(** A registered law read as a rule for the atoms of a carrier: a conjunct
    [H ⇒ … ⇒ C] of the law, with its variables free, and a subterm of [C] that
    the rule fires on, an application of a constant that is not one of the
    arithmetic operations: the left side of an equation, or a side of a
    comparison.  How [min], [max], [abs] and casts are read, without any of
    them being named. *)
type rule = { trigger : term; law : thm }

(** A registered law that specifies an operation by the two cases of the
    order, [(a ≤ b ⇒ f x̄ = r) ∧ (b ≤ a ⇒ f x̄ = s)], with its variables free:
    the application [f x̄] it specifies, over distinct variables that are all
    the law's variables but its dictionaries, and the law. Neither [r] nor [s]
    mentions [f], so the cases, which totality covers, give its value. How
    [abs], [max] and [min] are read, without any of them being named. *)
type specification = { applied : term; cases : thm }

(** An ordered carrier: its operations, the [ring] normaliser at it, the
    laws proved so far, and the unknown of each monomial met. *)
type carrier = {
  ty : simple_type;
  n : Ring.normaliser;
  le_f : term;
  less_f : term;
      (** the strict comparison of the facts: the order's [<], or a
          pseudo-order's [≺] where the order is not decided by cases *)
  order_less : term option;
      (** where the facts' strict comparison is a pseudo-order's [≺], the
          order's own [<], read by its definition [x ≤ y ∧ ¬y ≤ x] *)
  add_f : term;
  one : term option;  (** the unit, where the carrier is read as a semiring *)
  sub_f : term option;  (** truncated subtraction, at ℕ *)
  mul_f : term option;
  div_f : term option;
  mod_f : term option;
  inv_f : term option;  (** the inverse [x⁻¹] *)
  fraction_f : term option;  (** division [x / y], as [x ⋅ y⁻¹] *)
  laws : (law, (term list * thm) option) Hashtbl.t;
  registered : (string list * thm) list Lazy.t;
  rules : rule list Lazy.t;
  specifications : specification list Lazy.t;
  unknowns : int Algebra_terms.Monomials.t;
  mutable integer : bool option;
}

(** What refutes the linear facts of a carrier: [Fourier] eliminates the
    variables by real shadows and tightening, and is what [arith] is; [Omega]
    is the omega test, which decides the integers, also reads [div] and
    [mod] by numerals, and reads only discrete carriers. *)
type mode = Fourier | Omega

type proposal = variables:int -> inputs:Linear_form.constraint_ array -> Linear_certificate.cert option

type indexed_literal = {
  positive : bool;
  atom : int;
}

type prepared_atom_entry = {
  index : int;
  atom : term;
  constraint_ : Linear_form.constraint_;
  source : thm;
}

type atom_preparation = {
  environment : environment;
  context : term list;
  bound : World.t;
  entries : prepared_atom_entry list;
  variables : int;
  unknown_terms : (int * term) list;
  discrete : bool;
  complements : bool;
}

(* The generated LRA export owns the simplex search. [Linear_simplex] still
   validates the exact clause and weights against the original constraints
   before the arithmetic kernel replays them. *)
module Simplex = Linear_simplex.Make (Linear_lra_backend)

let simplex_limits = Linear_simplex.default_limits

(* A proposal of the generated backend, untrusted native data: one it gives
   malformed is refused and noted, and the exact elimination decides the
   constraints instead. *)
let refused_proposal control ~engine reason =
  Proof_trace.event Proof_trace.Engine "generated proposal refused" (fun () -> reason);
  if Search_control.has_trace control then
    Search_control.report control ~engine ("the generated proposal is malformed: " ^ reason)

(* A limit of a generated search that the problem reached, which a refusal
   names whether or not the request is traced: the search is skipped, not
   failed, so that no other message says it was not tried. Each is said
   once. *)
type cliffs = string list ref

let reached (cliffs : cliffs) reason =
  if not (List.mem reason !cliffs) then cliffs := !cliffs @ [reason]

(* Generated code is called only where it was generated for the library's
   own equations. A stale build is not a search that failed, for which an
   exact and perhaps far slower one could stand in: it ends the method,
   naming the command that repairs it. *)
let require_current env export =
  Option.iter (Replay_fault.stale ~source:"arith") (Native_providers.stale env ~exports:[export])

let native_fallback ?(engine = "arith") ~cliffs env (variables, inputs) =
  let control = env.Algebra_laws.control in
  let propose () =
    match Linear_simplex.admissible ~control ~limits:simplex_limits ~variables ~inputs with
    | Error reason ->
        reached cliffs ("the generated simplex was not tried: " ^ reason);
        None
    | Ok () ->
        if Search_control.has_trace control then
          Search_control.report control ~engine "trying bounded generated LRA proposal";
        require_current env "lra";
        Simplex.proposal ~control ~limits:simplex_limits ~variables ~inputs in
  match propose () with
  | proposal -> proposal
  | exception Linear_weights.Invalid_certificate reason ->
      refused_proposal control ~engine reason;
      None
  | exception Linear_weights.Beyond_allowance reason ->
      reached cliffs ("the generated simplex proposal is beyond its allowance: " ^ reason);
      if Search_control.has_trace control then
        Search_control.report control ~engine ("the generated LRA proposal is beyond its allowance: " ^ reason);
      None

let prefer_simplex control ~variables constraints =
  let count = Array.length constraints in
  if variables < 3 || variables > simplex_limits.weights.max_variables
     || count < 8 || count > simplex_limits.weights.max_inputs then false
  (* Avoid native setup for small systems or an already false constant. *)
  else if Array.exists (fun constraint_ -> Search_control.step control;
      Linear_form.false_constant constraint_) constraints then false
  else begin
    let lower = Array.make variables 0 and upper = Array.make variables 0
    and terms = ref 0 and full = ref false in
    let rec signs = function
      | [] -> ()
      | (variable, coefficient) :: rest ->
          Search_control.step control;
          if !terms = simplex_limits.weights.max_terms then full := true
          else begin
            incr terms;
            let index = Linear_form.Variable.to_int variable in
            if Z.sign coefficient > 0 then lower.(index) <- lower.(index) + 1
            else upper.(index) <- upper.(index) + 1;
            signs rest
          end in
    Array.iter (fun (constraint_ : Linear_form.constraint_) ->
        if not !full then signs constraint_.form.terms) constraints;
    if !full then false else
    let active = ref 0 and dense = ref true and first = ref max_int in
    for index = 0 to variables - 1 do
      Search_control.step control;
      let lo = lower.(index) and hi = upper.(index) in
      let degree = lo + hi in
      if degree > 0 then begin
        incr active;
        if lo = 0 || hi = 0 || degree < (count + 1) / 2 then dense := false;
        first := min !first (lo * hi + count - degree)
      end
    done;
    if not !dense || !active < 3 then false else
    (* A routing heuristic, not a model or proof: after the actual cheapest
       first projection, estimate balanced dense shadows only up to FM's
       retained cap. Sparse and one-sided systems keep the old cheap path. *)
    let projected = ref !first and remaining = ref (!active - 1) in
    let cap = Fourier_motzkin.default_limit in
    while !projected <= cap && !remaining > 1 do
      Search_control.step control;
      let lo = !projected / 2 and hi = !projected - !projected / 2 in
      projected := if hi <> 0 && lo > cap / hi then cap + 1 else lo * hi;
      decr remaining
    done;
    !projected > cap
  end

(** How the generated simplex joins the search for a rational refutation. *)
type rational_search =
  | Elimination_first
      (** Exact Fourier–Motzkin elimination first; the generated simplex serves
          a system it gives up on or one large enough to prefer it. *)
  | Simplex_first
      (** At a carrier that is not discrete, the generated simplex is tried
          before the exact elimination. *)

(** How the generated integer driver joins the omega test. *)
type integer_search =
  | Exact_only  (** The exact omega test alone. *)
  | Generated_fallback
      (** Where the exact test gives up on a refutation of falsity, the
          generated driver is tried. *)
  | Generated_first
      (** A refutation of falsity tries the generated driver before the exact
          test. *)
  | Generated_decisions
      (** As {!Generated_fallback}, and the generated driver also serves the
          refutation branches of a top-level comparison or equation that the
          proof decides by cases. *)

type policy = {rationals : rational_search; integers : integer_search}

type state = {
  mode : mode;
  policy : policy;
  mutable generated_target_decision : bool;
  mutable generated_refutation_branch : bool;
  proposal : (int * Linear_form.constraint_ array -> Linear_certificate.cert option) option;
  fallback_proposal : (int * Linear_form.constraint_ array -> Linear_certificate.cert option) option;
  mutable native_used : bool;
  cliffs : cliffs;  (** the limits of the generated searches that this problem reached *)
  env : environment;
  goal : Tactics.goal;
  statement : term;
  scope : (string * simple_type) list;
  simp : Simp.simpset;
  mutable carriers : (simple_type * carrier option) list;
  mutable notes : (string * string Lazy.t) list;
      (** Why a carrier or a law is missing, each said once: what is said,
          and the whole note, which may go on to name the theory that has
          what is missing and is made only when a refusal is. *)
  mutable refused : (simple_type * string) list;
      (** The types with comparisons that are not read as linear facts, and
          why: a comparison there is an atom, and a hypothesis that states one
          is dropped from the reading. *)
  mutable sources : int;  (** the hypotheses made pending so far *)
  mutable inverses : (term * thm option) list;
      (** each numeral [d] whose [d ⋅ d⁻¹ = 1] was evaluated, for want of
          the law [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1], with the theorem, or [None] where
          evaluation does not prove it *)
  fold : Conversion.conversion;  (** the closed subterms of a law's instance folded into numerals *)
}

let note_lazily st message whole =
  if not (List.mem_assoc message st.notes) then st.notes <- st.notes @ [ message, whole ]

let note st message = note_lazily st message (Lazy.from_val message)

(* The notes as a refusal says them. *)
let rendered st = List.map (fun (_, whole) -> Lazy.force whole) st.notes

(** The operation [name] at [ty], applied to its first [arity] arguments,
    which are dictionaries, or [None] when one of them does not resolve. *)
let operation st name arity ty =
  Algebra_laws.operation st.env.signature ~resolve:st.env.resolve ~scope:st.scope name arity ty

let operations = Algebra_laws.operations
let order = Algebra_laws.order

let le c a b = make_applications (c.le_f, [ a; b ])
let less c a b = make_applications (c.less_f, [ a; b ])
let plus c a b = make_applications (c.add_f, [ a; b ])

(** How a law is proved: from the named prelude facts and the registered
    laws about its operations, or derived from other laws. *)
type proof = Facts of string list | Derived of (unit -> thm)

let prelude_facts st c name =
  List.filter_map (Algebra_laws.specialise ~resolve:st.env.resolve ~is_class:st.env.is_class
                     ~dictionaries:st.env.dictionaries ~scope:st.scope c.ty) (st.env.facts name)

let establish st c names statement =
  Algebra_laws.establish st.env st.simp ~bound:st.goal.bound (fun () ->
      let fixed = List.concat_map (prelude_facts st c) names in
      fixed, Algebra_laws.relevant (Lazy.force c.registered) (statement :: List.map conclusion fixed)) statement

exception Unavailable

(** The omega test's refusal where it is decisive: the facts have an
    integer solution, so the goal does not follow from them. *)
exception Solvable of string

let neq_sym th =
  let a, b = destruct_equation (destruct_negation (conclusion th)) in
  not_intro (discharge (make_equation (b, a)) (modus_ponens (not_elim th) (sym (assumption (make_equation (b, a))))))

(* The state and carrier that the environment [env] gives, for asking
   whether its laws give one this carrier lacks: the law lookup reads only
   a carrier's operations and registered laws, and recalls nothing found
   with this one. *)
let widened st c env =
  { st with env; notes = [] },
  { c with laws = Hashtbl.create 8;
           registered = lazy (Algebra_laws.registered ~resolve:env.resolve ~is_class:env.is_class
                                ~dictionaries:env.dictionaries ~scope:st.scope c.ty env.laws) }

(* The least graded of the proofs the routes give, tried in turn until one
   is intuitionistic: a library may register a classical form of a law,
   such as a linear order's classical totality, beside an intuitionistic
   route to it, such as a decidable trichotomy, and a classical bound
   admits both. *)
let least_graded_route routes =
  let below th best = World.leq (Tactics.support th) (Tactics.support best)
                      && not (World.leq (Tactics.support best) (Tactics.support th)) in
  List.fold_left (fun best route ->
      match best with
      | Some th when World.equal (Tactics.support th) World.intuitionistic -> best
      | Some _ | None ->
          match route () with
          | Some th when Option.fold ~none:true ~some:(below th) best -> Some th
          | Some _ | None -> best
          | exception (Refusal.Refused _ | Unavailable) -> best) None routes

let rec law st c key =
  match Hashtbl.find_opt c.laws key with
  | Some (Some l) -> l
  | Some None -> raise Unavailable
  | None ->
      let vars, statement, proof = statement st c key in
      let proved = match proof with
        | Facts names -> (try establish st c names statement with Refusal.Refused _ -> None)
        | Derived derive ->
            (* A derived law is proved once in the environment and recalled
               by every later problem, as an established one is. A
               derivation that does not hold within the bound is kept for the
               note below, and not recalled. *)
            let beyond = ref None in
            let derived () = match derive () with
              | th when alpha_equal (conclusion th) statement && World.leq (Tactics.support th) st.goal.bound
                        && Signature.admits st.env.signature th -> Some th
              | th -> beyond := Some th; None
              | exception (Refusal.Refused _ | Unavailable) -> None in
            (match Algebra_laws.recall st.env ~bound:st.goal.bound statement derived with
             | Some _ as recalled -> recalled
             | None -> !beyond) in
      match proved with
      | Some th when alpha_equal (conclusion th) statement && World.leq (grade th) st.goal.bound ->
          Hashtbl.add c.laws key (Some (vars, th)); (vars, th)
      | found ->
          Hashtbl.add c.laws key None;
          (* The law is shown over x, y and z, as the library states it. *)
          let shown = substitute (List.map2 (fun v name -> (make_variable (name, c.ty), to_variable v)) vars
                                (List.filteri (fun i _ -> i < List.length vars) [ "x"; "y"; "z" ])) statement in
          let said why = Printf.sprintf "%s has no law %s %s" (st.env.show_type c.ty) (st.env.show shown) why in
          (match found with
           | Some th when alpha_equal (conclusion th) statement ->
               note st (said ("only above the goal's grade, at " ^ World_name.name (grade th)))
           | _ ->
               (* Which theory has it is sought only when a refusal says so. *)
               let said = said "from the [algebra] laws visible here" in
               note_lazily st said (lazy (
                   let fixed = match proof with
                     | Facts names -> List.concat_map (prelude_facts st c) names
                     | Derived _ -> [] in
                   said ^ Algebra_laws.missing_law st.env ~bound:st.goal.bound
                     ~mentions:(statement :: List.map conclusion fixed) statement
                     ~prove:(fun env -> let st, c = widened st c env in available st c key))));
          raise Unavailable

and inst st c key args =
  let vars, th = law st c key in
  if List.length vars <> List.length args then invalid_arg "arith: a law instantiated at the wrong arity";
  instantiate_theorem (List.combine args (List.map to_variable vars)) th

and available st c key = match law st c key with _ -> true | exception Unavailable -> false

(** A law's variables, its statement with them free, and how it is proved. *)
and statement st c key =
  let v name = make_variable ("arith_" ^ name, c.ty) in
  let x = v "x" and y = v "y" and z = v "z" in
  let by vars statement names = (vars, statement, Facts names) in
  let derived vars statement derive = (vars, statement, Derived derive) in
  (* A law of subtraction is not had where its operation is not visible. *)
  let sub a b = match c.sub_f with
    | Some f -> make_applications (f, [ a; b ])
    | None ->
        let said = st.env.show_type c.ty ^ " has no subtraction among the operations visible here" in
        note_lazily st said (lazy (said ^ Algebra_laws.missing_operation st.env ~scope:st.scope (operations ^ "subtract") 1 c.ty));
        raise Unavailable in
  (* Nor is a law of the unit where the carrier is read without its
     products, whose numerals are atoms. *)
  let unit () = match c.one with Some one -> one | None -> raise Unavailable in
  match key with
  | Cancel -> by [ x; y; z ] (make_iff (le c (plus c z x) (plus c z y), le c x y)) []
  | Cancel_strict when Option.is_some c.order_less ->
      (* A pseudo-order's ≺ is not the order's strict comparison, which is
         how the cancellation is derived below: its own is a law. *)
      by [ x; y; z ] (make_iff (less c (plus c z x) (plus c z y), less c x y)) []
  | Cancel_strict ->
      (* z + x < z + y ⇔ x < y, by unfolding strict comparison into
         comparisons and cancelling in each. *)
      derived [ x; y; z ] (make_iff (less c (plus c z x) (plus c z y), less c x y)) (fun () ->
          let unfold = inst st c Less_def [ plus c z x; plus c z y ] in
          let forwards = inst st c Cancel [ x; y; z ] and backwards = inst st c Cancel [ y; x; z ] in
          let conj_c = operator (operator (make_conjunction (truth_term, truth_term))) and neg_c = operator (make_negation truth_term) in
          let middle = application_congruence (apply_to_term conj_c forwards) (apply_to_term neg_c backwards) in
          transitivity (transitivity unfold middle) (sym (inst st c Less_def [ x; y ])))
  | Split ->
      (* x ≤ y ∨ y < x, as the library states it, from trichotomy, or from
         totality in the form x < y ∨ y ≤ x, whichever the library registers
         at the least grade. *)
      let target = make_disjunction (le c x y, less c y x) in
      let trichotomy = make_disjunction (less c x y, make_disjunction (make_equation (x, y), less c y x)) in
      let total = make_disjunction (less c y x, le c x y) in
      let from_trichotomy th =
        let rest = make_disjunction (make_equation (x, y), less c y x) in
        let smaller = left_disjunction (modus_ponens (inst st c Less_le [ x; y ]) (assumption (less c x y))) (less c y x) in
        let equal = left_disjunction (equality_modus_ponens (apply_to_term (make_application (c.le_f, x)) (assumption (make_equation (x, y))))
                             (inst st c Le_refl [ x ])) (less c y x) in
        let greater = right_disjunction (le c x y) (assumption (less c y x)) in
        disj_cases th smaller (disj_cases (assumption rest) equal greater) in
      let from_total th =
        disj_cases th (right_disjunction (le c x y) (assumption (less c y x)))
          (left_disjunction (assumption (le c x y)) (less c y x)) in
      derived [ x; y ] target (fun () ->
          match least_graded_route
                  [ (fun () -> establish st c [] target);
                    (fun () -> Option.map from_trichotomy (establish st c [] trichotomy));
                    (fun () -> Option.map from_total (establish st c [] total)) ] with
          | Some th -> th
          | None -> raise Unavailable)
  | Discrete ->
      let successor =
        if Ring.additive c.n then raise Unavailable else if Ring.natural c.n then make_successor x else plus c x (unit ()) in
      by [ x; y ] (make_iff (less c x y, le c successor y)) []
  | Zero_le -> by [ x ] (le c zero_term x) []
  | Zero_le_one -> by [] (le c (Ring.render c.n Ring.zero) (unit ())) []
  | Zero_less_one ->
      (* 0 < 1, as the library states it, or where the carrier is discrete
         from 0 + 1 ≤ 1. *)
      let zero = Ring.render c.n Ring.zero and one = unit () in
      let target = less c zero one in
      derived [] target (fun () ->
          match establish st c [] target with
          | Some th -> th
          | None ->
              let successor = if Ring.natural c.n then make_successor zero else plus c zero one in
              let th1, p1 = Ring.normalise c.n one and th2, p2 = Ring.normalise c.n successor in
              if p1 <> p2 then raise Unavailable;
              let step = transitivity th1 (sym th2) in
              let le_one = equality_modus_ponens (application_congruence (apply_to_term c.le_f step) (reflexive one)) (inst st c Le_refl [ one ]) in
              equality_modus_ponens (sym (inst st c Discrete [ zero; one ])) le_one)
  | Sub_le -> by [ x; y ] (make_implication (le c x y, make_equation (sub x y, zero_term))) []
  | Sub_add -> by [ x; y ] (make_implication (le c y x, make_equation (plus c (sub x y) y, x))) []
  | Le_witness ->
      (* y ≤ x ⇒ ∃d. x = y + d: the difference of a comparison, as an order
         defined by addition has it, where no subtraction is visible. *)
      let d = make_variable ("d", c.ty) in
      by [ x; y ] (make_implication (le c y x, make_exists (d, make_equation (x, plus c y d)))) []
  | Le_refl -> by [ x ] (le c x x) [ order ^ "le_refl" ]
  | Le_trans -> by [ x; y; z ] (make_implication (le c x y, make_implication (le c y z, le c x z))) [ order ^ "le_trans" ]
  | Le_less_trans -> by [ x; y; z ] (make_implication (le c x y, make_implication (less c y z, less c x z))) [ order ^ "le_less_trans" ]
  | Less_le_trans -> by [ x; y; z ] (make_implication (less c x y, make_implication (le c y z, less c x z))) [ order ^ "less_le_trans" ]
  | Less_trans -> by [ x; y; z ] (make_implication (less c x y, make_implication (less c y z, less c x z))) [ order ^ "less_trans" ]
  | Less_le -> by [ x; y ] (make_implication (less c x y, le c x y)) [ order ^ "less_le" ]
  | Antisym -> by [ x; y ] (make_implication (le c x y, make_implication (le c y x, make_equation (x, y)))) [ order ^ "le_antisym" ]
  | Less_irrefl -> by [ x ] (make_negation (less c x x)) [ order ^ "less_irrefl" ]
  | Less_not_le -> by [ x; y ] (make_implication (less c y x, make_negation (le c x y))) [ order ^ "less_not_le" ]
  | Le_not_less -> by [ x; y ] (make_implication (le c y x, make_negation (less c x y))) [ order ^ "le_not_less" ]
  | Less_ne -> by [ x; y ] (make_implication (less c x y, make_negation (make_equation (x, y)))) [ order ^ "less_ne" ]
  | Less_def -> by [ x; y ] (make_iff (less c x y, make_conjunction (le c x y, make_negation (le c y x)))) [ order ^ "less.def" ]
  | Le_not_less_iff -> by [ x; y ] (make_iff (le c x y, make_negation (less c y x))) []
  | Order_less_def ->
      let lt = match c.order_less with Some f -> f | None -> raise Unavailable in
      by [ x; y ] (make_iff (make_applications (lt, [ x; y ]), make_conjunction (le c x y, make_negation (le c y x))))
        [ order ^ "less.def" ]
  | Mul_pos ->
      (* Positive factors have a positive product, as the library states it
         for an ordered domain. *)
      let multiply = match c.mul_f with Some f -> f | None -> raise Unavailable in
      let zero = Ring.render c.n Ring.zero in
      by [ x; y ] (make_implication (less c zero x, make_implication (less c zero y,
                                                                    less c zero (make_applications (multiply, [ x; y ]))))) []
  | Mul_inverse | Inverse_zero | Fraction_eq ->
      (* A nonzero element times its inverse is one, zero is its own
         inverse, and division is multiplication by the inverse. *)
      let operation = function Some f -> f | None -> raise Unavailable in
      let mul a b = make_applications (operation c.mul_f, [ a; b ]) in
      let inv a = make_applications (operation c.inv_f, [ a ]) in
      (* The enclosing case admits only these three laws. *)
      (match[@warning "-4"] key with
       | Mul_inverse ->
           by [ x ] (make_implication (make_negation (make_equation (x, Ring.render c.n Ring.zero)), make_equation (mul x (inv x), unit ()))) []
       | Inverse_zero ->
           let zero = Ring.render c.n Ring.zero in
           by [] (make_equation (inv zero, zero)) []
       | _ ->
           by [ x; y ] (make_equation (make_applications (operation c.fraction_f, [ x; y ]), mul x (inv y)))
             [ operations ^ "fraction_eq" ])
  | Div_mod | Mod_less | Mod_nonneg | Mod_less_negative | Mod_nonneg_negative ->
      (* x is the dividend and y the divisor: y ⋅ (x div y) + x mod y = x,
         for a positive divisor 0 ≤ x mod y < y, and for a negative divisor
         0 ≤ x mod y < -y. *)
      let negate = operation st (operations ^ "negate") 1 c.ty in
      let operation = function Some f -> f | None -> raise Unavailable in
      let mul a b = make_applications (operation c.mul_f, [ a; b ]) in
      let quot a b = make_applications (operation c.div_f, [ a; b ]) in
      let rem a b = make_applications (operation c.mod_f, [ a; b ]) in
      let zero = Ring.render c.n Ring.zero in
      (* The enclosing case admits only the laws of division. *)
      (match[@warning "-4"] key with
       | Div_mod -> by [ x; y ] (make_equation (plus c (mul y (quot x y)) (rem x y), x)) []
       | Mod_less_negative | Mod_nonneg_negative ->
           let conclusion =
             if key = Mod_less_negative then less c (rem x y) (make_application (operation negate, y))
             else le c zero (rem x y) in
           by [ x; y ] (make_implication (less c y zero, conclusion)) []
       | _ ->
           let conclusion = if key = Mod_less then less c (rem x y) y else le c zero (rem x y) in
           let target = make_implication (less c zero y, conclusion) in
           (* Also the law stated for a divisor that is not zero: a positive
              divisor is not zero. *)
           derived [ x; y ] target (fun () ->
               match establish st c [] target with
               | Some th -> th
               | None ->
                   let zeros = zero :: (if Ring.natural c.n then [ zero_term ] else []) in
                   let positive = less c zero y in
                   let found = List.find_map (fun z ->
                       Option.map (fun th ->
                           let apart = neq_sym (modus_ponens (inst st c Less_ne [ zero; y ]) (assumption positive)) in
                           let apart =
                             if alpha_equal z zero then apart
                             else
                               let same = fst (Ring.normalise c.n z) in
                               not_intro (discharge (make_equation (y, z))
                                            (modus_ponens (not_elim apart) (transitivity (assumption (make_equation (y, z))) same))) in
                           discharge positive (modus_ponens th apart))
                         (establish st c [] (make_implication (make_negation (make_equation (y, z)), conclusion)))) zeros in
                   match found with Some th -> th | None -> raise Unavailable))

(** The conjuncts of a law, each with the hypotheses of the whole. *)
let rec split_conjuncts th =
  let t = conclusion th in
  if is_conjunction t then split_conjuncts (left_conjunct th) @ split_conjuncts (right_conjunct th)
  else if is_implication t then
    let a, b = destruct_implication t in
    if is_conjunction b then
      let under f = discharge a (f (modus_ponens th (assumption a))) in
      split_conjuncts (under left_conjunct) @ split_conjuncts (under right_conjunct)
    else [ th ]
  else [ th ]

(** Whether a term is an application of a constant that neither the ring
    normaliser nor the comparisons account for. *)
let opaque t =
  match strip_applications t with
  | (Constant _ as f), _ :: _ ->
      let name = fst (destruct_constant f) in
      not (List.mem name (List.map (fun op -> operations ^ op)
                            [ "add"; "multiply"; "subtract"; "negate"; "zero_value"; "one_value"; "pow"; "numeral"; "scale" ])
           || name = order ^ "le" || name = order ^ "less")
  | (Variable _ | Application _ | Abstraction _), _ | Constant _, [] -> false

(** The terms of a law's conclusion it fires on. *)
let triggers t =
  let sides = match as_equation t with
    | Some (l, _) when not (type_equal (type_of l) prop_type) -> [ l ]
    | Some _ -> []
    | None ->
        (match strip_applications t with
         | (Constant _ as f), (_ :: _ :: _ as args) when
             (let name = fst (destruct_constant f) in name = order ^ "le" || name = order ^ "less") ->
             List.filteri (fun i _ -> i >= List.length args - 2) args
         | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> []) in
  List.filter opaque sides

let atom_rules registered =
  List.concat_map (fun (_, th) ->
      match Logic.specialise_all th with
      | th ->
          List.concat_map (fun conjunct ->
              let rec conclusion t = if is_implication t then conclusion (snd (destruct_implication t)) else t in
              List.map (fun trigger -> { trigger; law = conjunct }) (triggers (conclusion (Kernel.conclusion conjunct))))
            (split_conjuncts th)
      | exception Refusal.Refused _ -> []) registered

(** The sides of a non-strict comparison [a ≤ b]. *)
let at_most_sides t =
  match strip_applications t with
  | Constant (symbol, _), (_ :: _ :: _ as arguments) when symbol.name = order ^ "le" ->
      (match List.rev arguments with right :: left :: _ -> Some (left, right) | _ -> None)
  | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None

(** The application [f x̄] that a statement [(a ≤ b ⇒ f x̄ = r) ∧ (b ≤ a ⇒ f
    x̄ = s)] specifies by the cases of the order, where it has that shape:
    [f x̄] is not a proposition, [f] is not an arithmetic operation, and
    neither [r] nor [s] mentions [f]. *)
let specified statement =
  let case t =
    if not (is_implication t) then None
    else
      let premise, equation = destruct_implication t in
      match at_most_sides premise, destruct_equation equation with
      | Some sides, (left, right) -> Some (sides, left, right)
      | None, _ | exception Refusal.Refused _ -> None in
  if not (is_conjunction statement) then None
  else
    let first, second = destruct_conjunction statement in
    match case first, case second with
    | Some ((a, b), applied, r), Some ((b', a'), applied', s)
      when alpha_equal applied applied' && alpha_equal a a' && alpha_equal b b' && opaque applied
           && not (type_equal (type_of applied) prop_type) ->
        let head = fst (strip_applications applied) in
        let rec mentions t =
          alpha_equal t head
          || match t with
          | Application (f, x, _) -> mentions f || mentions x
          | Abstraction (_, body, _) -> mentions body
          | Variable _ | Constant _ -> false in
        if mentions r || mentions s then None else Some applied
    | _ -> None

(** A registered law read as a specification ({!specification}), from its
    statement. *)
let specification is_class law =
  match Logic.specialise_all law with
  | exception Refusal.Refused _ -> None
  | cases ->
      Option.bind (specified (conclusion cases)) (fun applied ->
          let ordinary = List.filter (fun t -> not (is_class (type_of t))) in
          let variables = ordinary (snd (strip_applications applied)) in
          let among v = List.exists (alpha_equal v) variables in
          if List.for_all is_variable variables
             && List.compare_lengths (List.sort_uniq alpha_compare variables) variables = 0
             && List.for_all among (ordinary (free_variables (conclusion cases)))
          then Some { applied; cases }
          else None)

let refuse st ty reason =
  if not (List.exists (fun (t, _) -> type_equal t ty) st.refused) then st.refused <- (ty, reason) :: st.refused

(** The relation [R] of a registered law [x ≤ y ⇔ ¬R y x] at the carrier,
    other than its own [<]: the strict comparison of a pseudo-order, whose
    complement the order is. *)
let complement_relation c =
  let constant_name t = match fst (strip_applications t) with
    | Constant _ as k -> Some (fst (destruct_constant k))
    | Variable _ | Application _ | Abstraction _ -> None in
  let le_name = constant_name c.le_f in
  let complement (_, th) =
    let vars, body = strip_forall (conclusion th) in
    let bound v = is_variable v && List.exists (alpha_equal v) vars in
    match[@warning "-4"] destruct_equation body with
    | exception Refusal.Refused _ -> None
    | Application (Application (le, a, _), b, _), negated
      when Option.is_some le_name && constant_name le = le_name && is_negation negated ->
        (match[@warning "-4"] destruct_negation negated with
         | Application (Application (r, b', _), a', _)
           when bound a && bound b && not (alpha_equal a b) && alpha_equal a a' && alpha_equal b b'
                && not (List.exists (fun v -> is_free_in v r) vars) && not (alpha_equal r c.less_f) -> Some r
         | _ -> None)
    | _ -> None in
  List.find_map complement (Lazy.force c.registered)

(** The carrier read with a pseudo-order's strict comparison [≺] for its
    strict facts, where the order is not decided by cases, as the reals'
    is not intuitionistically, and the laws of [≺] are had: [x ≤ y] is then
    [¬y ≺ x], proved by refuting [y ≺ x], and a contradiction is [0 ≺ 0].
    The carrier as it is otherwise. *)
let strict_reading st c =
  match complement_relation c with
  | None -> c
  | Some below when not (available st c Split) ->
      let read = { c with less_f = below; order_less = Some c.less_f; laws = Hashtbl.create 32; integer = None } in
      if available st read Le_not_less_iff && available st read Less_irrefl && available st read Cancel_strict then read
      else c
  | Some _ -> c

(** The carrier at a type with comparisons and an addition that cancels in
    them; [None] otherwise, and its comparisons are then atoms like any other
    proposition.  The carrier is read as a commutative semiring where it is
    one here, and otherwise as an additive commutative monoid alone, whose
    products, units and numerals are atoms: a linear certificate only adds
    facts and scales them by numbers, which repeated addition does, so a
    goal that multiplies by no more than that needs no multiplication laws.
    Why the carrier is not read as a semiring is noted, for a refusal to say
    what would give the products their meaning. *)
let make_carrier st ty =
  (* A span of its own, so that a profile shows what reading a carrier's
     operations and laws costs each problem that reads it. *)
  Proof_trace.span Proof_trace.Phase "arith carrier" @@ fun () ->
  let op name arity = operation st name arity ty in
  let reading () =
    match Ring.normaliser st.env st.goal ty with
    | n -> Ok n
    | exception Refusal.Refused {reason; _} ->
        let said = Printf.sprintf "%s is read without its products: %s" (st.env.show_type ty) reason in
        match Ring.additive_normaliser st.env st.goal ty with
        | n -> note_lazily st said (lazy (said ^ Ring.lacking st.env st.goal ty)); Ok n
        | exception Refusal.Refused {reason; _} -> Error reason in
  match op (order ^ "le") 1, op (order ^ "less") 1, op (operations ^ "add") 1 with
  | Some le_f, Some less_f, Some add_f ->
      (match reading () with
       | Ok n ->
           let registered = lazy (Algebra_laws.registered ~resolve:st.env.resolve ~is_class:st.env.is_class
                                    ~dictionaries:st.env.dictionaries ~scope:st.scope ty st.env.laws) in
           (* The operations a semiring reading gives meaning to; in the
              additive reading their applications are atoms. *)
           let multiplicative name arity = if Ring.additive n then None else op name arity in
           let c = { ty; n; le_f; less_f; order_less = None; add_f;
                     one = multiplicative (operations ^ "one_value") 1;
                     sub_f = (if Ring.natural n then op (operations ^ "subtract") 1 else None);
                     mul_f = multiplicative (operations ^ "multiply") 1;
                     div_f = multiplicative (operations ^ "quotient") 1;
                     mod_f = multiplicative (operations ^ "remainder") 1;
                     inv_f = multiplicative (operations ^ "invert") 1;
                     fraction_f = multiplicative (operations ^ "fraction") 2;
                     laws = Hashtbl.create 32;
                     registered;
                     rules = lazy (atom_rules (Lazy.force registered));
                     specifications = lazy (List.filter_map (fun (_, law) -> specification st.env.is_class law)
                                              (Lazy.force registered));
                     unknowns = Algebra_terms.Monomials.create 16;
                     integer = None } in
           if available st c Cancel then Some (strict_reading st c)
           else (refuse st ty "its addition does not cancel in comparisons"; None)
       | Error reason ->
           let said = Printf.sprintf "%s is not an ordered ring carrier here: %s" (st.env.show_type ty) reason in
           note_lazily st said (lazy (said ^ Ring.lacking st.env st.goal ty));
           refuse st ty "it is not an ordered ring carrier";
           None)
  | le_f, less_f, add_f ->
      let missing = List.filter_map (fun (found, name) -> if Option.is_none found then Some name else None)
          [ le_f, order ^ "le"; less_f, order ^ "less"; add_f, operations ^ "add" ] in
      (* A type with no comparison is not one arithmetic was asked about. *)
      if Option.is_some le_f || Option.is_some less_f then begin
        let said = Printf.sprintf "%s has no linear arithmetic here: %s %s not resolve at it" (st.env.show_type ty)
            (String.concat ", " missing) (if List.length missing = 1 then "does" else "do") in
        note_lazily st said (lazy (said ^ match missing with
          | name :: _ -> Algebra_laws.missing_operation st.env ~scope:st.scope name 1 ty
          | [] -> ""));
        refuse st ty "it has no linear arithmetic here"
      end;
      None

let integer st c = match c.integer with
  | Some b -> b
  | None -> let b = available st c Discrete in c.integer <- Some b; b

let carrier st ty =
  let c = match List.find_opt (fun (t, _) -> type_equal t ty) st.carriers with
    | Some (_, c) -> c
    | None ->
        let c = if type_equal ty prop_type then None else make_carrier st ty in
        st.carriers <- (ty, c) :: st.carriers;
        c in
  (* Carriers are shared by the Fourier attempt and its omega fallback.
     Reapply this mode restriction even to an already prepared carrier:
     rational comparisons must never become integer constraints. *)
  match c with
  | Some c when st.mode = Omega && not (integer st c) ->
      refuse st ty "it is not discrete, and the omega test decides the integers";
      None
  | c -> c

(** {1 Literals} *)

type kind = Less_eq | Less_than | Equal

(** A comparison or equation between terms of a carrier. *)
let literal st t =
  match t with
  | Application (Application (r, a, _), b, _) ->
      let ty = type_of a in
      if type_equal ty prop_type then None
      else
        (match carrier st ty with
         | None -> None
         | Some c ->
             if is_equation t then Some (c, Equal, a, b)
             else if alpha_equal r c.le_f then Some (c, Less_eq, a, b)
             else if alpha_equal r c.less_f then Some (c, Less_than, a, b)
             else None)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** [⊢ x < y ⇔ x ≤ y ∧ ¬y ≤ x] for the order's [<] at a carrier whose
    strict facts are a pseudo-order's [≺]: [<] is read by its definition. *)
let order_less_definition st t =
  match t with
  | Application (Application (r, a, _), b, _) when not (type_equal (type_of a) prop_type) ->
      (match carrier st (type_of a) with
       | Some ({ order_less = Some lt; _ } as c) when alpha_equal r lt ->
           (try Some (inst st c Order_less_def [ a; b ]) with Unavailable -> None)
       | Some _ | None -> None)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** Whether the carrier's strict facts are a pseudo-order's [≺], whose
    complement the order is: [x ≤ y ⇔ ¬y ≺ x]. *)
let complemented st c = Option.is_some c.order_less && available st c Le_not_less_iff

(** A literal is decided by cases when its carrier has the law
    [x ≤ y ∨ y < x], and an equation when it is also antisymmetric. *)
let decidable st t = match literal st t with
  | Some (c, Equal, _, _) -> available st c Split && available st c Antisym
  | Some (c, (Less_eq | Less_than), _, _) -> available st c Split
  | None -> false

(** [⊢ t ∨ ¬t] for a decidable literal. *)
let excluded st t =
  match literal st t with
  | Some (c, Less_eq, a, b) ->
      disj_cases (inst st c Split [ a; b ]) (left_disjunction (assumption t) (make_negation t))
        (right_disjunction t (modus_ponens (inst st c Less_not_le [ a; b ]) (assumption (less c b a))))
  | Some (c, Less_than, a, b) ->
      disj_cases (inst st c Split [ b; a ]) (right_disjunction t (modus_ponens (inst st c Le_not_less [ a; b ]) (assumption (le c b a))))
        (left_disjunction (assumption t) (make_negation t))
  | Some (c, Equal, a, b) ->
      let equal = modus_ponens (modus_ponens (inst st c Antisym [ a; b ]) (assumption (le c a b))) (assumption (le c b a)) in
      let below = disj_cases (inst st c Split [ b; a ]) (left_disjunction equal (make_negation t))
          (right_disjunction t (modus_ponens (inst st c Less_ne [ a; b ]) (assumption (less c a b)))) in
      disj_cases (inst st c Split [ a; b ]) below
        (right_disjunction t (neq_sym (modus_ponens (inst st c Less_ne [ b; a ]) (assumption (less c b a)))))
  | None -> internal "%s is not a comparison" (st.env.show t)

(** {1 Linear facts}

    A fact is a theorem [p ⋈ q] whose sides are canonical polynomials with
    positive coefficients and no monomial in common. *)

type fact = { th : thm; rel : rel; p : Ring.polynomial; q : Ring.polynomial }

(** The terms of a polynomial, in its order. *)
let terms (p : Ring.polynomial) = (p :> Ring.mterm list)

let positive p = Ring.polynomial (List.filter (fun (t : Ring.mterm) -> Z.sign t.c > 0) (terms p))
let negative p =
  Ring.polynomial (List.filter_map (fun (t : Ring.mterm) -> if Z.is_negative t.c then Some { t with c = Z.neg t.c } else None) (terms p))

(** The constant term of a polynomial, zero where it has none. *)
let constant_of p = List.fold_left (fun k (t : Ring.mterm) -> if List.is_empty t.m then Z.add k t.c else k) Z.zero (terms p)

(** The polynomial of a constant. *)
let constant_polynomial k = Ring.polynomial [ { Ring.c = k; m = [] } ]

(** [⊢ l ⋈ r] rewritten by [⊢ l = l'] and [⊢ r = r'] to [⊢ l' ⋈ r']. *)
let rewrite_sides th el er = equality_modus_ponens (application_congruence (apply_to_term (operator (operator (conclusion th))) el) er) th

(** From [⊢ t = R(p)], [⊢ t = target] where [target] normalises to [p]. *)
let towards c (th, p) target =
  let th', p' = Ring.normalise c.n target in
  if p <> p' then internal "a rearranged side does not normalise as expected";
  transitivity th (sym th')

let cancel rel = match rel with Le -> Cancel | Lt -> Cancel_strict

(** [⊢ l ⋈ r] as a fact: both sides are normalised, their common part [z]
    written out as [z + p] and [z + q], and cancelled. *)
let normalise st c rel th =
  let l, r = match conclusion th with Application (Application (_, l, _), r, _) -> (l, r) | Variable _ | Constant _ | Application _ | Abstraction _ -> internal "not a comparison" in
  let (tl, pl) as nl = Ring.normalise c.n l and ((tr, _) as nr) = Ring.normalise c.n r in
  let d = Ring.difference_of pl (snd nr) in
  let p = positive d and q = negative d in
  let common = Ring.difference_of pl p in
  let th =
    if List.is_empty (terms common) then rewrite_sides th tl tr
    else
      let z = Ring.render c.n common in
      let rp = Ring.render c.n p and rq = Ring.render c.n q in
      let side = rewrite_sides th (towards c nl (plus c z rp)) (towards c nr (plus c z rq)) in
      equality_modus_ponens (inst st c (cancel rel) [ rp; rq; z ]) side in
  { th; rel; p; q }

(** [⊢ z + x ⋈ z + y] from [⊢ x ⋈ y]. *)
let mono st c rel z th =
  let x, y = match conclusion th with Application (Application (_, x, _), y, _) -> (x, y) | Variable _ | Constant _ | Application _ | Abstraction _ -> internal "not a comparison" in
  equality_modus_ponens (sym (inst st c (cancel rel) [ x; y; z ])) th

(** The sum of two facts: [p₁ + p₂ ⋈ p₁ + q₂ = q₂ + p₁ ⋈ q₂ + q₁], by
    monotonicity of addition twice and transitivity. *)
let add st c f1 f2 =
  let p1 = Ring.render c.n f1.p and q2 = Ring.render c.n f2.q in
  let s1 = mono st c f2.rel p1 f2.th and s2 = mono st c f1.rel q2 f1.th in
  let swap = towards c (Ring.normalise c.n (plus c p1 q2)) (plus c q2 p1) in
  let s1 = equality_modus_ponens (apply_to_term (operator (conclusion s1)) swap) s1 in
  let law, rel = match f2.rel, f1.rel with
    | Le, Le -> Le_trans, Le | Le, Lt -> Le_less_trans, Lt
    | Lt, Le -> Less_le_trans, Lt | Lt, Lt -> Less_trans, Lt in
  let left = operand (operator (conclusion s1)) and middle = operand (conclusion s1) and right = operand (conclusion s2) in
  normalise st c rel (modus_ponens (modus_ponens (inst st c law [ left; middle; right ]) s1) s2)

(** [k] times a fact, for [k ≥ 1], by doubling along the binary digits of
    [k]: as many additions as [k] has digits, twice over at most. *)
let rec scale st c k f =
  if Z.is_one k then f
  else if Z.is_even k then let h = scale st c (Z.half k) f in add st c h h
  else add st c (scale st c (Z.sub k Z.one) f) f

(** [⊢ ⊥] from a fact between constants that is false: [0 < 0] by
    irreflexivity, and a positive constant compared with [0] by
    [evaluate]. *)
let absurd st c f =
  let constant p = List.for_all (fun (t : Ring.mterm) -> List.is_empty t.m) (terms p) in
  if not (constant f.p && constant f.q) || not (List.is_empty (terms f.q)) || (f.rel = Le && List.is_empty (terms f.p)) then
    internal "the certificate does not end in a false comparison";
  if List.is_empty (terms f.p) then modus_ponens (not_elim (inst st c Less_irrefl [ Ring.render c.n Ring.zero ])) f.th
  else if Ring.natural c.n && available st c Discrete && available st c Zero_le && available st c Le_not_less
          && (f.rel = Le || available st c Less_le) then
    (* At ℕ, [k ⋈ 0] for a positive constant [k = Suc r] gives [r < 0] by
       discreteness, which [0 ≤ r] refutes: ℕ's own order laws suffice
       where its numerals cannot be evaluated. *)
    let k = constant_of f.p in
    let z = Ring.render c.n Ring.zero and big = Ring.render c.n f.p in
    let r = Ring.render c.n (constant_polynomial (Z.sub k Z.one)) in
    let le_th = if f.rel = Le then f.th else modus_ponens (inst st c Less_le [ big; z ]) f.th in
    let suc_le = rewrite_sides le_th (sym (towards c (Ring.normalise c.n (make_successor r)) big)) (reflexive z) in
    let below = equality_modus_ponens (sym (inst st c Discrete [ r; z ])) suc_le in
    let zero_le = rewrite_sides (inst st c Zero_le [ r ]) (towards c (Ring.normalise c.n zero_term) z) (reflexive r) in
    modus_ponens (not_elim (modus_ponens (inst st c Le_not_less [ r; z ]) zero_le)) below
  else if available st c (if f.rel = Le then Zero_less_one else Zero_le_one) then
    (* [k ⋈ 0] for a positive constant [k]: [k] times [0 < 1], or [0 ≤ 1]
       against a strict comparison, gives [0 ⋈' k], and the sum of the two
       is [0 < 0] once the common [k] is cancelled.  The carrier's order
       laws suffice where its numerals cannot be evaluated. *)
    let k = constant_of f.p in
    let one = if f.rel = Le then normalise st c Lt (inst st c Zero_less_one [])
      else normalise st c Le (inst st c Zero_le_one []) in
    let sum = add st c f (scale st c k one) in
    if not (List.is_empty (terms sum.p)) || not (List.is_empty (terms sum.q)) || sum.rel <> Lt then internal "a positive constant is not cancelled";
    modus_ponens (not_elim (inst st c Less_irrefl [ Ring.render c.n Ring.zero ])) sum.th
  else
    (* Where neither the order laws nor evaluation refute it, the law the
       carrier lacks is what the refusal names, not evaluation's own
       complaint. *)
    match Evaluation.decide_conversion st.env st.goal (conclusion f.th) with
    | th ->
        if not (alpha_equal (right_side (conclusion th)) falsity_term) then internal "evaluate does not refute %s" (st.env.show (conclusion f.th));
        equality_modus_ponens th f.th
    | exception Refusal.Refused _ ->
        fail "the facts reduce to %s, which is false, but %s" (st.env.show (conclusion f.th))
          (if List.is_empty st.notes then "neither the laws visible here nor evaluation refute it"
           else String.concat "; " (rendered st))

(** A strict fact over a discrete carrier as [p + 1 ≤ q]. *)
let strengthen st c f =
  if f.rel = Le then f
  else normalise st c Le (equality_modus_ponens (inst st c Discrete [ Ring.render c.n f.p; Ring.render c.n f.q ]) f.th)

(** What a refutation over the integers needs of its carrier: the split
    [⊢ p ≤ q ∨ q < p] of two sides, and a strict fact [p < q] as
    [p + 1 ≤ q]. A discrete carrier gives both by its own laws
    ({!own_integral}); at another, they are had only of sides that take
    integer values. *)
type integral = { split : term -> term -> thm; strengthened : fact -> fact }

(** The integral operations of a discrete carrier: its totality and its
    discreteness. *)
let own_integral st c = { split = (fun p q -> inst st c Split [ p; q ]); strengthened = strengthen st c }

(** A non-strict fact over a discrete carrier divided by a divisor [g] of
    the coefficients of its unknowns, the constant rounded: with
    [d = p - q = Σ aₘ ⋅ m + k], the fact [d' ≤ 0] for
    [d' = Σ (aₘ / g) ⋅ m + ⌈k / g⌉].  Were it false, discreteness would give
    [0 + 1 ≤ d'], and [g] times that added to [d ≤ 0] leaves
    [g + k - g ⋅ ⌈k / g⌉ ≤ 0], a positive constant. *)
let tighten_by ?integral st c g f =
  let integral = match integral with Some integral -> integral | None -> own_integral st c in
  let d = Ring.difference_of f.p f.q in
  let k = constant_of d in
  let quotient a = Z.quotient_exact a g in
  if Z.compare g Z.one <= 0 || List.exists (fun (t : Ring.mterm) -> not (List.is_empty t.m) && quotient t.c = None) (terms d) then
    internal "%s does not divide the coefficients of a tightened fact" (Z.to_string g);
  let d' = Ring.sum (constant_polynomial (Z.ceil_div k g))
      (Ring.polynomial (List.filter_map (fun (t : Ring.mterm) -> if List.is_empty t.m then None else Some { t with c = Internal_error.expected "an exact quotient" (quotient t.c) }) (terms d))) in
  let p' = positive d' and q' = negative d' in
  let rp = Ring.render c.n p' and rq = Ring.render c.n q' in
  let target = le c rp rq in
  let failed = assumption (less c rq rp) in
  let reverse = integral.strengthened (normalise st c Lt failed) in
  let contradiction = absurd st c (add st c (scale st c g reverse) f) in
  { th = disj_cases (integral.split rp rq) (assumption target) (Logic.contradiction target contradiction);
    rel = Le; p = p'; q = q' }

(** {1 Refutation of the linear facts}

    The searches work on linear constraints ({!Linear_form}) over the
    unknowns of a carrier, each monomial of its facts numbered as one: a
    fact [p ≤ q] is the constraint [q - p ≥ 0], and [p < q] the strict
    [q - p > 0].  Fourier–Motzkin elimination ({!Fourier_motzkin}) answers
    with a certificate, the omega test ({!Omega_search}) with a refutation
    that may also split cases, and both are one {!Linear_certificate} type,
    replayed here alike: a combination is scaled and added, a division is a
    tightening, and a split [e ≤ i ∨ i < e] is the carrier's totality
    [x ≤ y ∨ y < x] with [y < x] strengthened to [y + 1 ≤ x].  The omega test
    introduces variables for the modular substitution of equalities, but they
    are linear expressions of the unknowns, so the facts it derives are facts
    about the unknowns all the same; the replay never meets one. *)

let unknown c m =
  match Algebra_terms.Monomials.find_opt c.unknowns m with
  | Some v -> v
  | None -> let v = Algebra_terms.Monomials.length c.unknowns in Algebra_terms.Monomials.add c.unknowns m v; v

(** The form of a polynomial over the carrier's unknowns. *)
let form_of c (p : Ring.polynomial) =
  Linear_form.make (List.filter_map (fun (t : Ring.mterm) ->
      if List.is_empty t.m then None else Some (Linear_form.Variable.of_int (unknown c t.m), t.c)) (terms p)) (constant_of p)

(** A fact [p ⋈ q] as the constraint [q - p ≥ 0], or [> 0] when strict. *)
let constraint_of c f : Linear_form.constraint_ = { form = form_of c (Ring.difference_of f.q f.p); strict = f.rel = Lt }

type input = Fact of fact | Nonnegative of int list

(** The facts of a carrier as the inputs of a refutation: the facts, and at
    ℕ each unknown is also nonnegative. *)
let inputs_of st c facts =
  let monomials = List.sort_uniq compare
      (List.concat_map (fun f -> List.filter_map (fun (t : Ring.mterm) -> if List.is_empty t.m then None else Some t.m) (terms f.p @ terms f.q)) facts) in
  let nonnegative = if Ring.natural c.n && available st c Zero_le then List.map (fun m -> Nonnegative m) monomials else [] in
  Array.of_list (List.map (fun f -> Fact f) facts @ nonnegative)

(** The input as the fact [⊢ p ≤ q]. *)
let input_fact st c = function
  | Fact f -> f
  | Nonnegative m -> normalise st c Le (inst st c Zero_le [ Ring.render c.n (Ring.polynomial [ { c = Z.one; m } ]) ])

let input_constraint c = function
  | Fact f -> constraint_of c f
  | Nonnegative m ->
      ({ form = Linear_form.make [ (Linear_form.Variable.of_int (unknown c m), Z.one) ] Z.zero; strict = false }
       : Linear_form.constraint_)

module Certificate_nodes = Hashtbl.Make (struct
  type t = Linear_certificate.cert
  let equal a b = a == b
  let hash (cert : t) = Hashtbl.hash cert.id
end)

(** [⊢ ⊥] by replaying a refutation of the inputs.  Each derived fact is
    checked to be the constraint the search says it derived, its form
    [expand]ed over the unknowns; a step used twice is replayed once.  Its
    splits and tightenings are those of [integral], by default the
    carrier's own. *)
let replay_refutation ?integral st c inputs ~expand (tree : Linear_certificate.refutation) =
  let integral = match integral with Some integral -> integral | None -> own_integral st c in
  let monomial_of = Hashtbl.create 16 in
  Algebra_terms.Monomials.iter (fun m v -> Hashtbl.replace monomial_of v m) c.unknowns;
  let polynomial (f : Linear_form.t) =
    Ring.polynomial ({ Ring.c = f.constant; m = [] } :: List.map (fun (v, a) ->
        Search_control.step st.env.control;
        let monomial = match Hashtbl.find_opt monomial_of (Linear_form.Variable.to_int v) with
          | Some monomial -> monomial
          | None -> internal "a refutation uses an unknown variable" in
        { Ring.c = a; m = monomial }) f.terms) in
  let hypotheses = Hashtbl.create 16 and memo = Certificate_nodes.create 64 in
  let unit = lazy (normalise st c Le (inst st c Zero_le_one [])) in
  let rec replay (cert : Linear_certificate.cert) =
    Search_control.step st.env.control;
    match Certificate_nodes.find_opt memo cert with
    | Some f -> f
    | None ->
        let f = match cert.step with
          | Hypothesis i ->
              if i >= 0 && i < Array.length inputs then input_fact st c inputs.(i)
              else (match Hashtbl.find_opt hypotheses i with
                | Some fact -> fact
                | None -> internal "a refutation uses an unknown hypothesis")
          | Combination (parts, slack) ->
              let scaled = List.map (fun (k, part) -> scale st c k (replay part)) parts in
              let sum = match scaled with
                | first :: rest -> List.fold_left (add st c) first rest
                | [] -> internal "an empty combination" in
              if Z.is_zero slack then sum else add st c sum (scale st c slack (Lazy.force unit))
          | Tightened (g, part) -> tighten_by ~integral st c g (replay part) in
        if polynomial (expand cert.fact.form) <> Ring.difference_of f.q f.p || (f.rel = Lt) <> cert.fact.strict then
          internal "a step of the refutation is not the fact it derives";
        Certificate_nodes.add memo cert f;
        f in
  let rec replay_tree : Linear_certificate.refutation -> thm = function
    | Absurd cert -> absurd st c (replay cert)
    | Cases { form; bound; below; above; if_below; if_above } ->
        let d = Ring.difference_of (polynomial form) (constant_polynomial bound) in
        let rp = Ring.render c.n (positive d) and rq = Ring.render c.n (negative d) in
        Hashtbl.replace hypotheses below (normalise st c Le (assumption (le c rp rq)));
        Hashtbl.replace hypotheses above (integral.strengthened (normalise st c Lt (assumption (less c rq rp))));
        disj_cases (integral.split rp rq) (replay_tree if_below) (replay_tree if_above) in
  replay_tree tree

(** What a search made of the facts at one carrier: [⊢ ⊥], no refutation, or
    none because the search gave up, with the reason. *)
type verdict = Refuted of thm | Consistent | Gave_up of string

(** [action ()] with the arithmetic of its integers polling the control,
    batched as other work that charges no step is: the exact searches'
    coefficients are unbounded, so one long multiplication must still meet a
    cancellation or the memory budget. *)
let exact_arithmetic control action =
  Search_control.with_batched_poll ~poll:(fun () -> Search_control.poll control) (fun charged ->
      Big_natural.with_limits ~max_bits:max_int ~step:charged action)

(** [⊢ ⊥] from the facts at one carrier, when elimination or the generated
    simplex solver supplies a refutation. *)
let refute_fourier st c facts =
  let inputs = inputs_of st c facts in
  let constraints = Array.map (input_constraint c) inputs in
  let attempted = ref false in
  let native_candidate () =
    if !attempted then None else begin
      attempted := true;
      match st.fallback_proposal with
      | None -> None
      | Some propose ->
          Search_control.step st.env.control;
          propose (Algebra_terms.Monomials.length c.unknowns, Array.copy constraints)
    end in
  let receive ~native certificate =
    Callback_guard.wrap (fun certificate ->
        let theorem = replay_refutation st c inputs ~expand:Fun.id (Absurd certificate) in
        if native then begin
          st.native_used <- true;
          if Search_control.has_trace st.env.control then
            Search_control.report st.env.control ~engine:"arith" "generated LRA proposal replayed the original constraints"
        end;
        Refuted theorem) certificate in
  let candidate = match st.proposal with
    | None -> None
    | Some propose ->
        Search_control.step st.env.control;
        propose (Algebra_terms.Monomials.length c.unknowns, Array.copy constraints) in
  match candidate with
  | Some certificate ->
      (* A malformed supplied DAG must not choose an unrelated logical or
         search alternative. The invocation boundary restores the original
         exception after the proof engine's ordinary refusal handlers. *)
      receive ~native:false certificate
  | None ->
      let early = if Option.is_some st.fallback_proposal &&
          ((st.policy.rationals = Simplex_first && not (integer st c)) ||
           prefer_simplex st.env.control
             ~variables:(Algebra_terms.Monomials.length c.unknowns) constraints)
        then native_candidate () else None in
      match early with
      | Some certificate -> receive ~native:true certificate
      | None ->
      if Search_control.has_trace st.env.control then
        Search_control.report st.env.control ~engine:"arith exact"
          "running exact Fourier-Motzkin elimination";
      match exact_arithmetic st.env.control (fun () ->
          Fourier_motzkin.refute ~step:(fun () -> Search_control.step st.env.control)
            ~integer:(integer st c) (Array.to_list constraints)) with
      | Exhausted -> Consistent
      | Gave_up reason ->
          let candidate = native_candidate () in
          (match candidate with
           | Some certificate -> receive ~native:true certificate
           | None -> Gave_up ("Fourier–Motzkin elimination gave up: " ^ reason))
      | Refuted certificate -> Refuted (replay_refutation st c inputs ~expand:Fun.id (Absurd certificate))

(** [⊢ ⊥] from the inputs by the generated checked integer driver, when it
    refutes them within its bounded search. *)
let refute_generated st c ~variables inputs constraints =
  require_current st.env "integers";
  if Search_control.has_trace st.env.control then
    Search_control.report st.env.control ~engine:"omega generated"
      (Printf.sprintf "searching %d normalized integer constraints over %d variables"
         (Array.length constraints) variables);
  match Proof_trace.span Proof_trace.Engine "integer generated search"
      ~detail:(fun () -> Printf.sprintf "%d constraints over %d variables"
        (Array.length constraints) variables) (fun () ->
      Generated_integer.refute ~control:st.env.control ~variables constraints) with
  | exception Generated_integer.Invalid_certificate reason ->
      refused_proposal st.env.control ~engine:"omega generated" reason;
      None
  | Generated_integer.Refuted tree ->
      if Search_control.has_trace st.env.control then
        Search_control.report st.env.control ~engine:"omega generated"
          "kernel-replaying a generated integer refutation tree";
      Some (Proof_trace.span Proof_trace.Engine "integer generated kernel replay"
        (fun () -> replay_refutation st c inputs ~expand:Fun.id tree))
  | Generated_integer.Gave_up reason ->
      reached st.cliffs ("the generated integer search gave up: " ^ reason);
      None

(** [⊢ ⊥] from the facts at one carrier, when integer search refutes them.
    An explicit omega falsity goal first offers the complete prepared input to
    the checked Graded driver.  If that bounded search gives up, the exact omega
    test remains the complete fallback. Other eligible branches first try
    exact search. Replay the first refutation found in either order. *)
let refute_omega st c facts =
  let inputs = Array.map (fun input ->
      Fact (strengthen st c (input_fact st c input))) (inputs_of st c facts) in
  (* Number every source monomial before the generated driver receives the
     declared variable count.  A fresh direct omega invocation has no earlier
     Fourier pass to populate this table. *)
  let constraints = Array.map (input_constraint c) inputs in
  let variables = Algebra_terms.Monomials.length c.unknowns in
  let try_generated () = refute_generated st c ~variables inputs constraints in
  let generated_positive =
    st.policy.integers = Generated_decisions && st.generated_refutation_branch in
  let generated = st.policy.integers <> Exact_only &&
    (alpha_equal st.goal.w falsity_term || generated_positive) in
  let generated_first = st.policy.integers = Generated_first &&
      alpha_equal st.goal.w falsity_term in
  let exact ~fallback =
    if Search_control.has_trace st.env.control then
      Search_control.report st.env.control ~engine:"omega exact"
        "running integer elimination with a bounded rational relaxation";
    let forms = Array.map (fun (row : Linear_form.constraint_) -> row.form) constraints in
    (* The omega test first tries the generated search for a model. *)
    require_current st.env "integers";
    let result = exact_arithmetic st.env.control (fun () ->
        Omega_search.refute ?relaxation:st.fallback_proposal
          ~step:(fun () -> Search_control.step st.env.control) forms) in
    match result.outcome with
    | Satisfiable -> Consistent
    | Refuted tree ->
        Refuted (replay_refutation st c inputs ~expand:result.expand tree)
    | Gave_up reason ->
        match (if fallback then try_generated () else None) with
        | Some theorem -> Refuted theorem
        | None -> Gave_up ("the omega test gave up: " ^ reason) in
  if generated_first then
    match try_generated () with
    | Some theorem -> Refuted theorem
    | None -> exact ~fallback:false
  else
    exact ~fallback:generated

let refute_at st c facts =
  match st.mode with
  | Fourier -> refute_fourier st c facts
  | Omega -> refute_omega st c facts

(** {1 Case analysis} *)

type item =
  | Disjunction of thm
  | Implication of thm  (** [A ⇒ B] with [A] decidable *)
  | Not_both of thm  (** [¬(A ∧ B)] with [A] or [B] decidable *)
  | Distinct of carrier * term * term * thm  (** [¬(x = y)] *)

(** A hypothesis that awaits a proposition the branch may yet hold: an
    implication [A ⇒ B] whose antecedent is not decided by cases, read as
    [B] once [A] is held, by modus ponens; and a negated conjunction
    [¬(A ∧ B)] of two such propositions, read as [¬B] once [A] is held and
    as [¬A] once [B] is.  The entries of one hypothesis share its [source],
    and the first that fires retires the others. *)
type pending = { antecedent : term; consequent : thm -> thm; source : int; shown : term }

(** The reading of a branch: its linear facts, the items still to split on,
    and the propositions it holds.  A hypothesis the reading cannot use, such
    as a quantified one, is [dropped], with the reason; a branch whose reading
    dropped nothing is {e complete}, and only then is a failure to refute its
    facts evidence that they have a model. *)
type branch = {
  facts : (carrier * fact) list;
  items : item list;
  split : term list;  (** the truncated differences already split *)
  held : (term * thm) list;  (** the propositions held as stated, for modus ponens *)
  pending : pending list;
  defined : (carrier * term * term) list;  (** the quotients and remainders already defined *)
  cleared : (carrier * int list) list;  (** the monomials whose numeral denominators are scaled out *)
  expanded : term list;  (** the atoms whose laws were already added *)
  dropped : string list;  (** what the reading could not use, newest first *)
  depth : int;
}

(** The dictionaries an instance of a registered law leaves free, as
    [dimension_a] in [unsigned x < 2 ^ dimension_of univ], which the atom
    [unsigned x] does not mention: each of a class type is replaced by the
    dictionary the elaborator would insert at that type, and the instance is
    [None] when one does not resolve.  The variables of the dictionaries so
    chosen are the goal's. *)
let close_dictionaries st th atom =
  let free = List.filter (fun v -> st.env.is_class (type_of v) && not (List.exists (alpha_equal v) (free_variables atom)))
      (free_variables (conclusion th)) in
  let chosen = List.map (fun v -> (v, st.env.resolve ~scope:st.scope (type_of v))) free in
  if List.exists (fun (_, d) -> Option.is_none d) chosen then None
  else
    let replacements = List.filter_map (fun (v, d) -> Option.map (fun d -> (d, to_variable v)) d) chosen in
    if List.is_empty replacements then Some th
    else
      match Conversion.instantiate_theorem replacements th with
      | th -> Some th
      | exception Refusal.Refused _ -> None

(** Whether a term has a closed atom the ring normaliser cannot read: a
    subterm without variables, apart from those of the classes' dictionaries,
    that is an application of a constant such as [dimension_of], and neither a
    proposition, a function nor a dictionary.  A numeral is not searched. *)
let has_closed_atom st t =
  let closed t = List.for_all (fun v -> st.env.is_class (type_of v)) (free_variables t) in
  let numeral t = match strip_applications t with
    | (Constant _ as f), _ :: _ -> fst (destruct_constant f) = operations ^ "numeral"
    | (Variable _ | Application _ | Abstraction _), _ | Constant _, [] -> false in
  let is_function ty = match destruct_function_type ty with _ -> true | exception Refusal.Refused _ -> false in
  let rec walk t =
    not (numeral t)
    && ((opaque t && closed t
         && not (type_equal (type_of t) prop_type || st.env.is_class (type_of t) || is_function (type_of t)))
        || match t with
        | Application (f, x, _) -> walk f || walk x
        | Abstraction (_, body, _) -> walk body
        | Variable _ | Constant _ -> false) in
  walk t

(** An instance of a registered law with its closed atoms folded into
    numerals, as [2 ^ dimension_of univ] is [256] at a word of eight digits:
    the instance as it is when it has no closed atom, when nothing folds, or
    when what folds rests on laws above the goal's grade.  The subterms with
    variables are untouched, so the atoms of the instance still match the
    goal's. *)
let folded st th =
  if not (has_closed_atom st (conclusion th)) then th
  else
    match st.fold (conclusion th) with
    | equation ->
        let folded = equality_modus_ponens equation th in
        if World.leq (grade folded) st.goal.bound then folded else th
    | exception Refusal.Refused _ -> th

(** A branch whose hypotheses give [⊥] without arithmetic. *)
exception Closed of thm

let empty = { facts = []; items = []; split = []; held = []; pending = []; defined = []; cleared = []; expanded = []; dropped = [];
              depth = 0 }

let maximum_depth = 12


(** The atoms of a branch whose laws are added, at most. *)
let maximum_atoms = 64

(** The branch with the hypothesis [t] dropped from its reading, and why. *)
let drop st br reason t = { br with dropped = Printf.sprintf "%s (%s)" (st.env.show t) reason :: br.dropped }

(** Why a comparison or equation is not read as a linear fact: its type has
    comparisons, but no carrier that this procedure reads.  [None] for any
    other proposition, an equation at a type without an order included. *)
let refused_comparison st t =
  match t with
  | Application (Application (r, a, _), _, _) when not (type_equal (type_of a) prop_type) ->
      let compares = is_equation t || (match fst (strip_applications r) with
          | Constant ({ name; _ }, _) -> name = order ^ "le" || name = order ^ "less"
          | Variable _ | Application _ | Abstraction _ -> false) in
      if not compares then None
      else Option.map snd (List.find_opt (fun (u, _) -> type_equal u (type_of a)) st.refused)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

(** A held proposition's theorem, as stated. *)
let holds br t = List.find_map (fun (u, th) -> if alpha_equal u t then Some th else None) br.held

(** One entry of each hypothesis among [pending]. *)
let sources pending =
  List.fold_left (fun acc p -> if List.exists (fun q -> q.source = p.source) acc then acc else acc @ [ p ]) [] pending

(** [⊢ a ≤ b] and [⊢ b ≤ a] from [⊢ a = b], by reflexivity. *)
let equation_bounds st c th =
  let a = left_side (conclusion th) and b = right_side (conclusion th) in
  equality_modus_ponens (apply_to_term (make_application (c.le_f, a)) th) (inst st c Le_refl [ a ]),
  equality_modus_ponens (apply_to_term (make_application (c.le_f, b)) (sym th)) (inst st c Le_refl [ b ])

(** An atom [d⁻¹] as [(d⁻¹, None, d)], and [n / d] as [(n / d, Some n, d)]. *)
let denominator inv_f fraction_f atom =
  match atom with
  | Application (op, d, _) when alpha_equal op inv_f -> Some (atom, None, d)
  | Application (Application (op, n, _), d, _)
    when (match fraction_f with Some f -> alpha_equal op f | None -> false) -> Some (atom, Some n, d)
  | Variable _ | Constant _ | Application _ | Abstraction _ -> None

let rec remove_one i = function
  | [] -> []
  | j :: rest -> if j = i then rest else j :: remove_one i rest

(** [⊢ d ⋅ d⁻¹ = 1] where [d] normalises to a nonzero numeral, by the law
    [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1] or, with [evaluate], by evaluation; [None] for any
    other [d].
    @raise Unavailable where the carrier lacks a law it needs. *)
let numeral_inverse ?(evaluate = false) st c mul_f d =
  let mul a b = make_applications (mul_f, [ a; b ]) in
  match Ring.normalise c.n d with
  | exception Refusal.Refused _ -> None
  | _, p ->
  match (p :> Ring.mterm list) with
  | [ { Ring.c = k; m = [] } ] ->
      (* d ≠ 0 for a nonzero numeral: the other side of the comparison
         that would make it zero is a positive constant against zero. *)
      let zero = Ring.render c.n Ring.zero in
      let ordered lo hi =
        let target = less c lo hi in
        disj_cases (inst st c Split [ hi; lo ])
          (contradiction target (absurd st c (normalise st c Le (assumption (le c hi lo)))))
          (assumption target) in
      let nonzero = lazy
          (if Z.sign k > 0 then neq_sym (modus_ponens (inst st c Less_ne [ zero; d ]) (ordered zero d))
           else modus_ponens (inst st c Less_ne [ d; zero ]) (ordered d zero)) in
      let inverse = match inst st c Mul_inverse [ d ] with
        | law -> modus_ponens law (Lazy.force nonzero)
        | exception Unavailable when evaluate ->
            let inverse, one = match c.inv_f, c.one with
              | Some f, Some one -> make_application (f, d), one
              | _ -> raise Unavailable in
            let target = make_equation (mul d inverse, one) in
            (* Each numeral is evaluated once in a problem, however many
               branches and monomials clear it. *)
            let evaluated = match List.find_opt (fun (known, _) -> alpha_equal known d) st.inverses with
              | Some (_, found) -> found
              | None ->
                  let found = match Evaluation.evaluate_conversion st.env st.goal target with
                    | decided when alpha_equal (right_side (conclusion decided)) truth_term ->
                        Some (equality_modus_ponens (sym decided) truth)
                    | _ -> None
                    | exception Refusal.Refused _ -> None in
                  st.inverses <- (d, found) :: st.inverses;
                  found in
            (match evaluated with Some inverse -> inverse | None -> raise Unavailable) in
      Some inverse
  | _ -> None

(** [⊢ d ⋅ a = n] for the atom [a] that is [n / d], or [⊢ d ⋅ a = 1] for
    the atom [d⁻¹] ([n] [None]), from [⊢ d ⋅ d⁻¹ = 1]:
    [d ⋅ (n / d) = d ⋅ (n ⋅ d⁻¹) = n ⋅ (d ⋅ d⁻¹) = n ⋅ 1 = n].
    @raise Unavailable where the carrier lacks the law [x / y = x ⋅ y⁻¹]. *)
let cancelled_denominator st c mul_f inverse n d =
  match n with
  | None -> inverse
  | Some n ->
      let mul a b = make_applications (mul_f, [ a; b ]) in
      let unfolded = apply_to_term (make_application (mul_f, d)) (inst st c Fraction_eq [ n; d ]) in
      let regrouped = towards c (Ring.normalise c.n (right_side (conclusion unfolded))) (mul n (left_side (conclusion inverse))) in
      let one = apply_to_term (make_application (mul_f, n)) inverse in
      let unit = towards c (Ring.normalise c.n (right_side (conclusion one))) n in
      transitivity unfolded (transitivity regrouped (transitivity one unit))

(** [⊢ d ⋅ m = m' ⋅ n] for a monomial [m = m' ⋅ atom] whose factor [i] is
    the [atom] [d⁻¹] or [n / d], with [n] one for an inverse: what scales the
    denominator out, since [d ⋅ (n / d) = n] for [d ≠ 0].  [None] where [d]
    is not a nonzero numeral.  [d ⋅ d⁻¹ = 1] is the law [x ≠ 0 ⇒ x ⋅ x⁻¹ =
    1] at [d]; with [evaluate], where the carrier registers no such law, it
    is the evaluation of that equation between closed numerals, by the laws
    that numeral evaluation reads from the whole loaded ancestry.
    @raise Unavailable where the carrier lacks a law the equation needs. *)
let denominator_equation ?(evaluate = false) st c mul_f m i atom n d =
  let mul a b = make_applications (mul_f, [ a; b ]) in
  match numeral_inverse ~evaluate st c mul_f d with
  | None -> None
  | Some inverse ->
      let cancelled = cancelled_denominator st c mul_f inverse n d in
      let rest = Ring.render c.n (Ring.polynomial [ { Ring.c = Z.one; m = remove_one i m } ]) in
      let whole = mul d (Ring.render c.n (Ring.polynomial [ { Ring.c = Z.one; m } ])) in
      let regrouped = towards c (Ring.normalise c.n whole) (mul rest (mul d atom)) in
      Some (transitivity regrouped (apply_to_term (make_application (mul_f, rest)) cancelled))

let rec add_hyp st br th =
  let t = conclusion th in
  if alpha_equal t falsity_term then raise (Closed th)
  else if alpha_equal t truth_term then br
  else
    let br = hold st br t th in
    if is_conjunction t then add_hyp st (add_hyp st br (left_conjunct th)) (right_conjunct th)
    else if is_disjunction t then { br with items = br.items @ [ Disjunction th ] }
    else if is_implication t then
      let a, b = destruct_implication t in
      if is_conjunction a then
        let a1, a2 = destruct_conjunction a in
        add_hyp st br (discharge a1 (discharge a2 (modus_ponens th (conj (assumption a1) (assumption a2)))))
      else if is_disjunction a then
        let a1, a2 = destruct_disjunction a in
        add_hyp st (add_hyp st br (discharge a1 (modus_ponens th (left_disjunction (assumption a1) a2)))) (discharge a2 (modus_ponens th (right_disjunction a1 (assumption a2))))
      else if alpha_equal b falsity_term then add_hyp st br (not_intro th)
      else if decidable st a then { br with items = br.items @ [ Implication th ] }
      else await st br t [ (a, fun held -> modus_ponens th held) ]
    else if is_negation t then add_negation st br th (destruct_negation t)
    else match as_equation t with
      | Some (a, _) when type_equal (type_of a) prop_type ->
          let forwards, backwards = equality_implication_rule th in
          add_hyp st (add_hyp st br forwards) backwards
      | _ ->
          match order_less_definition st t with
          | Some definition -> add_hyp st br (equality_modus_ponens definition th)
          | None ->
          match literal st t with
          | Some (c, Less_eq, _, _) -> add_fact st br c Le th
          | Some (c, Less_than, _, _) -> add_fact st br c Lt th
          | Some (c, Equal, _, _) ->
              let below, above = equation_bounds st c th in
              add_fact st (add_fact st br c Le below) c Le above
          | None ->
              (* Any other proposition is an atom: held as stated, it closes
                 the branch against its negation and fires the hypotheses
                 waiting for it. *)
              match refused_comparison st t with
              | Some reason -> drop st br reason t
              | None when is_forall t || is_exists t || is_unique_exists t ->
                  drop st br "a quantified hypothesis is not instantiated" t
              | None -> br

(** [⊢ t] held as stated: a held [¬t], or for [t = ¬u] a held [u], closes the
    branch, and each hypothesis awaiting [t] fires, once. *)
and hold st br t th =
  (match holds br (make_negation t) with Some negation -> raise (Closed (modus_ponens (not_elim negation) th)) | None -> ());
  (if is_negation t then match holds br (destruct_negation t) with
     | Some positive -> raise (Closed (modus_ponens (not_elim th) positive))
     | None -> ());
  let br = { br with held = (t, th) :: br.held } in
  match List.partition (fun p -> alpha_equal p.antecedent t) br.pending with
  | [], _ -> br
  | fired, rest ->
      let fired = sources fired in
      let rest = List.filter (fun p -> not (List.exists (fun q -> q.source = p.source) fired)) rest in
      List.fold_left (fun br p -> add_hyp st br (p.consequent th)) { br with pending = rest } fired

(** A hypothesis [t] that follows from any one of the [entries], each an
    antecedent with the consequence it gives: fired at once by an antecedent
    held already, and otherwise kept pending until one is. *)
and await st br t entries =
  match List.find_map (fun (a, consequent) -> Option.map consequent (holds br a)) entries with
  | Some th -> add_hyp st br th
  | None ->
      st.sources <- st.sources + 1;
      let source = st.sources in
      { br with pending = br.pending @ List.map (fun (antecedent, consequent) ->
            { antecedent; consequent; source; shown = t }) entries }

and add_negation st br th a =
  if alpha_equal a falsity_term then br
  else if alpha_equal a truth_term then raise (Closed (modus_ponens (not_elim th) truth))
  else if is_disjunction a then
    let a1, a2 = destruct_disjunction a in
    let left = not_intro (discharge a1 (modus_ponens (not_elim th) (left_disjunction (assumption a1) a2)))
    and right = not_intro (discharge a2 (modus_ponens (not_elim th) (right_disjunction a1 (assumption a2)))) in
    add_hyp st (add_hyp st br left) right
  else if is_conjunction a then
    let a1, a2 = destruct_conjunction a in
    if decidable st a1 || decidable st a2 then { br with items = br.items @ [ Not_both th ] }
    else
      (* ¬(A ∧ B) with A held gives ¬B, and with B held ¬A. *)
      let without other conjoined = not_intro (discharge other (modus_ponens (not_elim th) conjoined)) in
      await st br (conclusion th)
        [ (a1, fun held -> without a2 (conj held (assumption a2)));
          (a2, fun held -> without a1 (conj (assumption a1) held)) ]
  else if is_implication a then
    (* ¬(A ⇒ B) gives ¬B, and ¬¬A. *)
    let a1, b1 = destruct_implication a in
    let not_b = not_intro (discharge b1 (modus_ponens (not_elim th) (discharge a1 (assumption b1)))) in
    let not_a = assumption (make_negation a1) in
    let not_not_a = not_intro (discharge (make_negation a1)
        (modus_ponens (not_elim th) (discharge a1 (contradiction b1 (modus_ponens (not_elim not_a) (assumption a1)))))) in
    add_hyp st (add_hyp st br not_b) not_not_a
  else if is_negation a then
    let a1 = destruct_negation a in
    if decidable st a1 then
      add_hyp st br (disj_cases (excluded st a1) (assumption a1) (contradiction a1 (modus_ponens (not_elim th) (assumption (make_negation a1)))))
    else if Option.is_some (literal st a1) then drop st br "a double negation of a comparison not decided by cases" (conclusion th)
    else br
  else
    match literal st a with
    | Some (c, Less_eq, x, y) when available st c Split ->
        (* ¬(x ≤ y) gives y < x: the case x ≤ y contradicts it. *)
        let reverse = disj_cases (inst st c Split [ x; y ])
            (contradiction (less c y x) (modus_ponens (not_elim th) (assumption (le c x y)))) (assumption (less c y x)) in
        add_fact st br c Lt reverse
    | Some (c, Less_than, x, y) when available st c Split ->
        let reverse = disj_cases (inst st c Split [ y; x ]) (assumption (le c y x))
            (contradiction (le c y x) (modus_ponens (not_elim th) (assumption (less c x y)))) in
        add_fact st br c Le reverse
    | Some (c, Equal, x, y) when available st c Split && available st c Antisym ->
        { br with items = br.items @ [ Distinct (c, x, y, th) ] }
    | Some (c, Less_than, x, y) when complemented st c ->
        (* ¬(x ≺ y) is y ≤ x where the order is the complement of ≺. *)
        add_fact st br c Le (equality_modus_ponens (sym (inst st c Le_not_less_iff [ y; x ])) th)
    | Some (c, Less_eq, _, _) when complemented st c ->
        drop st br "it says only that the reverse strict comparison is not refuted" (conclusion th)
    | Some (_, (Less_eq | Less_than | Equal), _, _) -> drop st br "the carrier's order is not decided by cases" (conclusion th)
    | None ->
        match order_less_definition st a with
        | Some definition ->
            add_negation st br (equality_modus_ponens (apply_to_term (operator (make_negation a)) definition) th)
              (right_side (conclusion definition))
        | None ->
        match refused_comparison st a with
        | Some reason -> drop st br reason (conclusion th)
        | None when is_forall a || is_exists a || is_unique_exists a ->
            drop st br "a quantified hypothesis is not instantiated" (conclusion th)
        | None -> br

(** A fact of a carrier, made strict-free where the carrier is discrete.  In
    the omega mode, the quotients and remainders it mentions are defined. *)
and add_fact st br c rel th =
  let f = normalise st c rel th in
  let f = if integer st c then strengthen st c f else f in
  let br = clear_denominators st { br with facts = br.facts @ [ (c, f) ] } c f in
  if st.mode = Omega then expand_atoms st (define_quotients st br c f) c f else br

(** The registered laws that fire on an atom of a fact, added as hypotheses:
    for [min x y], the two cases [x ≤ y ⇒ min x y = x] and [y ≤ x ⇒ min x y =
    y] the library states, whatever it names them.  A dictionary the law
    leaves free is the canonical one of its type, and the closed atoms of the
    instance are folded into numerals.  An instance that leaves another
    variable of the law free is not used, and no more than a fixed number of
    atoms are expanded in a branch: an atom past that number with laws to
    fire is dropped from the reading. *)
and expand_atoms st br c f =
  let atoms = List.filter_map (fun (t : Ring.mterm) ->
      match t.m with [ i ] -> Some (Ring.atom_term c.n i) | _ -> None) (terms f.p @ terms f.q) in
  List.fold_left (fun br atom ->
      if List.exists (alpha_equal atom) br.expanded || not (opaque atom) then br
      else
        let head = fst (destruct_constant (fst (strip_applications atom))) in
        let rules = List.filter (fun rule -> fst (destruct_constant (fst (strip_applications rule.trigger))) = head) (Lazy.force c.rules) in
        if List.is_empty rules then br
        else if List.length br.expanded >= maximum_atoms then
          drop st br (Printf.sprintf "the laws of more than %d atoms are not read" maximum_atoms) atom
        else
          let br = { br with expanded = atom :: br.expanded } in
          let instances = List.filter_map (fun rule ->
              match Dictionary_matching.term_match_opt ~dictionaries:st.env.dictionaries [] rule.trigger atom with
              | Some theta ->
                  (match close_dictionaries st (Conversion.instantiate_substitution theta rule.law) atom with
                   | Some th when World.leq (grade th) st.goal.bound
                                  && List.for_all (fun v -> st.env.is_class (type_of v) || List.exists (alpha_equal v) (free_variables atom))
                                    (free_variables (conclusion th)) ->
                       Some (folded st th)
                   | _ -> None)
              | None -> None
              | exception Refusal.Refused _ -> None) rules in
          List.fold_left (add_hyp st) br instances) br atoms

(** For each [n div d] or [n mod d] among the unknowns of a fact whose divisor
    is a nonzero numeral, the facts that determine them: [d ⋅ (n div d) + n
    mod d = n], [n mod d < d] for a positive divisor and [n mod d < -d] for a
    negative one, and at a carrier with negative elements [0 ≤ n mod d].  A
    quotient whose facts are not had — its divisor is not a nonzero numeral,
    or the library does not provide a law — is an unknown without them,
    dropped from the reading with the reason. *)
and define_quotients st br c f =
  match c.div_f, c.mod_f with
  | Some div_f, Some mod_f ->
      let operands = List.filter_map (fun (t : Ring.mterm) ->
          match t.m with
          | [ i ] ->
              (match Ring.atom_term c.n i with
               | Application (Application (op, n, _), d, _) as q when alpha_equal op div_f || alpha_equal op mod_f -> Some (q, n, d)
               | Variable _ | Constant _ | Application _ | Abstraction _ -> None)
          | _ -> None) (terms f.p @ terms f.q) in
      List.fold_left (fun br (q, n, d) ->
          if List.exists (fun (c', n', d') -> c' == c && alpha_equal n n' && alpha_equal d d') br.defined then br
          else quotient_facts st { br with defined = (c, n, d) :: br.defined } c q n d) br operands
  | _ -> br

and quotient_facts st br c q n d =
  match Ring.normalise c.n d with
  | exception Refusal.Refused {reason = message; _} ->
      note st ("a divisor is not read: " ^ message);
      drop st br "its divisor is not read" q
  | _, p ->
  match (p :> Ring.mterm list) with
  | [ { Ring.c = k; m = [] } ] when Z.sign k <> 0 ->
      (match
         (* The sign of the numeral d, 0 < d or d < 0: the other case, d ≤ 0
            or 0 ≤ d, is a nonzero constant against zero, which the order
            laws refute. *)
         let zero = Ring.render c.n Ring.zero in
         let positive = Z.sign k > 0 in
         let low, high = if positive then zero, d else d, zero in
         let target = less c low high in
         let sign =
           disj_cases (inst st c Split [ high; low ])
             (contradiction target (absurd st c (normalise st c Le (assumption (le c high low)))))
             (assumption target) in
         let less_law, nonnegative_law =
           if positive then Mod_less, Mod_nonneg else Mod_less_negative, Mod_nonneg_negative in
         let reconstruction = inst st c Div_mod [ n; d ] in
         let bound = modus_ponens (inst st c less_law [ n; d ]) sign in
         let nonnegative =
           if Ring.natural c.n then None else Some (modus_ponens (inst st c nonnegative_law [ n; d ]) sign) in
         reconstruction :: bound :: Option.to_list nonnegative
       with
       | facts -> List.fold_left (add_hyp st) br facts
       | exception Unavailable -> drop st br "the laws of quotient and remainder are not had" q
       | exception Refusal.Refused {reason = message; _} ->
           note st ("a quotient by a numeral is not defined: " ^ message);
           drop st br "its laws do not apply" q)
  | _ -> drop st br "its divisor is not a nonzero numeral" q

(** For each monomial [m] of a fact with a factor [d⁻¹] or [n / d] whose
    [d] is a nonzero numeral, the equation [d ⋅ m = m' ⋅ n] for [m = m' ⋅
    (n / d)], with [n] one for an inverse: what scales the denominator out,
    since [d ⋅ (n / d) = n] for [d ≠ 0].  The equation is read as any other,
    and the factors of [m'] and [n] are cleared in their turn.  Where the
    law [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1] is not had, [d ⋅ d⁻¹ = 1] is evaluated
    instead; where neither proves it the factor is an unknown like any
    other, and the fact is read without the equation. *)
and clear_denominators st br c f =
  match c.mul_f, c.inv_f with
  | Some mul_f, Some inv_f ->
      let monomials = List.sort_uniq compare (List.filter_map (fun (t : Ring.mterm) ->
          if List.is_empty t.m then None else Some t.m) (terms f.p @ terms f.q)) in
      List.fold_left (fun br m ->
          if List.exists (fun (c', m') -> c' == c && m' = m) br.cleared then br
          else
            let br = { br with cleared = (c, m) :: br.cleared } in
            List.fold_left (fun br i ->
                match denominator inv_f c.fraction_f (Ring.atom_term c.n i) with
                | None -> br
                | Some (atom, n, d) ->
                    (match denominator_equation ~evaluate:true st c mul_f m i atom n d with
                     | Some equation -> add_hyp st br equation
                     | None -> br
                     | exception Unavailable -> br
                     | exception Refusal.Refused {reason = message; _} ->
                         note st ("a numeral denominator is not scaled out: " ^ message);
                         br)) br (List.sort_uniq Int.compare m)) br monomials
  | _ -> br

let with_hyps st br hyps = List.fold_left (add_hyp st) br hyps

(** The truncated differences [x - y] of ℕ occurring linearly in the
    branch's facts and not yet split. *)
let differences br =
  List.concat_map (fun (c, f) ->
      match c.sub_f with
      | None -> []
      | Some sub_f ->
          List.filter_map (fun (t : Ring.mterm) -> match t.m with
              | [ i ] ->
                  (match Ring.atom_term c.n i with
                   | Application (Application (f', x, _), y, _) as s when alpha_equal f' sub_f && not (List.exists (alpha_equal s) br.split) ->
                       Some (c, s, x, y)
                   | Variable _ | Constant _ | Application _ | Abstraction _ -> None)
              | _ -> None) (terms f.p @ terms f.q)) br.facts

let carriers_of br =
  List.fold_left (fun found (c, _) -> if List.memq c found then found else found @ [ c ]) [] br.facts

(* The facts a refusal lists, before it says how many more there are. *)
let facts_listed = 6

(** [⊢ ⊥] from the branch: from its linear facts at some carrier, or else by
    a case split on its first item, or on a truncated difference, and
    refuting each case. [searched] is what the linear search of these very
    facts gave up on, where a caller has already run it and found no
    refutation, so that it is not run again. *)
let rec refute ?searched st br =
  Search_control.step st.env.control;
  (* The carriers' facts share no unknown, so they are refuted one carrier
     at a time; a search that gave up at one leaves the branch undecided. *)
  let rec linear branch gave_up = function
    | [] -> Error (List.rev gave_up)
    | c :: rest ->
        match refute_at st c (List.filter_map (fun (c', f) -> if c' == c then Some f else None) branch.facts) with
        | Refuted th -> Ok th
        | Consistent -> linear branch gave_up rest
        | Gave_up reason -> linear branch (reason :: gave_up) rest in
  let searched = match searched with
    | Some gave_up -> Error gave_up
    | None -> linear br [] (carriers_of br) in
  match searched with
  | Ok th -> th
  | Error gave_up ->
      match br.items with
      | item :: items ->
          let rest = { br with items } in
          let cases disjunction left right =
            (* A branch already contradicted by the linear facts forces the
               other alternative; it is propagation, not another search
               decision. In particular successive excluded endpoints of an
               integer interval need not consume the branching-depth limit. *)
            let prepare hyps = match with_hyps st rest hyps with
              | branch -> (match linear branch [] (carriers_of branch) with
                  | Ok th -> `Closed th | Error gave_up -> `Open (branch, gave_up))
              | exception Closed th -> `Closed th in
            (* An open side's linear search has been run: its refutation
               goes on from what that search gave up on. *)
            let under = function
              | `Closed th -> th
              | `Open (branch, searched) -> refute ~searched st branch in
            match prepare left with
            | `Closed th -> disj_cases disjunction th (under (prepare right))
            | `Open left ->
                match prepare right with
                | `Closed th -> disj_cases disjunction (under (`Open left)) th
                | `Open right ->
                    if br.depth >= maximum_depth then
                      fail "gave up after %d nested case splits" maximum_depth;
                    let deeper (branch, searched) = `Open ({branch with depth = br.depth + 1}, searched) in
                    disj_cases disjunction (under (deeper left)) (under (deeper right)) in
          (match item with
           | Disjunction th ->
               let a, b = destruct_disjunction (conclusion th) in
               cases th [ assumption a ] [ assumption b ]
           | Implication th ->
               let a, _ = destruct_implication (conclusion th) in
               cases (excluded st a) [ assumption a; modus_ponens th (assumption a) ] [ assumption (make_negation a) ]
           | Not_both th ->
               let a, b = destruct_conjunction (destruct_negation (conclusion th)) in
               let both = conj (assumption a) (assumption b) in
               if decidable st a then
                 cases (excluded st a) [ assumption a; not_intro (discharge b (modus_ponens (not_elim th) both)) ] [ assumption (make_negation a) ]
               else
                 cases (excluded st b) [ assumption b; not_intro (discharge a (modus_ponens (not_elim th) both)) ] [ assumption (make_negation b) ]
           | Distinct (c, x, y, th) ->
               (* x ≠ y gives x < y ∨ y < x: x ≤ y and y ≤ x would make them
                  equal. *)
               let target = make_disjunction (less c x y, less c y x) in
               let equal = modus_ponens (modus_ponens (inst st c Antisym [ x; y ]) (assumption (le c x y))) (assumption (le c y x)) in
               let below = disj_cases (inst st c Split [ y; x ]) (contradiction target (modus_ponens (not_elim th) equal))
                   (left_disjunction (assumption (less c x y)) (less c y x)) in
               let either = disj_cases (inst st c Split [ x; y ]) below (right_disjunction (less c x y) (assumption (less c y x))) in
               cases either [ assumption (less c x y) ] [ assumption (less c y x) ])
      | [] ->
          match differences br with
          | (c, s, x, y) :: _ when available st c Sub_le && available st c Sub_add && available st c Split ->
              if br.depth >= maximum_depth then
                fail "gave up after %d nested case splits" maximum_depth;
              let marked = { br with split = s :: br.split } in
              let deeper = { marked with depth = marked.depth + 1 } in
              let under hyps = match with_hyps st deeper hyps with
                | br' -> refute st br'
                | exception Closed th -> th in
              let below = assumption (le c x y) and above = assumption (less c y x) in
              disj_cases (inst st c Split [ x; y ])
                (under [ below; modus_ponens (inst st c Sub_le [ x; y ]) below ])
                (under [ above; modus_ponens (inst st c Sub_add [ x; y ]) (modus_ponens (inst st c Less_le [ y; x ]) above) ])
          | differences ->
              let br = List.fold_left (fun br (_, s, _, _) ->
                  drop st br "the laws of truncated subtraction are not had" s) br differences in
              unrefuted st br gave_up

(** The refusal of a branch whose facts are not refuted.  The omega test is
    complete, so where it did not give up and the reading of the branch
    dropped nothing, the facts have an integer solution, and that is the
    answer; otherwise the refusal says what was given up on. *)
and unrefuted st br gave_up =
  let count = List.length br.facts in
  let listing =
    let shown = List.map (fun (_, f) -> st.env.show (conclusion f.th)) br.facts in
    let first = List.filteri (fun position _ -> position < facts_listed) shown in
    if List.is_empty first then ""
    else Printf.sprintf " (%s%s)" (String.concat "; " first)
        (if count > facts_listed then Printf.sprintf "; and %d more" (count - facts_listed) else "") in
  let facts = Printf.sprintf "%d linear fact%s%s" count (if count = 1 then "" else "s") listing in
  (* A product of unknowns is an unknown of its own in the facts, so that
     what is found of them is found of their linear abstraction. *)
  let abstracted = List.exists (fun c ->
      Algebra_terms.Monomials.fold (fun monomial _ found -> found || List.compare_length_with monomial 1 > 0)
        c.unknowns false) (carriers_of br) in
  let abstraction = if abstracted then ", whose products of unknowns are unknowns of their own," else "" in
  let limits = match !(st.cliffs) with
    | [] -> "" | reached -> "; limits reached: " ^ String.concat "; " reached in
  let dropped = List.rev br.dropped
                @ List.map (fun p -> Printf.sprintf "%s (it waits for %s)" (st.env.show p.shown) (st.env.show p.antecedent))
                  (sources br.pending) in
  let dropped_text = if List.is_empty dropped then "" else ", and gave up on what the reading dropped: " ^ String.concat "; " dropped in
  let notes = if List.is_empty st.notes then "" else "; " ^ String.concat "; " (rendered st) in
  if count = 0 then fail "found no linear arithmetic among the goal and the chained facts%s%s" dropped_text notes
  else if not (List.is_empty gave_up) then
    fail "found no contradiction among %s%s: %s%s%s%s" facts abstraction (String.concat "; " gave_up) dropped_text notes limits
  else if st.mode = Omega && List.is_empty dropped then
    raise (Solvable (Printf.sprintf "found no contradiction among %s: %s an integer solution%s"
                       facts (if abstracted then "their linear abstraction, in which each product of unknowns is an unknown of its own, has"
                              else "they have") notes))
  else fail "found no contradiction among %s%s%s%s%s" facts abstraction dropped_text notes limits

let refute_with st br hyps = match with_hyps st br hyps with
  | br' -> refute st br'
  | exception Closed th -> th

(** Run the decision proof of the invocation's positive integer equality with
    generated refutation branches enabled.  The flag is invocation-local and
    restored across every outcome so a nested or unrelated satisfiable goal
    never becomes eligible for generated integer search. *)
let with_generated_refutation_branches st action =
  let previous = st.generated_refutation_branch in
  st.generated_refutation_branch <- true;
  Fun.protect ~finally:(fun () -> st.generated_refutation_branch <- previous)
    action

(** Mark the sub-comparisons used to decide the invocation's top-level
    equality. Only their complementary refutation branches are admitted to
    generated search; ordinary proof attempts inside the decision remain
    speculative and ineligible. *)
let with_generated_target_decision st action =
  let previous = st.generated_target_decision in
  st.generated_target_decision <- true;
  Fun.protect ~finally:(fun () -> st.generated_target_decision <- previous)
    action

let generated_positive_decision st goal =
  st.policy.integers = Generated_decisions &&
  (alpha_equal goal st.statement || st.generated_target_decision)

(** {1 Direct proofs}

    A comparison is refuted in its negation only where the carrier decides
    it by cases, with [x ≤ y ∨ y < x]; a linear order that is not
    decidable, such as that of an arbitrary ordered ring, has no such law
    within intuitionistic logic.  There a comparison that is a sum of the
    hypotheses is proved as one: elimination refutes the hypotheses with
    the negated goal, and where the certificate takes the negated goal
    exactly once, the rest of it adds up to the goal itself, up to a
    nonnegative constant that [0 ≤ 1] or [0 < 1] supplies. *)

(** How many times a certificate takes each given constraint, or [None]
    where it tightens or adds a constant.  A certificate shares its parts,
    and a part is numbered before the steps that use it, so the multipliers
    are propagated from the root down by decreasing number. *)
let multiplicities (root : Linear_certificate.cert) =
  let nodes = Hashtbl.create 16 in
  let rec collect (cert : Linear_certificate.cert) =
    if not (Hashtbl.mem nodes cert.id) then begin
      Hashtbl.add nodes cert.id cert;
      match cert.step with
      | Combination (parts, _) -> List.iter (fun (_, part) -> collect part) parts
      | Tightened (_, part) -> collect part
      | Hypothesis _ -> ()
    end in
  collect root;
  let weight = Hashtbl.create 16 and given = Hashtbl.create 8 in
  Hashtbl.replace weight root.id Z.one;
  let ids = List.sort (fun a b -> compare b a) (Hashtbl.fold (fun id _ acc -> id :: acc) nodes []) in
  let current table key = Option.value ~default:Z.zero (Hashtbl.find_opt table key) in
  let rec go = function
    | [] -> Some given
    | id :: rest ->
        let w = current weight id in
        let cert : Linear_certificate.cert = Hashtbl.find nodes id in
        if Z.is_zero w then go rest
        else match cert.step with
          | Hypothesis i -> Hashtbl.replace given i (Z.add w (current given i)); go rest
          | Tightened _ -> None
          | Combination (_, slack) when not (Z.is_zero slack) -> None
          | Combination (parts, _) ->
              if List.exists (fun (_, (part : Linear_certificate.cert)) -> part.id >= id) parts then None
              else begin
                List.iter (fun (k, (part : Linear_certificate.cert)) ->
                    Hashtbl.replace weight part.id (Z.add (Z.mul k w) (current weight part.id))) parts;
                go rest
              end in
  go ids

(** [⊢ a ⋈ b] from facts at the carrier, each taken the given positive
    number of times, whose sum is the comparison up to a nonnegative
    constant, which [0 ≤ 1] or [0 < 1] supplies. A sum that is not the
    comparison so fails. *)
let sum_towards st c rel a b taken =
  let _, pa = Ring.normalise c.n a and _, pb = Ring.normalise c.n b in
  let d = Ring.difference_of pa pb in
  let pg = positive d and qg = negative d in
  let zero = Ring.render c.n Ring.zero in
  let start = normalise st c Le (inst st c Le_refl [ zero ]) in
  let sum = List.fold_left (fun acc (k, f) -> add st c acc (scale st c k f)) start taken in
  let excess = Ring.difference_of (Ring.difference_of sum.p sum.q) d in
  if List.exists (fun (t : Ring.mterm) -> not (List.is_empty t.m)) (terms excess) then fail "the sum is not the comparison";
  let k = constant_of excess in
  if Z.is_negative k then fail "the sum exceeds the comparison";
  let sum =
    if Z.is_zero k then sum
    else if rel = Lt && sum.rel = Le then add st c sum (scale st c k (normalise st c Lt (inst st c Zero_less_one [])))
    else add st c sum (scale st c k (normalise st c Le (inst st c Zero_le_one []))) in
  if sum.p <> pg || sum.q <> qg || (rel = Lt && sum.rel = Le) then fail "the sum is not the comparison";
  let th = if rel = Le && sum.rel = Lt then
      modus_ponens (inst st c Less_le [ Ring.render c.n pg; Ring.render c.n qg ]) sum.th else sum.th in
  let common = Ring.difference_of pa pg in
  let th = if List.is_empty (terms common) then th else mono st c rel (Ring.render c.n common) th in
  let l, r = match conclusion th with Application (Application (_, l, _), r, _) -> (l, r) | Variable _ | Constant _ | Application _ | Abstraction _ -> internal "not a comparison" in
  rewrite_sides th (towards c (Ring.normalise c.n l) a) (towards c (Ring.normalise c.n r) b)

(** [⊢ a ⋈ b] as a sum of the branch's facts at the carrier. *)
let direct st br c rel a b =
  let _, pa = Ring.normalise c.n a and _, pb = Ring.normalise c.n b in
  let d = Ring.difference_of pa pb in
  let pg = positive d and qg = negative d in
  let facts = List.filter_map (fun (c', f) -> if c' == c then Some f else None) br.facts in
  (* The negated goal, [b < a] or [b ≤ a], needs no theorem: it is only
     searched with, never replayed. *)
  let negated = constraint_of c { th = truth; rel = (if rel = Le then Lt else Le); p = qg; q = pg } in
  let index = List.length facts in
  let certificate = match exact_arithmetic st.env.control (fun () ->
      Fourier_motzkin.refute ~step:(fun () -> Search_control.step st.env.control) ~integer:false
        (List.map (constraint_of c) facts @ [ negated ])) with
    | Refuted certificate -> certificate
    | Exhausted -> fail "found no contradiction"
    | Gave_up reason -> fail "Fourier–Motzkin elimination gave up: %s" reason in
  let times = match multiplicities certificate with
    | Some times -> times
    | None -> fail "the certificate cannot be read as a sum" in
  (* A refutation's multipliers matter only up to a common positive factor:
     the elimination may reach the same contradiction with every multiplier
     doubled, as it does when it eliminates a variable of coefficient two
     first, and the sum divided by their common divisor is a refutation too,
     its constant divided with them. *)
  let common = Hashtbl.fold (fun _ k g -> Z.gcd g k) times Z.zero in
  if Z.compare common Z.one > 0 then
    Hashtbl.filter_map_inplace (fun _ k -> Z.quotient_exact k common) times;
  if not (Option.fold ~none:false ~some:Z.is_one (Hashtbl.find_opt times index)) then
    fail "the goal is not a sum of the hypotheses";
  sum_towards st c rel a b (List.filter_map (fun (i, f) ->
      match Hashtbl.find_opt times i with
      | Some k when Z.sign k > 0 -> Some (k, f)
      | _ -> None) (List.mapi (fun i f -> (i, f)) facts))

(** The first disjunctive hypothesis of a branch, and the branch without it. *)
let next_disjunction br =
  let rec find before = function
    | [] -> None
    | Disjunction th :: after -> Some (th, { br with items = List.rev_append before after })
    | (Implication _ | Not_both _ | Distinct _) as item :: after -> find (item :: before) after in
  find [] br.items

(** [⊢ a ⋈ b] as a sum of the branch's facts, or else, in each case of its
    disjunctive hypotheses in turn, as a sum of the facts of that case, as
    [|x| + |y| ≤ w] is from [abs_cases] for [x] and for [y] and bounds on
    [±x] and [±y]. Cases on a hypothesis need no law of the carrier, so
    this proves, within intuitionistic logic, comparisons over an order that
    does not decide them, such as that of an arbitrary linearly ordered
    ring. A case whose facts contradict themselves is refuted instead. *)
let direct_by_cases st br c rel a b =
  let goal = if rel = Le then le c a b else less c a b in
  let rec within br =
    try direct st br c rel a b with (Refusal.Refused _ | Unavailable) as failure ->
      match next_disjunction br with
      | Some (th, rest) -> split rest th
      | None ->
          (try contradiction goal (refute st br)
           with Refusal.Refused _ | Unavailable | Solvable _ -> raise failure)
  and split rest th =
    if rest.depth >= maximum_depth then fail "gave up after %d nested case splits" maximum_depth;
    let left, right = destruct_disjunction (conclusion th) in
    let case hypothesis = match with_hyps st { rest with depth = rest.depth + 1 } [ assumption hypothesis ] with
      | br -> within br
      | exception Closed refutation -> contradiction goal refutation in
    disj_cases th (case left) (case right) in
  try direct st br c rel a b with (Refusal.Refused _ | Unavailable) as failure ->
    match next_disjunction br with
    | None -> raise failure
    | Some (th, rest) ->
        (try split rest th with Refusal.Refused _ | Unavailable | Solvable _ -> raise failure)

(** [⊢ a ⋈ b] as a sum of the branch's facts at the carrier, case by case
    ({!direct_by_cases}), where deciding it by cases would rest it on a
    split above their grade, as a classical totality law is above an ordered
    ring's own laws; [None] where the split adds nothing to their grade, or
    the comparison is no such sum. *)
let sum_below_split st br c rel a b =
  let held = List.fold_left (fun world (c', f) -> if c' == c then World.join world (Tactics.support f.th) else world)
      World.intuitionistic br.facts in
  if World.leq (Tactics.support (snd (law st c Split))) held then None
  else try Some (direct_by_cases st br c rel a b)
    with Refusal.Refused _ | Unavailable | Solvable _ -> None

(** Prove the goal under the branch's hypotheses: its connectives are
    introduced, and a comparison, equation or disjunction is decided by
    cases on its comparisons, the case against it refuted. *)
let rec prove st br goal =
  Search_control.step st.env.control;
  if alpha_equal goal truth_term then truth
  else if alpha_equal goal falsity_term then refute st br
  else if is_conjunction goal then
    let a, b = destruct_conjunction goal in
    conj (prove st br a) (prove st br b)
  else if is_implication goal then
    let a, b = destruct_implication goal in
    discharge a (prove_under st br [ assumption a ] b)
  else if is_negation goal then
    let a = destruct_negation goal in
    not_intro (discharge a (refute_with st br [ assumption a ]))
  else if is_forall goal then
    (* The bound variable is introduced fresh for everything the proof of
       the body may rest on, so that it can be generalised: the branch's
       held propositions and linear facts, and the hypotheses of each, as
       a chained fact derived under an assumption carries that assumption,
       and the variables the goal's context fixes. A variable of the same
       name free there is another variable, and capturing it would identify
       the two. *)
    let v, body = destruct_forall goal in
    let avoid = st.goal.ctx @ free_variables_of_list (goal
        :: List.concat_map (fun (t, th) -> t :: hypotheses th) br.held
        @ List.concat_map (fun (_, f) -> conclusion f.th :: hypotheses f.th) br.facts) in
    let v' = variant avoid v in
    generalise v' (prove st br (substitute [ (v', to_variable v) ] body))
  else if is_disjunction goal then
    let a, b = destruct_disjunction goal in
    if decidable st a then
      disj_cases (excluded st a) (left_disjunction (assumption a) b) (right_disjunction a (prove_under st br [ assumption (make_negation a) ] b))
    else if decidable st b then
      disj_cases (excluded st b) (right_disjunction a (assumption b)) (left_disjunction (prove_under st br [ assumption (make_negation b) ] a) b)
    else
      (* Neither disjunct is decided by cases: each is tried alone, and the
         second without the first, which its reading has dropped. *)
      (try left_disjunction (prove st br a) b with
       | Refusal.Refused _ | Solvable _ | Unavailable ->
           right_disjunction a (prove st (drop st br "a disjunct of the goal not decided by cases" a) b))
  else
    match as_equation goal with
    | Some (a, b) when type_equal (type_of a) prop_type ->
        implication_antisymmetry_rule (prove st br (make_implication (a, b))) (prove st br (make_implication (b, a)))
    | _ ->
        match order_less_definition st goal with
        | Some definition -> equality_modus_ponens (sym definition) (prove st br (right_side (conclusion definition)))
        | None ->
        match literal st goal with
        | Some (c, Equal, x, y) when available st c Antisym ->
            let decide () =
              modus_ponens
                (modus_ponens (inst st c Antisym [ x; y ])
                  (prove st br (le c x y)))
                (prove st br (le c y x)) in
            if st.policy.integers = Generated_decisions &&
                alpha_equal goal st.statement
            then with_generated_target_decision st decide
            else decide ()
        | Some (c, Less_eq, x, y) when available st c Split ->
            let decide () =
              let refute_negative () =
                refute_with st br [ assumption (less c y x) ] in
              let refutation =
                if generated_positive_decision st goal then
                  with_generated_refutation_branches st refute_negative
                else refute_negative () in
              disj_cases (inst st c Split [ x; y ]) (assumption goal)
                (contradiction goal refutation) in
            (match sum_below_split st br c Le x y with Some th -> th | None -> decide ())
        | Some (c, Less_than, x, y) when available st c Split ->
            let decide () =
              let refute_negative () =
                refute_with st br [ assumption (le c y x) ] in
              let refutation =
                if generated_positive_decision st goal then
                  with_generated_refutation_branches st refute_negative
                else refute_negative () in
              disj_cases (inst st c Split [ y; x ])
                (contradiction goal refutation)
                (assumption goal) in
            (match sum_below_split st br c Lt x y with Some th -> th | None -> decide ())
        | Some (c, Less_eq, x, y) when complemented st c ->
            (* x ≤ y is ¬y ≺ x, proved by refuting y ≺ x where it is not a
               sum of the hypotheses. *)
            (try direct st br c Le x y with Refusal.Refused _ | Unavailable ->
               let reverse = less c y x in
               equality_modus_ponens (sym (inst st c Le_not_less_iff [ x; y ]))
                 (not_intro (discharge reverse (refute_with st br [ assumption reverse ]))))
        | Some (c, ((Less_eq | Less_than) as kind), x, y) ->
            (try direct_by_cases st br c (if kind = Less_eq then Le else Lt) x y
             with Refusal.Refused _ | Unavailable | Solvable _ ->
               let reason =
                 if kind = Less_than && Option.is_some c.order_less then
                   "the goal, a strict comparison of a pseudo-order, which is proved only as a sum of the hypotheses: \
                    to refute its negation would be Markov's principle"
                 else "the goal, whose negation is not decided by cases" in
               contradiction goal (refute st (drop st br reason goal)))
        | Some (_, Equal, _, _) -> contradiction goal (refute st (drop st br "the goal, whose negation is not decided by cases" goal))
        | None ->
            let reason = match refused_comparison st goal with
              | Some reason -> "the goal, as " ^ reason
              | None -> "the goal, which is not linear arithmetic" in
            contradiction goal (refute st (drop st br reason goal))

and prove_under st br hyps goal = match with_hyps st br hyps with
  | br' -> prove st br' goal
  | exception Closed th -> contradiction goal th

(** What a generic fact is read against: the constants of the goal and the
    chained facts, and the type variables the goal fixes. *)
type targets = { constants : term list; tyvars : simple_type list }

(** The constants of a term, each at the type it takes there, added to
    [acc] in the order they are first met. Each node of the term is visited
    once, charged ({!Term_nodes.visit}), so that a shared subterm costs
    one visit. *)
let term_constants acc t =
  let found = ref acc in
  Term_nodes.visit (function
      | Constant _ as c -> if not (List.exists (alpha_equal c) !found) then found := c :: !found
      | Application _ | Abstraction _ | Variable _ -> ()) [t];
  !found

(** A class-generic fact chained into the proof, as [pi_positive] is stated
    for every complete ordered field and cited at ℝ, read at the carriers the
    goal and the other facts take its operations at: each type at which a
    constant of the fact occurs there, at the place the fact's carrier
    takes in it, with the dictionaries that resolve at that type.  A fact
    with no leading dictionary, or none at the goal's carriers, is read as
    it is. *)
let at_carriers st targets th =
  match as_forall (conclusion th) with
  | Some (v, _) when st.env.is_class (type_of v) -> (
      match as_type (type_of v) with
      | Some (_, [ carrier ]) when is_type_variable carrier && not (List.exists (type_equal carrier) targets.tyvars) ->
          let generic = term_constants [] (snd (strip_forall (conclusion th))) in
          let mentions c = List.exists (type_equal carrier) (type_variables (type_of c)) in
          let carriers = List.fold_left (fun acc c ->
              if not (mentions c) then acc
              else
                let name = fst (destruct_constant c) in
                List.fold_left (fun acc t ->
                    if fst (destruct_constant t) <> name then acc
                    else match type_match_opt (type_of c) (type_of t) [] with
                      | Some theta ->
                          let ty = substitute_types theta carrier in
                          if type_equal ty carrier || List.exists (type_equal ty) acc then acc else acc @ [ ty ]
                      | None -> acc) acc targets.constants) [] generic in
          (match List.filter_map (fun ty ->
               Algebra_laws.specialise ~resolve:st.env.resolve ~is_class:st.env.is_class
                 ~dictionaries:st.env.dictionaries ~scope:st.scope ty th) carriers with
           | [] -> [ th ]
           | instances -> instances)
      | Some _ -> [ th ]
      | None -> [ th ])
  | Some _ -> [ th ]
  | None -> [ th ]

(** Goal-local preparation shared by a Fourier attempt and its omega
    fallback. Normalisers, established carrier laws and folded closed terms
    remain tied to this exact environment, grade and variable scope. *)
type prepared = { state : state; statement : thm; hypotheses : thm list }

let prepare ?proposal ?fallback_proposal ?(cliffs = ref []) ?(rational = Elimination_first) ~mode
    (env : environment) chained (goal : Tactics.goal) =
  let name = match mode with Fourier -> "arith" | Omega -> "omega" in
  List.iter (Tactics.admit name goal) chained;
  (* Canonicalise class dictionaries once, before either solver reads the
     facts. Keep the arithmetic operations, including numerals, unreduced. *)
  let canonical = Rewrite.ground_dictionaries_conversion env.dictionaries in
  let statement = canonical goal.w in
  let scope = Tactics.goal_scope goal in
  let state = { mode; policy = {rationals = rational; integers = Exact_only};
                generated_target_decision = false;
                generated_refutation_branch = false;
                proposal; fallback_proposal; native_used = false; cliffs;
                env; goal; statement = right_side (conclusion statement); scope;
                simp = Simp.with_control env.simplifier env.control; carriers = []; notes = [];
                refused = []; sources = 0; inverses = []; fold = Evaluation.fold_conversion env goal } in
  let targets =
    let terms = goal.w :: List.map conclusion chained in
    { constants = List.fold_left term_constants [] terms;
      tyvars = List.concat_map term_type_variables (goal.w :: goal.ctx) } in
  let chained = List.concat_map (at_carriers state targets) chained in
  { state; statement; hypotheses = List.map (conversion_rule canonical) chained }

exception Atom_preparation_refused of string

exception Lacking_law of string

(* A replay's action, a law that the carrier does not supply refused as
   [Lacking_law], named as the notes of the laws looked up name it. *)
let with_laws st action =
  try action () with
  | Unavailable ->
      raise (Lacking_law (if List.is_empty st.notes then "none of the laws visible here gives it"
                          else String.concat "; " (rendered st)))

type preparation_refusal = Unsupported of string | Lacking_laws of string

let refuse_atom fmt = Printf.ksprintf (fun message -> raise (Atom_preparation_refused message)) fmt

let same_constraint (left : Linear_form.constraint_) (right : Linear_form.constraint_) =
  left.strict = right.strict && Linear_form.equal left.form right.form

let quote_positive_atom st ~context atom =
  let source = Kernel.assume ~context:(Context.of_terms context) atom in
  if not (Signature.admits st.env.signature source) then
    refuse_atom "an arithmetic atom refers to declarations outside the receiving signature";
  if not (World.leq (grade source) st.goal.bound) then
    refuse_atom "an arithmetic atom exceeds the receiving grade";
  match literal st atom with
  | Some (c, Less_eq, _, _) -> c, normalise st c Le source, source
  | Some (c, Less_than, _, _) -> c, normalise st c Lt source, source
  | Some (_, Equal, _, _) ->
      refuse_atom "an equality is not a single linear-arithmetic constraint"
  | None ->
      refuse_atom "the term is not a supported linear-arithmetic atom"

let prepare_atoms environment ~context ~bound atoms =
  Mechanism_usage.(note_engine Linear_arithmetic);
  Proof_trace.span Proof_trace.Phase "arith atom preparation" @@ fun () ->
  Algebra_laws.protect_callbacks environment @@ fun env ->
  try
    let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
    ignore (Proof_state.start env.signature goal);
    let seen_indices = Hashtbl.create (List.length atoms) in
    let seen_atoms = ref [] in
    List.iter (fun (index, atom) ->
        Search_control.step env.control;
        if index < 0 then refuse_atom "an arithmetic atom has a negative global identifier";
        if Hashtbl.mem seen_indices index then refuse_atom "two arithmetic atoms have the same global identifier";
        if List.exists (alpha_equal atom) !seen_atoms then refuse_atom "one arithmetic atom has two global identifiers";
        Hashtbl.add seen_indices index ();
        seen_atoms := atom :: !seen_atoms) atoms;
    if List.is_empty atoms then refuse_atom "no arithmetic atoms were supplied";
    let st = (prepare ~mode:Fourier env [] goal).state in
    let carrier = ref None in
    let entries = List.map (fun (index, atom) ->
        Search_control.step env.control;
        let actual, fact, source = quote_positive_atom st ~context:goal.ctx atom in
        (match !carrier with
         | None -> carrier := Some actual
         | Some first when type_equal first.ty actual.ty -> ()
         | Some _ -> refuse_atom "arithmetic atoms use more than one carrier");
        {index; atom; constraint_ = constraint_of actual fact; source}) atoms in
    let actual = Internal_error.expected "a carrier for the linear problem" !carrier in
    let unknowns = ref [] in
    Algebra_terms.Monomials.iter (fun monomial index ->
        let term = Ring.render actual.n (Ring.polynomial [{Ring.c = Z.one; m = monomial}]) in
        unknowns := (index, term) :: !unknowns) actual.unknowns;
    let unknowns = List.sort (fun (left, _) (right, _) -> Int.compare left right) !unknowns in
    Ok {environment; context = goal.ctx; bound; entries;
        variables = Algebra_terms.Monomials.length actual.unknowns; unknown_terms = unknowns;
        discrete = integer st actual; complements = available st actual Split}
  with
  | Atom_preparation_refused message -> Error (Unsupported ("arith: " ^ message))
  | Unavailable -> Error (Lacking_laws "arith: the carrier lacks a law needed to quote its atoms")
  | Refusal.Refused {origin = Not_applicable | Grade_exceeded; reason = message} ->
      Error (Unsupported (if String.starts_with ~prefix:"arith: " message then message else "arith: " ^ message))

let refusal_reason = function Unsupported reason | Lacking_laws reason -> reason

(** The divisibility relation [R] of the carrier and its law: a registered
    law [∀d n. R d n ⇔ n mod d = 0] at or below [bound], read by its shape,
    with [mod] the carrier's remainder and [0] its zero; [R] is the law's,
    its dictionaries applied. The law comes with its universals opened, and
    the variables [d] and [n] they open to. *)
let divisibility c ~bound =
  match c.mod_f with
  | None -> None
  | Some mod_f ->
      let zero z = match Ring.normalise c.n z with
        | _, p -> List.is_empty (terms p)
        | exception Refusal.Refused _ -> false in
      let index v vars = List.find_index (alpha_equal v) vars in
      (* The relation of a law of the shape, and the positions of [d] and
         [n] among its universals, read without opening it. *)
      let shape vars body =
        match[@warning "-4"] destruct_equation body with
        | exception Refusal.Refused _ -> None
        | Application (Application (r, d, _), n, _), test when type_equal (type_of test) prop_type ->
            (match[@warning "-4"] as_equation test, index d vars, index n vars with
             | Some (Application (Application (m, n', _), d', _), z), Some i, Some j
               when i <> j && alpha_equal m mod_f && alpha_equal n n' && alpha_equal d d'
                    && not (List.exists (fun v -> is_free_in v r) vars) && zero z -> Some (r, i, j)
             | _ -> None)
        | _ -> None in
      let divides (_, th) =
        if not (World.leq (Tactics.support th) bound) then None
        else
          let vars, body = strip_forall (conclusion th) in
          Option.bind (shape vars body) (fun (r, i, j) ->
              match Logic.specialise_all_variables [] th with
              | exception Refusal.Refused _ -> None
              | opened_vars, opened -> Some (r, (opened, List.nth opened_vars i, List.nth opened_vars j))) in
      List.find_map divides (Lazy.force c.registered)

(** [⊢ R k x ⇔ x mod k = 0] at a test [R k x] of the divisibility relation
    of the carrier of [k] ({!divisibility}), at the state's bound. *)
let divisibility_instance st test =
  match[@warning "-4"] test with
  | Application (Application (r, k, _), x, _) ->
      (match carrier st (type_of k) with
       | Some c ->
           Option.bind (divisibility c ~bound:st.goal.bound) (fun (relation, (law, d, n)) ->
               if alpha_equal relation r then
                 Some (instantiate_theorem [ (k, to_variable d); (x, to_variable n) ] law)
               else None)
       | None -> None)
  | _ -> None

(** The integer cast [c] and the floor [f] of the carrier and their law: a
    registered law [∀x. c (f x) ≤ x ∧ x < c (f x + 1)] at or below the
    state's bound, read by its shape, with [≤] and [<] the carrier's
    comparisons and [+] and [1] those of the carrier of [f x], another
    ordered carrier; [c] and [f] are the law's, their dictionaries applied.
    The law comes with its universal opened, and the variable [x] it opens
    to. *)
let floor_reading st c =
  let unit c' t = match Ring.normalise c'.n t with
    | _, p -> (match terms p with [ { Ring.c = k; m = [] } ] -> Z.equal k Z.one | _ -> false)
    | exception Refusal.Refused _ -> false in
  let shape x body =
    let below, above = destruct_conjunction body in
    match[@warning "-4"] below, above with
    | Application (Application (le_f, Application (cast, (Application (floor, x', _) as part), _), _), x'', _),
      Application (Application (less_f, x''', _), Application (cast', Application (Application (add_f, part', _), one, _), _), _)
      when alpha_equal le_f c.le_f && alpha_equal less_f c.less_f && List.for_all (alpha_equal x) [ x'; x''; x''' ]
           && alpha_equal cast cast' && alpha_equal part part' && not (is_free_in x cast || is_free_in x floor) ->
        (match carrier st (type_of part) with
         | Some c' when not (type_equal c'.ty c.ty) && alpha_equal add_f c'.add_f && unit c' one -> Some (cast, floor)
         | Some _ | None -> None)
    | _ -> None in
  let read (_, th) =
    if not (World.leq (Tactics.support th) st.goal.bound) then None
    else match strip_forall (conclusion th) with
      | [ x ], body when is_conjunction body ->
          Option.bind (shape x body) (fun (cast, floor) ->
              match Logic.specialise_all_variables [] th with
              | [ x ], opened -> Some (cast, floor, (opened, x))
              | _ -> None
              | exception Refusal.Refused _ -> None)
      | _ -> None in
  List.find_map read (Lazy.force c.registered)

(** [⊢ c (f x) ≤ x ∧ x < c (f x + 1)] at an integer part [f x], the
    instance of the floor law of the carrier of [x] ({!floor_reading}). *)
let floor_instance st part =
  match[@warning "-4"] part with
  | Application (floor, x, _) ->
      (match carrier st (type_of x) with
       | Some c ->
           Option.bind (floor_reading st c) (fun (_, floor', (law, v)) ->
               if alpha_equal floor floor' then Some (instantiate_theorem [ (x, to_variable v) ] law) else None)
       | None -> None)
  | _ -> None

(** The integer test [P] of the carrier and its law: a registered law
    [∀x. P x ⇔ c (f x) = x] at or below the state's bound, read by its
    shape, for the integer cast [c] and the floor [f] of the carrier's floor
    law ({!floor_reading}); [P] is the law's, its dictionaries applied. The
    law comes with its universal opened, and the variable [x] it opens to. *)
let integral_reading st c (cast, floor) =
  let shape x body =
    match[@warning "-4"] destruct_equation body with
    | exception Refusal.Refused _ -> None
    | Application (test, x', _), equation when type_equal (type_of equation) prop_type ->
        (match[@warning "-4"] as_equation equation with
         | Some (Application (cast', Application (floor', x'', _), _), x''')
           when List.for_all (alpha_equal x) [ x'; x''; x''' ] && alpha_equal cast cast' && alpha_equal floor floor'
                && not (is_free_in x test) -> Some test
         | _ -> None)
    | _ -> None in
  let read (_, th) =
    if not (World.leq (Tactics.support th) st.goal.bound) then None
    else match strip_forall (conclusion th) with
      | [ x ], body ->
          Option.bind (shape x body) (fun test ->
              match Logic.specialise_all_variables [] th with
              | [ x ], opened -> Some (test, (opened, x))
              | _ -> None
              | exception Refusal.Refused _ -> None)
      | _ -> None in
  List.find_map read (Lazy.force c.registered)

(** [⊢ P x ⇔ c (f x) = x] at a test [P x] of the integer test of the carrier
    of [x] ({!integral_reading}). *)
let integral_instance st test =
  match[@warning "-4"] test with
  | Application (p, x, _) ->
      (match carrier st (type_of x) with
       | Some c ->
           Option.bind (floor_reading st c) (fun (cast, floor, _) ->
               Option.bind (integral_reading st c (cast, floor)) (fun (p', (law, v)) ->
                   if alpha_equal p p' then Some (instantiate_theorem [ (x, to_variable v) ] law) else None))
       | None -> None)
  | _ -> None

(** [⊢ c s = r] for the cast [c] of the floor law of the carrier [c]
    ({!floor_reading}) at a term [s] of its integers: the cast distributed
    over the sums, differences, negations and products of [s], and taken
    to its zero, one and numerals, by the laws [c (a + b) = c a + c b],
    [c (a - b) = c a - c b], [c (-a) = -c a], [c (a ⋅ b) = c a ⋅ c b],
    [c 0 = 0], [c 1 = 1] and [c (numeral k) = numeral k], each found by its
    statement among the laws registered at the carrier; the cast of any
    other term is left as it is. [Unavailable] where a law the term needs
    is not had, which is noted. *)
let distribute_cast st c cast s =
  let integers, _ = destruct_function_type (type_of cast) in
  let c' = match carrier st integers with Some c' -> c' | None -> raise Unavailable in
  let at t = make_application (cast, t) in
  let a = make_variable ("arith_a", integers) and b = make_variable ("arith_b", integers) in
  (* The law [statement] over [vars], at [arguments]. *)
  let law vars statement arguments =
    match establish st c [] statement with
    | Some th -> instantiate_theorem (List.combine arguments (List.map to_variable vars)) th
    | None | exception Refusal.Refused _ ->
        note st (Printf.sprintf "%s has no law %s from the [algebra] laws visible here"
                   (st.env.show_type c.ty) (st.env.show statement));
        raise Unavailable in
  let numeral ty = operation st (operations ^ "numeral") 2 ty in
  let negations = match Ring.negation c'.n, Ring.negation c.n with
    | Some (negate', subtract'), Some (negate, subtract) -> Some ((negate', negate), (subtract', subtract))
    | _ -> None in
  let rec push s =
    (* A binary operation [op'] of the integers that the cast takes to [op]. *)
    let binary op' op =
      Option.map (fun (x, y) ->
          let distributed = law [ a; b ] (make_equation (at (make_applications (op', [ a; b ])),
                                                         make_applications (op, [ at a; at b ]))) [ x; y ] in
          transitivity distributed (application_congruence (apply_to_term op (push x)) (push y)))
        (Algebra_terms.app2 op' s) in
    let constant value' value =
      if alpha_equal s value' then Some (law [] (make_equation (at value', value)) []) else None in
    let found = List.find_map (fun read -> read ()) [
        (fun () -> binary c'.add_f c.add_f);
        (fun () -> Option.bind negations (fun (_, (subtract', subtract)) -> binary subtract' subtract));
        (fun () -> Option.bind negations (fun ((negate', negate), _) ->
             Option.map (fun x ->
                 let distributed = law [ a ] (make_equation (at (make_application (negate', a)),
                                                             make_application (negate, at a))) [ x ] in
                 transitivity distributed (apply_to_term negate (push x)))
               (Algebra_terms.app1 negate' s)));
        (fun () -> match c'.mul_f, c.mul_f with
           | Some multiply', Some multiply -> binary multiply' multiply
           | _ -> None);
        (fun () -> constant (Ring.render c'.n Ring.zero) (Ring.render c.n Ring.zero));
        (fun () -> match c'.one, c.one with
           | Some one', Some one -> constant one' one
           | _ -> None);
        (fun () -> match numeral c'.ty, numeral c.ty with
           | Some numeral', Some numeral ->
               Option.map (fun k ->
                   let digits = make_variable ("arith_k", type_of k) in
                   law [ digits ] (make_equation (at (make_application (numeral', digits)),
                                                  make_application (numeral, digits))) [ k ])
                 (Algebra_terms.app1 numeral' s)
           | _ -> None) ] in
    match found with
    | Some th -> th
    | None -> reflexive (at s) in
  push s

let decide_atom environment ~context ~bound atom =
  Mechanism_usage.(note_engine Linear_arithmetic);
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context atom in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  let decide atom =
    if not (decidable st atom) then None
    else match excluded st atom with
      | decision -> Some decision
      | exception Unavailable -> None in
  match decide atom with
  | Some _ as decided -> decided
  | None ->
      (* A test of divisibility is decided as the equation of its remainder
         that its law equates it with. *)
      Option.bind (divisibility_instance st atom) (fun law ->
          let remainder = right_side (conclusion law) in
          Option.map (fun cases ->
              let held = equality_modus_ponens (sym law) (assumption remainder) in
              let denial = make_negation remainder in
              let denied = not_intro (discharge atom
                  (modus_ponens (not_elim (assumption denial)) (equality_modus_ponens law (assumption atom)))) in
              disj_cases cases (left_disjunction held (make_negation atom)) (right_disjunction atom denied))
            (decide remainder))

type order_laws = { at_most : term; reflexive : term -> thm; antisymmetric : term -> term -> thm }

let order_laws environment ~context ~bound ty =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  match carrier st ty with
  | None -> None
  | Some c ->
      match law st c Le_refl, law st c Antisym with
      | exception Unavailable -> None
      | reflexivity, antisymmetry ->
          (* The laws are proved once, here, and only instantiated after:
             nothing the callbacks guard is kept. *)
          let at (vars, th) args = instantiate_theorem (List.combine args (List.map to_variable vars)) th in
          Some { at_most = c.le_f; reflexive = (fun x -> at reflexivity [ x ]);
                 antisymmetric = (fun x y -> at antisymmetry [ x; y ]) }

let nonnegative environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  List.filter_map (fun term ->
      Search_control.step env.control;
      match carrier st (type_of term) with
      | Some c when Ring.natural c.n ->
          (match inst st c Zero_le [ term ] with
           | th ->
               let zero = towards c (Ring.normalise c.n zero_term) (Ring.render c.n Ring.zero) in
               Some (rewrite_sides th zero (reflexive term))
           | exception Unavailable -> None)
      | _ -> None) terms

let truncated_differences environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  List.filter_map (fun term ->
      Search_control.step env.control;
      match carrier st (type_of term), term with
      | Some ({ sub_f = Some sub_f; _ } as c), Application (Application (f, x, _), y, _)
        when Ring.natural c.n && alpha_equal f sub_f ->
          (match
             let zero = towards c (Ring.normalise c.n zero_term) (Ring.render c.n Ring.zero) in
             let below = assumption (le c x y) and above = assumption (less c y x) in
             let vanishing = rewrite_sides (modus_ponens (inst st c Sub_le [ x; y ]) below) (reflexive term) zero in
             let restoring = modus_ponens (inst st c Sub_add [ x; y ]) (modus_ponens (inst st c Less_le [ y; x ]) above) in
             let left = conj below vanishing and right = conj above restoring in
             disj_cases (inst st c Split [ x; y ])
               (left_disjunction left (conclusion right)) (right_disjunction (conclusion left) right)
           with
           | th -> Some th
           | exception Unavailable -> None)
      | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> None) terms

let quotient_laws environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  let law prove = match prove () with
    | th -> [ th ]
    | exception (Unavailable | Refusal.Refused _) -> [] in
  List.concat_map (fun term ->
      Search_control.step env.control;
      match carrier st (type_of term) with
      | Some ({ mul_f = Some mul_f; inv_f = Some inv_f; _ } as c) ->
          (match denominator inv_f c.fraction_f term with
           | None -> []
           | Some (_, n, d) ->
               match law (fun () -> numeral_inverse ~evaluate:true st c mul_f d) with
               | [ Some inverse ] -> law (fun () -> cancelled_denominator st c mul_f inverse n d)
               | _ ->
                   let zero = Ring.render c.n Ring.zero in
                   let vanishing = make_equation (d, zero) in
                   let nonzero = make_negation vanishing in
                   let specified = law (fun () ->
                       let inverse = modus_ponens (inst st c Mul_inverse [ d ]) (assumption nonzero) in
                       discharge nonzero (cancelled_denominator st c mul_f inverse n d)) in
                   (* At [d = 0] the inverse is [0⁻¹ = 0], and so is [n / d]. *)
                   let convention = law (fun () ->
                       let at_zero = sym (apply_to_term inv_f (assumption vanishing)) in
                       let inverse = transitivity (sym at_zero) (inst st c Inverse_zero []) in
                       let value = match n with
                         | None -> inverse
                         | Some n ->
                             let product = transitivity (inst st c Fraction_eq [ n; d ])
                                 (apply_to_term (make_application (mul_f, n)) inverse) in
                             transitivity product (towards c (Ring.normalise c.n (right_side (conclusion product))) zero) in
                       discharge vanishing value) in
                   specified @ convention)
      | _ -> []) terms

let negated_products environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  List.filter_map (fun term ->
      Search_control.step env.control;
      match carrier st (type_of term), term with
      | Some ({ mul_f = Some mul_f; _ } as c), Application (Application (f, x, _), y, _) when alpha_equal f mul_f ->
          (match Ring.negation c.n with
           | None -> None
           | Some (negate, _) ->
               let negated t = match t with
                 | Application (n, z, _) when alpha_equal n negate -> Some z
                 | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
               let product a b = make_application (make_application (mul_f, a), b) in
               let target = match negated x, negated y with
                 | Some a, Some b -> Some (product a b)
                 | Some a, None -> Some (make_application (negate, product a y))
                 | None, Some b -> Some (make_application (negate, product x b))
                 | None, None -> None in
               Option.bind target (fun target ->
                   match Ring.normalise c.n term, Ring.normalise c.n target with
                   | (left, p), (right, q) when p = q -> Some (transitivity left (sym right))
                   | _ -> None
                   | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None))
      | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> None) terms

let division_laws environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  List.concat_map (fun term ->
      Search_control.step env.control;
      match carrier st (type_of term), term with
      | Some ({ div_f = Some div_f; mod_f = Some mod_f; _ } as c), Application (Application (op, n, _), d, _)
        when alpha_equal op div_f || alpha_equal op mod_f ->
          (* A law the carrier lacks is shown as its instance. *)
          let shown key = match statement st c key with
            | vars, statement, _ ->
                st.env.show (substitute (List.combine [ n; d ] (List.map to_variable vars)) statement)
            | exception (Unavailable | Refusal.Refused _) -> "a law of division at " ^ st.env.show term in
          let law key = match inst st c key [ n; d ] with
            | th -> Either.Left th
            | exception (Unavailable | Refusal.Refused _) -> Either.Right (shown key) in
          let negative = if Ring.natural c.n then [] else [ Mod_nonneg_negative; Mod_less_negative ] in
          List.map law ([ Div_mod; Mod_nonneg; Mod_less ] @ negative)
      | _, (Variable _ | Constant _ | Application _ | Abstraction _) -> []) terms
  |> List.partition_map Fun.id

(** The absolute value at a carrier, read from the laws it registers by
    their statements: the operation [f] of the two rules [0 ≤ x ⇒ f x = x]
    and [x ≤ 0 ⇒ f x = -x], whatever the library names it. Each side is
    compared by the carrier's normaliser, so a law may state its zero and
    negation through its own dictionaries. *)
let absolute_value c negate =
  let polynomial t = match Ring.normalise c.n t with
    | _, p -> Some p
    | exception Refusal.Refused _ -> None in
  let same x y = match polynomial x, polynomial y with
    | Some p, Some q -> p = q
    | _ -> false in
  let zero t = polynomial t = Some Ring.zero in
  let case rule =
    match strip_applications rule.trigger with
    | head, (_ :: _ as arguments) ->
        let x = List.nth arguments (List.length arguments - 1) in
        let f = make_applications (head, List.take (List.length arguments - 1) arguments) in
        let law = conclusion rule.law in
        if not (is_variable x && is_implication law) then None
        else
          let premise, equation = destruct_implication law in
          (match as_equation equation, at_most_sides premise with
           | Some (left, right), Some (low, high) when alpha_equal left rule.trigger ->
               if zero low && alpha_equal high x && alpha_equal right x then Some (f, true)
               else if alpha_equal low x && zero high && same right (make_application (negate, x)) then Some (f, false)
               else None
           | _ -> None)
    | _ -> None in
  let cases = List.filter_map case (Lazy.force c.rules) in
  List.find_map (fun (f, nonnegative) ->
      if nonnegative && List.exists (fun (g, positive) -> not positive && alpha_equal f g) cases then Some f
      else None) cases

type ordered_carrier = {
  carrier : simple_type;
  at_most : term;
  less : term;
  add : term;
  zero : term;
  one : term;
  negate : term option;
  subtract : term option;
  multiply : term option;
  invert : term option;
  fraction : term option;
  quotient : term option;
  remainder : term option;
  absolute : term option;
  numeral : term option;
  natural : bool;
  discrete : bool;
  indiscrete : string option;
  fractions : string option;
  negations : string option;
  divides : term option;
  cast : term option;
  floor : term option;
  integral : term option;
}

let ordered_carrier environment ~context ~bound ty =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  (* The notes a reading makes from here on name the laws and operations it
     missed; they are its only ones, as the state is its own. *)
  let since count = List.filteri (fun index _ -> index >= count) (rendered st) in
  match carrier st ty with
  | None ->
      Error (Option.map (fun (_, reason) -> match since 0 with
          | [] -> st.env.show_type ty ^ ": " ^ reason
          | notes -> String.concat "; " notes) (List.find_opt (fun (t, _) -> type_equal t ty) st.refused))
  | Some { one = None; _ } ->
      (* Read without its products, the carrier has no numerals to give. *)
      Error (Some (String.concat "; " (since 0)))
  | Some ({ one = Some one; _ } as c) ->
      let natural = Ring.natural c.n in
      (* Negation and subtraction are given only where the carrier's
         normaliser reads them, so that a client quoting a term by them
         means what a replay at these laws proves of it. *)
      let negate, subtract = match Ring.negation c.n with
        | Some (negate, subtract) -> Some negate, (if natural then None else Some subtract)
        | None -> None, None in
      let negations = if Option.is_some negate then None else Ring.lacking_negation st.env st.goal ty in
      let before = List.length st.notes in
      let discrete = integer st c in
      let indiscrete = if discrete then None else Some (match since before with
          | [] -> st.env.show_type ty ^ " is not discrete here"
          | notes -> String.concat "; " notes) in
      (* A fraction of numerals is the rational it denotes only where
         [q ⋅ q⁻¹ = 1] is proved at a nonzero numeral [q], by the law
         [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1] or by evaluation, as replay proves it. *)
      let before = List.length st.notes in
      let fractions = match c.mul_f, c.inv_f with
        | Some mul_f, Some _ when not discrete ->
            let two = Ring.render c.n (Ring.polynomial [ { Ring.c = Z.of_int 2; m = [] } ]) in
            let unproved () = match since before with
              | [] -> st.env.show_type ty ^ " cannot cancel the inverse of a numeral here"
              | notes -> String.concat "; " notes in
            (match numeral_inverse ~evaluate:true st c mul_f two with
             | Some _ -> None
             | None -> Some (unproved ())
             | exception Unavailable -> Some (unproved ()))
        | _ -> Some (st.env.show_type ty ^ " has no inverse here") in
      let floored = if discrete then None else floor_reading st c in
      Ok {carrier = ty; at_most = c.le_f; less = c.less_f; add = c.add_f; zero = Ring.render c.n Ring.zero;
          one; negate;
          absolute = (if natural then None else Option.bind negate (absolute_value c));
          subtract;
          multiply = c.mul_f; invert = c.inv_f; fraction = c.fraction_f; quotient = c.div_f; remainder = c.mod_f;
          numeral = operation st (operations ^ "numeral") 2 ty;
          natural; discrete; indiscrete; fractions; negations;
          divides = Option.map fst (divisibility c ~bound);
          cast = Option.map (fun (cast, _, _) -> cast) floored;
          floor = Option.map (fun (_, floor, _) -> floor) floored;
          integral = Option.bind floored (fun (cast, floor, _) ->
              Option.map fst (integral_reading st c (cast, floor)))}

let divisibility_law environment ~context ~bound test =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  divisibility_instance (prepare ~mode:Fourier env [] goal).state test

let floor_law environment ~context ~bound part =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  floor_instance (prepare ~mode:Fourier env [] goal).state part

let integral_law environment ~context ~bound test =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  integral_instance (prepare ~mode:Fourier env [] goal).state test

let distributed_cast environment ~context ~bound term =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  match[@warning "-4"] term with
  | Application (cast, s, _) ->
      (match carrier st (type_of term) with
       | Some c ->
           Option.bind (floor_reading st c) (fun (cast', _, _) ->
               if not (alpha_equal cast cast') then None
               else match distribute_cast st c cast s with
                 | th -> Some th
                 | exception Unavailable -> None)
       | None -> None)
  | _ -> None

(** [⊢ (c a ⋈ c b) = (a ⋈' b)] for the integer cast [c] of the carrier [c],
    where [⋈'] is [relation], the comparison [≤] or [<] of the integers
    [c'], and [⋈] the carrier's own: the registered law that the cast
    reflects the comparison, found by its statement. [Unavailable] where it
    is not had. *)
let cast_reflects st c cast c' relation a b =
  let x = make_variable ("arith_a", c'.ty) and y = make_variable ("arith_b", c'.ty) in
  let at t = make_application (cast, t) in
  let compare = if alpha_equal relation c'.le_f then le c else less c in
  let statement = make_iff (compare (at x) (at y), make_applications (relation, [ x; y ])) in
  match establish st c [] statement with
  | Some th -> instantiate_theorem [ (a, to_variable x); (b, to_variable y) ] th
  | None | exception Refusal.Refused _ -> raise Unavailable

let transported_atoms environment ~context ~bound reals atoms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
  ignore (Proof_state.start env.signature goal);
  let st = (prepare ~mode:Fourier env [] goal).state in
  match carrier st reals with
  | None -> None
  | Some c ->
      Option.bind (floor_reading st c) (fun (cast, _, _) ->
          let integers, _ = destruct_function_type (type_of cast) in
          (* [⊢ t = t'] with each cast in [t] distributed. *)
          let rec distribute t = match[@warning "-4"] t with
            | Application (f, s, _) when alpha_equal f cast -> distribute_cast st c cast s
            | Application (f, x, _) -> application_congruence (distribute f) (distribute x)
            | _ -> reflexive t in
          (* [⊢ (a R b) = (c a R' c b)] for a comparison of the integers, by
             the law that the cast reflects it. *)
          let lifted atom = match[@warning "-4"] atom, carrier st integers with
            | Application (Application (relation, a, _), b, _), Some c'
              when type_equal (type_of a) integers
                   && (alpha_equal relation c'.le_f || alpha_equal relation c'.less_f) ->
                sym (cast_reflects st c cast c' relation a b)
            | _ -> reflexive atom in
          match List.map (fun atom ->
              Search_control.step env.control;
              let lifted = lifted atom in
              transitivity lifted (distribute (right_side (conclusion lifted)))) atoms with
          | laws -> Some laws
          | exception Unavailable -> None)

(** The integral operations of a carrier with an integer cast [c]
    ({!floor_reading}), had of sides that are casts: a side [r] whose
    polynomial, over atoms [c t] with integer coefficients, is that of
    [c s] with the cast distributed ({!distribute_cast}), for the term [s]
    of the integers it reads. The split of two such sides is the integers'
    [s ≤ s' ∨ s' < s] read by the laws [c a ≤ c b ⇔ a ≤ b] and
    [c a < c b ⇔ a < b] ({!cast_reflects}), and a strict fact between them
    [c s < c s'] the integers' [s + 1 ≤ s'], read back by the same laws.
    [Unavailable], noted, where a side is not such a cast or a law is not
    had. *)
let cast_integral st c =
  let reading = lazy (match floor_reading st c with
      | None -> note st (st.env.show_type c.ty ^ " has no integer cast here"); raise Unavailable
      | Some (cast, _, _) ->
          let integers, _ = destruct_function_type (type_of cast) in
          match carrier st integers with
          | Some c' when integer st c' -> cast, c'
          | Some _ | None -> note st ("the integers of " ^ st.env.show_type c.ty ^ " are not discrete here"); raise Unavailable) in
  (* The term [s] of the integers whose cast has the polynomial [p]. *)
  let integral_term cast c' (p : Ring.polynomial) =
    let not_cast () =
      note st ("an integer split or tightening is of a side of " ^ st.env.show_type c.ty
               ^ " that is not an integer cast");
      raise Unavailable in
    let term (t : Ring.mterm) = match t.m with
      | [] -> Ring.render c'.n (constant_polynomial t.c)
      | [ i ] ->
          (match[@warning "-4"] Ring.atom_term c.n i with
           | Application (f, s, _) when alpha_equal f cast ->
               if Z.is_one t.c then s
               else (match c'.mul_f with
                   | Some mul -> make_applications (mul, [ Ring.render c'.n (constant_polynomial t.c); s ])
                   | None -> not_cast ())
           | _ -> not_cast ())
      | _ -> not_cast () in
    match List.map term (terms p) with
    | [] -> Ring.render c'.n Ring.zero
    | first :: rest -> List.fold_left (fun sum t -> make_applications (c'.add_f, [ sum; t ])) first rest in
  (* [s] and [⊢ c s = r] for a side [r]. *)
  let side r =
    let cast, c' = Lazy.force reading in
    let normalised, p = Ring.normalise c.n r in
    let s = integral_term cast c' p in
    let distributed = distribute_cast st c cast s in
    let renormalised, p' = Ring.normalise c.n (right_side (conclusion distributed)) in
    if p' <> p then begin
      note st ("the cast of " ^ st.env.show s ^ " does not distribute to the side it reads");
      raise Unavailable
    end;
    s, transitivity (transitivity distributed renormalised) (sym normalised) in
  let split p q =
    let cast, c' = Lazy.force reading in
    let s, at_p = side p and s', at_q = side q in
    let below = transitivity (sym (cast_reflects st c cast c' c'.le_f s s'))
        (application_congruence (apply_to_term c.le_f at_p) at_q)
    and above = transitivity (sym (cast_reflects st c cast c' c'.less_f s' s))
        (application_congruence (apply_to_term c.less_f at_q) at_p) in
    let cases = inst st c' Split [ s; s' ] in
    equality_modus_ponens
      (application_congruence (apply_to_term (operator (operator (conclusion cases))) below) above) cases in
  let strengthened f =
    if f.rel = Le then f
    else
      let cast, c' = Lazy.force reading in
      let s, at_p = side (Ring.render c.n f.p) and s', at_q = side (Ring.render c.n f.q) in
      let held = equality_modus_ponens (cast_reflects st c cast c' c'.less_f s s')
          (rewrite_sides f.th (sym at_p) (sym at_q)) in
      let stepped = equality_modus_ponens (inst st c' Discrete [ s; s' ]) held in
      let successor = operand (operator (conclusion stepped)) in
      let lifted = equality_modus_ponens (sym (cast_reflects st c cast c' c'.le_f successor s')) stepped in
      normalise st c Le (rewrite_sides lifted (distribute_cast st c cast successor) at_q) in
  { split; strengthened }

(** The stamp of the operation a law specifies by the cases of the order
    ({!specified}), read from its statement under its quantifiers. *)
let specified_operation law =
  let rec body t = if is_forall t then body (snd (destruct_forall t)) else t in
  Option.bind (specified (body (conclusion law))) (fun applied ->
      match fst (strip_applications applied) with
      | Constant (symbol, _) -> Some symbol.stamp
      | Variable _ | Application _ | Abstraction _ -> None)

let specification_instances ?(admits = fun _ -> false) environment ~context ~bound terms =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let operations = Hashtbl.create 8 in
  List.iter (fun law ->
      Search_control.step env.control;
      Option.iter (fun stamp -> Hashtbl.replace operations stamp ()) (specified_operation law)) env.laws;
  (* The applications of those operations outside every binder, each once,
     in the order they are met. *)
  let is_function ty = match destruct_function_type ty with _ -> true | exception Refusal.Refused _ -> false in
  let seen = Term_nodes.create 32 and applications = ref [] in
  let rec walk = function
    | [] -> ()
    | t :: pending ->
        Search_control.step env.control;
        if Term_nodes.mem seen t then walk pending
        else begin
          Term_nodes.add seen t ();
          (match strip_applications t with
           | Constant (symbol, _), _ :: _
             when Hashtbl.mem operations symbol.stamp && not (is_function (type_of t))
                  && not (List.exists (alpha_equal t) !applications) ->
               applications := t :: !applications
           | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> ());
          match t with
          | Application (f, x, _) -> walk (f :: x :: pending)
          | Variable _ | Constant _ | Abstraction _ -> walk pending
        end in
  if Hashtbl.length operations > 0 then walk terms;
  match List.rev !applications with
  | [] -> []
  | applications ->
      let goal = Tactics.mk_goal ~bound ~ctx:context falsity_term in
      ignore (Proof_state.start env.signature goal);
      let st = (prepare ~mode:Fourier env [] goal).state in
      (* The instance stated at the application as it is written: the law's
         dictionaries are the canonical ones, which the application's may
         reach another way. *)
      let written t th =
        let first, _ = destruct_conjunction (conclusion th) in
        let applied, _ = destruct_equation (snd (destruct_implication first)) in
        if alpha_equal applied t then th
        else
          let rec at u =
            if alpha_equal u applied then t
            else match u with
              | Application (f, x, _) -> make_application (at f, at x)
              | Variable _ | Constant _ | Abstraction _ -> u in
          Rewrite.dictionaries_bridge env.dictionaries (at (conclusion th)) th in
      let instance t spec =
        let of_application v = env.is_class (type_of v) || List.exists (alpha_equal v) (free_variables t) in
        match Dictionary_matching.term_match_opt ~dictionaries:env.dictionaries [] spec.applied t with
        | None -> None
        | Some theta ->
            (match close_dictionaries st (Conversion.instantiate_substitution theta spec.cases) t with
             | Some th when World.leq (grade th) bound && List.for_all of_application (free_variables (conclusion th)) ->
                 Some (written t th)
             | Some _ | None -> None)
        | exception Refusal.Refused _ -> None in
      (* The specifications among every registered law, for a type that is
         no ordered carrier but that the caller admits. *)
      let registered = lazy (List.filter_map (specification env.is_class) env.laws) in
      List.filter_map (fun t ->
          match carrier st (type_of t) with
          | Some c -> List.find_map (instance t) (Lazy.force c.specifications)
          | None when admits (type_of t) -> List.find_map (instance t) (Lazy.force registered)
          | None -> None) applications

let prepared_variables preparation = preparation.variables

let prepared_unknowns preparation = preparation.unknown_terms

let prepared_discrete (preparation : atom_preparation) = preparation.discrete

let prepared_complements (preparation : atom_preparation) = preparation.complements

let prepared_constraints preparation =
  List.map (fun entry -> entry.index, entry.constraint_) preparation.entries

let prepared_facts preparation =
  List.map (fun entry -> entry.index, entry.source) preparation.entries

let prepared_atom preparation index =
  List.find_map (fun entry -> if entry.index = index then Some entry.atom else None) preparation.entries

let invalid_certificate message = raise (Linear_weights.Invalid_certificate message)

let certificate_quotation action =
  try action () with
  | Atom_preparation_refused message ->
      invalid_certificate ("the arithmetic preparation cannot be quoted for replay: " ^ message)
  | Unavailable ->
      invalid_certificate "the arithmetic carrier no longer supplies a law required for replay"
  | Refusal.Refused {reason = message; _} ->
      invalid_certificate ("the arithmetic preparation cannot be quoted for replay: " ^ message)

let find_prepared preparation index =
  match List.find_opt (fun entry -> entry.index = index) preparation.entries with
  | Some entry -> entry
  | None -> invalid_certificate "an arithmetic certificate names an unknown global atom"

(* The complement of a denied atom, [y < x] from [¬(x ≤ y)] and [y ≤ x] from
   [¬(x < y)], by the carrier's split [x ≤ y ∨ y < x]; a carrier without one
   is refused as [Lacking_law], naming the law it lacks. *)
let complement_fact st c ~context atom =
  if not (available st c Split) then
    raise (Lacking_law ("the carrier does not read the complement of a denied atom: "
                        ^ (if List.is_empty st.notes then "it has no law x ≤ y ∨ y < x"
                           else String.concat "; " (rendered st))));
  let denied = Kernel.assume ~context:(Context.of_terms context) (make_negation atom) in
  match literal st atom with
  | Some (actual, Less_eq, x, y) when type_equal actual.ty c.ty ->
      let reverse = disj_cases (inst st c Split [x; y])
          (contradiction (less c y x) (modus_ponens (not_elim denied) (assumption (le c x y))))
          (assumption (less c y x)) in
      normalise st c Lt reverse
  | Some (actual, Less_than, x, y) when type_equal actual.ty c.ty ->
      let reverse = disj_cases (inst st c Split [y; x]) (assumption (le c y x))
          (contradiction (le c y x) (modus_ponens (not_elim denied) (assumption (less c x y)))) in
      normalise st c Le reverse
  | Some (_, (Less_eq | Less_than | Equal), _, _) | None -> invalid_certificate "a prepared arithmetic atom no longer quotes at its original carrier"

(** An integer coefficient as a rational. *)
let rational_of_coefficient k =
  let magnitude = Graded_rational.from_integer (Graded_rational.integer_of_natural
      (Graded_rational.natural_literal (Big_natural.to_string (Z.magnitude k)))) in
  if Z.is_negative k then Graded_rational.negate magnitude else magnitude

(** The weighted [inputs] with the inputs that fold numeral denominators
    into coefficients.  Quotation keeps a factor [d⁻¹] or [n / d] of a
    monomial as an unknown of its own, so [2⁻¹ ⋅ x ⋅ y] and [x ⋅ y] are
    unrelated unknowns, while a certificate weighs the facts as the
    rationals they denote.  Each monomial [m] of the weighted combination
    with such a factor and a nonzero coefficient, most such factors first,
    is cancelled by its equation [d ⋅ m = m' ⋅ n] at the weight that
    cancels the coefficient, read as [≤] or as [≥] by its sign; [m'] has the
    factor removed, and is folded in its turn.  A combination with no such
    monomial gains no input, and a denominator that is not a nonzero
    numeral stays an unknown.  [d ⋅ d⁻¹ = 1] comes from the registered law
    [x ≠ 0 ⇒ x ⋅ x⁻¹ = 1], or else from evaluating it, as a closed equation
    between numerals, as the branch search's own equations do.  A carrier
    with neither raises
    {!Linear_weights.Invalid_certificate} naming the law. *)
let fold_denominators st c inputs weights =
  match c.mul_f, c.inv_f with
  | None, _ | _, None -> inputs, weights
  | Some mul_f, Some inv_f ->
      let form = function
        | Fact f -> Ring.difference_of f.q f.p
        | Nonnegative m -> Ring.polynomial [ { Ring.c = Z.one; m } ] in
      let residual = Hashtbl.create 16 in
      let accumulate weight input =
        List.iter (fun (t : Ring.mterm) ->
            if not (List.is_empty t.m) then
              let a = Option.value ~default:Graded_rational.zero (Hashtbl.find_opt residual t.m) in
              Hashtbl.replace residual t.m
                (Graded_rational.add a (Graded_rational.multiply weight (rational_of_coefficient t.c))))
          (terms (form input)) in
      List.iter (fun (index, weight) -> accumulate weight inputs.(index)) weights;
      let denominators m = List.filter_map (fun i ->
          Option.map (fun found -> i, found) (denominator inv_f c.fraction_f (Ring.atom_term c.n i)))
          (List.sort_uniq Int.compare m) in
      let tried = Hashtbl.create 16 in
      let rec fold added =
        Search_control.step st.env.control;
        let candidates = Hashtbl.fold (fun m a candidates ->
            if Graded_rational.equal a Graded_rational.zero || Hashtbl.mem tried m then candidates
            else match denominators m with
              | [] -> candidates
              | factors ->
                  let count = List.length (List.filter (fun i -> List.mem_assoc i factors) m) in
                  (count, m, a, factors) :: candidates) residual [] in
        match List.sort (fun (k, m, _, _) (k', m', _, _) -> compare (k', m') (k, m)) candidates with
        | [] -> List.rev added
        | (_, m, a, factors) :: _ ->
            Hashtbl.replace tried m ();
            match List.find_map (fun (i, (atom, n, d)) ->
                denominator_equation ~evaluate:true st c mul_f m i atom n d) factors with
            | exception Unavailable ->
                invalid_certificate ("a numeral denominator cannot be folded: " ^ String.concat "; " (rendered st))
            | None -> fold added
            | Some equation ->
                let below, above = equation_bounds st c equation in
                let below = Fact (normalise st c Le below) in
                let e = List.fold_left (fun e (t : Ring.mterm) -> if t.m = m then rational_of_coefficient t.c else e)
                    Graded_rational.zero (terms (form below)) in
                if Graded_rational.equal e Graded_rational.zero then fold added
                else
                  let weight = Graded_rational.negate (Graded_rational.divide a e) in
                  let input, weight =
                    if Graded_rational.less Graded_rational.zero weight then below, weight
                    else Fact (normalise st c Le above), Graded_rational.negate weight in
                  accumulate weight input;
                  fold ((input, weight) :: added) in
      match fold [] with
      | [] -> inputs, weights
      | added ->
          let base = Array.length inputs in
          Array.append inputs (Array.of_list (List.map fst added)),
          weights @ List.mapi (fun k (_, weight) -> base + k, weight) added

(** [⊢ a ⋈ b] for the one denied atom [a ⋈ b] of a Farkas certificate,
    weighted [weight], from the other weighted facts: the weights refute the
    atom's complement with them, so they add up to the atom itself, up to a
    nonnegative constant, each taken its weight divided by [weight] times
    ({!sum_towards}). No complement is read, so the carrier needs no split.
    [None] where a quotient is not a whole number or the sum is not the
    atom. *)
let affirmed ~control ~limits st c weight atom weighted =
  let multiple w =
    let k = Graded_rational.divide w weight in
    if Graded_rational.equal k (Graded_rational.from_integer (Graded_rational.numerator k))
    then Some (Linear_weights.integer ~control ~limits (Graded_rational.numerator k)) else None in
  let rec taken = function
    | [] -> Some []
    | (w, f) :: rest ->
        match multiple w with
        | Some k when Z.is_zero k -> taken rest
        | Some k when Z.sign k > 0 -> Option.map (fun rest -> (k, f) :: rest) (taken rest)
        | Some _ | None -> None in
  if not (Graded_rational.less Graded_rational.zero weight) then None
  else match literal st atom, taken weighted with
    | Some (_, ((Less_eq | Less_than) as kind), a, b), Some taken ->
        (try Some (sum_towards st c (if kind = Less_eq then Le else Lt) a b taken)
         with Refusal.Refused _ | Unavailable -> None)
    | Some (_, (Less_eq | Less_than | Equal), _, _), _ | None, _ -> None

let reconstruct_weights ~limits ?target preparation ~clause weights =
  Algebra_laws.protect_callbacks preparation.environment @@ fun env ->
  (* Quoting the same registered laws for certificate replay can emit a trace
     event for every simplifier rule. Keep the caller's shared accounting and
     cancellation, but leave those low-level events inside this replay. The
     generated-combined driver reports the coarse replay boundary itself. *)
  let parent = env.control in
  let control = Search_control.worker parent
      ~cancelled:(fun () -> Search_control.poll parent; false) ~trace:None in
  let env = {env with control} in
  let assume = Kernel.assume ~context:(Context.of_terms preparation.context) in
  let goal = {Tactics.ctx = preparation.context;
              asl = List.map (fun literal -> "", assume (Clause.hypothesis literal)) clause;
              ambient = []; w = falsity_term; bound = preparation.bound} in
  ignore (Proof_state.start env.signature goal);
  List.iter (fun literal ->
      Search_control.step env.control;
      if not (List.exists (fun entry -> alpha_equal literal.Clause.atom entry.atom) preparation.entries) then
        invalid_certificate "an arithmetic clause contains an unprepared HOL atom") clause;
  (* The quotation, the combination and the certification are spans of
     their own, so that a profile shows how the replay's time divides. *)
  let quoted, fresh, c = Proof_trace.span Proof_trace.Phase "arith weights quotation" (fun () ->
      let quoted = (prepare ~mode:Fourier env [] (Tactics.mk_goal ~bound:preparation.bound
          ~ctx:preparation.context falsity_term)).state in
      let carrier = ref None in
      let fresh = List.map (fun entry ->
          Search_control.step env.control;
          let actual, fact, _ = certificate_quotation (fun () ->
              quote_positive_atom quoted ~context:preparation.context entry.atom) in
          (match !carrier with
           | None -> carrier := Some actual
           | Some first when type_equal first.ty actual.ty -> ()
           | Some _ -> invalid_certificate "a prepared arithmetic carrier changed between quotation and replay");
          let constraint_ = constraint_of actual fact in
          if not (same_constraint constraint_ entry.constraint_) then
            invalid_certificate "an arithmetic atom changed its exact sparse constraint before replay";
          entry.index, fact) preparation.entries in
      let c = Internal_error.expected "a carrier for the linear problem" !carrier in
      if Algebra_terms.Monomials.length c.unknowns <> preparation.variables then
        invalid_certificate "the arithmetic atom unknown map changed before replay";
      quoted, fresh, c) in
  (* Each weighted literal, checked to negate a clause literal: whether it
     asserts its atom, and the atom's entry. *)
  let weighted = List.map (fun (weight, (literal : indexed_literal)) ->
      Search_control.step env.control;
      let entry = find_prepared preparation literal.atom in
      let asserted = {Clause.sign = literal.positive; atom = entry.atom} in
      if not (List.exists (fun source -> Clause.same_literal asserted (Clause.negate source)) clause) then
        invalid_certificate "a weighted arithmetic literal does not negate the supplied clause";
      weight, literal.positive, entry) weights in
  let fact_of entry = snd (List.find (fun (index, _) -> index = entry.index) fresh) in
  let weaken literals proof = List.fold_left (fun proof literal ->
      Search_control.step env.control;
      Logic.add_assum (Clause.hypothesis literal) proof) proof literals in
  (* Falsity from the weighted facts, a denied atom's being its complement. *)
  let refutation () =
    let weighted_inputs = List.map (fun (weight, positive, entry) ->
        weight, Fact (if positive then fact_of entry
                      else certificate_quotation (fun () ->
                          complement_fact quoted c ~context:preparation.context entry.atom))) weighted in
    let inputs, indexed_weights = certificate_quotation (fun () ->
        fold_denominators quoted c (Array.of_list (List.map snd weighted_inputs))
          (List.mapi (fun index (weight, _) -> index, weight) weighted_inputs)) in
    let numeric = Array.map (input_constraint c) inputs in
    let certificate = Linear_weights.of_weights ~control:env.control ~limits
        ~variables:(Algebra_terms.Monomials.length c.unknowns) ~inputs:numeric indexed_weights in
    with_laws quoted (fun () -> replay_refutation quoted c inputs ~expand:Fun.id certificate) in
  let certify goal literals proof = Proof_trace.span Proof_trace.Phase "arith weights certification" (fun () ->
      Proof_state.certify env.signature goal ~operation:"arith generated certificate" (weaken literals proof)) in
  let falsity proof = certify goal clause proof in
  let combination = Proof_trace.span Proof_trace.Phase "arith weights combination" (fun () ->
      (* A sole denied atom is proved from the asserted facts where it is
         the target, or where the carrier cannot read its complement;
         falsity then follows from its denial. *)
      let affirming = match List.filter (fun (_, positive, _) -> not positive) weighted, target with
        | [(weight, _, entry)], Some atom when alpha_equal atom entry.atom -> Some (weight, entry)
        | [(weight, _, entry)], None when not (available quoted c Split) -> Some (weight, entry)
        | _, (Some _ | None) -> None in
      let proved = Option.bind affirming (fun (weight, entry) ->
          Option.map (fun proof -> entry, proof)
            (affirmed ~control:env.control ~limits quoted c weight entry.atom
               (List.filter_map (fun (weight, positive, entry) ->
                    if positive then Some (weight, fact_of entry) else None) weighted))) in
      match proved with
      | Some proved -> Either.Left proved
      | None -> Either.Right (refutation ())) in
  match combination, target with
  | Either.Left (entry, proof), Some atom ->
      let others = List.filter (fun (literal : Clause.literal) ->
          not (literal.sign && alpha_equal literal.atom atom)) clause in
      let goal = {goal with asl = List.map (fun literal -> "", assume (Clause.hypothesis literal)) others;
                            w = entry.atom} in
      certify goal others proof
  | Either.Left (entry, proof), None ->
      falsity (modus_ponens (not_elim (assume (make_negation entry.atom))) proof)
  | Either.Right refutation, (Some _ | None) -> falsity refutation

let reconstruct_facts ~limits environment ~context ~bound weighted =
  Algebra_laws.protect_callbacks environment @@ fun env ->
  let parent = env.control in
  let control = Search_control.worker parent
      ~cancelled:(fun () -> Search_control.poll parent; false) ~trace:None in
  let env = {env with control} in
  if List.is_empty weighted then invalid_certificate "no weighted arithmetic facts were supplied";
  let hypotheses = List.fold_left (fun seen (_, theorem) ->
      List.fold_left (fun seen hypothesis ->
          if List.exists (alpha_equal hypothesis) seen then seen else hypothesis :: seen)
        seen (Kernel.hypotheses theorem)) [] weighted in
  let assume = Kernel.assume ~context:(Context.of_terms context) in
  let goal = {Tactics.ctx = context; asl = List.rev_map (fun hypothesis -> "", assume hypothesis) hypotheses;
              ambient = []; w = falsity_term; bound} in
  ignore (Proof_state.start env.signature goal);
  let quoted = (prepare ~mode:Fourier env [] (Tactics.mk_goal ~bound ~ctx:context falsity_term)).state in
  let carrier = ref None in
  let inputs = Array.of_list (List.map (fun (_, theorem) ->
      Search_control.step env.control;
      certificate_quotation (fun () ->
          let c, relation = match literal quoted (conclusion theorem) with
            | Some (c, Less_eq, _, _) -> c, Le
            | Some (c, Less_than, _, _) -> c, Lt
            | Some (_, Equal, _, _) | None ->
                invalid_certificate "a weighted arithmetic fact is not a comparison of a supported carrier" in
          (match !carrier with
           | None -> carrier := Some c
           | Some first when type_equal first.ty c.ty -> ()
           | Some _ -> invalid_certificate "weighted arithmetic facts compare at more than one carrier");
          Fact (normalise quoted c relation theorem))) weighted) in
  let c = Internal_error.expected "a carrier for the weighted facts" !carrier in
  let inputs, indexed_weights = certificate_quotation (fun () ->
      fold_denominators quoted c inputs (List.mapi (fun index (weight, _) -> index, weight) weighted)) in
  let numeric = Array.map (input_constraint c) inputs in
  let certificate = Linear_weights.of_weights ~control:env.control ~limits
      ~variables:(Algebra_terms.Monomials.length c.unknowns) ~inputs:numeric indexed_weights in
  let proof = with_laws quoted (fun () ->
      replay_refutation quoted c inputs ~expand:Fun.id certificate) in
  Proof_state.certify env.signature goal ~operation:"arith weighted facts" proof

type product_fact =
  | Hypothesis of int
  | Product of int * int
  | Multiple of term * int * int
  | Square of term

let multiply c a b = match c.mul_f with
  | Some f -> make_applications (f, [ a; b ])
  | None -> raise Unavailable

(** [⊢ 0 ⋈ d] from a fact [p ⋈ q], with [d] the canonical [q - p]: [p] is
    cancelled from [p + 0 ⋈ p + d]. *)
let difference st c f =
  let l, r = match conclusion f.th with
    | Application (Application (_, l, _), r, _) -> l, r
    | Variable _ | Constant _ | Application _ | Abstraction _ -> internal "not a comparison" in
  let zero = Ring.render c.n Ring.zero in
  let d = Ring.render c.n (Ring.difference_of f.q f.p) in
  let left = towards c (Ring.normalise c.n l) (plus c l zero)
  and right = towards c (Ring.normalise c.n r) (plus c l d) in
  equality_modus_ponens (inst st c (cancel f.rel) [ zero; d; l ]) (rewrite_sides f.th left right), d

(** [⊢ t = 0] from [⊢ t = t'], where [t'] is a product with a factor
    replaced by zero, and so normalises to zero. *)
let vanishing c replaced =
  transitivity replaced (towards c (Ring.normalise c.n (right_side (conclusion replaced))) (Ring.render c.n Ring.zero))

(** [⊢ 0 ≤ t] from [⊢ t = 0]. *)
let nonnegative_of_zero st c equation =
  let zero = Ring.render c.n Ring.zero in
  rewrite_sides (inst st c Le_refl [ zero ]) (reflexive zero) (sym equation)

(** [⊢ 0 ≤ a ⋅ b] from [⊢ 0 ≤ a] and [⊢ 0 ≤ b], by cases on the signs of the
    factors: a factor that is not positive is zero by antisymmetry, and then
    so is the product; positive factors have a positive product. *)
let product_nonnegative st c (a, below_a) (b, below_b) =
  let zero = Ring.render c.n Ring.zero in
  let f = match c.mul_f with Some f -> f | None -> raise Unavailable in
  let zero_factor x below =
    modus_ponens (modus_ponens (inst st c Antisym [ x; zero ]) (assumption (le c x zero))) below in
  let left = vanishing c (application_congruence (apply_to_term f (zero_factor a below_a)) (reflexive b)) in
  let right = vanishing c (apply_to_term (make_application (f, a)) (zero_factor b below_b)) in
  let positive =
    modus_ponens (inst st c Less_le [ zero; multiply c a b ])
      (modus_ponens (modus_ponens (inst st c Mul_pos [ a; b ]) (assumption (less c zero a)))
         (assumption (less c zero b))) in
  disj_cases (inst st c Split [ a; zero ]) (nonnegative_of_zero st c left)
    (disj_cases (inst st c Split [ b; zero ]) (nonnegative_of_zero st c right) positive)

(** [⊢ 0 ≤ r ⋅ r]: for [0 ≤ r] as a product of nonnegative factors, and for
    [r < 0] as the square of the positive [-r]. *)
let square_nonnegative st c r =
  let zero = Ring.render c.n Ring.zero in
  let below = assumption (le c zero r) in
  let positive, d = difference st c (normalise st c Lt (assumption (less c r zero))) in
  let square = modus_ponens (modus_ponens (inst st c Mul_pos [ d; d ]) positive) positive in
  let weak = modus_ponens (inst st c Less_le [ zero; multiply c d d ]) square in
  let negative = rewrite_sides weak (reflexive zero) (towards c (Ring.normalise c.n (multiply c d d)) (multiply c r r)) in
  disj_cases (inst st c Split [ zero; r ]) (product_nonnegative st c (r, below) (r, below)) negative

(** [⊢ l ⋈ r] from a fact whose sides are those of [l ⋈ r] less their
    common part, as {!normalise} leaves them: the common part is added
    back to both sides. *)
let restate st c f l r =
  let nl = Ring.normalise c.n l and nr = Ring.normalise c.n r in
  let common = Ring.difference_of (snd nl) f.p in
  if Ring.difference_of (snd nr) f.q <> common || List.exists (fun (t : Ring.mterm) -> Z.sign t.c < 0) (terms common) then
    internal "a restated fact does not have the sides given";
  let z = Ring.render c.n common in
  let raised = mono st c f.rel z f.th in
  rewrite_sides raised (towards c (Ring.normalise c.n (plus c z (Ring.render c.n f.p))) l)
    (towards c (Ring.normalise c.n (plus c z (Ring.render c.n f.q))) r)

(** At ℕ, [⊢ 0 ≤ t], with zero rendered as the normaliser renders it. *)
let natural_nonnegative st c t =
  rewrite_sides (inst st c Zero_le [ t ]) (towards c (Ring.normalise c.n zero_term) (Ring.render c.n Ring.zero)) (reflexive t)

(** At ℕ, which has no negation, the product [0 ≤ (qᵢ - pᵢ) ⋅ (qⱼ - pⱼ)]
    of [⊢ pᵢ ≤ qᵢ] and [⊢ pⱼ ≤ qⱼ] with its negative terms moved across:
    [⊢ pᵢ ⋅ qⱼ + qᵢ ⋅ pⱼ ≤ qᵢ ⋅ qⱼ + pᵢ ⋅ pⱼ]. With [eₖ] the difference of
    the comparison, qₖ is the sum of [eₖ] and [pₖ], and written so the right
    side is the left plus [eᵢ ⋅ eⱼ], which is at least zero. The difference
    is the truncated [qₖ - pₖ] where subtraction is visible, and otherwise a
    witness of the order's law [p ≤ q ⇒ ∃d. q = p + d], from which the
    product, which mentions no difference, is then proved. *)
let natural_product st c (p_i, q_i, below_i) (p_j, q_j, below_j) =
  let f = match c.mul_f with Some f -> f | None -> raise Unavailable in
  (* The product from the differences [eₖ] and [⊢ sₖ = qₖ], [sₖ] the sum
     of [eₖ] and [pₖ]. *)
  let product (e_i, restored_i) (e_j, restored_j) =
    let multiplied a b = application_congruence (apply_to_term f a) b in
    let added a b = application_congruence (apply_to_term c.add_f a) b in
    let left = plus c (multiply c p_i q_j) (multiply c q_i p_j) in
    (* Each side with every [qₖ] written [eₖ + pₖ]; the right side is
       [qᵢ ⋅ qⱼ + pᵢ ⋅ pⱼ]. *)
    let left_written = added (multiplied (reflexive p_i) (sym restored_j)) (multiplied (sym restored_i) (reflexive p_j))
    and right_written = added (multiplied (sym restored_i) (sym restored_j)) (reflexive (multiply c p_i p_j)) in
    let square = multiply c e_i e_j and zero = Ring.render c.n Ring.zero in
    let raised = mono st c Le left (natural_nonnegative st c square) in
    let lower = towards c (Ring.normalise c.n (plus c left zero)) left in
    let written = added left_written (reflexive square) in
    let upper = transitivity written
        (transitivity (towards c (Ring.normalise c.n (right_side (conclusion written)))
                         (right_side (conclusion right_written))) (sym right_written)) in
    rewrite_sides raised lower upper in
  if Option.is_some c.sub_f && available st c Sub_add then
    let restored p q below =
      let restored = modus_ponens (inst st c Sub_add [ q; p ]) below in
      (operand (operator (left_side (conclusion restored))), restored) in
    product (restored p_i q_i below_i) (restored p_j q_j below_j)
  else
    let witnessed p q below = modus_ponens (inst st c Le_witness [ q; p ]) below in
    let avoid = List.concat_map (fun th -> free_variables (conclusion th) @ free_variables_of_list (hypotheses th))
        [ below_i; below_j ] in
    let e_i = variant avoid (make_variable ("arith_e", c.ty)) in
    let e_j = variant (e_i :: avoid) (make_variable ("arith_e", c.ty)) in
    let restored e p q = (e, sym (assumption (make_equation (q, plus c p e)))) in
    choose e_i (witnessed p_i q_i below_i)
      (choose e_j (witnessed p_j q_j below_j) (product (restored e_i p_i q_i) (restored e_j p_j q_j)))

(** At ℕ, [⊢ pᵢ ⋅ qⱼ + qᵢ ⋅ pⱼ < qᵢ ⋅ qⱼ + pᵢ ⋅ pⱼ] from [⊢ pᵢ < qᵢ] and
    [⊢ pⱼ < qⱼ]: each is [Suc pₖ ≤ qₖ] by discreteness, and their product
    ({!natural_product}) and the two of them sum to the successor of the
    left side below the right. *)
let natural_strict_product st c (p_i, q_i, below_i) (p_j, q_j, below_j) =
  let raised_i = equality_modus_ponens (inst st c Discrete [ p_i; q_i ]) below_i
  and raised_j = equality_modus_ponens (inst st c Discrete [ p_j; q_j ]) below_j in
  let product = natural_product st c (make_successor p_i, q_i, raised_i) (make_successor p_j, q_j, raised_j) in
  let sum = add st c (add st c (normalise st c Le product) (normalise st c Le raised_i)) (normalise st c Le raised_j) in
  let left = plus c (multiply c p_i q_j) (multiply c q_i p_j)
  and right = plus c (multiply c q_i q_j) (multiply c p_i p_j) in
  equality_modus_ponens (sym (inst st c Discrete [ left; right ])) (restate st c sum (make_successor left) right)

let reconstruct_products ~limits preparation ~clause facts =
  Algebra_laws.protect_callbacks preparation.environment @@ fun env ->
  let parent = env.control in
  let control = Search_control.worker parent
      ~cancelled:(fun () -> Search_control.poll parent; false) ~trace:None in
  let env = {env with control} in
  let assume = Kernel.assume ~context:(Context.of_terms preparation.context) in
  let goal = {Tactics.ctx = preparation.context;
              asl = List.map (fun literal -> "", assume (Clause.hypothesis literal)) clause;
              ambient = []; w = falsity_term; bound = preparation.bound} in
  ignore (Proof_state.start env.signature goal);
  let quoted = (prepare ~mode:Fourier env [] (Tactics.mk_goal ~bound:preparation.bound
      ~ctx:preparation.context falsity_term)).state in
  let carrier = ref None in
  (* The hypothesis of each clause literal, its negation, as a fact: the atom
     of a negative literal, and the complement of a positive one. *)
  let hypotheses = Array.of_list (List.map (fun (literal : Clause.literal) ->
      Search_control.step env.control;
      if not (List.exists (fun entry -> alpha_equal literal.atom entry.atom) preparation.entries) then
        invalid_certificate "an arithmetic clause contains an unprepared HOL atom";
      certificate_quotation (fun () ->
          let actual, fact, _ = quote_positive_atom quoted ~context:preparation.context literal.atom in
          (match !carrier with
           | None -> carrier := Some actual
           | Some first when type_equal first.ty actual.ty -> ()
           | Some _ -> invalid_certificate "a product lemma compares at more than one carrier");
          if literal.sign then complement_fact quoted actual ~context:preparation.context literal.atom
          else fact)) clause) in
  let c = match !carrier with
    | Some c -> c
    | None -> invalid_certificate "a product lemma has no hypotheses" in
  let hypothesis k =
    if k < 0 || k >= Array.length hypotheses then invalid_certificate "a product lemma names an absent hypothesis";
    hypotheses.(k) in
  let zero = Ring.render c.n Ring.zero in
  let derive = function
    | Hypothesis k -> (hypothesis k).th
    | Product (i, j) when Ring.natural c.n ->
        let fi = hypothesis i and fj = hypothesis j in
        let p_i = Ring.render c.n fi.p and q_i = Ring.render c.n fi.q
        and p_j = Ring.render c.n fj.p and q_j = Ring.render c.n fj.q in
        if fi.rel = Lt && fj.rel = Lt then natural_strict_product quoted c (p_i, q_i, fi.th) (p_j, q_j, fj.th)
        else
          let weak p q f = match f.rel with
            | Lt -> modus_ponens (inst quoted c Less_le [ p; q ]) f.th
            | Le -> f.th in
          natural_product quoted c (p_i, q_i, weak p_i q_i fi) (p_j, q_j, weak p_j q_j fj)
    | Multiple (r, i, j) when Ring.natural c.n ->
        (* At ℕ the opposite constraints [p ≤ q] and [q ≤ p] give [p = q],
           and so [r ⋅ p ≤ r ⋅ q], which is [0 ≤ r ⋅ (q - p)] with nothing
           negated. *)
        let fi = hypothesis i and fj = hypothesis j in
        if fi.rel <> Le || fj.rel <> Le then
          invalid_certificate "an equation multiple names a strict constraint";
        if not (List.is_empty (terms (Ring.sum (Ring.difference_of fi.q fi.p) (Ring.difference_of fj.q fj.p)))) then
          invalid_certificate "an equation multiple names constraints that are not opposite";
        let p = Ring.render c.n fi.p and q = Ring.render c.n fi.q in
        let equal = modus_ponens (modus_ponens (inst quoted c Antisym [ p; q ]) fi.th) fj.th in
        let f = match c.mul_f with Some f -> f | None -> raise Unavailable in
        rewrite_sides (inst quoted c Le_refl [ multiply c r p ]) (reflexive (multiply c r p))
          (apply_to_term (make_application (f, r)) equal)
    | Square r when Ring.natural c.n -> natural_nonnegative quoted c (multiply c r r)
    | Product (i, j) ->
        let fi = hypothesis i and fj = hypothesis j in
        let below_i, di = difference quoted c fi and below_j, dj = difference quoted c fj in
        if fi.rel = Lt && fj.rel = Lt then
          modus_ponens (modus_ponens (inst quoted c Mul_pos [ di; dj ]) below_i) below_j
        else
          let weak d below = function
            | Lt -> modus_ponens (inst quoted c Less_le [ zero; d ]) below
            | Le -> below in
          product_nonnegative quoted c (di, weak di below_i fi.rel) (dj, weak dj below_j fj.rel)
    | Multiple (r, i, j) ->
        (* The opposite constraints [0 ≤ dᵢ] and [0 ≤ dⱼ], with [dⱼ = -dᵢ],
           give [dᵢ = 0], and so [r ⋅ dᵢ = 0]. *)
        let fi = hypothesis i and fj = hypothesis j in
        if fi.rel <> Le || fj.rel <> Le then
          invalid_certificate "an equation multiple names a strict constraint";
        if not (List.is_empty (terms (Ring.sum (Ring.difference_of fi.q fi.p) (Ring.difference_of fj.q fj.p)))) then
          invalid_certificate "an equation multiple names constraints that are not opposite";
        let below_i, di = difference quoted c fi and below_j, dj = difference quoted c fj in
        let shifted = equality_modus_ponens (sym (inst quoted c Cancel [ zero; dj; di ])) below_j in
        let above = rewrite_sides shifted (towards c (Ring.normalise c.n (plus c di zero)) di)
            (towards c (Ring.normalise c.n (plus c di dj)) zero) in
        let vanishes = modus_ponens (modus_ponens (inst quoted c Antisym [ di; zero ]) above) below_i in
        let f = match c.mul_f with Some f -> f | None -> raise Unavailable in
        nonnegative_of_zero quoted c (vanishing c (apply_to_term (make_application (f, r)) vanishes))
    | Square r -> square_nonnegative quoted c r in
  (* A fact whose derivation needs a law that the carrier does not supply
     is a gap in the context, as the notes of the laws looked up say. *)
  let derived fact =
    try derive fact with Unavailable ->
      raise (Lacking_law ("a product certificate's fact needs a law that the carrier lacks: "
                          ^ (if List.is_empty quoted.notes then "none of the laws visible here gives it"
                             else String.concat "; " (rendered quoted)))) in
  let weighted = List.filter_map (fun (weight, fact) ->
      Search_control.step env.control;
      if Graded_rational.equal weight Graded_rational.zero then None
      else Some (weight, certificate_quotation (fun () -> derived fact))) facts in
  let proof = reconstruct_facts ~limits env ~context:preparation.context ~bound:preparation.bound weighted in
  let proof = List.fold_left (fun proof literal ->
      Search_control.step env.control;
      Logic.add_assum (Clause.hypothesis literal) proof) proof clause in
  Proof_state.certify env.signature goal ~operation:"arith product certificate" proof

let reconstruct_integer_refutation preparation ~clause certificate =
  Algebra_laws.protect_callbacks preparation.environment @@ fun env ->
  let parent = env.control in
  let control = Search_control.worker parent
      ~cancelled:(fun () -> Search_control.poll parent; false) ~trace:None in
  let env = {env with control} in
  let assume = Kernel.assume ~context:(Context.of_terms preparation.context) in
  let goal = {Tactics.ctx = preparation.context;
              asl = List.map (fun literal -> "", assume (Clause.hypothesis literal)) clause;
              ambient = []; w = falsity_term; bound = preparation.bound} in
  ignore (Proof_state.start env.signature goal);
  List.iter (fun literal ->
      Search_control.step env.control;
      if not (List.exists (fun entry -> alpha_equal literal.Clause.atom entry.atom)
          preparation.entries) then
        invalid_certificate "an integer theory clause contains an unprepared HOL atom") clause;
  let quoted = (prepare ~mode:Fourier env [] (Tactics.mk_goal
      ~bound:preparation.bound ~ctx:preparation.context falsity_term)).state in
  let carrier = ref None in
  let fresh = List.map (fun entry ->
      Search_control.step env.control;
      let actual, fact, _ = certificate_quotation (fun () ->
          quote_positive_atom quoted ~context:preparation.context entry.atom) in
      (match !carrier with
       | None -> carrier := Some actual
       | Some first when type_equal first.ty actual.ty -> ()
       | Some _ -> invalid_certificate
           "a prepared integer carrier changed between quotation and replay");
      let constraint_ = constraint_of actual fact in
      if not (same_constraint constraint_ entry.constraint_) then
        invalid_certificate
          "an integer atom changed its exact sparse constraint before replay";
      entry.index, fact) preparation.entries in
  let c = Internal_error.expected "a carrier for the linear problem" !carrier in
  if Algebra_terms.Monomials.length c.unknowns <> preparation.variables then
    invalid_certificate "the integer atom unknown map changed before replay";
  let discrete = integer quoted c in
  let input literal =
    Search_control.step env.control;
    let entry = List.find (fun entry -> alpha_equal literal.Clause.atom entry.atom)
        preparation.entries in
    let fact = if literal.Clause.sign then
        snd (List.find (fun (index, _) -> index = entry.index) fresh)
      else
        certificate_quotation (fun () ->
          complement_fact quoted c ~context:preparation.context entry.atom) in
    Fact (if discrete then strengthen quoted c fact else fact) in
  (* A split of the tree is a case of the carrier's [x ≤ y ∨ y < x], and a
     strict input is strengthened by its discreteness; at a carrier that is
     not discrete, the inputs are as they are, and the splits and the
     strict facts they give are those of the integers its cast reads. *)
  let proof = with_laws quoted (fun () ->
      let inputs = Array.of_list (List.map (fun literal -> input (Clause.negate literal)) clause) in
      let integral = if discrete then own_integral quoted c else cast_integral quoted c in
      replay_refutation ~integral quoted c inputs ~expand:Fun.id certificate) in
  Proof_state.certify env.signature goal
    ~operation:"arith generated integer certificate" proof

let solve ?(integer = Exact_only) ~mode prepared =
  (* Reuse only goal-local carrier and conversion caches. Each attempt has
     its own branch state and hypothesis numbering. Retain missing-law
     diagnostics alongside negative law-cache entries. *)
  let st = if prepared.state.mode = mode && prepared.state.policy.integers = integer
    then prepared.state
    else {prepared.state with mode; policy = {prepared.state.policy with integers = integer}; sources = 0} in
  let th = try prove_under st empty prepared.hypotheses (right_side (conclusion prepared.statement)) with
    | Unavailable -> fail "%s" (String.concat "; " (rendered st)) in
  equality_modus_ponens (sym prepared.statement) th

let fourier_tactic prepared (goal : Tactics.goal) =
  Mechanism_usage.(note_engine Linear_arithmetic);
  Proof_trace.span Proof_trace.Engine "arith" ~detail:(fun () -> Trace_printing.summary goal.w) @@ fun () ->
  let prepared = Lazy.force prepared in
  let theorem = solve ~mode:Fourier prepared in
  let theorem = if prepared.state.native_used then
      Proof_state.certify prepared.state.env.signature goal ~operation:"arith" theorem else theorem in
  Tactics.accept_as "arith" theorem goal

let arithmetic_tactic env chained goal =
  Replay_fault.confine ~procedure:"arith" @@ fun () ->
  Algebra_laws.protect_callbacks env @@ fun env ->
  let cliffs = ref [] in
  Callback_guard.protect (native_fallback ~cliffs env) @@ fun fallback_proposal ->
  fourier_tactic (lazy (prepare ~fallback_proposal ~cliffs ~mode:Fourier env chained goal)) goal

let arithmetic_proposal_tactic (propose : proposal) (env : environment) chained goal =
  Replay_fault.confine ~procedure:"arith" @@ fun () ->
  Algebra_laws.protect_callbacks env @@ fun env ->
  Callback_guard.protect (fun (variables, inputs) -> propose ~variables ~inputs) @@ fun proposal ->
  let state = Proof_state.start env.signature goal in
  List.iter (fun theorem ->
      Search_control.step env.control;
      if not (Signature.admits env.signature theorem) then
        fail "a chained fact refers to declarations outside the receiving signature") chained;
  let prepared = lazy (prepare ~proposal ~mode:Fourier env chained goal) in
  let theorem = state |> Proof_state.apply (fourier_tactic prepared) |> Proof_state.theorem in
  Tactics.accept_as "arith" theorem goal

let omega_solve ?integer prepared (goal : Tactics.goal) =
  Mechanism_usage.(note_engine Omega_test);
  Proof_trace.span Proof_trace.Engine "omega" ~detail:(fun () -> Trace_printing.summary goal.w) @@ fun () ->
  let as_omega message =
    let prefix = "arith: " in
    "omega: " ^ (if String.starts_with ~prefix message
                 then String.sub message (String.length prefix) (String.length message - String.length prefix) else message) in
  match solve ?integer ~mode:Omega (Lazy.force prepared) with
  | th -> Ok th
  | exception Refusal.Refused {origin = Not_applicable | Grade_exceeded; reason = message} -> Error (`Refused (as_omega message))
  | exception Solvable message -> Error (`Solvable message)

let omega_prove_with ~integer env chained goal =
  Replay_fault.confine ~procedure:"arith" @@ fun () ->
  Algebra_laws.protect_callbacks env @@ fun env ->
  let cliffs = ref [] in
  Callback_guard.protect (native_fallback ~engine:"omega" ~cliffs env) @@ fun fallback_proposal ->
  Result.map_error (function `Refused message -> message | `Solvable message -> "omega: " ^ message)
    (omega_solve ~integer
       (lazy (prepare ~fallback_proposal ~cliffs ~mode:Omega env chained goal)) goal)

let omega_prove env chained goal =
  omega_prove_with ~integer:Generated_fallback env chained goal

let arithmetic_method_tactic_with_policy {rationals = rational; integers = integer} env chained
    (goal : Tactics.goal) =
  Replay_fault.confine ~procedure:"arith" @@ fun () ->
  Algebra_laws.protect_callbacks env @@ fun env ->
  let cliffs = ref [] in
  Callback_guard.protect (native_fallback ~cliffs env) @@ fun fallback_proposal ->
  let prepared = lazy (prepare ~fallback_proposal ~cliffs ~rational ~mode:Fourier env chained goal) in
  match fourier_tactic prepared goal with
  | result -> result
  | exception Refusal.Refused {origin = Not_applicable | Grade_exceeded; reason} ->
      (* The omega test decides the integers, so where it finds that the
         facts have an integer solution that is the answer; where it refuses
         otherwise, the refusal gives both reasons. Resource controls escape
         both methods so that exhaustion cannot select a tactic alternative. *)
      match omega_solve ~integer prepared goal with
      | Ok th -> Tactics.accept_as "omega" th goal
      | Error (`Solvable message) -> fail "%s, by the omega test" message
      | Error (`Refused omega) ->
          let without prefix text =
            if String.starts_with ~prefix text then String.sub text (String.length prefix) (String.length text - String.length prefix)
            else text in
          let omega = without "omega: " omega in
          if String.equal omega (without "arith: " reason) then Refusal.refuse reason
          else Refusal.refuse (Printf.sprintf "%s; the omega test, tried next, refused: %s" reason omega)

let arithmetic_method_tactic env chained goal =
  arithmetic_method_tactic_with_policy
    {rationals = Simplex_first; integers = Generated_decisions} env chained goal

let omega_tactic env chained (goal : Tactics.goal) =
  match omega_prove_with ~integer:Generated_first env chained goal with
  | Ok th -> Tactics.accept_as "omega" th goal
  | Error message -> Refusal.refuse message
