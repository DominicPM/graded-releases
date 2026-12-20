[@@@warning "+4"]

(** Boolean-ring normalisation of bitwise expressions by proof-producing
    algebra.  See the interface for what is normalised; the comments here say
    how each step is justified. *)

open Kernel
open Syntax
open Conversion
open Logic

module Native = Graded_solvers.Bitwise

type environment = Algebra_laws.environment

let fail fmt = Printf.ksprintf (fun message -> Refusal.refuse ("bitwise: " ^ message)) fmt

(** {1 The laws}

    The procedure needs eight laws of the Boolean ring, and three that tie
    the other operations to it.  Each is stated at the goal's operations and
    proved at most once per call from the laws the library registers
    [[algebra]] and from the goal's assumptions; the derived ones are then
    built from those by kernel inferences alone. *)

type law =
  | Xor_assoc | Xor_comm | Xor_zero | Xor_self
  | And_assoc | And_comm | And_self | And_ones | And_xor
  | Or_def | Not_def
  | Zero_xor | Xor_left_comm | Xor_right_comm | Xor_swap
  | And_left_comm | And_left_self | And_zero | Zero_and | Ones_and | Xor_and

let core = [ Xor_assoc; Xor_comm; Xor_zero; Xor_self; And_assoc; And_comm; And_self; And_xor ]

let law_name = function
  | Xor_assoc -> "(x XOR y) XOR z = x XOR (y XOR z)"
  | Xor_comm -> "x XOR y = y XOR x"
  | Xor_zero -> "x XOR 0 = x"
  | Xor_self -> "x XOR x = 0"
  | And_assoc -> "(x AND y) AND z = x AND (y AND z)"
  | And_comm -> "x AND y = y AND x"
  | And_self -> "x AND x = x"
  | And_ones -> "x AND 1 = x"
  | And_xor -> "x AND (y XOR z) = (x AND y) XOR (x AND z)"
  | Or_def -> "x OR y = (x XOR y) XOR (x AND y)"
  | Not_def -> "NOT x = x XOR 1"
  | Zero_xor | Xor_left_comm | Xor_right_comm | Xor_swap | And_left_comm | And_left_self | And_zero | Zero_and | Ones_and | Xor_and -> "a derived law"

type structure = {
  env : environment;
  scope : (string * simple_type) list;
  bound : World.t;
  ty : simple_type;
  and_f : term;
  xor_f : term;
  or_f : term option;
  not_f : term option;
  zero : term;
  ones : term option;
  candidates : (string list * thm) list;
      (** Every law that holds at the carrier and might prove a statement:
          those registered [[algebra]] there and the goal's assumptions, each
          with the operations it mentions. *)
  simp : Simp.simpset;
  laws : (law, thm) Hashtbl.t;
  schemes : (law, term list * thm) Hashtbl.t;
      (** Each law with its variables free: one instantiation then replaces
          them all at once. *)
}

let and_ s a b = make_applications (s.and_f, [ a; b ])
let xor s a b = make_applications (s.xor_f, [ a; b ])
let get what = function Some x -> x | None -> fail "%s is not available here" what
let ones s = get "the all-ones constant" s.ones

let rec law s key =
  match Hashtbl.find_opt s.laws key with
  | Some th -> th
  | None ->
      let th = derive s key in
      Hashtbl.add s.laws key th;
      th

and scheme s key =
  match Hashtbl.find_opt s.schemes key with
  | Some scheme -> scheme
  | None ->
      let th = law s key in
      let vars, _ = strip_forall (conclusion th) in
      let scheme = (vars, specialise_list vars th) in
      Hashtbl.add s.schemes key scheme;
      scheme

(** The law at the given terms. *)
and inst s key args = Algebra_terms.instantiate ~engine:"bitwise" (scheme s key) args

(** A law of the goal's operations, by its statement: a direct instance of a
    registered law or assumption, else what the simplifier proves from the
    laws about the operations it mentions. *)
and registered s vars l r =
  let statement = make_equation (l, r) in
  match Algebra_laws.establish s.env s.simp ~bound:s.bound
          (fun () -> [], Algebra_laws.relevant s.candidates [ statement ]) statement with
  | Some th -> generalise_list vars th
  | None -> fail "cannot establish %s at this type" (s.env.show statement)

and derive s key =
  let v name = make_variable ("bitwise_" ^ name, s.ty) in
  let x = v "x" and y = v "y" and z = v "z" in
  let xor = xor s in
  let ( >> ) = transitivity in
  let xor_c th1 th2 = application_congruence (apply_to_term s.xor_f th1) th2 in
  let and_c th1 th2 = application_congruence (apply_to_term s.and_f th1) th2 in
  (* x ∘ (y ∘ z) = y ∘ (x ∘ z), from associativity and commutativity *)
  let left_comm assoc comm op =
    generalise_list [ x; y; z ]
      (sym (inst s assoc [ x; y; z ])
       >> application_congruence (apply_to_term op (inst s comm [ x; y ])) (reflexive z)
       >> inst s assoc [ y; x; z ]) in
  match key with
  | Xor_assoc -> registered s [ x; y; z ] (xor (xor x y) z) (xor x (xor y z))
  | Xor_comm -> registered s [ x; y ] (xor x y) (xor y x)
  | Xor_zero -> registered s [ x ] (xor x s.zero) x
  | Xor_self -> registered s [ x ] (xor x x) s.zero
  | And_assoc -> registered s [ x; y; z ] (and_ s (and_ s x y) z) (and_ s x (and_ s y z))
  | And_comm -> registered s [ x; y ] (and_ s x y) (and_ s y x)
  | And_self -> registered s [ x ] (and_ s x x) x
  | And_ones -> registered s [ x ] (and_ s x (ones s)) x
  | And_xor -> registered s [ x; y; z ] (and_ s x (xor y z)) (xor (and_ s x y) (and_ s x z))
  | Or_def ->
      let or_f = get "disjunction" s.or_f in
      registered s [ x; y ] (make_applications (or_f, [ x; y ])) (xor (xor x y) (and_ s x y))
  | Not_def ->
      let not_f = get "complement" s.not_f in
      registered s [ x ] (make_application (not_f, x)) (xor x (ones s))
  | Zero_xor -> generalise_list [ x ] (inst s Xor_comm [ s.zero; x ] >> inst s Xor_zero [ x ])
  | Xor_left_comm -> left_comm Xor_assoc Xor_comm s.xor_f
  | And_left_comm -> left_comm And_assoc And_comm s.and_f
  | Xor_right_comm ->
      (* (x ⊕ y) ⊕ z = x ⊕ (y ⊕ z) = x ⊕ (z ⊕ y) = (x ⊕ z) ⊕ y *)
      generalise_list [ x; y; z ]
        (inst s Xor_assoc [ x; y; z ]
         >> application_congruence (apply_to_term s.xor_f (reflexive x)) (inst s Xor_comm [ y; z ])
         >> sym (inst s Xor_assoc [ x; z; y ]))
  | Xor_swap ->
      (* (x ⊕ y) ⊕ (z ⊕ w) = x ⊕ (y ⊕ (z ⊕ w)) = x ⊕ (z ⊕ (y ⊕ w)) = (x ⊕ z) ⊕ (y ⊕ w) *)
      let w = v "w" in
      generalise_list [ x; y; z; w ]
        (inst s Xor_assoc [ x; y; xor z w ]
         >> application_congruence (apply_to_term s.xor_f (reflexive x)) (inst s Xor_left_comm [ y; z; w ])
         >> sym (inst s Xor_assoc [ x; z; xor y w ]))
  | And_left_self ->
      (* x ∧ (x ∧ y) = (x ∧ x) ∧ y = x ∧ y *)
      generalise_list [ x; y ]
        (sym (inst s And_assoc [ x; x; y ]) >> and_c (inst s And_self [ x ]) (reflexive y))
  | And_zero ->
      (* x ∧ 0 = x ∧ (0 ⊕ 0) = (x ∧ 0) ⊕ (x ∧ 0) = 0 *)
      generalise_list [ x ]
        (application_congruence (apply_to_term s.and_f (reflexive x)) (sym (inst s Xor_self [ s.zero ]))
         >> inst s And_xor [ x; s.zero; s.zero ]
         >> inst s Xor_self [ and_ s x s.zero ])
  | Zero_and -> generalise_list [ x ] (inst s And_comm [ s.zero; x ] >> inst s And_zero [ x ])
  | Ones_and -> generalise_list [ x ] (inst s And_comm [ ones s; x ] >> inst s And_ones [ x ])
  | Xor_and ->
      (* (x ⊕ y) ∧ z = z ∧ (x ⊕ y) = (z ∧ x) ⊕ (z ∧ y) = (x ∧ z) ⊕ (y ∧ z) *)
      generalise_list [ x; y; z ]
        (inst s And_comm [ xor x y; z ]
         >> inst s And_xor [ z; x; y ]
         >> xor_c (inst s And_comm [ z; x ]) (inst s And_comm [ z; y ]))

(** Whether a law can be had. *)
let available s key = Algebra_terms.available (law s) key

(** {1 Reading the carrier}

    Nothing is known of the carrier by name.  Its operations are the
    prelude's; its zero is the constant [c] of whichever registered law or
    assumption reads [x XOR c = x], and its all-ones constant the [c] of one
    that reads [x AND c = x], with [c] closed, so that at the Booleans they
    are [False] and [True], and at the words of a width [0] and [-1]. *)

let app2 = Algebra_terms.app2

let mentions f t =
  let rec go t = alpha_equal t f || (match t with
      | Application (a, b, _) -> go a || go b
      | Abstraction (_, body, _) -> go body
      | Constant _ | Variable _ -> false) in
  go t

(** The constants [c] of the laws [x ∘ c = x] and [c ∘ x = x] among the
    candidates. *)
let identities op candidates =
  List.fold_left (fun found (_, th) ->
      let vars, body = strip_forall (conclusion th) in
      let variable x = List.exists (alpha_equal x) vars in
      let closed c = not (List.exists (fun v -> List.exists (alpha_equal v) vars) (free_variables c)) in
      let constant = match as_equation body with
        | Some (l, r) ->
            (match app2 op l with
             | Some (x, c) when variable x && alpha_equal r x && closed c -> Some c
             | Some (c, x) when variable x && alpha_equal r x && closed c -> Some c
             | _ -> None)
        | None -> None in
      match constant with
      | Some c when not (List.exists (alpha_equal c) found) -> found @ [ c ]
      | _ -> found) [] candidates

(** The goal type's structure: its conjunction and exclusive disjunction, the
    zero and the core laws of the Boolean ring, and whichever of the
    all-ones constant, disjunction and complement have the laws that tie them
    to those. *)
let structure (env : environment) (goal : Tactics.goal) ty canonical =
  let scope = Tactics.goal_scope goal in
  let op name = Algebra_laws.operation env.signature ~resolve:env.resolve ~scope
      (Algebra_laws.operations ^ name) 1 ty in
  let and_f, xor_f = match op "bitwise_and", op "bitwise_xor" with
    | Some a, Some x -> (a, x)
    | _ -> fail "%s has no bitwise conjunction and exclusive disjunction here" (env.show_type ty) in
  let canonically th = try Some (conversion_rule canonical th) with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> None in
  let bound = goal.bound in
  let equation th =
    match destruct_equation (snd (strip_forall (conclusion th))) with _ -> true | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> false in
  let assumed = List.filter_map (fun (_, th) -> if equation th then canonically th else None) goal.asl in
  let candidates =
    List.filter_map (fun (used, th) ->
        if World.leq (grade th) bound then Option.map (fun th -> (used, th)) (canonically th) else None)
      (Algebra_laws.available ~resolve:env.resolve ~is_class:env.is_class ~dictionaries:env.dictionaries
         ~scope ty env.laws)
    @ List.map (fun th -> (Algebra_laws.operations_in (conclusion th), th)) assumed in
  let start zero =
    { env; scope; bound; ty; and_f; xor_f; or_f = None; not_f = None; zero; ones = None; candidates;
      simp = Simp.with_control env.simplifier env.control;
      laws = Hashtbl.create 32; schemes = Hashtbl.create 32 } in
  let zeros = identities xor_f candidates in
  if List.is_empty zeros then
    fail "no law x XOR c = x for a constant c is registered or assumed at this type";
  let attempt zero =
    let s = start zero in
    match List.find_opt (fun key -> not (available s key)) core with
    | None -> Ok s
    | Some key -> Error (law_name key) in
  let rec choose missing = function
    | [] -> fail "cannot establish %s at this type" (String.concat " or " (List.rev missing))
    | zero :: rest -> (match attempt zero with Ok s -> s | Error m -> choose (m :: missing) rest) in
  let s = choose [] zeros in
  let s =
    match List.find_map (fun one -> let s' = { s with ones = Some one } in if available s' And_ones then Some s' else None)
            (identities and_f candidates) with
    | Some s' -> s'
    | None -> s in
  let s = match op "bitwise_or" with
    | Some f when (let s' = { s with or_f = Some f } in available s' Or_def) -> { s with or_f = Some f }
    | _ -> s in
  match op "bitwise_not" with
  | Some f when Option.is_some s.ones && (let s' = { s with not_f = Some f } in available s' Not_def) -> { s with not_f = Some f }
  | _ -> s

(** {1 Polynomials}

    A monomial is the sorted list of the indices of its distinct atoms, and
    a polynomial the list of its distinct monomials in increasing order, by
    size and then by atoms: the polynomial over the two-element field whose
    terms they are.  The empty monomial is the all-ones constant and the
    empty polynomial zero.  Rendering is fixed: a monomial is a right-nested
    conjunction of its atoms and a polynomial the right-nested exclusive
    disjunction of its monomials. *)

type monomial = int list
type polynomial = monomial list

let compare_monomial a b =
  let c = Int.compare (List.length a) (List.length b) in
  if c <> 0 then c else compare a b

module Terms = Algebra_terms.Terms
module Monomials = Algebra_terms.Monomials

(** Polynomials as keys, hashed over their whole length, as monomials are. *)
let hash_monomial = Algebra_terms.hash_ints

let hash_polynomial p = Algebra_terms.hash_ints (List.map hash_monomial p)

module Polynomials = Hashtbl.Make (struct
  type t = polynomial
  let equal = ( = )
  let hash = hash_polynomial
end)

module Products = Hashtbl.Make (struct
  type t = monomial * monomial
  let equal = ( = )
  let hash (a, b) = (hash_monomial a * 31 + hash_monomial b) land max_int
end)

type normaliser = {
  s : structure;
  atoms : Algebra_terms.atoms;
  monomials : term Monomials.t;
  polynomials : term Polynomials.t;
      (** Rendered terms are shared rather than rebuilt: the kernel charges
          for every node it is handed afresh. *)
  products : (thm * monomial) Products.t;
  normalised : (thm * polynomial) Terms.t;
      (** A subterm met again is not normalised again, so a term that
          shares subterms has a proof as small as its DAG. *)
}

let make s =
  { s; atoms = Algebra_terms.atoms (); monomials = Monomials.create 64;
    polynomials = Polynomials.create 256; products = Products.create 64; normalised = Terms.create 64 }

let atom_index n t = Algebra_terms.atom_index n.atoms t

let atom n i = Algebra_terms.atom n.atoms i

let memo = Algebra_terms.memo

let rec rmono n m =
  memo Monomials.find_opt Monomials.add n.monomials m (fun () ->
      match m with
      | [] -> ones n.s
      | [ i ] -> atom n i
      | i :: rest -> and_ n.s (atom n i) (rmono n rest))

let rec rpoly n p =
  memo Polynomials.find_opt Polynomials.add n.polynomials p (fun () ->
      match p with
      | [] -> n.s.zero
      | [ m ] -> rmono n m
      | m :: rest -> xor n.s (rmono n m) (rpoly n rest))

(** More monomials than a proof can reasonably carry: a disjunction of a few
    dozen variables has exponentially many. *)
let monomial_limit = 512

let checked p =
  if List.compare_length_with p monomial_limit > 0 then
    fail "the normal form has more than %d monomials" monomial_limit
  else p

(** {1 Proof-producing algebra} *)

let ( >> ) = transitivity

let xor_c s th1 th2 = application_congruence (apply_to_term s.xor_f th1) th2
let and_c s th1 th2 = application_congruence (apply_to_term s.and_f th1) th2

(** [⊢ R(p) XOR R(q) = R(p ⊕ q)]: the two sorted sums merged, a monomial in
    both cancelling, as in the sum of two polynomials with coefficients
    modulo two. *)
let rec poly_xor n p q =
  let s = n.s in
  Search_control.step s.env.control;
  let inst = inst s in
  let cons t th rest =
    let th = xor_c s (reflexive (rmono n t)) th in
    if List.is_empty rest then th >> inst Xor_zero [ rmono n t ] else th in
  match p, q with
  | [], _ -> (inst Zero_xor [ rpoly n q ], q)
  | _, [] -> (inst Xor_zero [ rpoly n p ], p)
  | t :: p', u :: q' ->
      let order = compare_monomial t u in
      if order < 0 then
        if List.is_empty p' then (reflexive (xor s (rmono n t) (rpoly n q)), t :: q)
        else
          let th, r = poly_xor n p' q in
          (inst Xor_assoc [ rmono n t; rpoly n p'; rpoly n q ] >> cons t th r, t :: r)
      else if order > 0 then
        if List.is_empty q' then (inst Xor_comm [ rpoly n p; rmono n u ], u :: p)
        else
          let th, r = poly_xor n p q' in
          (inst Xor_left_comm [ rpoly n p; rmono n u; rpoly n q' ] >> cons u th r, u :: r)
      else
        let x = rmono n t in
        let cancel = inst Xor_self [ x ] in
        match p', q' with
        | [], [] -> (cancel, [])
        | [], _ ->
            (sym (inst Xor_assoc [ x; x; rpoly n q' ]) >> xor_c s cancel (reflexive (rpoly n q'))
             >> inst Zero_xor [ rpoly n q' ], q')
        | _, [] ->
            (inst Xor_right_comm [ x; rpoly n p'; x ] >> xor_c s cancel (reflexive (rpoly n p'))
             >> inst Zero_xor [ rpoly n p' ], p')
        | _ ->
            let th, r = poly_xor n p' q' in
            (inst Xor_swap [ x; rpoly n p'; x; rpoly n q' ] >> xor_c s cancel th >> inst Zero_xor [ rpoly n r ], r)

(** [⊢ a AND R(m) = R(a ∪ m)] for a nonempty monomial [m]: the atom placed
    where it sorts, or absorbed where [m] has it. *)
let rec insert n a m =
  let s = n.s in
  let inst = inst s in
  match m with
  | [] -> invalid_arg "bitwise: inserting into an empty monomial"
  | b :: r ->
      if a < b then (reflexive (and_ s (atom n a) (rmono n m)), a :: m)
      else if a = b then
        if List.is_empty r then (inst And_self [ atom n a ], m)
        else (inst And_left_self [ atom n a; rmono n r ], m)
      else if List.is_empty r then (inst And_comm [ atom n a; atom n b ], [ b; a ])
      else
        let th, r' = insert n a r in
        (inst And_left_comm [ atom n a; atom n b; rmono n r ] >> and_c s (reflexive (atom n b)) th, b :: r')

(** [⊢ R(m1) AND R(m2) = R(m1 ∪ m2)]. *)
let mono_times n m1 m2 =
  memo Products.find_opt Products.add n.products (m1, m2) (fun () ->
      let s = n.s in
      let rec merge m1 m2 = match m1 with
        | [] -> invalid_arg "bitwise: merging an empty monomial"
        | [ a ] -> insert n a m2
        | a :: r1 ->
            let th, m' = merge r1 m2 in
            let th', m'' = insert n a m' in
            (inst s And_assoc [ atom n a; rmono n r1; rmono n m2 ] >> and_c s (reflexive (atom n a)) th >> th', m'') in
      if List.is_empty m1 then (inst s Ones_and [ rmono n m2 ], m2)
      else if List.is_empty m2 then (inst s And_ones [ rmono n m1 ], m1)
      else merge m1 m2)

(** [⊢ M AND R(q) = R(m q)]: the monomial distributed over the sum. *)
let rec mono_poly n m q =
  let s = n.s in
  Search_control.step s.env.control;
  match q with
  | [] -> (inst s And_zero [ rmono n m ], [])
  | [ u ] -> let th, r = mono_times n m u in (th, [ r ])
  | u :: q' ->
      let th1, mu = mono_times n m u in
      let th2, r2 = mono_poly n m q' in
      let th3, r = poly_xor n [ mu ] r2 in
      (inst s And_xor [ rmono n m; rmono n u; rpoly n q' ] >> xor_c s th1 th2 >> th3, checked r)

(** [⊢ R(p) AND R(q) = R(p q)]. *)
let rec poly_and n p q =
  let s = n.s in
  match p with
  | [] -> (inst s Zero_and [ rpoly n q ], [])
  | [ t ] -> mono_poly n t q
  | t :: p' ->
      let th1, r1 = mono_poly n t q in
      let th2, r2 = poly_and n p' q in
      let th3, r = poly_xor n r1 r2 in
      (inst s Xor_and [ rmono n t; rpoly n p'; rpoly n q ] >> xor_c s th1 th2 >> th3, checked r)

(** {1 Reading terms} *)

type shape =
  | Xor of term * term
  | And of term * term
  | Or of term * term
  | Not of term
  | Zero
  | Ones
  | Atom

let shape s t =
  if alpha_equal t s.zero then Zero
  else if (match s.ones with Some one -> alpha_equal t one | None -> false) then Ones
  else match app2 s.xor_f t with
    | Some (a, b) -> Xor (a, b)
    | None -> match app2 s.and_f t with
      | Some (a, b) -> And (a, b)
      | None ->
          match Option.bind s.or_f (fun f -> app2 f t) with
          | Some (a, b) -> Or (a, b)
          | None ->
              match s.not_f, t with
              | Some f, Application (g, a, _) when alpha_equal g f -> Not a
              | (Some _ | None), (Variable _ | Constant _ | Application _ | Abstraction _) -> Atom

(** Quote the term DAG for the checked generated decision procedure. Atom
    numbering is shared with kernel reconstruction, so the returned natural
    indices identify exactly the terms that [norm] will render. *)
let quote n =
  let quoted = Terms.create 64 in
  let rec go t =
    match Terms.find_opt quoted t with
    | Some expression -> expression
    | None ->
        Search_control.step n.s.env.control;
        let expression = match shape n.s t with
          | Xor (a, b) ->
              let left = go a in
              let right = go b in
              Native.BitXor (left, right)
          | And (a, b) ->
              let left = go a in
              let right = go b in
              Native.BitAnd (left, right)
          | Or (a, b) ->
              let left = go a in
              let right = go b in
              Native.BitOr (left, right)
          | Not a -> Native.BitNot (go a)
          | Zero -> Native.BitZero
          | Ones -> Native.BitOne
          | Atom -> Native.BitAtom
              (Graded_rational.natural_of_small (atom_index n t)) in
        Terms.add quoted t expression;
        expression in
  go

(** Decode one generated canonical form. A result referring to an atom
    quotation did not introduce is a defect of the generated procedure. *)
let decode_polynomial n polynomial =
  let decode value =
    match Graded_rational.natural_index value with
    | Some index ->
        (match atom n index with
         | _ -> index
         | exception Invalid_argument _ ->
             Internal_error.violated (Printf.sprintf "a generated bitwise normal form refers to unknown atom %d" index))
    | None -> Internal_error.violated "a generated bitwise normal form has an oversized atom index" in
  List.map (List.map decode) polynomial

(** [⊢ t = R(p)] for the term's normal form [p]. *)
let rec norm n t =
  match Terms.find_opt n.normalised t with
  | Some result -> result
  | None ->
      Search_control.step n.s.env.control;
      let s = n.s in
      let result = match shape s t with
        | Xor (a, b) ->
            let ta, pa = norm n a and tb, pb = norm n b in
            let th, r = poly_xor n pa pb in
            (xor_c s ta tb >> th, checked r)
        | And (a, b) ->
            let ta, pa = norm n a and tb, pb = norm n b in
            let th, r = poly_and n pa pb in
            (and_c s ta tb >> th, r)
        | Or (a, b) -> via n (inst s Or_def [ a; b ])
        | Not a -> via n (inst s Not_def [ a ])
        | Zero -> (reflexive t, [])
        | Ones -> (reflexive t, [ [] ])
        | Atom -> (reflexive t, [ [ atom_index n t ] ]) in
      Terms.add n.normalised t result;
      result

(** Normalise the right side of [⊢ t = t'], giving [⊢ t = R(p)]. *)
and via n th =
  let th', p = norm n (right_side (conclusion th)) in
  (th >> th', p)

(** {1 The tactic} *)

(** A normal form as a refusal prints it: its first monomials in the goal's
    own notation, with a count of the rest. *)
let display (env : environment) n p =
  let shown = 8 in
  if List.compare_length_with p shown <= 0 then env.show (rpoly n p)
  else
    Printf.sprintf "%s XOR … (%d more monomials)"
      (env.show (rpoly n (List.filteri (fun index _ -> index < shown) p))) (List.length p - shown)

(** The operations of the goal that were left as atoms for want of their laws. *)
let opaque s sides =
  let note present what = if present then [ what ] else [] in
  let has f = match f with Some f -> List.exists (mentions f) sides | None -> false in
  let class_op name = Algebra_laws.operation s.env.signature ~resolve:s.env.resolve ~scope:s.scope
      (Algebra_laws.operations ^ name) 1 s.ty in
  let unread name known what =
    note (Option.is_none known && has (class_op name)) what in
  unread "bitwise_or" s.or_f (law_name Or_def ^ " is not registered, so OR is an atom")
  @ unread "bitwise_not" s.not_f
    (if Option.is_none s.ones then "no law x AND c = x gives the all-ones constant, so NOT is an atom"
     else law_name Not_def ^ " is not registered, so NOT is an atom")

let normalise_sides (env : environment) (goal : Tactics.goal) =
  let ty = match as_equation goal.w with
    | Some (l, _) when not (type_equal (type_of l) prop_type) -> type_of l
    | _ -> fail "the goal is not an equation between bitwise expressions" in
  let canonical = Dictionary_matching.canonical_dictionaries_conversion env.dictionaries in
  let s = structure env goal ty canonical in
  let n = make s in
  let w_th = canonical goal.w in
  let l, r = destruct_equation (right_side (conclusion w_th)) in
  let decision = Proof_trace.span Proof_trace.Engine "bitwise generated decision" (fun () ->
      let quote = quote n in
      let left = quote l in
      let right = quote r in
      (* Generated recursion exposes a hook at every source-level recursive
         entry, substantially finer than the tactic's algebraic search steps.
         Charge native work for every entry and one search step per small,
         fixed group, while polling cancellation at every batch of entries. *)
      let pending = ref 0 in
      let charge steps =
        Work_budget.charge steps;
        Search_control.poll env.control;
        let entries = !pending + steps in
        pending := entries mod 8;
        Search_control.charge env.control (entries / 8) in
      let answer = Solver_control.with_charge ~charge (fun () ->
          Native.decide_bitwise
            (Graded_rational.natural_of_small monomial_limit) left right) in
      if !pending > 0 then Search_control.step env.control;
      answer) in
  match decision with
  | Native.BitwiseTooLarge ->
      fail "the normal form has more than %d monomials" monomial_limit
  | Native.BitwiseDifferent (left, right) ->
      let pl = decode_polynomial n left and pr = decode_polynomial n right in
      let notes = match opaque s [ l; r ] with
        | [] -> ""
        | notes -> " (" ^ String.concat "; " notes ^ ")" in
      fail "the two sides differ: the left is %s, the right is %s%s"
        (display env n pl) (display env n pr) notes
  | Native.BitwiseEquivalent expected ->
      let expected = decode_polynomial n expected in
      Proof_trace.span Proof_trace.Engine "bitwise kernel reconstruction" (fun () ->
        let tl, pl = norm n l and tr, pr = norm n r in
        if pl <> expected || pr <> expected then
          Internal_error.violated "the kernel normal form of a bitwise equation is not the generated decision's";
        equality_modus_ponens (sym w_th) (tl >> sym tr))

let prove env goal =
  match normalise_sides env goal with
  | th -> Ok th
  | exception (Failure message | Kernel.Refused message | Refusal.Refused message) when String.starts_with ~prefix:"bitwise: " message -> Error message
  | exception (Failure message | Kernel.Refused message | Refusal.Refused message) -> Error ("bitwise: internal inference failed: " ^ message)

let bitwise_tactic env goal =
  Proof_trace.span Proof_trace.Engine "bitwise" ~detail:(fun () -> Trace_printing.summary goal.Tactics.w) @@ fun () ->
  match prove env goal with
  | Ok th -> Tactics.accept_as "bitwise" th goal
  | Error message -> Refusal.refuse message
