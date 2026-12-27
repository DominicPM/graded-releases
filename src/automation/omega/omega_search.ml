[@@@warning "+4"]

(** The omega test with certificates.  See the interface for what is decided;
    the comments here say why each step is a valid combination. *)

module Z = Big_integer
module F = Linear_form
module C = Linear_certificate

type outcome = Refuted of C.refutation | Satisfiable | Gave_up of string

type result = { outcome : outcome; expand : F.t -> F.t }

exception Gave_up_with of string
exception Refuted_with of C.refutation

let first_introduced = 1_000_000
let maximum_cases = 256
let maximum_constraints = 20000

let two = Z.of_int 2

(** {1 The search's state} *)

type context = {
  tick : unit -> unit;
  builder : C.builder;
  mutable hypotheses : int;
  mutable variables : int;
  mutable definitions : (F.Variable.t * F.t) list;  (** newest first *)
  relaxation : (int * F.constraint_ array -> C.cert option) option;
  histories : (int, int list) Hashtbl.t;
      (** For a constraint of a run of eliminations, the constraints the run
          began with that it is a combination of. *)
}

let fact form : F.constraint_ = { form; strict = false }

let form (c : C.cert) = c.fact.form

let rec union p q = match p, q with
  | [], r | r, [] -> r
  | a :: p', b :: q' -> if a < b then a :: union p' q else if b < a then b :: union p q' else a :: union p' q'

let history ctx (c : C.cert) = match Hashtbl.find_opt ctx.histories c.id with Some h -> h | None -> [ c.id ]

(** [Σ kᵢ ⋅ cᵢ + slack], remembering which constraints of the run it combines. *)
let combine ctx ?slack parts =
  let c = C.combine ctx.builder ?slack parts in
  Hashtbl.replace ctx.histories c.id (List.fold_left (fun h (_, part) -> union h (history ctx part)) [] parts);
  c

(** A hypothesis of a case split, with its number. *)
let hypothesis ctx f =
  let id = ctx.hypotheses in
  ctx.hypotheses <- id + 1;
  (id, C.hypothesis ctx.builder id (fact f))

(** A form over the problem's variables: each variable a modular
    substitution introduced is replaced by its definition, the newest first,
    since a definition mentions only variables older than itself. *)
let expand ctx f =
  List.fold_left (fun f (v, d) ->
      let a = F.coefficient v f in
      if Z.is_zero a then f else F.add (F.without v f) (F.scale a d)) f ctx.definitions

(** An inequality [f ≥ 0] proved by its certificate; an equality [e = 0] by
    both [e ≥ 0] and [-e ≥ 0]. *)
type equation = { pos : C.cert; neg : C.cert }

(** {1 Normalising constraints} *)

let tighten ctx g (c : C.cert) =
  let t = C.tighten ctx.builder g c in
  Hashtbl.replace ctx.histories t.id (history ctx c);
  t

(** The constraint divided by the divisor of its coefficients, or [None] when
    it is trivial; a false constant is a refutation. *)
let normalise_inequality ctx (c : C.cert) =
  if F.is_constant (form c) then
    if Z.is_negative (form c).constant then raise (Refuted_with (Absurd c)) else None
  else
    let g = F.content (form c) in
    if Z.is_one g then Some c else Some (tighten ctx g c)

(** The equation divided by the divisor of its coefficients: exactly when it
    divides the constant, and otherwise the two inequalities, tightened,
    have constants [⌊c / g⌋] and [⌊-c / g⌋] adding to [-1]. *)
let normalise_equation ctx (q : equation) =
  let f = form q.pos in
  if F.is_constant f then
    if Z.is_zero f.constant then None
    else raise (Refuted_with (Absurd (if Z.is_negative f.constant then q.pos else q.neg)))
  else
    let g = F.content f in
    if Z.is_one g then Some q
    else
      let pos = tighten ctx g q.pos and neg = tighten ctx g q.neg in
      if Option.is_some (Z.quotient_exact f.constant g) then Some { pos; neg }
      else raise (Refuted_with (Absurd (combine ctx [ (Z.one, pos); (Z.one, neg) ])))

(** {1 Eliminating equalities} *)

(** The constraint with variable [x] removed by adding the multiple of the
    equation [q], whose coefficient at [x] is [s = ±1], that cancels it. *)
let substitute ctx x s (q : equation) (c : C.cert) =
  let a = F.coefficient x (form c) in
  if Z.is_zero a then c
  else
    let lambda = Z.neg (Z.mul a s) in
    combine ctx [ (Z.one, c); (Z.abs lambda, if Z.sign lambda > 0 then q.pos else q.neg) ]

let unit_coefficient (q : equation) = List.find_opt (fun (_, a) -> Z.is_one (Z.abs a)) (form q.pos).terms

let smallest_coefficient (q : equation) =
  List.fold_left (fun best (v, a) ->
      match best with Some (_, b) when Z.compare (Z.abs b) (Z.abs a) <= 0 -> best | _ -> Some (v, a)) None (form q.pos).terms

let rec eliminate ctx eqs ges =
  match List.filter_map (normalise_equation ctx) eqs with
  | [] -> ges
  | eqs ->
      match List.find_map (fun q -> Option.map (fun (x, s) -> (q, x, s)) (unit_coefficient q)) eqs with
      | Some (q, x, s) ->
          let sub c = substitute ctx x s q c in
          eliminate ctx
            (List.filter_map (fun q' -> if q' == q then None else Some { pos = sub q'.pos; neg = sub q'.neg }) eqs)
            (List.map sub ges)
      | None -> modular ctx eqs ges

(** Pugh's substitution for an equation whose coefficients all exceed one.
    With [aₖ > 0] the smallest, [m = aₖ + 1] and [mod̂] the residue nearest
    zero, [m ⋅ σ - Σ (aᵢ mod̂ m) ⋅ xᵢ - (c mod̂ m) = 0] has [xₖ] with
    coefficient one, since [aₖ mod̂ m = -1].  Its variable [σ] is
    [-(Σ ⌊aᵢ / m + 1/2⌋ ⋅ xᵢ + ⌊c / m + 1/2⌋)], and with that definition the
    new equation is the negation of the old one, so each of its two
    inequalities is the other one of the old equation. *)
and modular ctx eqs ges =
  let key (q : equation) = Option.map (fun (_, a) -> Z.abs a) (smallest_coefficient q) in
  let smaller q r = match key q, key r with
    | Some a, Some b -> Z.compare a b < 0
    | Some _, None -> true
    | None, _ -> false in
  let q = List.fold_left (fun best q -> if smaller q best then q else best) (match eqs with first :: _ -> first | [] -> Refusal.refuse "omega: no equation to choose from") eqs in
  let others = List.filter (fun q' -> q' != q) eqs in
  let q = match smallest_coefficient q with
    | Some (_, a) when Z.is_negative a -> { pos = q.neg; neg = q.pos }
    | _ -> q in
  let m = match smallest_coefficient q with Some (_, a) -> Z.add a Z.one | None -> invalid_arg "Omega_search.modular" in
  let nearest a = Z.floor_div (Z.add (Z.mul two a) m) (Z.mul two m) in
  let sigma = F.Variable.of_int ctx.variables in
  ctx.variables <- ctx.variables + 1;
  let f = form q.pos in
  let definition = F.make (List.map (fun (v, a) -> (v, Z.neg (nearest a))) f.terms) (Z.neg (nearest f.constant)) in
  ctx.definitions <- (sigma, definition) :: ctx.definitions;
  let residue a = Z.sub a (Z.mul m (nearest a)) in
  let derived = F.make ((sigma, m) :: List.map (fun (v, a) -> (v, Z.neg (residue a))) f.terms)
      (Z.neg (residue f.constant)) in
  (match smallest_coefficient q with
   | Some (k, _) when Z.is_one (F.coefficient k derived) -> ()
   | _ -> raise (Gave_up_with "internal: a modular substitution has no unit coefficient"));
  let pos = C.node ctx.builder (fact derived) (Combination ([ (Z.one, q.neg) ], Z.zero))
  and neg = C.node ctx.builder (fact (F.negate derived)) (Combination ([ (Z.one, q.pos) ], Z.zero)) in
  eliminate ctx ({ pos; neg } :: q :: others) ges

(** {1 Preparing inequalities} *)

(** Prepared inequalities, and whether [combined]: none was divided or
    dropped for a stronger one, so that the counting rule of {!shadow} still
    holds of the run. *)
type prepared = Inequalities of { ges : C.cert list; combined : bool } | Equalities of equation list * C.cert list

(** The inequalities divided by their divisors, the strongest of those with
    one variable part kept, and a pair [e + c₁ ≥ 0], [-e + c₂ ≥ 0] refuted
    or turned into the equation [e + c₁ = 0]. *)
let prepare ctx ges =
  let combined = ref true in
  let ges = List.filter_map (fun (c : C.cert) ->
      let normalised = normalise_inequality ctx c in
      (match normalised with Some n when n != c -> combined := false | Some _ | None -> ());
      normalised) ges in
  let table = F.Terms.create 64 in
  List.iter (fun (c : C.cert) ->
      match F.Terms.find_opt table (form c).terms with
      | Some (d : C.cert) when Z.compare (form d).constant (form c).constant <= 0 -> combined := false
      | Some _ -> combined := false; F.Terms.replace table (form c).terms c
      | None -> F.Terms.replace table (form c).terms c) ges;
  let kept = List.sort (fun (a : C.cert) (b : C.cert) -> Int.compare a.id b.id) (F.Terms.fold (fun _ c acc -> c :: acc) table []) in
  let equations = ref [] and merged = ref [] in
  List.iter (fun (c : C.cert) ->
      let opposite = (F.negate (F.make (form c).terms Z.zero)).terms in
      match F.Terms.find_opt table opposite with
      | Some d when F.compare (F.make (form c).terms Z.zero) (F.make opposite Z.zero) < 0 ->
          let sum = Z.add (form c).constant (form d).constant in
          if Z.is_negative sum then raise (Refuted_with (Absurd (combine ctx [ (Z.one, c); (Z.one, d) ])))
          else if Z.is_zero sum then begin
            equations := { pos = c; neg = d } :: !equations;
            merged := c :: d :: !merged
          end
      | _ -> ()) kept;
  if List.is_empty !equations then Inequalities {ges = kept; combined = !combined}
  else Equalities (List.rev !equations, List.filter (fun c -> not (List.memq c !merged)) kept)

(** {1 Shadows} *)

type bounds = {
  variable : F.Variable.t;
  lowers : (C.cert * Z.t) list;  (** constraints with the variable's positive coefficient *)
  uppers : (C.cert * Z.t) list;  (** with the magnitude of its negative coefficient *)
}

let bounds_of ges =
  let table = Hashtbl.create 16 in
  List.iter (fun (c : C.cert) ->
      List.iter (fun (v, a) ->
          let lower, upper = match Hashtbl.find_opt table v with
            | Some pair -> pair
            | None -> let pair = (ref [], ref []) in Hashtbl.add table v pair; pair in
          if Z.sign a > 0 then lower := (c, a) :: !lower else upper := (c, Z.neg a) :: !upper) (form c).terms) ges;
  Hashtbl.fold (fun variable (lower, upper) acc ->
      { variable; lowers = List.rev !lower; uppers = List.rev !upper } :: acc) table []
  |> List.sort (fun a b -> F.Variable.compare a.variable b.variable)

let exact b = List.for_all (fun (_, a) -> Z.is_one a) b.lowers || List.for_all (fun (_, a) -> Z.is_one a) b.uppers

let pairs b = List.length b.lowers * List.length b.uppers

let cost b = pairs b - List.length b.lowers - List.length b.uppers

let cheapest candidates =
  List.fold_left (fun best b -> match best with Some c when cost c <= cost b -> best | _ -> Some b) None candidates

let without variable ges = List.filter (fun (c : C.cert) -> Z.is_zero (F.coefficient variable (form c))) ges

(** The real shadow: each lower and upper bound of the variable combine, by
    multipliers with no common factor, to a constraint without it, the step
    Fourier–Motzkin elimination also takes. *)
let shadow ctx ~depth b ges =
  if pairs b > maximum_constraints then raise (Gave_up_with "a variable has too many bounds to eliminate");
  let rest = without b.variable ges in
  let derived = List.concat_map (fun ((l : C.cert), _) ->
      List.map (fun ((u : C.cert), _) ->
          ctx.tick ();
          let c = C.real_shadow ctx.builder b.variable l u in
          Hashtbl.replace ctx.histories c.id (union (history ctx l) (history ctx u));
          c) b.uppers) b.lowers in
  (* After [depth] variables are eliminated, a constraint that combines more
     than [depth + 1] of the constraints the run began with is implied by the
     others (Chernikov, Kohler): the polyhedron is unchanged, and so are its
     integer points, whatever tightening did to the constraint. *)
  let derived = List.filter (fun c -> List.compare_length_with (history ctx c) (depth + 1) <= 0) derived in
  if List.length rest + List.length derived > maximum_constraints then
    raise (Gave_up_with "too many constraints arose in elimination");
  rest @ derived

(** How far above its lower bound the expression of a lower bound with
    coefficient [b] can be while the dark shadow still fails: at most
    [⌊(a_max ⋅ b - a_max - b) / a_max⌋]. *)
let grey_range a_max b = Z.floor_div (Z.sub (Z.mul a_max b) (Z.add a_max b)) a_max

let a_max_of b = List.fold_left (fun m (_, a) -> Z.max m a) Z.zero b.uppers

(** The cases a grey shadow splits into, counted up to a bound past
    {!maximum_cases}: the count is only compared with it. *)
let grey_cases b =
  let a_max = a_max_of b in
  let cap = Z.of_int (maximum_cases + 1) in
  List.fold_left (fun n (_, coefficient) ->
      let t = grey_range a_max coefficient in
      if Z.sign t >= 0 then Z.min cap (Z.add n (Z.add t Z.one)) else n) Z.zero b.lowers

(** {1 Refuting the rational relaxation} *)

(* Modular substitutions introduce variable numbers from [first_introduced]
   upwards. Give the remaining unknowns dense numbers for the simplex,
   stopping as soon as the problem exceeds its admission limits. *)
let refute_relaxation ctx ges propose =
  let limits = Linear_simplex.default_limits.weights in
  let exception Declined in
  let variables = Hashtbl.create 16 and terms = ref 0 in
  let rename (v, a) =
    ctx.tick ();
    if !terms >= limits.max_terms then raise Declined;
    incr terms;
    match Hashtbl.find_opt variables v with
    | Some i -> i, a
    | None ->
        let n = Hashtbl.length variables in
        if n >= limits.max_variables then raise Declined;
        let i = F.Variable.of_int n in
        Hashtbl.add variables v i;
        i, a in
  let input row =
    ctx.tick ();
    let f = form row in
    fact (F.make (List.map rename f.terms) f.constant) in
  try
    (* [prepare] has already discharged constant contradictions and
       opposing bounds, the only possible conflicts with at most two rows. *)
    if List.compare_length_with ges 2 <= 0 ||
       List.compare_length_with ges limits.max_inputs > 0 then raise Declined;
    let rows = Array.of_list ges in
    let inputs = Array.map input rows in
    (* The simplex numbers the normalised rows as hypotheses in its own
       certificate. Rebuild the combination on their actual derivations,
       including any tightenings, substitutions and case assumptions. *)
    let rec rebuild (c : C.cert) =
      ctx.tick ();
      match c.step with
      | Hypothesis i when 0 <= i && i < Array.length rows -> rows.(i)
      | Combination ([(k, p)], slack) when Z.is_one k && Z.is_zero slack -> rebuild p
      | Combination (parts, slack) ->
          C.combine ctx.builder ~slack (List.map (fun (k, p) -> k, rebuild p) parts)
      | Hypothesis _ | Tightened _ -> raise Declined in
    match propose (Hashtbl.length variables, inputs) with
    | None -> None
    | Some proof ->
        let root = rebuild proof in
        if F.false_constant root.fact then Some root else None
  with Declined -> None

(** {1 The search} *)

(** A refutation of the constraints and equations, or [None] when they have
    an integer solution.  With [grey] false a variable that cannot be
    eliminated exactly is eliminated by its real shadow alone, which is
    sound but may miss a refutation, and [None] then says nothing. *)
let rec solve ?(depth = 0) ctx ~grey eqs ges : C.refutation option =
  ctx.tick ();
  match prepare ctx (eliminate ctx eqs ges) with
  | exception Refuted_with r -> Some r
  | Equalities (eqs, ges) -> solve ctx ~grey eqs ges
  | Inequalities {ges; combined} ->
      (* A run of eliminations begins with the constraints it is given, and
         with the question whether they are false even over the rationals.
         A constraint divided by its divisor is no longer the combination its
         history names, and one dropped for a stronger with its variable part
         takes with it the descendants by which the counting rule of
         {!shadow} judges others implied: the run ends there, and the
         constraints begin another. *)
      let restart () = List.iter (fun (c : C.cert) -> Hashtbl.remove ctx.histories c.id) ges in
      if depth > 0 then
        if combined then inequalities ctx ~depth ~grey ges
        else begin restart (); inequalities ctx ~depth:0 ~grey ges end
      else begin
        restart ();
        match Option.bind ctx.relaxation (refute_relaxation ctx ges) with
        | Some c -> Some (Absurd c)
        | None -> inequalities ctx ~depth ~grey ges
      end

and inequalities ctx ~depth ~grey ges =
  match ges with
  | [] -> None
  | _ ->
      let all = bounds_of ges in
      match List.find_opt (fun b -> List.is_empty b.lowers || List.is_empty b.uppers) all with
      | Some b -> solve ctx ~depth:(depth + 1) ~grey [] (without b.variable ges)
      | None ->
          match cheapest (List.filter exact all) with
          | Some b -> solve ctx ~depth:(depth + 1) ~grey [] (shadow ctx ~depth:(depth + 1) b ges)
          | None ->
              if not grey then
                (match cheapest all with
                 | Some b -> solve ctx ~depth:(depth + 1) ~grey [] (shadow ctx ~depth:(depth + 1) b ges)
                 | None -> None)
              else
                let b = List.fold_left (fun best b ->
                    match best with
                    | Some c when (match Z.compare (grey_cases c) (grey_cases b) with
                        | 0 -> pairs c <= pairs b
                        | order -> order < 0) -> best
                    | _ -> Some b) None all |> Internal_error.expected "a bound among the candidates" in
                match solve ctx ~depth:(depth + 1) ~grey:false [] (shadow ctx ~depth:(depth + 1) b ges) with
                | Some r -> Some r
                | None -> dark_and_grey ctx b ges

(** The dark shadow of a variable and the grey shadows of its lower bounds;
    the problem is refuted when all of them are.  For a lower bound [b ⋅ x +
    l ≥ 0] let [v = b ⋅ x + l] and [t] its range: [v] is at most [t] or
    at least [t + 1].  With [v ≥ t + 1] for every lower bound whose range is
    not empty, each dark shadow constraint [a ⋅ l + b ⋅ u ≥ (a - 1) ⋅ (b -
    1)] is [a ⋅ (v - t - 1) + b ⋅ (-a ⋅ x + u)], which is [a ⋅ l + b ⋅ u - a ⋅
    (t + 1)], plus the constant [a ⋅ (t + 1) - (a - 1) ⋅ (b - 1)], which is
    not negative since [(a_max - 1) ⋅ (b - 1) < a_max ⋅ (t + 1)] and
    [a ≤ a_max].  Where the range is empty [(a - 1) ⋅ (b - 1)] is zero and
    the dark shadow is the real shadow.  With [v ≤ t] the value of [v] is
    one of [0, …, t], each an equation. *)
and dark_and_grey ctx b ges =
  let a_max = a_max_of b in
  let cases = grey_cases b in
  if Z.compare cases (Z.of_int maximum_cases) > 0 then
    raise (Gave_up_with (Printf.sprintf "the grey shadow has more than %d cases" maximum_cases));
  let lowers = List.map (fun ((l : C.cert), coefficient) ->
      let t = grey_range a_max coefficient in
      let split =
        if Z.is_negative t then None
        else
          let below_id, below = hypothesis ctx (F.add (F.negate (form l)) (F.constant t))
          and above_id, above = hypothesis ctx (F.add (form l) (F.constant (Z.neg (Z.add t Z.one)))) in
          Some (below_id, below, above_id, above) in
      (l, coefficient, t, split)) b.lowers in
  let dark = List.concat_map (fun ((l : C.cert), coefficient, t, split) ->
      let base = match split with Some (_, _, _, above) -> above | None -> l in
      List.map (fun ((u : C.cert), a) ->
          ctx.tick ();
          let waste = Z.mul (Z.sub a Z.one) (Z.sub coefficient Z.one) in
          let slack = match split with
            | Some _ -> Z.sub (Z.mul a (Z.add t Z.one)) waste
            | None -> Z.zero in
          if Z.is_negative slack || (split = None && not (Z.is_zero waste)) then
            raise (Gave_up_with "internal: the dark shadow is not a combination");
          combine ctx ~slack [ (a, base); (coefficient, u) ]) b.uppers) lowers in
  let rest = without b.variable ges in
  if List.length rest + List.length dark > maximum_constraints then
    raise (Gave_up_with "too many constraints arose in elimination");
  match solve ctx ~grey:true [] (rest @ dark) with
  | None -> None
  | Some dark_refutation ->
      let grey_tree (l : C.cert) t (below : C.cert) =
        let v = form l in
        let expanded = expand ctx v in
        let leaf positive negative = solve ctx ~grey:true [ { pos = positive; neg = negative } ] ges in
        let rec chain i (positive : C.cert) =
          if Z.equal i t then leaf positive below
          else
            let below_id, below_i = hypothesis ctx (F.add (F.negate v) (F.constant i))
            and above_id, above_i = hypothesis ctx (F.add v (F.constant (Z.neg (Z.add i Z.one)))) in
            match leaf positive below_i with
            | None -> None
            | Some if_below ->
                match chain (Z.add i Z.one) above_i with
                | None -> None
                | Some if_above ->
                    Some (C.Cases { form = expanded; bound = i; below = below_id; above = above_id; if_below; if_above }) in
        chain Z.zero l in
      let rec build = function
        | [] -> Some dark_refutation
        | (_, _, _, None) :: more -> build more
        | ((l : C.cert), _, t, Some (below_id, below, above_id, _)) :: more ->
            match grey_tree l t below with
            | None -> None
            | Some if_below ->
                match build more with
                | None -> None
                | Some if_above ->
                    Some (C.Cases { form = expand ctx (form l); bound = t; below = below_id; above = above_id; if_below; if_above }) in
      build lowers

let refute ?(shortcuts = true) ?relaxation ~step constraints =
  step ();
  Array.iter (fun (form : F.t) ->
      step ();
      List.iter (fun (variable, _) ->
          step ();
          if F.Variable.to_int variable >= first_introduced then
            invalid_arg "Omega_search.refute: an input variable is reserved for the search") form.terms) constraints;
  let relaxation = if shortcuts then relaxation else None in
  let ctx = { tick = step; builder = C.builder (); hypotheses = Array.length constraints; variables = first_introduced;
              definitions = []; relaxation; histories = Hashtbl.create 64 } in
  let outcome =
    if shortcuts && Generated_integer.find_model ~step constraints then Satisfiable
    else
      let ges = Array.to_list (Array.mapi (fun i f -> C.hypothesis ctx.builder i (fact f)) constraints) in
      match solve ctx ~grey:true [] ges with
      | Some r -> Refuted r
      | None -> Satisfiable
      | exception Gave_up_with reason -> Gave_up reason in
  { outcome; expand = expand ctx }
