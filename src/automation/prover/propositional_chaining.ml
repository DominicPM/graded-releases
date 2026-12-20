[@@@warning "+4"]

(** Structural proof of propositional entailments. *)
open Kernel

module Statements = Map.Make (struct type t = term let compare = alpha_compare end)

exception Unproved

let formula term = type_equal (type_of term) prop_type

(* Whether a formula has a connective that the rules take apart. *)
let compound term =
  match Syntax.connective term with
  | Conj _ | Disj _ | Imp _ | Neg _ -> true
  | Eq (a, _) -> formula a
  | Truth | Falsity | Forall _ | Exists _ | Uexists _ | Other -> false

(* The leaves of a formula's nested disjunctions, left to right. *)
let disjuncts term =
  let rec leaves acc term =
    match Syntax.connective term with
    | Disj (a, b) -> leaves (leaves acc b) a
    | Truth | Falsity | Conj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> term :: acc in
  leaves [] term

(* The number of connectives and atoms of formulas, an atom however large
   counting as one, up to a cap that no proof's budget approaches. *)
let size terms =
  let cap = 1_000_000 in
  let rec count total term =
    if total >= cap then total
    else match Syntax.connective term with
      | Conj (a, b) | Disj (a, b) | Imp (a, b) -> count (count (total + 1) a) b
      | Eq (a, b) when formula a -> count (count (total + 1) a) b
      | Neg a -> count (total + 1) a
      | Truth | Falsity | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> total + 1 in
  List.fold_left count 0 terms

(* The equation [y = x] of an equation [x = y] between terms. *)
let reversed_equation term =
  match Syntax.connective term with
  | Eq (x, y) when not (formula x) -> Some (Syntax.make_equation (y, x))
  | Truth | Falsity | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None

(* [⊢ ¬(y = x)] from [⊢ ¬(x = y)]. *)
let reversed_denial denial =
  let x, y = Syntax.destruct_equation (Syntax.destruct_negation (conclusion denial)) in
  let reversed = Syntax.make_equation (y, x) in
  let equation = Conversion.sym (Conversion.assumption reversed) in
  Logic.not_intro (Logic.discharge reversed (Logic.modus_ponens (Logic.not_elim denial) equation))

(* What is known along a branch: every fact by its statement, the
   disjunctions, denials and implications not yet used backwards along it,
   the implications that wait for their antecedents, and falsity once it
   follows. *)
type known = {
  facts : thm Statements.t;
  disjunctions : thm list;
  denials : thm list;
  implications : thm list;
  waiting : thm list Statements.t;
  falsity : thm option;
}

let nothing = {facts = Statements.empty; disjunctions = []; denials = []; implications = [];
               waiting = Statements.empty; falsity = None}

(* A known statement, an equation between terms read either way round, as
   in its denial. *)
let lookup known statement =
  match Statements.find_opt statement known.facts with
  | Some _ as found -> found
  | None ->
      match Syntax.connective statement with
      | Eq (x, y) when not (formula x) ->
          Option.map Conversion.sym (Statements.find_opt (Syntax.make_equation (y, x)) known.facts)
      | Neg equation ->
          Option.bind (reversed_equation equation) (fun reversed ->
              let denial = Syntax.make_negation reversed in
              Option.map reversed_denial (Statements.find_opt denial known.facts))
      | Truth | Falsity | Conj _ | Disj _ | Imp _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None

(* A statement that holds at once: a known one, truth, or an equation
   between a term and itself. *)
let immediate known statement =
  match lookup known statement with
  | Some _ as found -> found
  | None ->
      match Syntax.connective statement with
      | Truth -> Some Logic.truth
      | Eq (x, y) when alpha_equal x y -> Some (Conversion.reflexive x)
      | Falsity | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None

(* Whether the facts refute a statement at once: it is falsity, or its
   denial is known, or it denies a statement that holds at once. *)
let refuted known statement =
  match Syntax.connective statement with
  | Falsity -> true
  | Neg a -> Option.is_some (immediate known a)
  | Truth | Conj _ | Disj _ | Imp _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> Option.is_some (lookup known (Syntax.make_negation statement))

(* Whether a statement is one of [targets], an equation between terms read
   either way round. *)
let member targets statement =
  Statements.mem statement targets
  || match reversed_equation statement with
  | Some reversed -> Statements.mem reversed targets
  | None -> false

(* The facts with one more, taken apart: conjunctions into conjuncts, an
   equivalence into its implications, and an implication used as soon as
   its antecedent holds. A fact that meets its denial gives falsity. *)
let rec add known fact =
  if Option.is_some known.falsity then known
  else
    let statement = conclusion fact in
    match Syntax.connective statement with
    | Truth -> known
    | Falsity -> {known with falsity = Some fact}
    | Conj _ -> add (add known (Logic.left_conjunct fact)) (Logic.right_conjunct fact)
    | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other when Statements.mem statement known.facts -> known
    | (Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other) as connective ->
        let denied = match connective with
          | Neg a -> Option.map (Logic.modus_ponens (Logic.not_elim fact)) (immediate known a)
          | Truth | Falsity | Conj _ | Disj _ | Imp _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None in
        let contradiction = match denied with
          | Some _ -> denied
          | None -> Option.map (fun denial -> Logic.modus_ponens (Logic.not_elim denial) fact)
                      (lookup known (Syntax.make_negation statement)) in
        match contradiction with
        | Some falsity -> {known with falsity = Some falsity}
        | None ->
            let known = {known with facts = Statements.add statement fact known.facts} in
            let known = match connective with
              | Disj _ -> {known with disjunctions = fact :: known.disjunctions}
              | Neg _ -> {known with denials = fact :: known.denials}
              | Imp (a, _) ->
                  (match immediate known a with
                   | Some premise -> add known (Logic.modus_ponens fact premise)
                   | None ->
                       let waiting = Option.value (Statements.find_opt a known.waiting) ~default:[] in
                       {known with implications = fact :: known.implications;
                                   waiting = Statements.add a (fact :: waiting) known.waiting})
              | Eq (a, _) when formula a ->
                  let forwards, backwards = Logic.equality_implication_rule fact in
                  add (add known forwards) backwards
              | Truth | Falsity | Conj _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> known in
            match Statements.find_opt statement known.waiting with
            | None -> known
            | Some implications ->
                List.fold_left (fun known implication -> add known (Logic.modus_ponens implication fact))
                  {known with waiting = Statements.remove statement known.waiting} implications

(* The proof of a disjunction from a proof of one of its leaves. *)
let rec inject statement proof =
  if alpha_equal statement (conclusion proof) then Some proof
  else match Syntax.connective statement with
    | Disj (a, b) ->
        (match inject a proof with
         | Some left -> Some (Logic.left_disjunction left b)
         | None -> Option.map (Logic.right_disjunction a) (inject b proof))
    | Truth | Falsity | Conj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> None

let without fact = List.filter (fun other -> other != fact)

let is_falsity term =
  match Syntax.connective term with
  | Falsity -> true
  | Truth | Conj _ | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> false

type state = {
  classical : bool;
  control : Search_control.t;
  mutable fuel : int;
  mutable excluded : term list;
}

let tick state =
  Search_control.poll state.control;
  if state.fuel <= 0 then raise Unproved;
  state.fuel <- state.fuel - 1

(* Whether assuming a formula settles a goal at once: it is one of the
   goal's [targets], or the facts refute it, or it is a conjunction with
   such a conjunct. *)
let rec settles known targets formula =
  member targets formula || refuted known formula
  || match Syntax.connective formula with
  | Conj (a, b) -> settles known targets a || settles known targets b
  | Truth | Falsity | Disj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> false

(* A known disjunction each of whose leaves settles the goal, so that
   eliminating it closes every case. *)
let closable known targets =
  List.find_opt (fun fact -> List.for_all (settles known targets) (disjuncts (conclusion fact)))
    known.disjunctions

let rec prove state known goal =
  tick state;
  match known.falsity with
  | Some falsity -> Logic.contradiction goal falsity
  | None ->
      match immediate known goal with
      | Some proof -> proof
      | None ->
          let assuming a = add known (Conversion.assumption a) in
          match Syntax.connective goal with
          | Conj (a, b) -> Logic.conj (prove state known a) (prove state known b)
          | Imp (a, b) -> Logic.discharge a (prove state (assuming a) b)
          | Neg a -> Logic.not_intro (Logic.discharge a (prove state (assuming a) Syntax.falsity_term))
          | Eq (a, b) when formula a ->
              deduction_antisymmetry (prove state (assuming b) a) (prove state (assuming a) b)
          | Disj _ -> disjunction state known goal
          | Truth | Falsity | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> stuck state known goal (Statements.singleton goal ())

(* A disjunction: by a leaf that holds at once; by eliminating a known
   disjunction whose cases it closes; classically, by the cases of a leaf
   whose denial is also a leaf; by a compound leaf; and otherwise as a goal
   that no rule takes apart ([stuck]). *)
and disjunction state known goal =
  let leaves = disjuncts goal in
  match List.find_map (immediate known) leaves with
  | Some proof -> injected goal proof
  | None ->
      let targets = List.fold_left (fun set leaf -> Statements.add leaf () set) Statements.empty leaves in
      match closable known targets with
      | Some fact -> eliminate state known fact goal
      | None ->
          let opposed leaf = Statements.mem (Syntax.make_negation leaf) targets in
          match if state.classical then List.find_opt opposed leaves else None with
          | Some q -> excluded state known q goal
          | None ->
              let compound_leaf leaf = if compound leaf then attempt state known leaf else None in
              match List.find_map compound_leaf leaves with
              | Some proof -> injected goal proof
              | None -> stuck state known goal targets

and injected goal proof =
  match inject goal proof with
  | Some proof -> proof
  | None -> raise Unproved

and attempt state known goal =
  match prove state known goal with
  | proof -> Some proof
  | exception Unproved when state.fuel > 0 -> None

(* The goal from each leaf of a known disjunction, which is not eliminated
   again along these cases. *)
and eliminate state known fact goal =
  let known = {known with disjunctions = without fact known.disjunctions} in
  let rec cases proof =
    match Syntax.connective (conclusion proof) with
    | Disj (a, b) ->
        Logic.disj_cases proof (cases (Conversion.assumption a)) (cases (Conversion.assumption b))
    | Truth | Falsity | Conj _ | Imp _ | Neg _ | Eq _ | Forall _ | Exists _ | Uexists _ | Other -> prove state (add known proof) goal in
  cases fact

(* The goal from each case of [q ∨ ¬q], assumed. *)
and excluded state known q goal =
  if not (List.exists (alpha_equal q) state.excluded) then state.excluded <- q :: state.excluded;
  let denial = Syntax.make_negation q in
  Logic.disj_cases (Conversion.assumption (Syntax.make_disjunction (q, denial)))
    (prove state (add known (Conversion.assumption q)) goal)
    (prove state (add known (Conversion.assumption denial)) goal)

(* A goal, one of [targets], that no rule takes apart: by eliminating a
   known disjunction whose cases [targets] and the facts close; by a known
   implication, from its compound antecedent, that concludes a target or
   falsity; by a known denial of a compound formula, which is proved; and,
   classically, by the cases of a formula whose denial is denied. Each
   implication and denial is used so at most once along a branch. *)
and stuck state known goal targets =
  match closable known targets with
  | Some fact -> eliminate state known fact goal
  | None ->
      let concluding implication =
        let a, b = Syntax.destruct_implication (conclusion implication) in
        if compound a && (member targets b || is_falsity b) then
          let known = {known with implications = without implication known.implications} in
          Option.map (fun premise -> prove state (add known (Logic.modus_ponens implication premise)) goal)
            (attempt state known a)
        else None in
      let denying denial =
        let a = Syntax.destruct_negation (conclusion denial) in
        if compound a then
          let known = {known with denials = without denial known.denials} in
          let contradict proof = Logic.contradiction goal (Logic.modus_ponens (Logic.not_elim denial) proof) in
          Option.map contradict (attempt state known a)
        else None in
      match List.find_map concluding known.implications with
      | Some proof -> proof
      | None ->
          match List.find_map denying known.denials with
          | Some proof -> proof
          | None ->
              let doubly denial = Syntax.as_negation (Syntax.destruct_negation (conclusion denial)) in
              match if state.classical then List.find_map (fun denial ->
                  Option.map (fun q -> denial, q) (doubly denial)) known.denials else None with
              | Some (denial, q) -> excluded state {known with denials = without denial known.denials} q goal
              | None -> raise Unproved

let entails ~classical ~control facts goal =
  let fuel = 64 + 16 * size (goal :: List.map conclusion facts) in
  let state = {classical; control; fuel; excluded = []} in
  match prove state (List.fold_left add nothing facts) goal with
  | proof -> Some (proof, state.excluded)
  | exception Unproved -> None

let discharge_excluded formulas proof =
  if not (alpha_equal (conclusion proof) Syntax.falsity_term) then
    invalid_arg "Propositional_chaining.discharge_excluded: the theorem does not conclude falsity";
  List.fold_left (fun proof q ->
      let denial = Syntax.make_negation q in
      let middle = Syntax.make_disjunction (q, denial) in
      if not (List.exists (alpha_equal middle) (hypotheses proof)) then proof
      else
        let affirmed =
          Conversion.cut_hypothesis (Logic.left_disjunction (Conversion.assumption q) denial) proof in
        let denied = Logic.not_intro (Logic.discharge q affirmed) in
        Conversion.cut_hypothesis (Logic.right_disjunction q denied) proof)
    proof formulas
