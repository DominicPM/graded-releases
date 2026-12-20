[@@@warning "+4"]

(** The separation entailment method; see the interface. *)

open Kernel

type discharger = string * Tactics.tactic

type config = {
  control : Search_control.t;
  specs : Wp_rules.t;  (** Contract entailments. *)
  rules : Sep_rules.t;
  depth : int;
  dischargers : discharger list;
  show : term -> string;
}

(* A branch of the search that cannot be completed; the state's report
   says why. *)
exception Dead_end

(* One attempt at the goal. *)
type state = {
  config : config;
  instance : Sep_vocabulary.instance;
  condition : thm;  (* The instance's condition. *)
  goal : Tactics.goal;
  wp : Tactics.goal -> thm option;  (* A nested program assertion under structural connectives. *)
  defer_wp : term -> bool;  (* Expose a nested program goal for stepwise inspection. *)
  residual : bool;  (* Hypothesis atoms nothing cancels may be left as a subgoal [F ⊢ emp]. *)
  mutable used : term list;  (* The variables a fresh name avoids. *)
  mutable pure : (string * thm) list;  (* The pure facts of the hypothesis in scope. *)
  mutable left : term list;  (* Conditions left as subgoals, newest first. *)
  mutable contracts : term list;  (* Contract goals being reduced on this branch. *)
  mutable report : (int * string) option;  (* The deepest failure: goal atoms cancelled before it, and why. *)
}

let show s term = s.config.show term

let shown s atoms = String.concat ", " (List.map (show s) atoms)

let fail s depth reason =
  (match s.report with
   | Some (deepest, _) when deepest >= depth -> ()
   | Some _ | None -> s.report <- Some (depth, reason));
  raise Dead_end

(* {1 Terms} *)

let apply f arguments = Syntax.make_applications (f, arguments)

let entails s a b = apply s.instance.entails_at [a; b]

let star s a b = apply s.instance.star_at [a; b]

let emp s = s.instance.emp_at

(* The separating conjunction of atoms, right-nested; [emp] for none. *)
let rec build s = function
  | [] -> emp s
  | [atom] -> atom
  | atom :: rest -> star s atom (build s rest)

(* The arguments of a binary application of [operator], which may itself
   be an application. *)
let binary operator term =
  match Syntax.strip_applications term with
  | _, ([] | [_]) -> None
  | _, _ :: _ :: _ ->
      if alpha_equal (Syntax.operator (Syntax.operator term)) operator
      then Some (Syntax.operand (Syntax.operator term), Syntax.operand term) else None

let unary operator term =
  match operator, Syntax.strip_applications term with
  | None, _ | Some _, (_, []) -> None
  | Some operator, (_, _ :: _) ->
      if alpha_equal (Syntax.operator term) operator then Some (Syntax.operand term) else None

let pure_of s atom = unary s.instance.pure_at atom

(* The quantified witness type is chosen independently at each binder.
   The assertion carrier and all arguments of the registered operator
   remain fixed. Use the operator in the goal when rebuilding a binder. *)
let quantified operator atom =
  match operator, Syntax.as_application atom with
  | Some registered, Some (actual, family) ->
      let symbol, arguments = Syntax.strip_applications registered
      and head, parameters = Syntax.strip_applications actual in
      (match Syntax.as_constant symbol, Syntax.as_constant head with
       | Some (name, _), Some (other, _) when name = other
           && type_equal (snd (Syntax.destruct_function_type (type_of registered))) (type_of atom)
           && List.equal alpha_equal arguments parameters -> Some family
       | _ -> unary operator atom)
  | _ -> None

let exists_of s atom = quantified s.instance.exists_at atom

let is_true s atom = match s.instance.true_at with Some truth -> alpha_equal atom truth | None -> false

let wand_of s atom = match s.instance.wand_at with Some wand -> binary wand atom | None -> None

let later_of s atom = unary s.instance.later_at atom

let sides s theorem = match binary s.instance.entails_at (conclusion theorem) with
  | Some sides -> sides
  | None -> Refusal.refuse ("sep: a step concluded " ^ show s (conclusion theorem) ^ ", which is no entailment")

let remove index list = List.filteri (fun other _ -> other <> index) list

let find_index predicate list =
  let rec go index = function
    | [] -> None
    | x :: rest -> if predicate x then Some index else go (index + 1) rest in
  go 0 list

let fresh s name ty =
  let variable = Tactics.readable_variant s.used (make_variable (name, ty)) in
  s.used <- variable :: s.used;
  variable

let domain term = fst (Syntax.destruct_function_type (type_of term))

(* {1 Laws} *)

(* The variables a statement quantifies and its antecedents, in order,
   under any alternation of the two, and its final conclusion. *)
let rec strip term =
  if Syntax.is_forall term then
    let variable, body = Syntax.destruct_forall term in
    let bound, antecedents, final = strip body in
    variable :: bound, antecedents, final
  else if Syntax.is_implication term then
    let antecedent, body = Syntax.destruct_implication term in
    let bound, antecedents, final = strip body in
    bound, antecedent :: antecedents, final
  else [], [], term

let beta = Matching.beta_norm

(* A proof of [target] from a theorem stating it up to beta conversion,
   normalised within the search's allowance. *)
let conform s target theorem =
  if alpha_equal target (conclusion theorem) then theorem
  else
    let normalise term =
      try Conversion.beta_normalise_within s.config.control term
      with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> Conversion.reflexive term in
    let theorem = equality_modus_ponens (normalise (conclusion theorem)) theorem in
    equality_modus_ponens (Conversion.sym (normalise target)) theorem

(* Specialise a statement by [images] for its quantified variables in
   order, proving each antecedent by [supply]. *)
let rec instantiate theorem images supply =
  let statement = conclusion theorem in
  if Syntax.is_forall statement then
    match images with
    | image :: rest -> instantiate (Logic.specialise image theorem) rest supply
    | [] -> invalid_arg "Sep_engine.instantiate"
  else if Syntax.is_implication statement then
    instantiate (Logic.modus_ponens theorem (supply (fst (Syntax.destruct_implication statement)))) images supply
  else theorem

let matching fixed pattern target =
  match Matching.first_order fixed pattern target with
  | exception (Matching.Match_miss _ | Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
  | substitution -> Some substitution

(* One substitution matching each pattern to its target. *)
let matching_all fixed patterns targets =
  if List.compare_lengths patterns targets <> 0 then None
  else
    List.fold_left2 (fun found pattern target ->
        match found with
        | None -> None
        | Some (terms, types) ->
            Option.map (fun (more, more_types) -> terms @ more, types @ more_types)
              (matching fixed (Kernel.instantiate types (substitute terms pattern)) target))
      (Some ([], [])) patterns targets

let images bound (terms : (term * var) list) =
  let image variable = List.find_map (fun (image, var) -> if alpha_equal (var_term var) variable then Some image else None) terms in
  let found = List.map image bound in
  if List.for_all Option.is_some found then Some (List.filter_map Fun.id found) else None

(* [theorem] specialised so that the patterns [select] picks from its
   antecedents and final conclusion become [targets], its antecedents
   proved by [supply]; its type variables are instantiated first. *)
let specialised theorem ~select ~targets supply =
  let attempt theorem =
    let bound, antecedents, final = strip (conclusion theorem) in
    (* The quantified variables renamed apart from the targets', so that a
       target variable of the same name is not taken for one of them. *)
    let fixed = free_variables (conclusion theorem) in
    let _, renamed = List.fold_left (fun (avoid, renamed) variable ->
        let variant = Tactics.readable_variant avoid variable in
        variant :: avoid, renamed @ [variant])
        (fixed @ List.concat_map free_variables targets @ bound, []) bound in
    let renaming = List.map2 (fun variable variant -> variant, to_variable variable) bound renamed in
    let bound = renamed and antecedents = List.map (substitute renaming) antecedents
    and final = substitute renaming final in
    match select antecedents final with
    | None -> None
    | Some patterns ->
        Option.map (fun substitution -> theorem, bound, substitution) (matching_all fixed patterns targets) in
  let found = match attempt theorem with
    | Some (_, _, (_, (_ :: _ as types))) -> attempt (instantiate_type_variables types theorem)
    | found -> found in
  match found with
  | Some (theorem, bound, (terms, _)) -> Option.map (fun images -> instantiate theorem images supply) (images bound terms)
  | None -> None

(* {1 Discharging pure conditions} *)

let discharge s term =
  Search_control.step s.config.control;
  let facts = s.pure @ s.goal.asl in
  match List.find_opt (fun (_, theorem) -> alpha_equal (conclusion theorem) term) facts with
  | Some (_, theorem) -> Some theorem
  | None when alpha_equal term s.instance.condition_at -> Some s.condition
  | None ->
      let goal = {s.goal with asl = facts; w = term} in
      List.find_map (fun (name, tactic) ->
          match tactic goal with
          | [], justify ->
              Proof_trace.event Proof_trace.Event "discharged" (fun () -> name ^ ": " ^ show s term);
              Some (justify [])
          | _ :: _, _ -> None
          | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None) s.config.dischargers

(* A condition the discharger proves, or else assumed and left as a subgoal. *)
let established s term =
  match discharge s term with
  | Some theorem -> theorem
  | None ->
      if not (List.exists (alpha_equal term) s.left) then s.left <- term :: s.left;
      Proof_trace.event Proof_trace.Event "left" (fun () -> show s term);
      assume term

(* A proof that an atom is closed, so that the later modality may be put on it. *)
let closed s atom = match s.instance.closed_at with
  | Some closed -> discharge s (apply closed [atom])
  | None -> None

(* A proof that an atom is persistent, so that it may be duplicated. *)
let persistent s atom = match s.instance.persistent_at with
  | Some persistent -> discharge s (apply persistent [atom])
  | None -> None

(* {1 Steps from the registered laws} *)

let registered s role =
  match Sep_vocabulary.law s.instance ~condition:s.condition role with
  | Some law -> law
  | None -> Refusal.refuse ("the registered logic has no " ^ role ^ " law")

let last count list = List.filteri (fun index _ -> index >= List.length list - count) list

(* The registered law for [role] at [target], an entailment or an equation
   of assertions in either direction, its premises among [matched], which
   take part in matching, and [supplied], which do not, and its side
   conditions established. *)
let derive s role ?(matched = []) ?(supplied = []) target =
  let law = registered s role in
  let supply antecedent =
    match List.find_opt (fun premise -> alpha_equal (beta (conclusion premise)) (beta antecedent)) (matched @ supplied) with
    | Some premise -> conform s antecedent premise
    | None -> established s antecedent in
  let as_entailment () =
    specialised law ~targets:(List.map conclusion matched @ [target]) supply
      ~select:(fun antecedents final -> Some (last (List.length matched) antecedents @ [final])) in
  let as_equation left right =
    Option.map (fun equation ->
        let equation = if alpha_equal (fst (Syntax.destruct_equation (conclusion equation))) left then equation
          else Conversion.sym equation in
        let reflexive = conform s (entails s left left)
            (Option.get (specialised (registered s "reflexive") ~targets:[entails s left left] supply
                           ~select:(fun _ final -> Some [final]))) in
        equality_modus_ponens (application_congruence (reflexivity (apply s.instance.entails_at [left])) equation) reflexive)
      (List.find_map (fun equation -> specialised law ~targets:[equation] supply
                         ~select:(fun _ final -> if Syntax.is_equation final then Some [final] else None))
         [Syntax.make_equation (left, right); Syntax.make_equation (right, left)]) in
  (* An equivalence of propositions, the target either side of it. *)
  let as_iff () =
    let side pick final =
      if Syntax.is_equation final && type_equal (type_of (fst (Syntax.destruct_equation final))) prop_type
      then Some [pick (Syntax.destruct_equation final)] else None in
    match specialised law ~targets:[target] supply ~select:(fun _ -> side fst) with
    | Some equation ->
        Some (equality_modus_ponens (Conversion.sym equation) (supply (snd (Syntax.destruct_equation (conclusion equation)))))
    | None ->
        Option.map (fun equation -> equality_modus_ponens equation (supply (fst (Syntax.destruct_equation (conclusion equation)))))
          (specialised law ~targets:[target] supply ~select:(fun _ -> side snd)) in
  let derived = match as_entailment () with
    | Some theorem -> Some theorem
    | None ->
        match binary s.instance.entails_at target with
        | Some (left, right) when matched = [] && supplied = [] -> as_equation left right
        | Some _ | None -> as_iff () in
  match derived with
  | Some theorem -> conform s target theorem
  | None -> Refusal.refuse (Printf.sprintf "the %s law does not apply to %s" role (show s target))

let reflexive s term = derive s "reflexive" (entails s term term)

let is_reflexive s theorem = let a, b = sides s theorem in alpha_equal a b

let transitive s first second =
  if is_reflexive s first then second
  else if is_reflexive s second then first
  else
    let a, _ = sides s first and _, c = sides s second in
    derive s "transitive" ~matched:[first; second] (entails s a c)

let monotone s first second =
  let a, a' = sides s first and b, b' = sides s second in
  if is_reflexive s first && is_reflexive s second then reflexive s (star s a b)
  else derive s "monotone" ~matched:[first; second] (entails s (star s a b) (star s a' b'))

(* {1 Bi-entailments} *)

(* [lhs ⊣⊢ rhs], each direction proved on demand. *)
type equivalence = { lhs : term; rhs : term; forward : thm Lazy.t; backward : thm Lazy.t }

let forward e = Lazy.force e.forward

let backward e = Lazy.force e.backward

let identity s term = let proof = lazy (reflexive s term) in {lhs = term; rhs = term; forward = proof; backward = proof}

let chain s first second =
  { lhs = first.lhs; rhs = second.rhs;
    forward = lazy (transitive s (forward first) (forward second));
    backward = lazy (transitive s (backward second) (backward first)) }

let beside s first second =
  { lhs = star s first.lhs second.lhs; rhs = star s first.rhs second.rhs;
    forward = lazy (monotone s (forward first) (forward second));
    backward = lazy (monotone s (backward first) (backward second)) }

let swap e = {lhs = e.rhs; rhs = e.lhs; forward = e.backward; backward = e.forward}

let laws s ~forward ~backward left right =
  { lhs = left; rhs = right; forward = lazy (derive s forward (entails s left right));
    backward = lazy (derive s backward (entails s right left)) }

let commute s a b = laws s ~forward:"commute" ~backward:"commute" (star s a b) (star s b a)

let associate s a b c = laws s ~forward:"associate" ~backward:"associate_back" (star s (star s a b) c) (star s a (star s b c))

(* [p ⊣⊢ emp ⋆ p]: the elimination may need a side condition. *)
let unit s p = laws s ~forward:"unit_intro" ~backward:"unit_elim" p (star s (emp s) p)

(* [build la ⋆ build lb ⊣⊢ build (la @ lb)]. *)
let rec append s la lb =
  match la, lb with
  | [], _ -> swap (unit s (build s lb))
  | _, [] -> chain s (commute s (build s la) (emp s)) (swap (unit s (build s la)))
  | [_], _ -> identity s (star s (build s la) (build s lb))
  | atom :: rest, _ -> chain s (associate s atom (build s rest) (build s lb)) (beside s (identity s atom) (append s rest lb))

(* The atoms of a separating conjunction and [term ⊣⊢ build atoms]; with
   [drop], the empty assertion has none. *)
let rec flatten s ~drop term =
  match binary s.instance.star_at term with
  | Some (a, b) ->
      let la, ea = flatten s ~drop a and lb, eb = flatten s ~drop b in
      la @ lb, chain s (beside s ea eb) (append s la lb)
  | None -> if drop && alpha_equal term (emp s) then [], identity s term else [term], identity s term

(* [build atoms ⊣⊢ build (atomᵢ :: the others)]. *)
let rec move_front s atoms index =
  match atoms with
  | _ when index = 0 -> identity s (build s atoms)
  | [x; y] -> commute s x y
  | x :: tail ->
      let y = List.nth tail (index - 1) and rest = build s (remove (index - 1) tail) in
      chain s (beside s (identity s x) (move_front s tail (index - 1)))
        (chain s (swap (associate s x y rest)) (chain s (beside s (commute s x y) (identity s rest)) (associate s y x rest)))
  | [] -> invalid_arg "Sep_engine.move_front"

(* [build atoms ⊣⊢ build (the atoms in [order])]. *)
let rec permute s atoms order =
  match order with
  | [] | [_] -> identity s (build s atoms)
  | index :: rest ->
      let atom = List.nth atoms index in
      let rest = List.map (fun other -> if other > index then other - 1 else other) rest in
      chain s (move_front s atoms index) (beside s (identity s atom) (permute s (remove index atoms) rest))

(* {1 Unknown witnesses} *)

type unknowns = { metas : term list; bindings : (term * var) list }

let resolve u term = if u.bindings = [] then term else substitute u.bindings term

let is_bound u meta = List.exists (fun (_, var) -> alpha_equal (var_term var) meta) u.bindings

let open_metas u = List.filter (fun meta -> not (is_bound u meta)) u.metas

(* Extend the bindings so that [pattern] becomes [target]. *)
let bind u pattern target =
  let pattern = resolve u pattern and open_ = open_metas u in
  let fixed = List.filter (fun variable -> not (Syntax.term_member variable open_)) (free_variables pattern) in
  match matching fixed pattern target with
  | Some (terms, []) ->
      Some {u with bindings = u.bindings @ List.filter (fun (_, var) -> Syntax.term_member (var_term var) open_) terms}
  | Some (_, _ :: _) | None -> None

(* A step proved with unknowns, at their witnesses. *)
let settle u theorem =
  let bindings = List.filter (fun (_, var) -> List.exists (alpha_equal (var_term var)) (context theorem)) u.bindings in
  if bindings = [] then theorem else instantiate_variables bindings theorem

let is_frame s u atom =
  List.exists (alpha_equal atom) (open_metas u) && type_equal (type_of atom) (type_of (emp s))

(* {1 Cancellation} *)

(* Run [attempt] on each candidate in turn until one succeeds, undoing the
   subgoals a failed one left. *)
let attempts s depth candidates attempt =
  let rec go = function
    | [] -> None
    | candidate :: rest ->
        let left = s.left in
        match attempt candidate with
        | result -> Some result
        | exception Dead_end -> s.left <- left; go rest
        | exception (Failure reason | Kernel.Refused reason | Refusal.Refused reason) ->
            s.left <- left;
            (try fail s depth reason with Dead_end -> ());
            go rest in
  go candidates

exception Refused of string

(* [cancel s ~uses u hypothesis goal depth] proves
   [build hypothesis ⊢ build goal] at the witnesses it returns. [depth]
   counts the goal atoms already cancelled, [uses] the [[sep]] rules
   applied on the branch. *)
let rec cancel s ~uses u hypothesis goal depth =
  match goal with
  | [] -> u, leftover s hypothesis depth
  | atom :: rest ->
      let atom = resolve u atom in
      if is_true s atom && rest = [] then
        u, derive s "true_intro" (entails s (build s hypothesis) atom)
      else if is_frame s u atom && rest = [] then
        let whole = build s hypothesis in
        Proof_trace.event Proof_trace.Event "frame" (fun () -> show s whole);
        Option.get (bind u atom whole), reflexive s whole
      else
        match whole s hypothesis atom with
        | Some proof when rest = [] && not (List.exists (alpha_equal atom) hypothesis) -> u, proof ()
        | Some _ | None ->
            match pure_of s atom, exists_of s atom with
            | Some proposition, _ -> pure_goal s ~uses u hypothesis atom proposition rest depth
            | None, Some family when not (List.exists (alpha_equal atom) hypothesis) ->
                open_goal s ~uses u hypothesis atom family rest depth
            | None, (Some _ | None) -> cancel_atom s ~uses u hypothesis atom rest depth

(* What is left of the hypothesis when the goal is cancelled. *)
and leftover s hypothesis depth =
  let whole = build s hypothesis in
  if alpha_equal whole (emp s) then reflexive s whole
  else if s.residual then established s (entails s whole (emp s))
  else fail s depth ("the hypothesis atoms " ^ shown s hypothesis ^ " are left over, and the goal has no frame for them")

(* A last goal atom that takes the whole of what is left of the
   hypothesis, [F]: a wand [B −∗ C], by [F ⋆ B ⊢ C]; a universal
   assertion, by [F ⊢ G x] for a fixed [x]; a conjunction of assertions,
   by each conjunct from [F]. *)
and whole s hypothesis atom =
  let frame = build s hypothesis in
  let target = entails s frame atom in
  match wand_of s atom, quantified s.instance.forall_at atom, Option.bind s.instance.and_at (fun conjunction -> binary conjunction atom) with
  | Some (premise, consequence), _, _ ->
      Some (fun () ->
          let framed = star s frame premise in
          Proof_trace.event Proof_trace.Event "wand" (fun () -> show s framed ^ " ⊢ " ^ show s consequence);
          derive s "wand_intro" ~supplied:[prove s framed consequence] target)
  | None, Some family, _ ->
      Some (fun () ->
          let fixed = fresh s "x" (domain family) in
          Proof_trace.event Proof_trace.Event "fix" (fun () -> show s fixed);
          let each = Logic.generalise fixed (prove s frame (beta (apply family [fixed]))) in
          derive s "forall_intro" ~supplied:[each] target)
  | None, None, Some (left, right) ->
      Some (fun () -> derive s "and_intro" ~matched:[prove s frame left; prove s frame right] target)
  | None, None, None ->
      Option.map (fun inner -> fun () -> later_whole s hypothesis atom inner) (later_of s atom)

(* [F ⊢ ▷G]: each atom of [F] is [▷P], or closed, so that it entails its own
   later; then [▷] is taken out of [F] and stripped, leaving [F' ⊢ G]. *)
and later_whole s hypothesis atom inner =
  let hypothesis = if hypothesis = [] then [emp s] else hypothesis in
  let stripped = List.map (fun candidate ->
      match later_of s candidate with
      | Some body -> body, reflexive s candidate
      | None ->
          match closed s candidate with
          | Some _ -> candidate, derive s "later_intro" (entails s candidate (apply (Option.get s.instance.later_at) [candidate]))
          | None -> Refusal.refuse ("the hypothesis atom " ^ show s candidate ^ " is neither under the later modality nor closed"))
      hypothesis in
  let next term = apply (Option.get s.instance.later_at) [term] in
  let rec beside_all = function
    | [] -> invalid_arg "Sep_engine.beside_all"
    | [(_, proof)] -> proof
    | (_, proof) :: rest -> monotone s proof (beside_all rest) in
  (* [▷a₁ ⋆ … ⋆ ▷aₙ ⊢ ▷(a₁ ⋆ … ⋆ aₙ)]. *)
  let rec gather = function
    | [] -> invalid_arg "Sep_engine.gather"
    | [body] -> reflexive s (next body)
    | body :: rest ->
        transitive s (monotone s (reflexive s (next body)) (gather rest))
          (derive s "later_star" (entails s (star s (next body) (next (build s rest))) (next (build s (body :: rest))))) in
  let bodies = List.map fst stripped in
  Proof_trace.event Proof_trace.Event "later" (fun () -> shown s bodies ^ " ⊢ " ^ show s inner);
  let stripped_proof = derive s "later_mono" ~matched:[prove s (build s bodies) inner] (entails s (next (build s bodies)) atom) in
  transitive s (transitive s (beside_all stripped) (gather bodies)) stripped_proof

(* A pure goal atom [⌜p⌝]: the rest of the goal, then [p]. *)
and pure_goal s ~uses u hypothesis atom proposition rest depth =
  let u, inner = cancel s ~uses u hypothesis rest (depth + 1) in
  let proposition = resolve u proposition and frame = resolve u (build s rest) and atom = resolve u atom in
  let introduced = derive s "pure_intro" ~supplied:[established s proposition] (entails s frame (star s atom frame)) in
  let proof = transitive s inner introduced in
  if rest = [] then u, transitive s proof (forward (append s [atom] [])) else u, proof

(* An existential goal atom: its body with an unknown witness, which the
   cancellation of the rest determines. *)
and open_goal s ~uses u hypothesis atom family rest depth =
  let meta = fresh s "w" (domain family) in
  let raw = apply family [meta] in
  let body = beta raw in
  let atoms, opened = flatten s ~drop:true body in
  let u, inner = cancel_sorted s ~uses {u with metas = meta :: u.metas} hypothesis (atoms @ rest) depth in
  if not (is_bound u meta) then
    fail s depth ("the witness of " ^ show s atom ^ " is not determined by the hypothesis");
  let introduce = conform s (entails s body atom) (derive s "exists_intro" (entails s raw atom)) in
  let into = transitive s (backward opened) introduce in
  let connect = if rest = [] then into
    else transitive s (backward (append s atoms rest)) (monotone s into (reflexive s (build s rest))) in
  u, transitive s inner (settle u connect)

(* An atom of the goal, against each atom of the hypothesis it matches,
   and else by a [[sep]] rule. *)
and cancel_atom s ~uses u hypothesis atom rest depth =
  let matched = List.filter_map (fun (index, candidate) -> Option.map (fun u -> index, u) (bind u atom candidate))
      (List.mapi (fun index candidate -> index, candidate) hypothesis) in
  (* A persistent atom is consumed first, and kept on backtracking. *)
  let kept = List.filter (fun (index, _) -> rest <> [] && Option.is_some (persistent s (List.nth hypothesis index))) matched in
  let choices = List.map (fun choice -> choice, false) matched @ List.map (fun choice -> choice, true) kept in
  match attempts s (depth + 1) choices (fun ((index, u), keep) ->
      if keep then duplicate s ~uses u hypothesis index rest depth else take s ~uses u hypothesis index rest depth) with
  | Some result -> result
  | None ->
  match by_wand s ~uses u hypothesis atom rest depth with
  | Some result -> result
  | None ->
  match by_later s ~uses u hypothesis atom rest depth with
  | Some result -> result
  | None ->
      let reasons = ref [] in
      let nested () =
        let w = entails s (build s hypothesis) atom in
        let ctx = List.fold_left (fun ctx x -> if Syntax.term_member x ctx then ctx else x :: ctx)
            s.goal.ctx (free_variables w) in
        (* A continuation proved for every binder can close the instance
           exposed by [forall_intro] before we unfold another program rule. *)
        let cited = List.find_map (fun (_, theorem) ->
            if not (World.leq (grade theorem) s.goal.bound) then None
            else if alpha_equal (conclusion theorem) w then Some theorem
            else if Syntax.is_forall (conclusion theorem) then
              specialised theorem ~select:(fun premises final -> if premises = [] then Some [final] else None)
                ~targets:[w] (fun _ -> Refusal.refuse "sep: expected an unconditional local entailment")
            else None) s.goal.asl in
        match cited with
        | Some proof -> Some (u, conform s w proof)
        | None when s.defer_wp w && not (alpha_equal w s.goal.w) ->
          (* Carry local pure assumptions and existential witnesses across the
             structural proof before exposing the program goal at its root. *)
          let premises = List.map (fun (_, th) -> conclusion th) s.pure in
          let body = List.fold_right (fun p q -> Syntax.make_implication (p, q)) premises w in
          let outer = Tactics.goal_frees s.goal in
          let vars = List.filter (fun x -> not (Syntax.term_member x outer)) (free_variables body) in
          let obligation = List.fold_right (fun x q -> Syntax.make_forall (x, q)) vars body in
          if not (Syntax.term_member obligation s.left) then s.left <- obligation :: s.left;
          let specialised = Logic.specialise_list vars (assume obligation) in
          Some (u, List.fold_left (fun th (_, fact) -> Logic.modus_ponens th fact) specialised s.pure)
        | None -> Option.map (fun proof -> u, proof) (s.wp {s.goal with ctx; asl = s.pure @ s.goal.asl; w}) in
      match by_contract s ~uses u hypothesis atom rest depth with
      | Some result -> result
      | None ->
      match by_rule s ~uses u hypothesis atom rest depth reasons with
      | None when rest = [] ->
          (match nested () with
           | Some result -> result
           | None -> cannot_cancel s depth hypothesis atom matched !reasons)
      | Some result -> result
      | None ->
          cannot_cancel s depth hypothesis atom matched !reasons

and cannot_cancel s depth hypothesis atom matched reasons =
  let rules = match List.rev reasons with
    | [] -> "no [sep] rule rewrites the hypothesis into it"
    | reasons -> "the [sep] rules tried fail: " ^ String.concat "; " reasons in
  let matching = match matched with
    | [] -> "matches no atom of the hypothesis " ^ (if hypothesis = [] then "emp" else shown s hypothesis)
    | _ :: _ -> "matches atoms of the hypothesis, but no choice cancels the rest of the goal" in
  fail s depth (Printf.sprintf "cannot cancel the goal atom %s: it %s, and %s" (show s atom) matching rules)

(* Cancel the goal atom against hypothesis atom [index]. *)
and take s ~uses u hypothesis index rest depth =
  Search_control.step s.config.control;
  let chosen = List.nth hypothesis index and others = remove index hypothesis in
  Proof_trace.event Proof_trace.Event "cancel" (fun () -> show s chosen);
  if rest = [] && others = [] then u, reflexive s chosen
  else
    let u, inner = cancel s ~uses u others rest (depth + 1) in
    let front = forward (move_front s hypothesis index) in
    let front = if others = [] then transitive s front (backward (append s [chosen] [])) else front in
    let proof = transitive s front (monotone s (reflexive s chosen) inner) in
    if rest = [] then u, transitive s proof (forward (append s [chosen] [])) else u, proof

(* Cancel the goal atom against a copy of the persistent hypothesis atom
   [index], keeping the atom for the rest of the goal. *)
and duplicate s ~uses u hypothesis index rest depth =
  Search_control.step s.config.control;
  let chosen = List.nth hypothesis index and others = remove index hypothesis in
  Proof_trace.event Proof_trace.Event "persistent" (fun () -> show s chosen);
  let kept = chosen :: others in
  let u, inner = cancel s ~uses u kept rest (depth + 1) in
  let front = forward (move_front s hypothesis index) in
  let copies = derive s "duplicate" (entails s chosen (star s chosen chosen)) in
  let doubled =
    if others = [] then copies
    else
      let frame = build s others in
      transitive s (monotone s copies (reflexive s frame)) (forward (associate s chosen chosen frame)) in
  u, transitive s (transitive s front doubled) (monotone s (reflexive s chosen) inner)

(* Back-chain a contract A ⊢ B at a requested B, keeping every other
   goal atom in its frame. Cancellation determines the resources paying
   A; the transitivity and monotonicity laws rebuild the entailment. *)
and by_contract s ~uses u hypothesis atom rest depth =
  if uses >= s.config.depth || Wp_rules.size s.config.specs = 0 then None
  else
    let target = entails s (build s hypothesis) atom in
    if List.length s.contracts >= s.config.depth || List.exists (alpha_equal target) s.contracts then None
    else attempts s depth (Wp_rules.matching_assertion s.config.specs atom) (fun contract ->
        Search_control.step s.config.control;
        if not (World.leq (grade contract) s.goal.bound) then raise Dead_end;
        let describe () = show s (conclusion contract) in
        let stat = Proof_trace.attempt (Proof_trace.Theorem contract) Proof_trace.Specification describe ~fallback:Trace_printing.plain atom in
        let use theorem =
          Proof_trace.matched stat;
          let precondition, _ = sides s theorem in
          let framed = match rest with
            | [] -> theorem
            | _ -> monotone s theorem (reflexive s (build s rest)) in
          let needed, _ = sides s framed in
          let atoms, flat = flatten s ~drop:true needed in
          Proof_trace.event Proof_trace.Event "spec" (fun () -> describe () ^ "; requires " ^ show s precondition);
          let saved = s.contracts in
          s.contracts <- target :: saved;
          let u, paid = Fun.protect ~finally:(fun () -> s.contracts <- saved)
              (fun () -> cancel_sorted s ~uses:(uses + 1) u hypothesis atoms (depth + 1)) in
          let result = transitive s paid (settle u (transitive s (backward flat) framed)) in
          Proof_trace.used stat;
          u, result in
        let select _ final = Option.map (fun (_, result) -> [result]) (binary s.instance.entails_at final) in
        match specialised contract ~targets:[atom] ~select (established s) with
        | Some theorem -> use theorem
        | None ->
            (* A state index may occur only in the owned resource. Try each
               caller atom, backtracking if cancellation fails. *)
            let select _ final =
              Option.map (fun (owned, result) -> [result; owned]) (binary s.instance.entails_at final) in
            match attempts s depth hypothesis (fun owned ->
                Search_control.step s.config.control;
                match specialised contract ~targets:[atom; owned] ~select (established s) with
                | Some theorem -> use theorem
                | None -> raise Dead_end) with
            | Some result -> result
            | None ->
                Proof_trace.event Proof_trace.Event "spec rejected" (fun () ->
                    describe () ^ ": no applicable instance at " ^ show s atom);
                raise Dead_end)

and by_rule s ~uses u hypothesis atom rest depth reasons =
  if uses >= s.config.depth then None
  else
    let rules = List.fold_left (fun found head ->
        List.fold_left (fun found rule -> if List.memq rule found then found else found @ [rule]) found
          (Sep_rules.candidates s.config.rules ~hypothesis:head ~goal:(Sep_rules.head atom)))
        [] (List.map Sep_rules.head hypothesis) in
    attempts s depth rules (fun rule ->
        match apply_rule s ~uses u hypothesis atom rest depth rule with
        | result -> result
        | exception Refused reason ->
            reasons := (show s (conclusion rule.Sep_rules.theorem) ^ ": " ^ reason) :: !reasons;
            raise Dead_end)

(* Rewrite the atoms of the hypothesis that the left side of [rule]
   matches into its right side, whose first atom is the goal atom. *)
and apply_rule s ~uses u hypothesis atom rest depth (rule : Sep_rules.rule) =
  Search_control.step s.config.control;
  let statistic = Proof_trace.attempt (Proof_trace.Theorem rule.theorem) Proof_trace.Separation
      (fun () -> show s (conclusion rule.theorem)) ~fallback:Trace_printing.plain atom in
  let vocabulary = s.instance.vocabulary in
  let parts final = Option.map (fun (from, into) -> Sep_vocabulary.factors vocabulary from, Sep_vocabulary.factors vocabulary into)
      (Sep_vocabulary.entailment vocabulary final) in
  let from_count = match parts (let _, _, final = strip (conclusion rule.theorem) in final) with
    | Some (from, _) -> List.length from
    | None -> raise (Refused "it concludes no entailment") in
  let rec choices taken count =
    if count = 0 then [List.rev taken]
    else List.concat_map (fun index -> if List.mem index taken then [] else choices (index :: taken) (count - 1))
        (List.init (List.length hypothesis) Fun.id) in
  let supply antecedent =
    match discharge s antecedent with
    | Some theorem -> theorem
    | None -> raise (Refused ("its side condition " ^ show s antecedent ^ " is not discharged")) in
  let instance = List.find_map (fun indices ->
      let targets = List.map (List.nth hypothesis) indices @ [atom] in
      Option.map (fun theorem -> indices, theorem)
        (specialised rule.theorem ~targets supply ~select:(fun _ final ->
             Option.map (fun (from, into) -> from @ [List.hd into]) (parts final))))
      (choices [] from_count) in
  match instance with
  | None -> raise (Refused "its left side matches no atoms of the hypothesis with its first atom the goal atom")
  | Some (indices, theorem) ->
      Proof_trace.matched statistic;
      if List.exists (fun meta -> Syntax.term_member meta (free_variables (conclusion theorem))) (open_metas u) then
        raise (Refused "its instance depends on a witness not yet determined");
      let result = rewrite s ~uses u hypothesis atom rest depth indices theorem in
      Proof_trace.used statistic;
      result

(* Rewrite the hypothesis atoms [indices], in the order the left side of
   [theorem] has them, into its right side, and cancel the goal on. *)
and rewrite s ~uses u hypothesis atom rest depth indices theorem =
      let from, into = sides s theorem in
      let chosen = List.map (List.nth hypothesis) indices in
      let others = List.filteri (fun index _ -> not (List.mem index indices)) hypothesis in
      let order = indices @ List.filter (fun index -> not (List.mem index indices)) (List.init (List.length hypothesis) Fun.id) in
      let _, flat_from = flatten s ~drop:false from in
      let front = forward (permute s hypothesis order) in
      let rewritten, connect =
        if others = [] then into, transitive s (backward flat_from) theorem
        else
          let frame = reflexive s (build s others) in
          star s into (build s others),
          transitive s (backward (append s chosen others))
            (transitive s (monotone s (backward flat_from) frame) (monotone s theorem frame)) in
      let atoms, flat = flatten s ~drop:false rewritten in
      Proof_trace.event Proof_trace.Event "rule" (fun () -> shown s chosen ^ " into " ^ shown s atoms);
      let step = transitive s (transitive s front connect) (forward flat) in
      let u, inner = cancel s ~uses:(uses + 1) u atoms (atom :: rest) depth in
      u, transitive s step inner

(* A goal atom [▷G] from a hypothesis atom [▷P] with [P ⊢ G], or from [G]
   itself when it is closed. *)
and by_later s ~uses u hypothesis atom rest depth =
  match later_of s atom with
  | None -> None
  | Some inner when uses < s.config.depth ->
      let candidates = List.filter_map (fun (index, candidate) ->
          match later_of s candidate with
          | Some body -> Some (index, fun () -> derive s "later_mono" ~matched:[prove s body inner] (entails s candidate atom))
          | None when alpha_equal candidate inner && Option.is_some (closed s candidate) ->
              Some (index, fun () -> derive s "later_intro" (entails s candidate atom))
          | None -> None)
          (List.mapi (fun index candidate -> index, candidate) hypothesis) in
      attempts s depth candidates (fun (index, theorem) ->
          Proof_trace.event Proof_trace.Event "later" (fun () -> show s (List.nth hypothesis index));
          rewrite s ~uses u hypothesis atom rest depth [index] (theorem ()))
  | Some _ -> None

(* A hypothesis wand [A −∗ C] whose premise's atoms are all in the
   hypothesis is replaced, with them, by [C]. *)
and by_wand s ~uses u hypothesis atom rest depth =
  if uses >= s.config.depth then None
  else
    let wands = List.filter_map (fun (index, candidate) ->
        Option.map (fun (premise, consequence) -> index, candidate, premise, consequence) (wand_of s candidate))
        (List.mapi (fun index candidate -> index, candidate) hypothesis) in
    let usable (index, candidate, premise, consequence) =
      let atoms, _ = flatten s ~drop:true premise in
      let rec place taken = function
        | [] -> Some (List.rev taken)
        | wanted :: more ->
            match List.find_opt (fun other -> not (List.mem other taken) && other <> index
                                                && alpha_equal (List.nth hypothesis other) wanted)
                    (List.init (List.length hypothesis) Fun.id) with
            | Some other -> place (other :: taken) more
            | None -> None in
      if atoms = [] then None
      else Option.map (fun indices -> index :: indices, candidate, premise, consequence) (place [] atoms) in
    attempts s depth (List.filter_map usable wands) (fun (indices, candidate, premise, consequence) ->
        Proof_trace.event Proof_trace.Event "wand" (fun () -> show s candidate);
        let theorem = derive s "wand_elim" (entails s (star s candidate premise) consequence) in
        rewrite s ~uses u hypothesis atom rest depth indices theorem)

(* The goal atoms in the order they are best cancelled: those without
   unknowns, those with, existentials, pure atoms, one that takes the rest
   of the hypothesis, a frame and [true]. *)
and cancel_sorted s ~uses u hypothesis goal depth =
  let rank atom =
    let atom = resolve u atom in
    if is_true s atom then 6 else if is_frame s u atom then 5 else if Option.is_some (whole s [] atom) then 4
    else if Option.is_some (pure_of s atom) then 3 else if Option.is_some (exists_of s atom) then 2
    else if List.exists (fun meta -> Syntax.term_member meta (free_variables atom)) (open_metas u) then 1 else 0 in
  let indices = List.init (List.length goal) Fun.id in
  let order = List.stable_sort (fun i j -> compare (rank (List.nth goal i)) (rank (List.nth goal j))) indices in
  let u, inner = cancel s ~uses u hypothesis (List.map (List.nth goal) order) depth in
  if order = indices then u, inner else u, transitive s inner (settle u (backward (permute s goal order)))

(* {1 The hypothesis} *)

(* [build hypothesis ⊢ build goal], its pure atoms assumed and its
   existential witnesses fixed first. *)
and extract s hypothesis goal =
  match find_index (fun atom -> Option.is_some (pure_of s atom)) hypothesis with
  | Some index ->
      Proof_trace.span Proof_trace.Phase "pure" (fun () -> pure_hypothesis s hypothesis index goal)
  | None ->
      match find_index (fun atom -> Option.is_some (exists_of s atom)) hypothesis with
      | Some index -> Proof_trace.span Proof_trace.Phase "witnesses" (fun () -> witness s hypothesis index goal)
      | None ->
          Proof_trace.span Proof_trace.Phase "cancel" (fun () ->
              snd (cancel_sorted s ~uses:0 {metas = []; bindings = []} hypothesis goal 0))

(* The hypothesis with its atom [index] in front, [emp] standing for an
   empty rest. *)
and in_front s hypothesis index =
  let atom = List.nth hypothesis index and others = remove index hypothesis in
  let front = forward (move_front s hypothesis index) in
  if others = [] then atom, [emp s], transitive s front (backward (append s [atom] []))
  else atom, others, front

and pure_hypothesis s hypothesis index goal =
  let atom, others, front = in_front s hypothesis index in
  let proposition = Option.get (pure_of s atom) in
  let saved = s.pure in
  s.pure <- ("pure", assume proposition) :: s.pure;
  let inner = Fun.protect ~finally:(fun () -> s.pure <- saved) (fun () -> extract s others goal) in
  let target = build s goal in
  transitive s front
    (derive s "pure_elim" ~supplied:[Logic.discharge proposition inner] (entails s (star s atom (build s others)) target))

and witness s hypothesis index goal =
  let atom = List.nth hypothesis index and others = remove index hypothesis in
  let family = Option.get (exists_of s atom) and target = build s goal in
  let front = forward (move_front s hypothesis index) in
  (* For each witness [x], [F x ⊢ goal]; then [∃ₐ F ⊢ goal]. *)
  let eliminate existential family =
    let fixed = fresh s "x" (domain family) in
    let atoms, flat = flatten s ~drop:false (beta (apply family [fixed])) in
    let each = Logic.generalise fixed (transitive s (forward flat) (extract s atoms goal)) in
    derive s "exists_elim" ~supplied:[each] (entails s existential target) in
  if others = [] then transitive s front (eliminate atom family)
  else
    let rest = build s others and bound = fresh s "i" (domain family) in
    let raw = apply (Syntax.operator atom) [make_abstraction (bound, star s (apply family [bound]) rest)] in
    let framed_family = make_abstraction (bound, star s (beta (apply family [bound])) rest) in
    let framed = apply (Syntax.operator atom) [framed_family] in
    let frame = conform s (entails s (star s atom rest) framed) (derive s "exists_frame" (entails s (star s atom rest) raw)) in
    transitive s front (transitive s frame (eliminate framed framed_family))

(* [lhs ⊢ rhs], both sides normalised. *)
and prove s lhs rhs =
  let hypothesis, from = Proof_trace.span Proof_trace.Phase "normalise" (fun () -> flatten s ~drop:false lhs) in
  let target, into = flatten s ~drop:true rhs in
  transitive s (transitive s (forward from) (extract s hypothesis target)) (backward into)

(* {1 The method} *)

let condition_proof (goal : Tactics.goal) (instance : Sep_vocabulary.instance) =
  let facts = goal.asl @ goal.ambient in
  let rec prove term =
    if alpha_equal term Syntax.truth_term then Logic.truth
    else match List.find_opt (fun (_, theorem) -> alpha_equal (conclusion theorem) term) facts with
      | Some (_, theorem) -> theorem
      | None ->
          if Syntax.is_conjunction term then
            let left, right = Syntax.destruct_conjunction term in
            Logic.conj (prove left) (prove right)
          else assume term in
  prove instance.condition_at

let report s =
  "sep: " ^ match s.report with Some (_, reason) -> reason | None -> "no proof found"

let tactic ?(wp = fun _ -> None) ?(defer_wp = fun _ -> false) config syntax (goal : Tactics.goal) =
  Proof_trace.span Proof_trace.Engine "sep" ~detail:(fun () -> config.show goal.w) (fun () ->
      let assumptions = List.map (fun (_, theorem) -> conclusion theorem) (goal.asl @ goal.ambient) in
      let instance = match Sep_vocabulary.find ~assumptions syntax goal.w with
        | Ok instance -> instance
        | Error reason -> Refusal.refuse ("sep: " ^ reason) in
      let condition = condition_proof goal instance in
      let lhs, rhs = match binary instance.entails_at goal.w with
        | Some sides -> sides
        | None -> Refusal.refuse "sep: the goal is no entailment" in
      let attempt residual =
        let s = {config; instance; condition; goal; wp; defer_wp; residual; used = Tactics.goal_frees goal @ free_variables goal.w;
                 pure = []; left = []; contracts = []; report = None} in
        let proof =
          try
            Ok (prove s lhs rhs)
          with
          | Dead_end -> Error (report s)
          | Failure reason | Kernel.Refused reason | Refusal.Refused reason -> Error ("sep: " ^ reason) in
        s, proof in
      let s, proof = match attempt false with
        | _, Ok _ as found -> found
        | _, Error first ->
            match attempt true with
            | _, Ok _ as found -> found
            | _, Error _ -> Refusal.refuse first in
      match proof with
      | Error message -> Refusal.refuse message
      | Ok proof ->
          let left = List.rev s.left in
          List.map (fun term -> {goal with w = term}) left,
          fun proofs -> List.fold_left2 (fun theorem term proof ->
              if List.exists (alpha_equal term) (hypotheses theorem) then Conversion.cut_hypothesis proof theorem else theorem)
              proof left proofs)
