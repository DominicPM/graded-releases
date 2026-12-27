[@@@warning "+4"]

(** Ordered conditional rewriting.

    A simpset is a set of conditional rewrite rules, a set of congruence
    rules that direct the traversal, a set of simplification procedures and
    a solver for side-conditions.  Simplification of a term descends into
    its subterms, rewrites at the top, and simplifies the result again,
    until nothing applies.  Nothing here is trusted: a simplification is a
    theorem [⊢ t = t'] built from the kernel's rules, so its grade records
    whatever the rules it used required. *)

open Kernel
open Syntax
open Conversion
open Logic
open Matching
open Dictionary_matching
open Quantifier_conversion
open Rewrite

(** {2 Tracing} *)

(** Under a trace, terms are printed as the traced theory writes them. *)
let show tm = Trace_printing.term tm

(** {2 A term order}

    Ordered rewriting applies a permutative rule, such as commutativity,
    only when it makes the term smaller in this order, so that a set of
    permutative rules normalises rather than loops. The order compares subtree
    sizes lexicographically, modulo bound variable names, and also orients
    right associativity consistently. *)

(* Sizes are {!Syntax.term_size}: variables, constants and abstractions,
   counted with an explicit worklist that stops once the count passes a
   limit, since only which of two terms is larger is ever asked. *)

(** The size of every node of the terms given, as {!Syntax.term_size}
    counts it, in a table keyed by node: one explicit postorder traversal
    visits each physically distinct node once, charging the work budget a
    step for it, so a term with shared subterms costs its distinct nodes
    and not its size as a tree. Sizes saturate at [max_int]. *)
let node_sizes terms =
  let sizes = Term_nodes.create 64 in
  let add a b = if a >= max_int - b then max_int else a + b in
  let size tm = Term_nodes.find sizes tm in
  let rec fill = function
    | [] -> ()
    | (tm, children_done) :: rest ->
        if Term_nodes.mem sizes tm then fill rest
        else match tm with
          | Variable _ | Constant _ -> Work_budget.step (); Term_nodes.add sizes tm 1; fill rest
          | Application (f, x, _) ->
              if children_done then (Work_budget.step (); Term_nodes.add sizes tm (add (size f) (size x)); fill rest)
              else fill ((f, false) :: (x, false) :: (tm, true) :: rest)
          | Abstraction (_, body, _) ->
              if children_done then (Work_budget.step (); Term_nodes.add sizes tm (add 1 (size body)); fill rest)
              else fill ((body, false) :: (tm, true) :: rest) in
  fill (List.map (fun tm -> (tm, false)) terms);
  size

(** Size is compared at every subtree, not just at the root. In particular
    an application is greater than either argument: associativity and ordered
    commutativity then decrease the same order, even with compound operands.
    Bound variables are compared by their binder correspondence, preserving
    alpha-invariance. The comparison descends from the roots with an explicit
    worklist, charging the work budget a step for each pair of nodes it
    compares. Outside any binder a pair of nodes found equal is remembered,
    and a pair of one node is equal at once, so terms sharing subterms cost
    their distinct pairs of nodes and not their sizes as trees. *)
let term_ord t u =
  let st = term_size t in
  let size_order = compare st (term_size ~limit:st u) in
  if size_order <> 0 then size_order else
  let size = node_sizes [t; u] in
  let equal = Term_nodes.create 64 in
  let known left right = List.exists (fun other -> other == right) (Term_nodes.find_all equal left) in
  let rec variables env x y = match env with
    | [] -> alpha_compare x y
    | (a, b) :: rest ->
        if term_equal x a then (if term_equal y b then 0 else -1)
        else if term_equal y b then 1 else variables rest x y in
  let rank = function
    | Constant _ -> 0 | Variable _ -> 1 | Application _ -> 2 | Abstraction _ -> 3 in
  (* [`Equal] marks where the pairs below a pair outside any binder end,
     all of them found equal. *)
  let rec compare_nodes = function
    | [] -> 0
    | `Equal (left, right) :: rest -> Term_nodes.add equal left right; compare_nodes rest
    | `Compare ([], left, right) :: rest when left == right || known left right -> compare_nodes rest
    | `Compare (env, left, right) :: rest ->
        Work_budget.step ();
        let order = Int.compare (size left) (size right) in
        if order <> 0 then order else
        let finish order = if order = 0 then compare_nodes rest else order in
        let below pairs = compare_nodes (if List.is_empty env then pairs @ `Equal (left, right) :: rest else pairs @ rest) in
        (* Nodes of different kinds are ordered by their kind. *)
        match[@warning "-4"] left, right with
        | Variable _, Variable _ -> finish (variables env left right)
        | Constant _, Constant _ -> finish (alpha_compare left right)
        | Application (lf, lx, _), Application (rf, rx, _) ->
            below [`Compare (env, lf, rf); `Compare (env, lx, rx)]
        | Abstraction (lv, lb, _), Abstraction (rv, rb, _) ->
            let order = type_compare lv.var_ty rv.var_ty in
            if order <> 0 then order
            else below [`Compare ((var_term lv, var_term rv) :: env, lb, rb)]
        | _ -> Int.compare (rank left) (rank right) in
  compare_nodes [`Compare ([], t, u)]

let term_less t u = term_ord t u < 0

(** {2 Rules and simpsets} *)

(** Rules, congruences and split rules filed by the name they are looked
    up under. A simpset is built from the one before it by filing a few
    rules, so the tables of successive simpsets share all but the paths to
    what changed, and their differences are found by visiting those paths
    alone ({!Shared_map.Make.fold_changes}). *)
module Buckets = Shared_map.Make (String)

let bucket key table = Option.value ~default:[] (Buckets.find_opt key table)

let buckets_of_list groups = List.fold_left (fun table (key, value) -> Buckets.add key value table) Buckets.empty groups

(** What one simplification read of the stack of side-conditions under
    discharge, the only part of a simpset that differs between a term's
    visits at different depths of conditional rewriting: the conditions it
    looked for on the stack, whether it found one or met the depth limit,
    and how far below its own depth it looked.  A normal form that met
    neither is what the same rules give under any stack on which none of
    those conditions stands and which leaves it the same room below.  The
    conditions are a set, so that a reading is bounded by the distinct
    conditions met: a term sharing its subterms reads a subterm's conditions
    once for each path to it. *)
type stack_reading = { consulted : Term_set.t; bound_by_stack : bool; deepest_below : int }

(** The reading of the simplification in progress, accumulated. *)
type stack_watch = { mutable conditions : Term_set.t; mutable pinned : bool; mutable deepest : int }

(** Where a proposition stands: [Positive] where it is to be proved,
    [Negative] where it is assumed, and [Mixed] where it is read both ways,
    as an equation's sides and a function's arguments are. *)
type polarity = Positive | Negative | Mixed

(** Where the subterm being simplified stands, shared by the simpsets of
    one simplification and set around each operand it descends into, and
    whether the conversion in progress has read it ({!polarity}). *)
type position = { mutable polarity : polarity; mutable read : bool }

(** A conditional rewrite rule [⊢ c1 ⇒ ... ⇒ cn ⇒ l = r], with its
    conditions and sides separated out.  The variables of [protected] are
    local constants: they come from the hypotheses of the theorem the rule
    was made from, and matching does not instantiate them. *)
type rule = {
  rule_thm : thm;
  rule_conds : term list;
  rule_lhs : term;
  protected : term list;
  fixed_types : simple_type list;  (** the type variables of the rule's hypotheses *)
  permutative : bool;
  higher : bool;
  erasing : term list;
  erases_last : term option;
      (** A whole variable argument occurs nowhere else in the rule. *)
  rule_grade : World.t;  (** {!Tactics.support} of [rule_thm]: no instance of the rule needs less *)
  closed_numerals : bool;
      (** Some argument of the left side has a closed natural-number
          subterm or a numeral of a carrier, the only parts
          {!prepare_rule} rewrites. A rule without one cannot be prepared,
          so a miss against it costs no more than the match. *)
  settled : term list;
      (** Dictionaries the left side leaves open, which class inference
          settles at each instance ({!settled_dictionaries}). *)
}

(** The rules filed under one head, in the order they are tried, with the
    discrimination net of their left sides, built when first wanted.  Which
    subterms of a left side the net reads as wildcards depends on the class
    operations, so the net is kept with the operations it was built
    against, and built again for others. *)
type rule_bucket = { rules : rule list; index : (constant symbol list * rule Rule_index.t) option Atomic.t }

(** A split rule [⊢ ∀P d. P d ⇔ ⋀i (∀ys. d = pi ⇒ P pi)], taken apart: the
    specialised equation ready to instantiate, its two variables, and the
    head symbol of each branch's pattern, and whether every field a branch
    binds has a type that is a proper part of the scrutinee's, as the
    components of a pair are, or the Boolean of an optional Boolean. *)
type split = {
  split_thm : thm;
  split_spec : thm;
  split_pvar : term;
  split_dvar : term;
  split_heads : string list;
  split_shrinking : bool;
}

(* The variables a split may take apart ({!restrict_splits}), and the
   fields recursive steps unfolded, from which no compound scrutinee may be
   built. *)
type split_restriction = {variables : term list; unfolded : term list}

(** A simplification procedure: a conversion, given the simpset in force,
    tried on the terms whose head constant is its key, or on every term
    when it has none, and with an operand type only on those whose head's
    first argument has a type of that type constructor. *)
type proc = {
  proc_name : string;
  proc_key : string option;
  proc_operand : string option;
  proc_conv : simpset -> conversion;
  proc_rule : bool;  (** it stands for rewrite rules, and {!clear_simps} drops it with them *)
  proc_early : bool;  (** it is tried on a term before the term's subterms are simplified, too *)
  proc_cited : bool;  (** a proof may cite it by its name, as it cites a fact ({!cite_proc}) *)
  proc_offered : bool;  (** it is held only to be cited, and is not tried until a proof cites it *)
}

(** The procedures to try at a term, in {!field-ss_procs}' order, by the
    term's head: each key's own with the headless ones among them.  A head
    no procedure is keyed on reaches only {!field-headless}. Those with an
    operand type are apart, by key and then by type constructor, so that
    an equation meets the procedures of its own type and no others. *)
and proc_index = { by_head : proc list Buckets.t; by_operand : proc list Buckets.t Buckets.t; headless : proc list }

and simpset = {
  ss_control : Search_control.config;
  ss_work : Search_control.t option;
  ss_memo : (simpset * polarity option * stack_reading * outcome) list Term_table.t option;
      (** Completed conversions, each with the simpset it was made under,
          where the term stood if the conversion read that, and what it
          read of the stack of side-conditions: it answers the term again
          wherever it stands, or where it stands so if that was read, under
          any simpset with the same rewriting on a stack that reading holds
          on ({!entry_applies}, {!reading_holds}). *)
  ss_prepared : (simpset * thm * term list * rule option) list ref option;
      (** Closed rule arguments normalized in this invocation and local scope. *)
  ss_dictionary_forms : (dictionaries * thm) list Term_table.t option;
      (** Terms brought to their dictionaries' normal form in this
          invocation, each with the dictionaries it was brought there by:
          a closed natural argument of a rule meets one term after another,
          and each is compared with it through that form. *)
  ss_watch : stack_watch option;
      (** The stack reading of the simplification in progress, shared with
          {!field-ss_memo} and absent exactly when it is. *)
  ss_preparing : thm list;
      (** Rules whose own closed arguments are currently being normalized. *)
  ss_remaining : int ref option;  (** per-conversion cap, also under a shared request *)
  ss_rules : rule_bucket Buckets.t;  (** rules by the head symbol of their left side *)
  ss_closed_rules : rule_bucket Buckets.t;
      (** {!field-ss_rules} as a closed term meets them: without the later
          rules that only rewrite a local variable's terms
          ({!only_open_terms}). Simpsets that differ only by such rules
          give a closed term one normal form. *)
  ss_congs : thm Buckets.t;  (** congruence rules by the head symbol they govern *)
  ss_readings : thm list;
      (** Laws [⊢ ∀P v. every P v = (∀x. member x v ⇒ P x)] through which a
          local fact [every Q c] is also read ({!read_through}). *)
  ss_procs : proc list;
  ss_proc_index : proc_index;
  ss_splits : split list Buckets.t;  (** split rules by the scrutinee's type constructor *)
  ss_solver : simpset -> term -> thm option;  (** tried before simplification on a side-condition *)
  ss_avoid : term list;  (** the variables free in the rules' hypotheses *)
  ss_conditions : term list;  (** side-conditions currently being discharged *)
  ss_depth : int;  (** the depth of conditional rewriting reached *)
  ss_limit : int;
  ss_split_limit : int;  (** splits allowed in one top-level simplification *)
  ss_split_scope : split_restriction option; (** the variables a split may take apart *)
  ss_split_done : term list ref option;  (** the scrutinees split already, this simplification *)
  ss_dictionary_types : type_constructor symbol list; (** all class dictionary constructors, including classes without superclasses *)
  ss_dictionaries : dictionaries;  (** the class operations, and the equations matching may invert *)
  ss_scope : term list;  (** the variables of the goal, which a result may mention *)
  ss_elements : (scope:(string * simple_type) list -> simple_type -> term option) option;
      (** an element of a type over the variables of a scope, beyond those simplification finds itself *)
  ss_bound : bound option;
      (** the bound of the goal being simplified: a rule, congruence, split,
          procedure result or solution beyond it is passed over *)
  ss_position : position option;
      (** where the subterm being simplified stands, tracked only for a
          proposition whose bound admits [C] ({!with_polarity}) *)
}

(** A goal's bound, and the join of the grades of what was passed over
    for being beyond it, so that a simplification that came to nothing can
    say whether that is why. *)
and bound = { limit : World.t; mutable skipped : World.t option }

let tracing ss = match ss.ss_work with
  | Some control -> Search_control.tracing control
  | None -> Option.is_some ss.ss_control.trace || Proof_trace.events ()

let report ss fmt =
  Printf.ksprintf (fun message ->
      let message = String.make (2 * ss.ss_depth) ' ' ^ message in
      match ss.ss_work with
      | Some control -> Search_control.report control ~engine:"simp" message
      | None ->
          if Proof_trace.events () then Proof_trace.event Proof_trace.Event "simp" (fun () -> String.trim message);
          Option.iter (fun emit -> emit {Search_control.engine = "simp"; message}) ss.ss_control.trace) fmt

(** {2 The goal's bound}

    A simplification is a theorem whose grade joins those of every rule it
    used, and the tactics check that grade against the goal's bound.  A
    check made only at the end would refuse the whole simplification for one
    rule beyond the bound, though the rules within it might have done the
    job; so, as the reasoner's rule lookup does, every rule, congruence and
    split rule is weighed before it is tried, and the result of a procedure
    or the solver before it is used.  Instantiating a theorem can only raise
    its grade, so a rule passed over could never have been used; but a
    rule within the bound may have an instance beyond it, as a
    class-polymorphic rule matched at a type whose instance is stronger
    takes that instance's grade through the dictionaries the match chooses
    and the equations that normalise them.  So a rule's instance is weighed
    again once matching has made it, before its conditions are discharged.
    What is passed over is reported to the trace as skipped for grade, and
    remembered: where the simplification then comes to nothing, the tactics
    say it was for grade, as they did when such a rule was used and the
    result refused. *)

let within ss gr = match ss.ss_bound with None -> true | Some bound -> World.leq gr bound.limit

let skipped_for_grade ss what gr =
  match ss.ss_bound with
  | Some bound ->
      bound.skipped <- Some (match bound.skipped with Some g -> World.join g gr | None -> gr);
      if tracing ss then
        report ss "skipped for grade %s, beyond the bound %s: %s" (World_name.name gr)
          (World_name.name bound.limit) (what ())
  | None -> ()

(** Whether the theorems an instance is made of are within the bound,
    reporting the instance as skipped for grade where they are not.
    Without a bound nothing is weighed. *)
let instance_within ss what ths =
  match ss.ss_bound with
  | None -> true
  | Some _ ->
      let gr = List.fold_left (fun gr th -> World.join gr (Tactics.support th)) World.intuitionistic ths in
      within ss gr || (skipped_for_grade ss what gr; false)

(** Whether the goal's bound, which the simplification tactics set, admits
    [grade]. Without a bound nothing is admitted: the packages and
    conversions that simplify with no goal must stay at the grades of the
    rules they were given. *)
let admits ss grade = match ss.ss_bound with Some bound -> World.leq grade bound.limit | None -> false

(** {2 Polarity}

    A rewrite that holds only classically can take a proposition the
    intuitionistic search proves to one it does not: [¬¬p] is proved by
    assuming [¬p] and refuting it, [p] only with the excluded middle.  Such
    a rewrite is made only where the proposition is assumed, so that it
    strengthens what is assumed and never what is to be proved.  A goal
    stands [Positive] and an assumption [Negative]; a negation's operand and
    an implication's premise stand opposite their term, a conjunct, a
    disjunct, an implication's conclusion and a quantifier's body stand with
    it, and any other operand stands [Mixed].  Where a term stands is
    tracked only under a bound that admits [C], since only a classical
    rewrite reads it. *)

let with_polarity ss polarity =
  match polarity with
  | Positive | Negative when admits ss World.classical -> { ss with ss_position = Some { polarity; read = false } }
  | Positive | Negative | Mixed -> if Option.is_none ss.ss_position then ss else { ss with ss_position = None }

(** Where the subterm being simplified stands, read by a rewrite that
    depends on it: the conversion in progress then answers only where the
    term stands so ({!reading_polarity}). *)
let polarity ss =
  match ss.ss_position with
  | Some position -> position.read <- true; position.polarity
  | None -> Mixed

(** [simplify ()], with whether it read where the term stood
    ({!polarity}): [Some] that place if it did, and [None] if its result
    holds wherever the term stands.  The enclosing conversion has read
    whatever this one read.  Only a classical rewrite reads where a term
    stands, so a simplification that meets none, at a bound admitting [C],
    is memoised as it is under a constructive bound: a term met again
    where it stands otherwise, as a side-condition's subterms are when the
    same guard is assumed elsewhere, is not simplified afresh. *)
let reading_polarity ss simplify =
  match ss.ss_position with
  | None -> None, simplify ()
  | Some position ->
      let polarity = position.polarity and outer = position.read in
      position.read <- false;
      let finish () =
        let read = position.read in
        position.read <- outer || read;
        if read then Some polarity else None in
      match simplify () with
      | result -> finish (), result
      | exception error -> ignore (finish ()); raise error

(** [simplify ()] with the subterm standing at [polarity], where that is
    tracked. *)
let standing ss polarity simplify =
  match ss.ss_position with
  | Some position when position.polarity <> polarity ->
      let outer = position.polarity in
      position.polarity <- polarity;
      (match simplify () with
       | result -> position.polarity <- outer; result
       | exception error -> position.polarity <- outer; raise error)
  | Some _ | None -> simplify ()

let opposite = function Positive -> Negative | Negative -> Positive | Mixed -> Mixed

(** [simplify ()] at the [index]th operand, from 1, of a term headed by the
    constant named [head]. *)
let operand ss head index simplify =
  match ss.ss_position with
  | None -> simplify ()
  | Some position ->
      let polarity = match head, index with
        | ("~" | "==>"), 1 -> opposite position.polarity
        | "==>", 2 | ("/\\" | "\\/"), (1 | 2) | ("!" | "?"), 1 -> position.polarity
        | _ -> Mixed in
      standing ss polarity simplify

(** [simplify ()] at the last operand of the application [tm]. *)
let last_operand ss tm simplify =
  match ss.ss_position with
  | None -> simplify ()
  | Some _ ->
      let rec spine tm count = match tm with
        | Application (f, _, _) -> spine f (count + 1)
        | Constant ({ name; _ }, _) -> name, count
        | Variable _ | Abstraction _ -> "", count in
      let head, index = spine tm 0 in
      operand ss head index simplify

(** Where a rule came from, for the profile: one resting on a hypothesis
    was made from a local assumption. *)
let rule_origin rule = if List.is_empty (hypotheses rule.rule_thm) then Proof_trace.Fact else Proof_trace.Assumption

let attempt_rule rule tm =
  if Proof_trace.on () then
    Proof_trace.attempt (Proof_trace.Theorem rule.rule_thm) (rule_origin rule) (fun () -> show (conclusion rule.rule_thm)) ~fallback:Trace_printing.plain tm
  else None

let attempt_named name tm =
  if Proof_trace.on () then Proof_trace.attempt (Proof_trace.Named name) Proof_trace.Procedure (fun () -> name) ~fallback:Trace_printing.plain tm
  else None


(** Whether a term occurs free, up to alpha-equivalence, in another, each
    shared node of which is entered once.  An abstraction over one of its
    free variables holds no occurrence of it: in [y = sup {F S | S. S ∈ A}]
    the comprehension binds a variable of its own named [y], and the [y] it
    binds is not the one on the left. *)
let occurs_in sub tm =
  let entered = Term_nodes.create 16 in
  let rec inside tm =
    Work_budget.step ();
    not (Term_nodes.mem entered tm)
    && (Term_nodes.replace entered tm ();
        alpha_equal sub tm
        || match tm with
           | Application (f, x, _) -> inside f || inside x
           | Abstraction (v, b, _) -> not (is_free_in (var_term v) sub) && inside b
           | Variable _ | Constant _ -> false) in
  inside tm

(** {2 Making rules}

    A theorem is read as rewrite rules by splitting its conjunctions,
    taking its antecedents as conditions, and turning a conclusion that is
    not an equation into one: [¬p] gives [p = ⊥] and anything else [p = ⊤].
    An implication [p ⇒ ⊥] is the negation [¬p], and is read as one. *)

(** The rules a theorem yields, each as its conditions and the theorem
    [⊢ c1 ⇒ ... ⇒ cn ⇒ l = r], together with the conjunct of the theorem
    it came from, quantifiers and antecedents included: see {!statement}. *)
let rec split_parts protected conds whole th =
  let whole = match whole with Some w -> w | None -> th in
  let th = specialise_all th in
  let c = conclusion th in
  if is_conjunction c then
    (* A conjunct is a statement of its own, unless a condition governs it. *)
    let whole = if List.is_empty conds then None else Some whole in
    split_parts protected conds whole (left_conjunct th) @ split_parts protected conds whole (right_conjunct th)
  else if is_implication c && alpha_equal (snd (destruct_implication c)) falsity_term then split_parts protected conds (Some whole) (not_intro th)
  else if is_implication c then
    let a, _ = destruct_implication c in
    split_parts protected (conds @ [ a ]) (Some whole) (undischarge th)
  else
    let eq =
      if is_equation c then th else if is_negation c then to_equals_falsity th else to_equals_truth th
    in
    [ ((protected, conds, List.fold_right discharge conds eq), whole) ]

let split_rules protected conds th = List.map fst (split_parts protected conds None th)

(** A conjunct none of whose rules can rewrite, because its conditions
    mention a variable its left side does not determine, still says
    something the goal may say outright: [∀q r. q < r ⇒ r ∈ L ⇒ q ∈ L]
    gives no rule for [q ∈ L], but closes the same statement.  So the
    statement itself becomes the rule [(∀q r. q < r ⇒ r ∈ L ⇒ q ∈ L) = ⊤]. *)
let statement (protected, _, _) whole =
  let c = conclusion whole in
  if is_forall c || is_implication c || is_equation c then Some (protected, [], to_equals_truth whole) else None

(** The rule read the other way: [⊢ c1 ⇒ ... ⇒ r = l] from [⊢ c1 ⇒ ... ⇒ l = r]. *)
let flip (protected, conds, th) =
  let eq = List.fold_left (fun th _ -> undischarge th) th conds in
  (protected, conds, List.fold_right discharge conds (sym eq))

(** Sets of variables, compared as {!Kernel.term_compare} compares them,
    which on variables is {!Kernel.term_equal}: membership in a rule's
    variables costs logarithmic time rather than a scan, for rules over many
    variables. *)
module Variable_set = Stdlib.Set.Make (struct type t = term let compare = term_compare end)

(** Why a rule cannot be used for rewriting, if it cannot, and whether the
    same equation read the other way might be: a rule that would loop, or
    rewrite a closed term to a variable, or a constant to a term on one, is
    an equation the wrong way round, as is an [assumed] one from a constant
    to any compound term, where one that leaves a variable undetermined is
    not. A dictionary the left side does not determine is determined all
    the same once its type is: class inference settles it at each instance
    ({!settled_dictionaries}). The reason is written only when a trace or a
    refusal reads it: most rules judged unusable are dropped unseen, and
    writing one prints a term. *)
let unusable ~settled ~assumed protected variables conds l r =
  let protected_set = Variable_set.of_list protected in
  let instantiable v = not (Variable_set.mem v protected_set) in
  let pattern_vars = Variable_set.of_list (List.filter instantiable (free_set l)) in
  let known v = Variable_set.mem v pattern_vars || not (instantiable v) || settled v in
  (* Specialising a vacuous universal still requires an inhabitant of its
     type. Such a parameter remains in the kernel context even when absent
     from both sides and must not be silently invented by matching. *)
  let loose = List.filter (fun v -> not (known v)) (variables @ List.concat_map free_set (r :: conds)) in
  (* A protected variable matches only itself, so the type variables of its
     type are as fixed as it is: a condition about a hypothesis's own
     variables may mention types that the left side does not. *)
  let fixed_tyvars = List.concat_map term_type_variables protected in
  let loose_tyvars =
    List.filter (fun ty -> not (List.exists (type_equal ty) (term_type_variables l) || List.exists (type_equal ty) fixed_tyvars))
      (List.concat_map term_type_variables (r :: conds))
  in
  (* Beneath an abstraction over a variable the left side holds fixed, that
     name is another variable, and nothing there is an instance of the left
     side: matching would take the bound variable for the fixed one. *)
  let binds_fixed v = let v = var_term v in not (instantiable v) && is_free_in v l in
  (* An induction premise such as [forall y. R y x ==> P y] cannot
     discharge the rule [P x = true] by rewriting [P y] with that same
     rule. Each attempt introduces a fresh binder, evading the ordinary
     condition-cycle check. Keep such hypotheses for logical reasoning,
     rather than turning them into recursive simplifier side conditions. *)
  let bound_self_condition =
    let pending = ref (List.map (fun tm -> false, tm) conds) in
    let found = ref false in
    (* Each shared node is entered once outside and once under a binder. *)
    let entered = Term_nodes.create 16 in
    while not !found && not (List.is_empty !pending) do
      match !pending with
      | [] -> ()
      | (bound, tm) :: rest ->
          pending := rest;
          Work_budget.step ();
          let reached = Option.value ~default:[] (Term_nodes.find_opt entered tm) in
          if not (List.mem bound reached) then begin
            Term_nodes.replace entered tm (bound :: reached);
            if bound && Option.is_some (term_match_opt protected l tm) then found := true
            else match tm with
              | Application (f, x, _) -> pending := (bound, f) :: (bound, x) :: !pending
              | Abstraction (v, body, _) -> if not (binds_fixed v) then pending := (true, body) :: !pending
              | Variable _ | Constant _ -> ()
          end
    done;
    !found
  in
  (* An unconditional rule whose right side holds an instance of its left
     side rewrites that instance in turn, for ever: [q ∈ L = (∃r. q < r ∧
     r ∈ L)], which a contextual assumption yields, would unfold [r ∈ L]
     under its binder until the budget ran out.  A permutative rule is the
     exception, since ordering stops it; so is a condition, which may fail
     at the instance, and a left side with a variable at its head, which
     every application would count as an instance of. *)
  (* Any head but a constant is rigid exactly when it cannot be instantiated. *)
  let rigid = match[@warning "-4"] fst (strip_applications l) with Constant _ -> true | v -> not (instantiable v) in
  let self_instance () =
    List.is_empty conds && rigid && not (Option.is_some (term_match_opt protected l r) && Option.is_some (term_match_opt protected r l))
    && (let entered = Term_nodes.create 16 in
        let rec inside tm =
          Work_budget.step ();
          not (Term_nodes.mem entered tm)
          && (Term_nodes.replace entered tm ();
              Option.is_some (term_match_opt protected l tm)
              || (match tm with
                  | Application (f, x, _) -> inside f || inside x
                  | Abstraction (v, b, _) -> not (binds_fixed v) && inside b
                  | Variable _ | Constant _ -> false)) in
        inside r) in
  (* A closed term rewritten to a local variable, as [Zero = b] would
     rewrite [Zero] to [b] wherever it occurs, puts the variable where the
     goal meant the constant: the equation says that [b] is [Zero].  A
     constant is not rewritten to any term on local variables either: it
     occurs inside every numeral, and [Zero = u ⋅ v] would put [u ⋅ v] there,
     for the rules about [u] and [v] to rewrite again.  Nor does an
     assumption rewrite a constant to a closed compound term: the simpset's
     own rules make the constant, as they make [Zero] of every numeral, and
     may make it of that very term, so [Zero = height Leaf] would rewrite
     [Zero] to [height Leaf], which [height Leaf = 0] and [0 = Zero]
     rewrite back to [Zero], for ever; read the other way, it rewrites the
     term to the constant, as those rules do.  A declared rule from a
     constant, such as a definition, was chosen as one.  A closed compound
     term occurs only where it is meant, and [∏[] = ∏qs] may still rewrite
     it. *)
  let unground = List.is_empty (free_set l) && (is_variable r || (is_constant l && (not (List.is_empty (free_set r)) || (assumed && not (is_constant r))))) in
  if is_variable l && instantiable l then Some (lazy "its left side is a variable", true)
  else match loose with
  | variable :: _ -> Some (lazy (Printf.sprintf "%s is not determined by its left side" (show variable)), false)
  | [] ->
  if not (List.is_empty loose_tyvars) then Some (lazy "its right side has a type variable its left side lacks", false)
  else if occurs_in l r then Some (lazy "it is looping: its left side occurs in its right side", true)
  else if self_instance () then Some (lazy "it is looping: an instance of its left side occurs in its right side", true)
  else if bound_self_condition then Some (lazy "its quantified condition recursively matches its left side", false)
  else if unground then Some (lazy "it rewrites a closed term to a local variable, or a constant to a term on one, or an assumed constant to a compound term", true)
  else None

(** Maps keyed by terms, in {!Kernel.term_compare} order. *)
module Terms = Stdlib.Map.Make (struct type t = term let compare = term_compare end)

(** Whether [tm] is a numeral at a carrier: the prelude's [numeral] applied
    to its two dictionaries and the binary digits it denotes, as [2] is at
    every type with a one and an addition. The simplifier unfolds it by its
    equations, writing [2] as [1 + 1] at a carrier other than ℕ, so a rule
    whose left side says [2] is prepared as one that says [Suc (Suc Zero)]
    is ({!prepare_rule}). *)
let is_carrier_numeral tm =
  String.equal (head_name tm) "Prelude.Operations.numeral" && List.length (snd (strip_applications tm)) = 3

(** The variables of a rule that class inference settles at each
    instance: dictionaries [dictionary] recognises that its left side does
    not mention but whose types are fixed by the left side's types, or by
    those of the variables it holds fixed. [(of_int (of_nat (unsigned x)) :
    word β) = resize x] mentions no dimension of [α] on its left, and
    [resize] takes one on its right; matching [x] fixes [α], and coherence
    makes the dictionary class inference finds there the one to use. *)
let settled_dictionaries ~dictionary protected variables conds l r =
  let pattern = Variable_set.of_list (free_set l) and protected_set = Variable_set.of_list protected in
  let fixed = term_type_variables l @ List.concat_map term_type_variables protected in
  let settled v =
    dictionary v && not (Variable_set.mem v pattern || Variable_set.mem v protected_set)
    && List.for_all (fun ty -> List.exists (type_equal ty) fixed) (type_variables (type_of v)) in
  Variable_set.elements (Variable_set.of_list (List.filter settled (variables @ List.concat_map free_set (r :: conds))))

(** A rule from a theorem's conditions and equation, or [None] with a
    reason if it cannot be used for rewriting; [dictionary] recognises the
    variables class inference may settle. *)
let mk_rule ?(dictionary = fun _ -> false) (protected, conds, th) =
  let protected = protected @ free_variables_of_list (hypotheses th) in
  let l, r = destruct_equation (snd (strip_n_implications (List.length conds) (conclusion th))) in
  let settled = settled_dictionaries ~dictionary protected (context th) conds l r in
  let matches pat tm = Option.is_some (term_match_opt protected pat tm) in
  let permutative = matches l r && matches r l in
  let head, arguments = strip_applications l in
  (* A variable argument is unused when it is in no other argument, so in
     exactly one argument, and nowhere else in the rule. Counting the
     arguments each variable is in keeps this linear in the left side. *)
  let elsewhere = Variable_set.of_list (List.concat_map free_set (head :: r :: conds)) in
  let protected_set = Variable_set.of_list protected in
  let in_arguments = List.fold_left (fun counts argument ->
      List.fold_left (fun counts v -> Terms.update v (fun n -> Some (1 + Option.value ~default:0 n)) counts)
        counts (free_set argument))
      Terms.empty arguments in
  let unused argument =
    is_variable argument && Terms.find_opt argument in_arguments = Some 1
    && not (Variable_set.mem argument protected_set || Variable_set.mem argument elsewhere) in
  let erased = List.map unused arguments in
  (* Each shared node of an argument is entered once: an assumed condition
     can be a large closed value. *)
  let entered = Term_nodes.create 16 in
  let rec contains_closed_numeral tm =
    Work_budget.step ();
    not (Term_nodes.mem entered tm)
    && (Term_nodes.replace entered tm ();
        (type_equal (type_of tm) nat_type && List.is_empty (free_set tm))
        || (is_carrier_numeral tm && List.for_all (fun v -> Variable_set.mem v protected_set) (free_set tm))
        || match tm with
           | Application (f, x, _) -> contains_closed_numeral f || contains_closed_numeral x
           | Abstraction (_, b, _) -> contains_closed_numeral b
           | Variable _ | Constant _ -> false) in
  let assumed = not (List.is_empty (hypotheses th)) in
  match unusable ~settled:(fun v -> List.exists (alpha_equal v) settled) ~assumed protected (context th) conds l r with
  | Some (why, reversible) -> Error (why, reversible)
  | None -> Ok { rule_thm = th; rule_conds = conds; rule_lhs = l; protected; permutative; settled;
                 fixed_types = hypothesis_types th;
                 erasing = List.filter_map (fun (argument, erased) -> if erased then Some argument else None)
                     (List.combine arguments erased);
                 erases_last = (match List.rev erased, List.rev arguments with
                   | true :: _, last :: _ -> Some last | _ -> None);
                 closed_numerals = List.exists contains_closed_numeral arguments;
                 higher = is_higher_pattern protected l; rule_grade = Tactics.support th }

(** {2 Split rules}

    A split rule [⊢ ∀P d. P d ⇔ ⋀i (∀ys. d = pi ⇒ P pi)] replaces a
    proposition about a term by one case for each shape the term may have.
    Since [=] at [prop] is [⇔] it is an equation, so splitting is a rewrite
    like any other and the tactics still leave at most one subgoal.

    Its left side [P d] is not a pattern: both variables are open, and every
    subterm of a proposition would answer it as well as any other.  So the
    splitter is handed its scrutinee by the traversal below and builds the
    abstraction itself, rather than matching for it. *)

(** The outer existentials of a term, and what they quantify. *)
let rec exists_list tm =
  match as_exists tm with Some (v, b) ->
      let vs, body = exists_list b in
      (v :: vs, body)
  | None -> ([], tm)

(** The name of a type's constructor, or [""] for a type variable: the key a
    split rule is filed under. *)
let type_key ty = if is_type_variable ty then "" else fst (destruct_type ty)

let mk_split cases =
  let d, body =
    match as_forall (conclusion cases) with Some shape -> shape | None -> Refusal.refuse "split rule: the theorem does not describe a variable"
  in
  let ds = strip_disjunctions body in
  let parts =
    List.map
      (fun disj ->
        let ys, eq = exists_list disj in
        let l, r = match as_equation eq with Some shape -> shape | None -> Refusal.refuse "split rule: a case is not an equation" in
        if not (alpha_equal l d) then Refusal.refuse "split rule: a case does not describe the variable";
        (ys, r))
      ds
  in
  let k = List.length parts in
  let free = d :: free_variables body in
  let avoid = free @ List.concat_map fst parts in
  let p = variant avoid (make_variable ("P", make_function_type (type_of d, prop_type))) in
  let branch (ys, r) = make_iterated_forall (ys, make_implication (make_equation (d, r), make_application (p, r))) in
  let forward th =
    list_conj
      (List.map
         (fun (ys, r) ->
           let eq = make_equation (d, r) in
           generalise_list ys (discharge eq (equality_modus_ponens (apply_to_term p (assumption eq)) th)))
         parts)
  in
  let backward th =
    let cs = conj_parts k th in
    disj_elim ds (specialise d cases)
      (fun i di ->
        let ys, _ = List.nth parts i in
        (* A case's witnesses keep the names of its existentials, which
           are bound wherever they occur, so that neither choosing them
           nor specialising the case's branch at them renames anything. *)
        choose_chain_fresh (p :: free) (List.length ys) di (fun ws eq ->
            equality_modus_ponens (sym (apply_to_term p eq)) (modus_ponens (specialise_list ws (List.nth cs i)) eq)))
      0
  in
  generalise_list [ p; d ] (prove_iff (make_application (p, d)) (make_conjunctions (List.map branch parts)) forward backward)

(** Whether a type occurs within another, not as the whole of it. *)
let proper_part part whole =
  let rec occurs ty = type_equal ty part || match ty with
    | Type_application (_, arguments, _) -> List.exists occurs arguments
    | Type_variable _ -> false in
  match whole with
  | Type_application (_, arguments, _) -> List.exists occurs arguments
  | Type_variable _ -> false

(** A split rule taken apart, or a failure saying why it is not one. *)
let split_of_thm th =
  let sth = specialise_all th in
  let l, r = match as_equation (conclusion sth) with Some shape -> shape | None -> Refusal.refuse "split rule: it is not an equation" in
  let p, d = match as_application l with Some shape -> shape | None -> Refusal.refuse "split rule: its left side is not an application" in
  if not (is_variable p && is_variable d) then Refusal.refuse "split rule: its left side is not a variable applied to a variable";
  if is_free_in d p then Refusal.refuse "split rule: its left side repeats a variable";
  let branches =
    List.map
      (fun b ->
        let fields, body = strip_forall b in
        let eq, result = match as_implication body with Some shape -> shape | None -> Refusal.refuse "split rule: a branch has no case assumption" in
        let scrutinee, pattern = match as_equation eq with Some shape -> shape | None -> Refusal.refuse "split rule: a case assumption is not an equation" in
        if not (alpha_equal scrutinee d) then Refusal.refuse "split rule: a case assumption uses a different scrutinee";
        if is_free_in p pattern || is_free_in d pattern then Refusal.refuse "split rule: a case pattern mentions the predicate or scrutinee";
        if not (alpha_equal result (make_application (p, pattern))) then Refusal.refuse "split rule: a branch does not apply the predicate to its pattern";
        (head_name pattern, List.for_all (fun field -> proper_part (type_of field) (type_of d)) fields))
      (strip_conjunctions r)
  in
  let heads = List.map fst branches in
  if List.exists (fun h -> String.equal h "") heads then Refusal.refuse "split rule: a branch's pattern has no head symbol";
  { split_thm = th; split_spec = sth; split_pvar = p; split_dvar = d; split_heads = heads;
    split_shrinking = List.for_all snd branches }

let split_type sp = type_of sp.split_dvar

(** Replace every occurrence of a term, stopping under any binder that would
    capture one of its free variables. *)
let replace_all s z tm =
  let blocked = free_variables s in
  (* A subterm shared within [tm] is replaced in once, charged, and stays
     shared in the result; a subterm without [s] is kept as it is. *)
  let replaced = Term_nodes.create 32 in
  let rec go tm =
    match Term_nodes.find_opt replaced tm with
    | Some result -> result
    | None ->
        Work_budget.step ();
        let result =
          if alpha_equal tm s then z
          else
            match tm with
            | Application (f, x, _) ->
                let f' = go f and x' = go x in
                if f' == f && x' == x then tm else make_application (f', x')
            | Abstraction (v, b, _) ->
                if List.exists (alpha_equal (var_term v)) blocked then tm
                else let b' = go b in if b' == b then tm else make_abstraction (var_term v, b')
            | Variable _ | Constant _ -> tm in
        Term_nodes.add replaced tm result;
        result
  in
  go tm

(** [spec] at the proposition [tm] and its subterm [s]: [P] is [tm] with
    [s] abstracted, and [d] is [s]. *)
let instantiate_split spec sp s tm =
  (* [replace_all] descends under binders, so [z] avoids the bound
     variables of [tm] as well as its free ones: a binder named [z] would
     otherwise capture the occurrences of [s] beneath it. *)
  let binders found tm =
    let found = ref found in
    Term_nodes.visit (function
        | Abstraction (v, _, _) -> found := var_term v :: !found
        | Application _ | Variable _ | Constant _ -> ()) [tm];
    !found in
  let z = variant (binders (free_variables tm @ free_variables s) tm) (make_variable ("z", type_of s)) in
  let abstraction = make_abstraction (z, replace_all s z tm) in
  let tyi = match type_match_opt (type_of sp.split_dvar) (type_of s) [] with Some shape -> shape | None -> Refusal.refuse "split: the term is not of the type the rule splits" in
  let spec = instantiate_type_variables tyi spec in
  let th' = beta_rule (instantiate_theorem [ (abstraction, to_variable (instantiate tyi sp.split_pvar)); (s, to_variable (instantiate tyi sp.split_dvar)) ] spec) in
  if alpha_equal (left_side (conclusion th')) tm then th' else Refusal.refuse "split: the term does not occur in the goal"

let apply_split sp s tm = instantiate_split sp.split_spec sp s tm

(** The split rule read for an assumption, as Isabelle's [split_asm] reads
    it: [⊢ P d ⇔ ⋁i (∃ys. d = pi ∧ P pi)], one disjunct for each case the
    assumption may be in.  It is derived from the rule itself, at its
    grade: from left to right, the rule proves [P d ⇒ ⋁i ...] by proving
    it for each pattern [pi], where the [i]th disjunct holds; from right to
    left, each disjunct gives [P d] by substitution. *)
let asm_split_spec sp =
  let p = sp.split_pvar and d = sp.split_dvar in
  let branches =
    List.map (fun b -> let ys, body = strip_forall b in (ys, right_side (fst (destruct_implication body))))
      (strip_conjunctions (right_side (conclusion sp.split_spec))) in
  let k = List.length branches in
  let disjunct (ys, pi) = make_iterated_exists (ys, make_conjunction (make_equation (d, pi), make_application (p, pi))) in
  let ds = List.map disjunct branches in
  let cases = make_disjunctions ds in
  let avoid = free_variables (conclusion sp.split_spec) @ List.concat_map fst branches in
  let z = variant avoid (make_variable ("z", type_of d)) in
  let r = make_abstraction (z, make_implication (make_application (p, z), substitute [ (z, to_variable d) ] cases)) in
  (* [(P d ⇒ ⋁i ...) ⇔ ⋀i (∀ys. d = pi ⇒ P pi ⇒ ⋁j (∃ys'. pi = pj ∧ P pj))] *)
  let spec = beta_rule (instantiate_theorem [ (r, to_variable p) ] sp.split_spec) in
  let branch i c =
    let ys, body = strip_forall c in
    let eq, rest = destruct_implication body in
    let holds, disjunction = destruct_implication rest in
    let pi = right_side eq in
    let parts = split_n destruct_disjunction k disjunction in
    generalise_list ys (discharge eq (discharge holds
      (disj_inject parts i (exists_chain (List.nth parts i) ys (conj (reflexive pi) (assumption holds)))))) in
  let forward = equality_modus_ponens (sym spec) (list_conj (List.mapi branch (strip_conjunctions (right_side (conclusion spec))))) in
  let backward th =
    disj_elim ds th
      (fun i di ->
        choose_chain_fresh (z :: avoid) (List.length (fst (List.nth branches i))) di (fun _ body ->
            equality_modus_ponens (sym (apply_to_term p (left_conjunct body))) (right_conjunct body)))
      0 in
  prove_iff (make_application (p, d)) cases (modus_ponens forward) backward

let split_conversion th = apply_split (split_of_thm th)

(** {2 Building simpsets} *)

exception Not_applicable

let no_proc_index = { by_head = Buckets.empty; by_operand = Buckets.empty; headless = [] }

(** The index with a procedure placed before those it holds. *)
let index_procedure procedure index =
  if procedure.proc_offered then index
  else match procedure.proc_key, procedure.proc_operand with
  | Some key, Some operand ->
      { index with by_operand = Buckets.update key (fun by_type ->
            let by_type = Option.value ~default:Buckets.empty by_type in
            Some (Buckets.add operand (procedure :: bucket operand by_type) by_type)) index.by_operand }
  | None, _ -> { index with by_head = Buckets.map (fun procedures -> procedure :: procedures) index.by_head;
                            headless = procedure :: index.headless }
  | Some key, None ->
      { index with by_head = Buckets.update key (fun procedures ->
            Some (procedure :: Option.value ~default:index.headless procedures)) index.by_head }

let index_procs procedures = List.fold_right index_procedure procedures no_proc_index

let empty_ss =
  {
    ss_control = {Search_control.default with max_steps = 10000};
    ss_work = None;
    ss_remaining = None;
    ss_memo = None;
    ss_dictionary_forms = None;
    ss_prepared = None;
    ss_watch = None;
    ss_preparing = [];
    ss_rules = Buckets.empty;
    ss_closed_rules = Buckets.empty;
    ss_congs = Buckets.empty;
    ss_readings = [];
    ss_procs = [];
    ss_proc_index = no_proc_index;
    ss_splits = Buckets.empty;
    ss_solver = (fun _ _ -> None);
    ss_avoid = [];
    ss_conditions = [];
    ss_depth = 0;
    ss_limit = 20;
    ss_split_limit = 20;
    ss_split_scope = None;
    ss_split_done = None;
    ss_dictionary_types = [];
    ss_dictionaries = no_dictionaries;
    ss_scope = [];
    ss_elements = None;
    ss_bound = None;
    ss_position = None;
  }

(** The order an import joins a bucket's rules in: the canonical order of
    what their theorems say. *)
let compare_rule a b = Syntax.compare_thm a.rule_thm b.rule_thm

let rule_bucket rules = { rules; index = Atomic.make None }

(** Whether a subterm of a rule's left side is a wildcard of its path. *)
let wildcard operations rule ~root tm =
  (* Any other term is a wildcard only as a closed natural below the root. *)
  match[@warning "-4"] strip_applications tm with
  | (Variable _ as head), _ -> not (term_member head rule.protected)
  | Constant (symbol, _), _ :: _ when List.exists (symbol_equal symbol) operations -> true
  | _ -> (not root) && type_equal (type_of tm) nat_type && List.is_empty (free_variables tm)

(** A rule's left side as a path of the net of a bucket, in which the
    dictionary [operations] are wildcards. *)
let rule_path operations rule = Rule_index.path ~star:(wildcard operations rule) rule.rule_lhs

(** The net of [bucket], if one is built, changed by [change] for a bucket
    that differs from it by a few rules: changing the persistent net costs
    a path a rule, where building it again costs one for every rule. Like
    building it, this is charged to no proof. *)
let changed_index bucket change =
  Atomic.make (Option.map (fun (operations, net) -> (operations, Work_budget.uncharged (fun () -> change operations net)))
                 (Atomic.get bucket.index))

(** The rules filed under a head. *)
let rules_under key table = match Buckets.find_opt key table with Some bucket -> bucket.rules | None -> []

(** The rules of every bucket, as their heads' bindings, and back. *)
let rule_bindings table = List.map (fun (key, bucket) -> (key, bucket.rules)) (Buckets.bindings table)

let rule_buckets_of_list groups = buckets_of_list (List.map (fun (key, rules) -> (key, rule_bucket rules)) groups)

(* Whether rules are in canonical order, each before the next. *)
let rec canonical_rules = function
  | first :: (second :: _ as rest) -> compare_rule first second < 0 && canonical_rules rest
  | [] | [_] -> true

(* Buckets by physical identity, hashed by the identity of their first
   rule's left side. *)
module Bucket_table = Ephemeron.K1.Make (struct
    type t = rule_bucket
    let equal = ( == )
    let hash bucket = match bucket.rules with [] -> 0 | rule :: _ -> node_hash rule.rule_lhs
  end)

(* Whether each bucket asked about on this domain is in canonical order: a
   table's buckets are shared by every table built from it, and a join
   asks about every bucket of the tables it joins, comparing each rule with
   the next. *)
let canonical_buckets = Domain.DLS.new_key (fun () -> Bucket_table.create 1024)

let () = Domain_cache.register (fun () -> Bucket_table.reset (Domain.DLS.get canonical_buckets))

let canonical_bucket bucket =
  let known = Domain.DLS.get canonical_buckets in
  match Bucket_table.find_opt known bucket with
  | Some canonical -> canonical
  | None -> let canonical = canonical_rules bucket.rules in Bucket_table.replace known bucket canonical; canonical

(* Whether canonical [large] holds every rule of canonical [small]. *)
let rec rules_within small large = match small, large with
  | [], _ -> true
  | _, [] -> false
  | rule :: rest, rule' :: rest' ->
      let order = compare_rule rule rule' in
      if order = 0 then rules_within rest rest' else order > 0 && rules_within small rest'

(* One head's rules in every bucket that files them, in canonical order, as
   {!Context_merge.grouped} joins them. Where one bucket, already in that
   order, holds all of them, as an import's holds those of what it
   imported, that bucket is kept, and with it the index built for it. The
   buckets come in the reverse of their tables' order, the first of the
   longest being the one kept. *)
let merge_head buckets =
  let largest = match buckets with
    | [] -> Internal_error.violated "a collected head has no bucket"
    | first :: _ ->
        List.fold_left (fun largest bucket ->
            if List.compare_lengths bucket.rules largest.rules > 0 then bucket else largest) first buckets in
  let holds bucket = bucket == largest || (canonical_bucket bucket && rules_within bucket.rules largest.rules) in
  if canonical_bucket largest && List.for_all holds buckets then largest
  else rule_bucket (List.sort_uniq compare_rule (List.concat_map (fun bucket -> bucket.rules) buckets))

(* The rules of every table, each head's joined by {!merge_head}. Start with
   the largest input table so that keeping a bucket also keeps the
   surrounding map wherever the other inputs leave it alone. *)
let merge_rule_buckets tables =
  let collected = Hashtbl.create 64 in
  let start, _ = List.fold_left (fun (largest, size) table ->
      let heads = Buckets.fold (fun key bucket heads ->
          Hashtbl.replace collected key (bucket :: Option.value ~default:[] (Hashtbl.find_opt collected key));
          heads + 1) table 0 in
      if heads > size then table, heads else largest, size) (Buckets.empty, 0) tables in
  Hashtbl.fold (fun key buckets table -> Buckets.add key (merge_head buckets) table) collected start

(* The join of [rules] with [other], given [joined], the join of [before]
   with [other], as {!merge_rule_buckets} joins two tables, the first
   first: only the heads at which [rules] and [before] differ are joined
   again, and the rest of [joined] is kept. *)
let rejoin_rule_buckets ~before ~joined rules other =
  Buckets.fold_changes (fun key _ now table ->
      match Option.to_list (Buckets.find_opt key other) @ Option.to_list now with
      | [] -> Buckets.remove key table
      | buckets -> Buckets.add key (merge_head buckets) table) before rules joined

(** The bucket without the rules [keep] refuses, itself when it refuses none. *)
let filter_bucket keep bucket =
  match List.partition keep bucket.rules with
  | _, [] -> bucket
  | kept, gone ->
      let remove operations net rule = Rule_index.remove net (rule_path operations rule) (fun other -> other == rule) in
      { rules = kept; index = changed_index bucket (fun operations net -> List.fold_left (remove operations) net gone) }

(** The simpset with its rules replaced, for a change that may bear on
    closed terms. *)
let with_rules ss rules = { ss with ss_rules = rules; ss_closed_rules = rules }

(** Whether a rule's left side holds one of its local constants. A local
    constant matches only itself, so the rule rewrites no closed term, and
    none that a closed term rewrites to, as the premise [l ≠ "a"] of an
    implication rewrites nothing in the literals of the premises after it. *)
let only_open_terms rule =
  not (List.is_empty rule.protected)
  && List.exists (fun variable -> term_member variable rule.protected) (free_variables rule.rule_lhs)

(** A rule added later is tried first, so a theory's own rules come before
    those it imported. *)
let add_rule ss rule =
  let key = head_name rule.rule_lhs in
  let bucket = match Buckets.find_opt key ss.ss_rules with
    | Some bucket ->
        { rules = rule :: bucket.rules;
          index = changed_index bucket (fun operations net -> Rule_index.prepend net (rule_path operations rule) rule) }
    | None -> rule_bucket [rule] in
  let rules = Buckets.add key bucket ss.ss_rules in
  {
    ss with
    ss_rules = rules;
    ss_closed_rules = if only_open_terms rule then ss.ss_closed_rules else rules;
    ss_avoid = context_union ss.ss_avoid (variable_set (free_variables_of_list (hypotheses rule.rule_thm)));
  }

(** The right side of a rule. *)
let rule_rhs rule = right_side (snd (strip_n_implications (List.length rule.rule_conds) (conclusion rule.rule_thm)))

(** Why a rule would loop with the rules already in the simpset, if it
    would.  Each rule may be admissible on its own and the two still rewrite
    each other's results for ever: [t = x] beside [x = t], or [c = p] beside
    [p = c ^ k], which rewrite [c] to [p] to [c ^ k] to [p ^ k] ...  So does
    an assumption whose right side an unconditional rule rewrites to a term
    holding its left side: [Zero = 1] beside [1 = Suc Zero] rewrites [Zero]
    to [1] to [Suc Zero] to [Suc 1] ...  A declared rule was chosen as one,
    with the simpset it joins in view, where an assumption is whatever the
    proof has come to know; and ordering stops a permutative rule, so
    neither rule in that check is one.  A rule for a local variable [x] is
    a substitution, and the substitutions must not lead from [x] back to
    [x]. *)
let cyclic ss rule =
  let l = rule.rule_lhs and r = rule_rhs rule in
  let rules = rules_under (head_name r) ss.ss_rules in
  let unfolds_to_left rule' =
    not (List.is_empty (hypotheses rule.rule_thm)) && List.is_empty rule'.rule_conds && not (rule.permutative || rule'.permutative)
    && match term_match_opt ~fixed:rule'.fixed_types ~dictionaries:ss.ss_dictionaries rule'.protected rule'.rule_lhs r with
       | Some subst -> occurs_in l (rule_rhs { rule' with rule_thm = instantiate_substitution subst rule'.rule_thm })
       | None -> false in
  let substitution x = List.filter_map (fun rule' ->
      if alpha_equal rule'.rule_lhs x then Some (rule_rhs rule') else None)
      (rules_under "" ss.ss_rules) in
  let reaches x start =
    let rec go seen = function
      | [] -> false
      | v :: rest ->
          if alpha_equal v x then true
          else if List.exists (alpha_equal v) seen then go seen rest
          else go (v :: seen) (List.concat_map free_variables (substitution v) @ rest) in
    go [] start in
  if List.exists (fun rule' -> alpha_equal rule'.rule_lhs r && alpha_equal (rule_rhs rule') l) rules then
    Some "it is looping: the simpset rewrites its right side back to its left"
  else if List.exists unfolds_to_left rules then
    Some "it is looping: the simpset rewrites its right side to a term holding its left"
  else if is_variable l && List.exists (alpha_equal l) rule.protected && reaches l (free_variables r) then
    Some "it is looping: the substitutions already present lead from its right side back to its left"
  else None

(** A rule from a theorem's conditions and equation that can be added to
    the simpset, or why it cannot. *)
let admissible ss parts =
  let dictionary v = match type_of v with
    | Type_application (name, [_], _) -> List.exists (symbol_equal name) ss.ss_dictionary_types
    | Type_application _ | Type_variable _ -> false in
  match mk_rule ~dictionary parts with
  | Error (why, reversible) -> Error (why, reversible)
  | Ok rule -> (match cyclic ss rule with Some why -> Error (Lazy.from_val why, true) | None -> Ok rule)

(* The variables of a theorem's context that its rules hold fixed: all
   of them but those it was opened at. *)
let protected_context ~opened th = match opened with
  | [] -> context th
  | _ -> let opened = Variable_set.of_list opened in List.filter (fun v -> not (Variable_set.mem v opened)) (context th)

(** What a local fact also says through the simpset's readings, each
    conjunct [every Q c] read as [∀x. member x c ⇒ Q x]. An induction over
    a datatype nested in a container states its hypothesis so, as
    [∀t ← ts. P t], and its rules then rewrite [P x] under the condition
    [x ∈ ts], which a congruence rule's premise assumes. A theorem resting
    on no hypothesis is a lemma, which is read only as it is stated. *)
let read_through ss th =
  if List.is_empty (hypotheses th) || List.is_empty ss.ss_readings then []
  else
    List.concat_map (fun conjunct ->
        let statement = conclusion conjunct in
        (* A match through the dictionaries or up to eta gives a law whose
           left side is the fact's statement only up to them: the fact is
           brought to that left side first, and is read as it is stated
           alone where nothing brings it there. *)
        List.filter_map (fun reading ->
            let law = specialise_all reading in
            match term_match_opt ~dictionaries:ss.ss_dictionaries [] (left_side (conclusion law)) statement with
            | Some substitution ->
                let law = instantiate_substitution substitution law in
                Option.map (fun bridge -> beta_rule (equality_modus_ponens law (equality_modus_ponens bridge conjunct)))
                  (dictionaries_equal ss.ss_dictionaries statement (left_side (conclusion law)))
            | None -> None
            | exception Refusal.Refused _ -> None) ss.ss_readings)
      (Logic.conjuncts th)

(** Add a theorem's rules, ignoring those that cannot rewrite; with
    a trace callback configured, each one ignored is reported.  An equation
    that cannot rewrite from left to right because it would loop, or would
    rewrite a closed term to a variable, or a constant to a term on one, is
    read from right to left if that can: [a = gcd a b ⋅ a'] rewrites
    [gcd a b ⋅ a'] to [a], and [Zero = u ⋅ v] rewrites [u ⋅ v] to [Zero].
    Unless [strict], which registers a rule exactly as it is written.
    Also the rules added, so that they can be taken out again. *)
let add_thm_rules ?(strict = false) ?(opened = []) ss th =
  let added = ref [] in
  let rules = ref [] in
  let add_rule ss rule = rules := rule :: !rules; add_rule ss rule in
  let ss = List.fold_left
    (fun ss (parts, whole) ->
      let chosen = match admissible ss parts with
        | Error (why, true) when not strict -> (
            match admissible ss (flip parts) with
            | Ok rule ->
                if tracing ss then report ss "reversed %s: %s" (let _, _, t = parts in show (conclusion t)) (Lazy.force why);
                Ok rule
            | Error _ -> Error why)
        | Error (why, _) -> Error why
        | Ok rule -> Ok rule in
      match chosen with
      | Ok rule ->
          if tracing ss then report ss "rule: %s" (show (conclusion rule.rule_thm));
          add_rule ss rule
      | Error why ->
          if strict then Refusal.refuse ("simp registration: " ^ Lazy.force why);
          if tracing ss then (
            let _, _, theorem = parts in
            report ss "ignoring %s: %s" (show (conclusion theorem)) (Lazy.force why));
          (* A statement that is inadmissible or already added contributes no rule. *)
          match[@warning "-4"] Option.map (admissible ss) (statement parts whole) with
          | Some (Ok rule) when not (List.exists (alpha_equal (conclusion rule.rule_thm)) !added) ->
              added := conclusion rule.rule_thm :: !added;
              if tracing ss then report ss "rule for the whole statement: %s" (show (conclusion rule.rule_thm));
              add_rule ss rule
          | _ -> ss)
    ss (split_parts (protected_context ~opened th) [] None th
        @ List.concat_map (fun read -> split_parts (protected_context ~opened read) [] None read) (read_through ss th)) in
  (ss, !rules)

let add_thm ?strict ss th = fst (add_thm_rules ?strict ss th)

(** The conclusions of every rule {!add_thm} could make from a theorem,
    with an equation read from right to left where it cannot be read from
    left to right.  An equation that can is not taken as saying its
    reverse: [flip: h] is a rule of its own beside the assumption [h]. *)
let made_rules th =
  List.concat_map (fun (((_, _, eq) as parts), whole) ->
      let reversed = match mk_rule parts with
        | Error (_, true) -> let _, _, flipped = flip parts in [ conclusion flipped ]
        | Ok _ | Error _ -> [] in
      conclusion eq :: reversed @ (match statement parts whole with Some (_, _, eq) -> [ conclusion eq ] | None -> []))
    (split_parts (context th) [] None th)

(** A rewrite of a class operation at a dictionary is also recorded for
    matching to invert, so that a generic rule applies at an instance. *)
let addsimps ?strict ss ths =
  let ss = List.fold_left (add_thm ?strict) ss ths in
  { ss with ss_dictionaries = add_equations ss.ss_dictionaries ths }

let addsimps_opened ss variables ths =
  let ss = List.fold_left (fun ss th -> fst (add_thm_rules ~opened:variables ss th)) ss ths in
  { ss with ss_dictionaries = add_equations ss.ss_dictionaries ths }

let delsimps ss ths =
  let gone = List.concat_map made_rules ths in
  let keep rule = not (List.exists (alpha_equal (conclusion rule.rule_thm)) gone) in
  { (with_rules ss (Buckets.map (filter_bucket keep) ss.ss_rules)) with
    ss_dictionaries = remove_equations ss.ss_dictionaries ths }

let add_operations ss symbols = { ss with ss_dictionaries = Dictionary_matching.add_operations ss.ss_dictionaries symbols }

let add_coercions ss constants = { ss with ss_dictionaries = Dictionary_matching.add_coercions ss.ss_dictionaries constants }

let add_dictionary_type ss ty =
  match ty with
  | Type_application (name, [_], _) ->
      if List.exists (symbol_equal name) ss.ss_dictionary_types then ss
      else {ss with ss_dictionary_types = name :: ss.ss_dictionary_types}
  | Type_application _ | Type_variable _ -> invalid_arg "simplifier dictionary type must apply one class constructor"

let dictionaries ss = ss.ss_dictionaries

let with_dictionaries ss ss_dictionaries = { ss with ss_dictionaries }

let with_elements ss elements = { ss with ss_elements = Some elements }

let with_scope ss variables = { ss with ss_scope = variables }

let with_bound ss bound = { ss with ss_bound = Some { limit = bound; skipped = None } }

(** An element of a type, if one is to be had without assuming the type
    inhabited: [⊤] for a proposition, [Zero] for a natural, a variable of the
    scope, one the simpset's source of elements supplies, or a constant function into a
    type that has one. *)
let rec element ss ty =
  if type_equal ty prop_type then Some truth_term
  else if type_equal ty nat_type then Some zero_term
  else
    match List.find_opt (fun v -> type_equal (type_of v) ty) ss.ss_scope with
    | Some v -> Some v
    | None ->
        let supplied = match ss.ss_elements with
          | Some elements -> elements ~scope:(List.map destruct_variable ss.ss_scope) ty
          | None -> None in
        match supplied with
        | Some _ -> supplied
        | None -> (
            match as_function_type ty with
            | Some (dom, cod) ->
                Option.map (fun body -> make_abstraction (variant (free_variables body) (make_variable ("x", dom)), body)) (element ss cod)
            | None -> None)

(** A premise [∀xs. a1 ⇒ ... ⇒ ak ⇒ l = r xs] of a congruence rule: the
    variables [xs] it binds, the guards [ai] assumed while the subterm [l]
    is simplified, and the variable [r] standing for the result, applied to
    some of the bound variables, each at most once. *)
type premise = { bound : term list; guards : term list; subterm : term; result : term; parameters : term list }

let congruence_premise prem =
  let bound, body = strip_forall prem in
  let guards, equation = strip_implications body in
  if not (is_equation equation) then Refusal.refuse "congruence rule: a premise is not an equation";
  let subterm, right = destruct_equation equation in
  let result, parameters = strip_applications right in
  let rec distinct = function [] -> true | p :: rest -> not (List.exists (alpha_equal p) rest) && distinct rest in
  if not (is_variable result) || List.exists (alpha_equal result) bound
     || not (List.for_all (fun p -> List.exists (alpha_equal p) bound) parameters) || not (distinct parameters) then
    Refusal.refuse "congruence rule: each premise needs a fresh result variable";
  { bound; guards; subterm; result; parameters }

(* Whether a law reads a container's own universal predicate: its left
   side is a constant applied to the law's predicate and value. A container
   whose universal predicate is its unfolding, as a function's
   [∀i. P (v i)] is, states its hypotheses member by member already, and
   its law, whose left side is then a quantifier over any body, would read
   every universal fact as about a function. *)
let reads_a_predicate law =
  let law = specialise_all law in
  match strip_applications (left_side (conclusion law)) with
  | Constant _, arguments -> (
      match List.rev arguments with
      | value :: predicate :: _ -> is_variable value && is_variable predicate && not (alpha_equal value predicate)
      | [] | [ _ ] -> false)
  | (Variable _ | Application _ | Abstraction _), _ -> false

let add_readings ss laws =
  let fresh law = not (List.exists (fun known -> alpha_equal (conclusion known) (conclusion law)) ss.ss_readings) in
  { ss with ss_readings = ss.ss_readings @ List.filter (fun law -> reads_a_predicate law && fresh law) laws }

let addcongs ss ths =
  List.fold_left
    (fun ss th ->
      let prems, conc = strip_implications (conclusion (specialise_all th)) in
      let left = left_side conc in
      let results =
        List.map (fun prem ->
          let { result; _ } = congruence_premise prem in
          if is_free_in result left then Refusal.refuse "congruence rule: each premise needs a fresh result variable";
          result) prems
      in
      (* Simplifying a premise instantiates its result variable throughout,
         so a later premise sharing it would no longer end in a variable. *)
      if List.length (List.sort_uniq alpha_compare results) <> List.length results then
        Refusal.refuse "congruence rule: two premises share a result variable";
      let key = head_name left in
      { ss with ss_congs = Buckets.add key th ss.ss_congs;
                ss_avoid = context_union ss.ss_avoid (variable_set (free_variables_of_list (hypotheses th))) })
    ss ths

let delcongs ss ths =
  List.fold_left
    (fun ss th ->
      let _, conc = strip_implications (conclusion (specialise_all th)) in
      { ss with ss_congs = Buckets.remove (head_name (left_side conc)) ss.ss_congs })
    ss ths

let with_procs ss procs = { ss with ss_procs = procs; ss_proc_index = index_procs procs }

let add_proc ?(rule = false) ?(early = false) ?(cited = false) ?(offered = false) ?operand ss proc_name proc_key proc_conv =
  if cited && not rule then invalid_arg ("simp procedure " ^ proc_name ^ ": only a procedure that stands for rules is cited");
  if offered && not cited then invalid_arg ("simp procedure " ^ proc_name ^ ": only a cited procedure is offered");
  if Option.is_some operand && Option.is_none proc_key then
    invalid_arg ("simp procedure " ^ proc_name ^ ": an operand type needs a head constant");
  let procedure = { proc_name; proc_key; proc_operand = operand; proc_conv; proc_rule = rule; proc_early = early;
                    proc_cited = cited; proc_offered = offered } in
  if List.exists (fun p -> p.proc_name = proc_name) ss.ss_procs then
    with_procs ss (procedure :: List.filter (fun p -> p.proc_name <> proc_name) ss.ss_procs)
  else
    { ss with ss_procs = procedure :: ss.ss_procs; ss_proc_index = index_procedure procedure ss.ss_proc_index }

let del_proc ss name = with_procs ss (List.filter (fun p -> p.proc_name <> name) ss.ss_procs)

let has_proc ss name = List.exists (fun p -> p.proc_name = name) ss.ss_procs

let citable_proc ss name = List.exists (fun p -> p.proc_cited && p.proc_name = name) ss.ss_procs

let cite_proc ~from ss name =
  match List.find_opt (fun p -> p.proc_cited && p.proc_name = name) from.ss_procs with
  | Some procedure ->
      with_procs ss ({ procedure with proc_offered = false } :: List.filter (fun p -> p.proc_name <> name) ss.ss_procs)
  | None -> Refusal.refuse ("simp: no citable simplification procedure " ^ name ^ " is registered here")

let set_solver ss ss_solver = { ss with ss_solver }

let set_limit ss ss_limit =
  if ss_limit < 0 then invalid_arg "the rewrite limit must be nonnegative";
  { ss with ss_limit }

let configure ss ss_control =
  if ss.ss_work <> None then invalid_arg "cannot reconfigure an active simplifier";
  if ss_control.Search_control.max_steps < 1 then invalid_arg "simplifier work budget must be positive";
  { ss with ss_control }

let with_work_limit ss work =
  if work < 1 then invalid_arg "simplifier work budget must be positive";
  if ss.ss_remaining <> None then invalid_arg "cannot change the work limit of a running conversion";
  { ss with ss_control = { ss.ss_control with max_steps = work } }

let with_control ss control =
  match ss.ss_work with
  | Some previous when previous != control -> invalid_arg "cannot replace an active simplifier control"
  | _ -> { ss with ss_work = Some control }

let charge ss =
  match ss.ss_work, ss.ss_remaining with
  | Some control, Some remaining ->
      if !remaining = 0 then (
        Search_control.poll control;
        Search_control.exceeded (Printf.sprintf
          "simplifier work budget exhausted: one simplification may take %d steps, and the request has taken %d of its %d"
          ss.ss_control.max_steps (Search_control.used control) (Search_control.maximum_steps control)));
      Search_control.step control;
      decr remaining
  | _ -> invalid_arg "simp: no work counter is active"

let clear_simps ss =
  with_procs { (with_rules ss Buckets.empty) with ss_avoid = [] } (List.filter (fun p -> not p.proc_rule) ss.ss_procs)

let simp_rules ss = Buckets.fold (fun _ bucket acc -> List.map (fun r -> r.rule_thm) bucket.rules @ acc) ss.ss_rules []

let rules_for ss name = List.map (fun r -> r.rule_thm) (rules_under name ss.ss_rules)

let congruences ss = Buckets.fold (fun _ th acc -> th :: acc) ss.ss_congs []

let add_split ss th =
  let sp = split_of_thm th in
  let key = type_key (type_of sp.split_dvar) in
  if String.equal key "" then Refusal.refuse "its scrutinee has no type constructor";
  { ss with ss_splits = Buckets.add key (sp :: bucket key ss.ss_splits) ss.ss_splits }

let addsplits ss ths =
  List.fold_left
    (fun ss th ->
      match add_split ss th with
      | ss ->
          if tracing ss then report ss "split rule: %s" (show (conclusion th));
          ss
      | exception Refusal.Refused {reason = why; _} ->
          if tracing ss then report ss "ignoring %s: %s" (show (conclusion th)) why;
          ss)
    ss ths

let delsplits ss ths =
  let gone = List.map conclusion ths in
  let keep sp = not (List.exists (alpha_equal (conclusion sp.split_thm)) gone) in
  { ss with ss_splits = Buckets.map (List.filter keep) ss.ss_splits }

let clear_splits ss = { ss with ss_splits = Buckets.empty }

let same_without_rewrites a b =
  a == b
  || a.ss_congs == b.ss_congs && a.ss_procs == b.ss_procs && a.ss_solver == b.ss_solver
     && a.ss_dictionaries == b.ss_dictionaries && a.ss_dictionary_types == b.ss_dictionary_types
     && a.ss_scope == b.ss_scope && a.ss_elements == b.ss_elements && a.ss_control == b.ss_control
     && Option.equal (fun x y -> World.equal x.limit y.limit) a.ss_bound b.ss_bound
     && Option.equal (fun x y -> x.polarity = y.polarity) a.ss_position b.ss_position
     && List.equal ( == ) a.ss_conditions b.ss_conditions && Int.equal a.ss_depth b.ss_depth
     && Int.equal a.ss_limit b.ss_limit

let splits ss = Buckets.fold (fun _ sps acc -> List.map (fun sp -> sp.split_thm) sps @ acc) ss.ss_splits []

type split_scope = {reached : (term * string list) list; unfolded : term list}

let split_scope variables = {reached = List.map (fun v -> (v, [ type_key (type_of v) ])) variables; unfolded = []}

let restrict_splits ss scope =
  { ss with ss_split_scope = Some {variables = List.map fst scope.reached; unfolded = scope.unfolded} }

(* A field is followed from the variable it was split from only to a type
   constructor met nowhere on the way to it: the constructors are finitely
   many, so the scope grows only so far, and the tail of a list, of the
   list's own type, is never followed. *)
let widen_split_scope ss scope ~fresh facts =
  let key v = type_key (type_of v) in
  let constructs v term =
    match Buckets.find_opt (key v) ss.ss_splits with
    | None -> false
    | Some sps ->
        type_equal (type_of term) (type_of v)
        && List.exists (fun sp ->
            List.mem (head_name term) sp.split_heads
            && (try ignore (type_match (split_type sp) (type_of v) []); true with Refusal.Refused _ -> false)) sps in
  (* The distinct subterms of the facts, each node once and charged, so
     that a shared subterm is listed once ({!Term_nodes.visit}). *)
  let all =
    let found = ref [] in
    Term_nodes.visit (fun t -> found := t :: !found) facts;
    !found in
  let present = free_variables_of_list facts in
  let is_fresh x = List.exists (alpha_equal x) fresh in
  let arguments term = snd (strip_applications term) in
  (* What a variable was split into: a hypothesis [v = C x y] says so, and
     a variable substituted away since the last round was replaced by the
     one instance of a pattern of its type on variables new this round. *)
  let fields v =
    let stated = List.filter_map (fun t ->
        match as_equation t with
        | None -> None
        | Some (l, r) -> if alpha_equal l v && constructs v r then Some r else if alpha_equal r v && constructs v l then Some l else None) all in
    let replaced =
      if List.exists (alpha_equal v) present then []
      else
        let instances = List.fold_left (fun found t ->
            let xs = arguments t in
            if constructs v t && xs <> [] && List.for_all is_fresh xs
               && List.for_all (fun x -> List.length (List.filter (alpha_equal x) xs) = 1) xs
               && not (List.exists (alpha_equal t) found)
            then t :: found else found) [] all in
        match instances with [ t ] -> [ t ] | _ -> [] in
    List.filter is_variable (List.concat_map arguments (stated @ replaced)) in
  (* A hypothesis [t = C x y] for a term [t] that is no variable records a
     split of [t]; the fields of [t]'s own type, as the [m] of
     [n div 2 = Suc m], are where a recursive step unfolded again would
     look next. *)
  let unfolded = List.concat_map (fun t ->
      match as_equation t with
      | None -> []
      | Some (l, r) ->
          let recursive t c = if is_variable t || not (constructs t c) then [] else
              List.filter (fun x -> is_variable x && String.equal (key x) (key t)) (arguments c) in
          recursive l r @ recursive r l) all in
  let known found x = List.exists (fun (y, _) -> alpha_equal x y) found in
  let rec widen found = function
    | [] -> found
    | (v, path) :: rest ->
        let next = List.fold_left (fun next x ->
            if List.mem (key x) path || known found x || known next x then next else next @ [ (x, key x :: path) ])
            [] (fields v) in
        widen (found @ next) (rest @ next) in
  (* A variable substituted away is gone for good, and is not kept to
     claim the fields of a later round's splits. *)
  let reached = List.filter (fun (v, _) -> List.exists (alpha_equal v) present) (widen scope.reached scope.reached) in
  let unfolded = List.fold_left (fun found x ->
      if known reached x || List.exists (alpha_equal x) found then found else x :: found) scope.unfolded unfolded in
  {reached; unfolded = List.filter (fun x -> List.exists (alpha_equal x) present) unfolded}

let set_split_limit ss ss_split_limit =
  if ss_split_limit < 0 then invalid_arg "the split limit must be nonnegative";
  { ss with ss_split_limit }

(** {2 Choosing a scrutinee}

    A split rule keyed on its scrutinee's type alone would be a candidate at
    almost every proposition, would multiply the term by its number of cases
    each time, and its own guards would set it off again.  Isabelle is spared
    this because its key is the case combinator, which disappears when the
    rule fires.

    The key here is the same: a subterm is a candidate when it is the
    scrutinee of a case combinator, a function whose rules take that
    argument apart by the split rule's patterns, each only to select one of
    its other arguments or to give a constant, as [case a b c Less = a],
    [case n c (x # xs) = c x xs], or [(True && b) = b] and
    [(False && b) = False] do.  Once the split has settled the scrutinee,
    the application is gone, and a split never sets itself off again.  A
    recursive function waiting for a constructor, as [distinct t] waits for
    [t] to be [Nil] or a [Cons], is no case combinator: splitting [t] there
    would only unfold the function once more, on a new tail, which
    Isabelle's splitter never does.  Nor is a relation whose simplification
    rules decide it on constructors, as [permutation [] (x # xs) ⇔ ⊥]
    does: it selects nothing. *)

(** Whether the rule selects one of its other arguments, applied to
    variables of the pattern at argument [i]: [c x xs] from
    [case n c (x # xs)]. *)
let selects rule args i =
  match List.nth_opt args i with
  | None -> false
  | Some pattern ->
  let bound = free_variables pattern in
  let others = List.filteri (fun j _ -> j <> i) args in
  let head, arguments = strip_applications (rule_rhs rule) in
  is_variable head
  && List.exists (alpha_equal head) others
  && not (List.exists (alpha_equal head) bound)
  && List.for_all (fun x -> is_variable x && List.exists (alpha_equal x) bound) arguments

(** Whether [f] is a case combinator at its [i]th argument: its rules take
    that argument apart by these patterns, unconditionally and binding only
    variables, each selecting another argument or giving a closed term, and
    one at least selecting.  [[] ++ ys = ys] selects, but
    [(x # xs) ++ ys = x # (xs ++ ys)] computes, so [++] is none. *)
let waiting ss heads f i =
  let rules = rules_under f ss.ss_rules in
  let taking_apart =
    List.filter_map
      (fun rule ->
        (* Only a constant-headed left-hand side can take the scrutinee apart. *)
        match[@warning "-4"] strip_applications rule.rule_lhs with
        | Constant ({name = g; _}, _), args
          when g = f && (match List.nth_opt args i with Some argument -> List.mem (head_name argument) heads | None -> false) ->
            Some (rule, args)
        | _ -> None)
      rules in
  let flat (rule, args) =
    List.is_empty rule.rule_conds
    && match List.nth_opt args i with
       | Some argument -> List.for_all is_variable (snd (strip_applications argument))
       | None -> false in
  let finishes (rule, args) = selects rule args i || List.is_empty (free_variables (rule_rhs rule)) in
  List.exists (fun (rule, args) -> selects rule args i) taking_apart
  && List.for_all (fun r -> flat r && finishes r) taking_apart

(** The leftmost-outermost scrutinee of a case combinator, with the split
    rule that takes it apart. *)
let stuck ss seen tm =
  let candidate bound f i a =
    (* A variable is held to the scope: a case on a fresh field itself
       could unfold a recursive datatype without end. A case on a term
       built from a field, as on [look k] for the value [k] a previous
       split found, takes nothing apart that a later split could meet
       again, unless it is a term of the field's type, and the field one
       that a split of such a term found at the term's own type: a case on
       [m div 2] for the [m] of [n div 2 = Suc m] is the recursive step
       unfolded once more, and would be again for the field it finds. A
       case on a term of another type, as on a recursive call given the
       [rest] of [queue s = x # rest], unfolds nothing of that kind. A split whose fields all
       have types smaller than the scrutinee's, as on the Boolean [b] of a
       [Just b] or on the pair [p] of an [(a, p)], shrinks the type split
       next, so such splits are allowed anywhere. *)
    let outside_scope = match ss.ss_split_scope with
      | Some {variables; _} when is_variable a -> not (List.exists (alpha_equal a) variables)
      | Some {unfolded; _} ->
          List.exists (fun v -> String.equal (type_key (type_of v)) (type_key (type_of a))
                                && List.exists (alpha_equal v) unfolded) (free_variables a)
      | None -> false in
    if List.exists (fun v -> List.exists (alpha_equal v) bound) (free_variables a) || List.exists (alpha_equal a) seen then None
    else
      match Buckets.find_opt (type_key (type_of a)) ss.ss_splits with
      | None -> None
      | Some sps ->
          List.find_map
            (fun sp ->
              (* Rules for one type constructor share a bucket, and a rule
                 stated at one instance, as for [maybe ℕ], cannot split a
                 scrutinee of another, as of [maybe bool]. *)
              let fits = try ignore (type_match (split_type sp) (type_of a) []); true with Refusal.Refused _ -> false in
              if not fits || List.mem (head_name a) sp.split_heads || (outside_scope && not sp.split_shrinking) then None
              else if waiting ss sp.split_heads f i then (
                let gr = Tactics.support sp.split_thm in
                if within ss gr then Some (a, sp)
                else (
                  skipped_for_grade ss (fun () -> "split " ^ show (conclusion sp.split_thm) ^ " on " ^ show a) gr;
                  None))
              else None)
            sps
  in
  (* A subterm shared within the term is searched once under the binders
     it is met within: the nodes found to hold no scrutinee are kept with
     the list of binders, physically, they were searched under, and each
     node searched charges the work budget a step. A term whose tree is
     exponentially larger than its graph, such as a doubling [x + x]
     nested many times, then costs the size of its graph. *)
  let barren = Term_nodes.create 32 in
  let rec go bound tm =
    let searched = Option.value ~default:[] (Term_nodes.find_opt barren tm) in
    if List.memq bound searched then None
    else begin
      Work_budget.step ();
      let found = search bound tm in
      if Option.is_none found then Term_nodes.replace barren tm (bound :: searched);
      found
    end
  and search bound tm =
    (* Any other term is searched through its subterms. *)
    match[@warning "-4"] strip_applications tm with
    | Constant (s, _), (_ :: _ as args) when not (is_logical_symbol s) -> (
        let f = s.name in
        match List.find_map (fun (i, a) -> candidate bound f i a) (List.mapi (fun i a -> (i, a)) args) with
        | Some r -> Some r
        | None -> List.find_map (go bound) args)
    | _ -> (
        match tm with
        | Application (a, b, _) -> ( match go bound a with Some r -> Some r | None -> go bound b)
        | Abstraction (v, b, _) -> go (var_term v :: bound) b
        | Variable _ | Constant _ -> None)
  in
  go [] tm

(** Split a proposition on the scrutinee the traversal chose, at most
    {!set_split_limit} times in one simplification and at most once on any
    one scrutinee. *)
let split_step ss tm =
  match ss.ss_split_done with
  | None -> None
  | Some done_ ->
      if Buckets.is_empty ss.ss_splits || not (type_equal (type_of tm) prop_type) || List.length !done_ >= ss.ss_split_limit then None
      else (
        match stuck ss !done_ tm with
        | None -> None
        | Some (s, sp) -> (
            match (try Some (apply_split sp s tm) with Refusal.Refused _ -> None) with
            | None -> None
            | Some th ->
                done_ := s :: !done_;
                if tracing ss then report ss "split on %s" (show s);
                if Proof_trace.on () then
                  Proof_trace.rewritten
                    (Proof_trace.attempt (Proof_trace.Theorem sp.split_thm) Proof_trace.Procedure
                       (fun () -> "split " ^ show (conclusion sp.split_thm)) ~fallback:Trace_printing.plain s) ~show tm (right_side (conclusion th));
                Some th))

(** Split an assumption on the first scrutinee of a case combinator in it,
    into the disjunction of its cases, as Isabelle's [split_asm] rules do:
    a proposition to prove is split into what each case must show, and one
    that is known into which case holds. *)
let asm_split_step ss tm =
  if Buckets.is_empty ss.ss_splits || ss.ss_split_limit = 0 || not (type_equal (type_of tm) prop_type) then None
  else
    match stuck ss [] tm with
    | None -> None
    | Some (s, sp) -> (
        match (try Some (instantiate_split (asm_split_spec sp) sp s tm) with Refusal.Refused _ -> None) with
        | None -> None
        | Some th ->
            if tracing ss then report ss "split assumption on %s" (show s);
            if Proof_trace.on () then
              Proof_trace.rewritten
                (Proof_trace.attempt (Proof_trace.Theorem sp.split_thm) Proof_trace.Procedure
                   (fun () -> "split assumption " ^ show (conclusion sp.split_thm)) ~fallback:Trace_printing.plain s) ~show tm (right_side (conclusion th));
            Some th)

(** The propositional rewrites of {!Rewrite.basic_rewrites}, by the head
    symbol of their left sides: [⊤ ∧ p = p], [¬⊥ = ⊤], [∀x. ⊤ = ⊤] and the
    like.  Like reflexivity they are part of rewriting itself, so that a
    simpset restricted to the facts it was given, as by [simp only], still
    tidies the logical constants those facts leave behind. *)
let logical_rules =
  List.fold_left (fun buckets parts ->
      match mk_rule parts with
      | Ok rule ->
          let key = head_name rule.rule_lhs in
          Buckets.add key (rule :: bucket key buckets) buckets
      | Error (why, _) -> Refusal.refuse ("simp: basic rewrite unusable: " ^ Lazy.force why))
    Buckets.empty (List.concat_map (fun th -> split_rules (context th) [] th) basic_rewrites)
  |> Buckets.map List.rev

(** Whether two terms are one wherever no dictionary stands in either: they
    are built alike, and each place where they differ is a pair of
    dictionaries, or a pair of closed naturals that the dictionaries
    equate, as the literal [0] at ℕ is its instance's value [Zero]: a rule
    met through that equation ({!try_rule_pattern}) leaves the one beside
    the other. Closed naturals are equated only below the two terms' own
    roots, as arguments in a common context: two closed naturals compared
    whole, as [Suc Zero] and [1], are a statement about their values, which
    is the simpset's arithmetic to decide, and [simp only] does not decide
    it without the facts that say so. Binders correspond by position,
    whatever their names. *)
let differ_in_dictionaries dictionaries l r =
  let rec same_variable binders x y =
    match binders with
    | [] -> term_equal x y
    | (v, w) :: outer ->
        if term_equal x v then term_equal y w
        else (not (term_equal y w)) && same_variable outer x y in
  (* Only a term that reaches an instance through a dictionary has a value
     the dictionaries can say. *)
  let rec instantiated t = is_dictionary dictionaries t || match t with
    | Application (f, x, _) -> instantiated f || instantiated x
    | Abstraction (_, body, _) -> instantiated body
    | Variable _ | Constant _ -> false in
  let naturals l r =
    type_equal (type_of l) nat_type && type_equal (type_of r) nat_type
    && List.is_empty (free_variables l) && List.is_empty (free_variables r)
    && (instantiated l || instantiated r)
    && Option.is_some (dictionaries_equal dictionaries l r) in
  let rec like ~root binders l r =
    let naturals () = (not root) && naturals l r in
    (is_dictionary dictionaries l && is_dictionary dictionaries r)
    (* Terms of any other pair of shapes are not alike. *)
    || match[@warning "-4"] l, r with
       | Variable _, Variable _ -> same_variable binders l r
       | Constant _, Constant _ -> term_equal l r || naturals ()
       | Application (f, x, _), Application (g, y, _) ->
           (like ~root:false binders f g && like ~root:false binders x y) || naturals ()
       | Abstraction (v, b, _), Abstraction (w, c, _) ->
           type_equal v.var_ty w.var_ty && like ~root:false ((var_term v, var_term w) :: binders) b c
       | _ -> naturals () in
  (not (alpha_equal l r)) && like ~root:true [] l r

(** {2 The rule index}

    Rewriting at a term tries the rules filed under its head, then those
    filed under no head, whose left side is headed by a variable; a
    discrimination net of each bucket's left sides leaves out the rules
    whose shape rules a match out, keeping the order.

    The net reads a left side syntactically, so matching's concessions are
    wildcards in it: a variable matching may instantiate, an abstraction
    (matching is up to eta), an application of a class operation (matching
    may read a dictionary equation backwards and meet any term), and a
    closed natural-number argument (a rule's closed arguments may be
    normalised to meet the goal's).  A variable of the rule's hypotheses
    stands only for itself, and is read by its name.  On the side of the
    term, a dictionary may be met through the coherence laws by a pattern
    of any shape, and an abstraction by eta, so either passes over any
    subterm of a left side. *)

(** A bucket this small is tried whole: its net would cost more than it saves. *)
let indexed_bucket = 4

(** The rules filed under [key] that might rewrite [tm], in their order. *)
let candidates ss key tm =
  match Buckets.find_opt key ss.ss_rules with
  | None -> []
  | Some bucket when List.compare_length_with bucket.rules indexed_bucket <= 0 -> bucket.rules
  | Some bucket ->
      let operations = Dictionary_matching.operations ss.ss_dictionaries in
      (* The bucket is shared by every simpset holding it, whose dictionaries
         can list the same operations afresh, as a merge does: the net
         depends only on which operations they are. *)
      let net = match Atomic.get bucket.index with
        | Some (built, net) when built == operations -> net
        | Some (built, net) when List.equal symbol_equal built operations ->
            Atomic.set bucket.index (Some (operations, net)); net
        | Some _ | None ->
            (* The net outlives this proof, so building it is charged to
               none: a proof costs the same whichever builds it first. *)
            let net = Work_budget.uncharged (fun () ->
                Rule_index.build (List.map (fun rule -> (rule_path operations rule, rule)) bucket.rules)) in
            Atomic.set bucket.index (Some (operations, net));
            net in
      Rule_index.candidates ~wild:(is_dictionary ss.ss_dictionaries) net tm

(** The depth of conditional rewriting as it bears on a normal form: below
    the limit, how deep; at or beyond it, no side-condition is attempted,
    so every depth there is one. *)
let depth_band ss = min ss.ss_depth ss.ss_limit

(** Whether two simpsets agree on everything but their rules, the variables
    those avoid and the stack of side-conditions being discharged: the same
    congruences, procedures, split rules, solver, dictionaries, bound and
    budgets, physically, and the same rules being prepared. *)
let same_beside_rules a b =
  a.ss_congs == b.ss_congs && a.ss_procs == b.ss_procs && a.ss_splits == b.ss_splits
     && a.ss_solver == b.ss_solver && a.ss_dictionaries == b.ss_dictionaries
     && a.ss_dictionary_types == b.ss_dictionary_types && a.ss_bound == b.ss_bound && a.ss_scope == b.ss_scope
     && a.ss_elements == b.ss_elements
     && a.ss_control == b.ss_control && a.ss_work == b.ss_work && a.ss_remaining == b.ss_remaining
     && a.ss_prepared == b.ss_prepared && a.ss_split_done == b.ss_split_done && a.ss_split_scope == b.ss_split_scope
     && Int.equal a.ss_limit b.ss_limit && Int.equal a.ss_split_limit b.ss_split_limit
     && List.equal ( == ) a.ss_preparing b.ss_preparing

(** Whether a normal form of [term] reached under [a] is one under [b], the
    stack aside: the same rewriting, or for a closed term the same rules as
    it meets them, since the local assumptions a congruence grants along
    the way, which change a simpset's rules, say nothing about it. Without
    this a numeral written in successors is written again for each premise
    of an implication. *)
let same_rewriting term a b =
  a == b
  || same_beside_rules a b
     && (a.ss_rules == b.ss_rules && a.ss_avoid == b.ss_avoid
         || a.ss_closed_rules == b.ss_closed_rules && List.is_empty (free_variables term))

(** Whether a normal form reached under the stack of [scope], which read
    [reading] of it, is also what simplifying gives under [ss]: on the
    identical stack, or wherever the reading finds what it found, which for
    one that met neither a pending condition nor the depth limit is any
    stack holding none of the conditions it looked for and leaving it the
    depth it went down. *)
let reading_holds scope reading ss =
  if reading.bound_by_stack then
    Int.equal (depth_band scope) (depth_band ss) && List.equal alpha_equal scope.ss_conditions ss.ss_conditions
  else
    (Term_set.is_empty reading.consulted || ss.ss_depth + reading.deepest_below < ss.ss_limit)
    && not (List.exists (fun condition -> Term_set.mem condition reading.consulted) ss.ss_conditions)

(** Whether a memo entry answers the term under [ss], standing at
    [polarity]. *)
let entry_applies ss term polarity (scope, stood, reading, _) =
  (match stood with Some stood -> stood = polarity | None -> true)
  && same_rewriting term scope ss && reading_holds scope reading ss

let no_reading = { consulted = Term_set.empty; bound_by_stack = false; deepest_below = -1 }

(** Run a simplification, accumulating the reading of the stack it makes.
    The enclosing reading gains everything an inner one read. *)
let watching ss simplify =
  match ss.ss_watch with
  | None -> no_reading, simplify ()
  | Some watch ->
      let conditions = watch.conditions and pinned = watch.pinned and deepest = watch.deepest in
      watch.conditions <- Term_set.empty;
      watch.pinned <- false;
      watch.deepest <- -1;
      (* An exception leaves through here too, as a failed conversion
         inside a rule is caught above and the outer reading goes on. *)
      let finish () =
        let reading = { consulted = watch.conditions; bound_by_stack = watch.pinned;
                        deepest_below = if watch.deepest < 0 then -1 else watch.deepest - ss.ss_depth } in
        watch.conditions <- Term_set.union reading.consulted conditions;
        watch.pinned <- pinned || watch.pinned;
        watch.deepest <- max deepest watch.deepest;
        reading in
      match simplify () with
      | result -> finish (), result
      | exception error -> ignore (finish ()); raise error

(** A memoised result's reading, read again by the simplification reusing it. *)
let replay ss reading =
  Option.iter (fun watch ->
      watch.conditions <- Term_set.union reading.consulted watch.conditions;
      watch.pinned <- watch.pinned || reading.bound_by_stack;
      if reading.deepest_below >= 0 then watch.deepest <- max watch.deepest (ss.ss_depth + reading.deepest_below))
    ss.ss_watch

(** The side-condition [c] is looked for on the stack. *)
let looked_for ss c =
  Option.iter (fun watch ->
      watch.conditions <- Term_set.add c watch.conditions;
      watch.deepest <- max watch.deepest ss.ss_depth)
    ss.ss_watch

(** The stack answered: [c] is pending, or the depth limit was met. *)
let stack_bound ss = Option.iter (fun watch -> watch.pinned <- true) ss.ss_watch

(** A rule's match with the dictionaries it settles ({!settled_dictionaries})
    supplied, each at its type in the match: the instance the recorded
    equations give at that type, or else the dictionary class inference
    finds among the goal's variables, which coherence makes the one the
    elaborator would write; [None] if one has neither. *)
let settle ss rule (terms, types) =
  if List.is_empty rule.settled then Some (terms, types) else
  let scope = List.filter_map (fun v -> match v with Variable { var_name = name; var_ty = ty; _ } -> Some (name, ty) | Constant _ | Application _ | Abstraction _ -> None) ss.ss_scope in
  let rec go chosen = function
    | [] -> Some (chosen @ terms, types)
    | v :: rest ->
        let v = Kernel.instantiate types v in
        let found = match dictionary_instances ss.ss_dictionaries (type_of v) with
          | d :: _ -> Some d
          | [] -> resolve_dictionary ss.ss_dictionaries ~scope (type_of v) in
        match found with
        | Some d -> go ((d, to_variable v) :: chosen) rest
        | None -> None in
  go [] rule.settled

(** {!dictionaries_equal} at the simpset's dictionaries, through the normal
    forms remembered in this invocation. *)
let dictionaries_equal_remembered ss a b =
  let dictionaries = ss.ss_dictionaries in
  let normalise tm = match ss.ss_dictionary_forms with
    | None -> normalise_dictionaries_conversion dictionaries tm
    | Some forms ->
        let known = Option.value ~default:[] (Term_table.find_opt forms tm) in
        match List.assq_opt dictionaries known with
        | Some form -> form
        | None ->
            let form = normalise_dictionaries_conversion dictionaries tm in
            Term_table.replace forms tm ((dictionaries, form) :: known);
            form in
  dictionaries_equal ~normalise dictionaries a b

(** {2 The simplifier}

    [normalise ss t] returns [⊢ t = t'] with [t'] in normal form: its
    subterms are simplified, by a congruence rule where one governs the
    head symbol and structurally otherwise, then the result is rewritten at
    the top, and whatever that produces is normalised again. *)

let rec normalise ss tm =
  charge ss;
  (* Where the term stands, without reading it: a memo entry that did not
     read it answers wherever it stands. *)
  let stands = match ss.ss_position with Some position -> position.polarity | None -> Mixed in
  let entries = match ss.ss_memo with
    | None -> []
    | Some memo -> Option.value ~default:[] (Term_table.find_opt memo tm) in
  match List.find_opt (entry_applies ss tm stands) entries with
  | Some (_, stood, reading, outcome) ->
      replay ss reading;
      if Option.is_some stood then ignore (polarity ss);
      outcome
  | None ->
      let reading, (stood, result) = watching ss @@ fun () -> reading_polarity ss @@ fun () ->
      let descended = descend ss tm in
      let tm' = outcome_result tm descended in
      let result = match rewrite_step ss tm' with
        | None -> descended
        | Some step ->
            let tm'' = right_side (conclusion step) in
            if alpha_equal tm' tm'' then descended
            else
              let rest = normalise_result ss tm' tm'' in
              Changed (theorem_then (then_theorem descended step) rest) in
      result in
      (* The normal form is its own normal form under this simpset: its
         subterms are, and no rule rewrites it at the top.  Recording that
         spares every later visit to it the descent. *)
      Option.iter (fun memo ->
          Term_table.replace memo tm ((ss, stood, reading, result) :: Option.value ~default:[] (Term_table.find_opt memo tm));
          let normal = outcome_result tm result in
          if not (term_equal normal tm) then
            let known = Option.value ~default:[] (Term_table.find_opt memo normal) in
            if not (List.exists (entry_applies ss normal stands) known) then
              Term_table.replace memo normal ((ss, stood, reading, Unchanged) :: known)) ss.ss_memo;
      result

(** Normalise the result of rewriting [redex], which a trace watches for
    rewrites that lead back to a term still being normalised. *)
and normalise_result ss redex tm =
  if Proof_trace.on () then Proof_trace.chained ~fallback:Trace_printing.plain redex (fun () -> normalise ss tm) else normalise ss tm

(** Simplify the subterms, under a congruence rule if one applies, unless a
    procedure tried before them rewrites the whole term. *)
and descend ss tm =
  let finish redex step = theorem_then step (normalise_result ss redex (right_side (conclusion step))) in
  match proc_step ~early:true ss tm with
  | Some step -> Changed (finish tm step)
  | None ->
  match cong_step ss tm with
  | Some th -> Changed th
  | None -> (
      match erasing_step ~last:false ss tm with
      | Some step -> Changed (finish tm step)
      | None ->
      match tm with
      | Application (f, x, _) ->
          let prefix = normalise ss f in
          let f' = outcome_result f prefix in
          (* The normalized prefix may expose a zero multiplier. Apply a
             rule that discards this whole argument before descending into
             it; expanding a large numeral it throws away proves nothing.
             An unchanged prefix exposes nothing: a rule erasing the last
             argument erases an argument, so it has just been tried on this
             very term. *)
          (* The operand stands where the term's head places it; the prefix
             stands as the term does, so that the head places its other
             operands too ({!operand}). *)
          let last () = last_operand ss tm (fun () -> normalise ss x) in
          if term_equal f' f then application_outcome f x prefix (last ())
          else
            let current = make_application (f', x) in
            (match erasing_step ~last:true ss current with
             | Some step -> Changed (transitivity (application_congruence (outcome_theorem f prefix) (reflexive x)) (finish current step))
             | None -> application_outcome f x prefix (last ()))
      | Abstraction _ -> abs_step ss tm
      | Variable _ | Constant _ -> Unchanged)

(** Simplify under a binder, renaming it away from the variables the
    simpset's local assumptions use. *)
and abs_step ss tm =
  let v, b = destruct_abstraction tm in
  if List.exists (alpha_equal v) ss.ss_avoid then
    let tm' = let v' = variant (ss.ss_avoid @ free_variables b) v in make_abstraction (v', substitute [ (v', to_variable v) ] b) in
    Changed (theorem_then (alpha tm tm') (abs_step ss tm'))
  else abstraction_outcome v (normalise ss b)

(** Rewrite at the top with the first rule or procedure that applies. *)
and rewrite_step ss tm =
  let key = head_name tm in
  (* The rules filed under the term's head that might match it, then those
     under none, whose left side is headed by a variable. *)
  let rec try_rules rules later =
    match rules with
    | rule :: rest -> ( match try_rule ss rule tm with Some th -> Some th | None -> try_rules rest later)
    | [] -> (
        match later with
        | Some later -> try_rules (later ()) None
        | None -> (
            match proc_step ss tm with
            | Some th -> Some th
            | None -> ( match reflexive_step ss tm with Some th -> Some th | None -> logical_step ss tm)))
  in
  if String.equal key "" then try_rules (candidates ss "" tm) None
  else try_rules (candidates ss key tm) (Some (fun () -> candidates ss "" tm))

(** These are ordinary checked rewrites, with the same conditions, grade
    and ordering checks. Only rules discarding a whole independent
    variable argument can bypass its normalization; an explicit congruence
    still governs the traversal first. *)
and erasing_step ~last ss tm =
  let key = head_name tm in
  (* Selecting an erasing rule must not move it ahead of a contextual
     rule. For example, an assumption can prove [x < x] under a known
     premise, whereas the later irreflexivity rule erases the dictionary
     and rewrites it to false. Check skipped rules only after a candidate
     succeeds: ordinary terms incur no speculative top-down rewrites.
     Discarding only a class dictionary is not a reason to skip value
     normalization: it would let a general identity erase a local equation
     before its arguments expose the useful contextual instance. *)
  let rec first earlier = function
    | [] -> None
    | rule :: rest ->
        (* Conditional rules keep the ordinary bottom-up traversal: trying
           their premises here can repeatedly normalize unfinished operands
           before the enclosing call has memoized their normal forms. *)
        let value argument = match type_of argument with
          | Type_application (name, [_], _) -> not (List.exists (symbol_equal name) ss.ss_dictionary_types)
          | Type_application _ | Type_variable _ -> true in
        let eligible = if last then Option.fold ~none:false ~some:value rule.erases_last
          else List.exists value rule.erasing in
        if List.is_empty rule.rule_conds && eligible then
          match try_rule ss rule tm with
          | Some step ->
              (match List.find_map (fun prior -> try_rule ss prior tm) (List.rev earlier) with
               | Some _ as found -> found
               | None -> Some step)
          | None -> first earlier rest
        else first (rule :: earlier) rest in
  let rules = candidates ss key tm @ (if String.equal key "" then [] else candidates ss "" tm) in
  first [] rules

(** An equation between alpha-equivalent sides is ⊤. This is part of
    rewriting itself rather than a rule of some simpset, so that a simpset
    restricted to the facts it was given, as by [simp only], still closes the
    goal those facts reduce to an instance of reflexivity. *)
and reflexive_step ss tm =
  match as_equation tm with
  | Some (l, r) when eta_equal l r ->
      (* Up to eta: matching solves [f] in [λj. f j] as [g h] for the
         target [λj. g h j], and the two sides may name one function so. *)
      if tracing ss then report ss "reflexivity: %s ~> ⊤" (show tm);
      if Proof_trace.on () then Proof_trace.rewritten (attempt_named "reflexivity" tm) ~show tm truth_term;
      Some (to_equals_truth (eta_bridge tm (reflexive l)))
  | Some (l, r) when differ_in_dictionaries ss.ss_dictionaries l r -> (
      (* The sides differ only where a dictionary stands in each: a law
         stated at a class rewrote one of them, and reaches an instance's
         operations through the class hierarchy where the other names them
         directly. Reduced to the instances' own operations they are one
         term. *)
      let nl = normalise_dictionaries_conversion ss.ss_dictionaries l
      and nr = normalise_dictionaries_conversion ss.ss_dictionaries r in
      if alpha_equal (right_side (conclusion nl)) (right_side (conclusion nr)) then (
        if tracing ss then report ss "reflexivity up to dictionaries: %s ~> ⊤" (show tm);
        if Proof_trace.on () then Proof_trace.rewritten (attempt_named "reflexivity" tm) ~show tm truth_term;
        Some (to_equals_truth (transitivity nl (sym nr))))
      else None)
  | Some _ -> None
  | None -> None

and logical_step ss tm =
  List.find_map (fun rule -> try_rule ss rule tm) (bucket (head_name tm) logical_rules)

and proc_step ?(early = false) ss tm =
  let key = head_name tm in
  let applicable p = p.proc_early || not early in
  let rec go = function
    | [] -> None
    | p :: rest -> (
        if not (applicable p) then go rest
        else
          let stat = attempt_named p.proc_name tm in
          match (try Some (p.proc_conv ss tm) with Not_applicable -> None) with
          | Some th when is_equation (conclusion th) && alpha_equal (left_side (conclusion th)) tm && not (alpha_equal (left_side (conclusion th)) (right_side (conclusion th)))
                         && not (within ss (Tactics.support th)) ->
              skipped_for_grade ss (fun () -> p.proc_name ^ " on " ^ show tm) (Tactics.support th);
              go rest
          | Some th when is_equation (conclusion th) && alpha_equal (left_side (conclusion th)) tm && not (alpha_equal (left_side (conclusion th)) (right_side (conclusion th)))
            ->
              if tracing ss then report ss "%s: %s ~> %s" p.proc_name (show tm) (show (right_side (conclusion th)));
              if Proof_trace.on () then Proof_trace.rewritten stat ~show tm (right_side (conclusion th));
              Some th
          | Some th when is_equation (conclusion th) && alpha_equal (left_side (conclusion th)) tm
                         && alpha_equal (right_side (conclusion th)) tm -> go rest
          | Some _ -> invalid_arg ("simp procedure " ^ p.proc_name ^ ": invalid conversion result")
          | None -> go rest)
  in
  let index = ss.ss_proc_index in
  (* The procedures of the type of the head's first argument, read off the
     head's own type, come first. *)
  let typed = match Buckets.find_opt key index.by_operand with
    | None -> []
    | Some by_type -> match[@warning "-4"] fst (strip_applications tm) with
      | Constant (_, ty) ->
          (match as_function_type ty with
           | Some (domain, _) when not (is_type_variable domain) -> bucket (type_key domain) by_type
           | Some _ | None -> [])
      | _ -> [] in
  match go typed with
  | Some _ as found -> found
  | None ->
      go (match Buckets.find_opt key index.by_head with
          | Some procedures -> procedures
          | None -> index.headless)

(** Match a rule against a term, discharge its conditions, and check that
    a permutative rule makes the term smaller. *)
and try_rule ss rule tm =
  if List.memq rule.rule_thm ss.ss_preparing
     || (not (List.is_empty ss.ss_preparing) && (not (List.is_empty rule.rule_conds) || not (List.is_empty (hypotheses rule.rule_thm))))
  then None else
  try_rule_pattern ss rule tm

and try_rule_pattern ?(prepare = true) ss rule tm =
  let match_ = if rule.higher then higher_match_opt else term_match_opt in
  let matching () = match_ ~fixed:rule.fixed_types ~dictionaries:ss.ss_dictionaries rule.protected rule.rule_lhs tm in
  if not (within ss rule.rule_grade) then (
    (* Only a rule that would have fired is worth reporting. *)
    if Option.is_some (matching ()) then
      skipped_for_grade ss (fun () -> show (conclusion rule.rule_thm)) rule.rule_grade;
    None)
  else
  let stat = attempt_rule rule tm in
  match matching () with
  | None when not (prepare && rule.closed_numerals) -> None
  | None ->
      let head, arguments = strip_applications rule.rule_lhs and target, operands = strip_applications tm in
      (* Heads of any other pair of shapes are different. *)
      let same_head = match[@warning "-4"] head, target with
        | Constant (a, ty), Constant (b, target_ty) ->
            symbol_equal a b && List.length arguments = List.length operands
            && (try ignore (type_match ty target_ty []); true with Refusal.Refused _ -> false)
        | Variable _, _ when term_member head rule.protected -> alpha_equal head target && List.length arguments = List.length operands
        | Variable _, _ -> true
        | _ -> false in
      let same_type = try ignore (type_match (type_of rule.rule_lhs) (type_of tm) []); true with Refusal.Refused _ -> false in
      (* Preparing cannot repair a symbolic mismatch: the changed parts must
         be closed on both sides. In particular a rule at a fixed control
         never needs preparing against an arbitrary control variable. *)
      (* A procedure without a key may rewrite a term of any head, as the
         folding of closed arithmetic writes [Suc (Suc Zero)] as [2]: a rule
         stated in successors then meets a goal whose numeral stays whole. *)
      let reducible pattern =
        List.exists (fun candidate -> List.is_empty candidate.rule_conds && List.is_empty (hypotheses candidate.rule_thm)
            && not (List.memq candidate.rule_thm (rule.rule_thm :: ss.ss_preparing)))
          (rules_under (head_name pattern) ss.ss_rules)
        || List.exists (fun proc -> not proc.proc_offered && match proc.proc_key with
            | Some key -> String.equal key (head_name pattern)
            | None -> proc.proc_rule) ss.ss_procs in
      (* Each compatible pair gives the rule's parts to prepare and the
         target with the parts the dictionaries equate to the rule's
         written as the rule writes them: an instance's operation is its
         defining value there, as [0] at ℕ is [Zero], whether or not the
         simpset holds the equation that says so. *)
      let closed_natural tm = type_equal (type_of tm) nat_type && List.is_empty (free_variables tm) in
      (* A numeral at a carrier is closed when it holds no variable the rule
         matches: its dictionaries are the rule's own, as when the rule was
         a fact of the goal, and not a class instance the target supplies. *)
      let fixed_numeral tm = is_carrier_numeral tm && List.for_all (fun v -> term_member v rule.protected) (free_variables tm) in
      (* Whether a closed pattern holds a part to prepare. *)
      let rec preparable tm =
        ((closed_natural tm || fixed_numeral tm) && reducible tm)
        || match tm with
           | Application (f, x, _) -> preparable f || preparable x
           | Abstraction (_, body, _) -> preparable body
           | Variable _ | Constant _ -> false in
      (* Below the outermost closed pair, [inside] is set. That pair is
         compatible when the dictionaries equate it whole, and otherwise only
         through a part of the pattern to prepare: parts the dictionaries
         equate leave a target that must meet the term the dictionaries
         equate with it whole (the [bridge] of the rewritten target below),
         which for this pair they have just failed to do. Asking
         {!dictionaries_equal} of each pair of parts instead normalises each
         part again, so that a numeral written in successors met a rule's
         closed argument at the cost of the square of its size, for each
         rule tried. *)
      let rec compatible ~inside pattern target =
        if alpha_equal pattern target then Some ([], target)
        else if is_variable pattern then if term_member pattern rule.protected then None else Some ([], target)
        else if not (try ignore (type_match (type_of pattern) (type_of target) []); true with Refusal.Refused _ -> false)
        then None
        else
          let closed = (closed_natural pattern && List.is_empty (free_variables target)) || fixed_numeral pattern in
          if closed && reducible pattern then Some ([ pattern ], target)
          else if closed && Option.is_some (dictionaries_equal_remembered ss pattern target) then Some ([], pattern)
          else if closed && not inside && not (preparable pattern) then None
          else
            let inside = inside || closed in
            (* Terms of any other pair of shapes are not compatible. *)
            match[@warning "-4"] pattern, target with
            | Application (f, x, _), Application (g, y, _) -> (
                match compatible ~inside f g with
                | None -> None
                | Some (before, g') ->
                    match compatible ~inside x y with
                    | None -> None
                    | Some (after, y') ->
                        Some (before @ after, if g' == g && y' == y then target else make_application (g', y')))
            (* The target under a binder is kept as it is. *)
            | Abstraction (_, a, _), Abstraction (_, b, _) -> (
                match compatible ~inside a b with
                | Some (parts, b') when b' == b -> Some (parts, target)
                | _ -> None)
            | Constant (a, _), Constant (b, _) when symbol_equal a b -> Some ([], target)
            | _ -> None in
      let found = if not (same_head && same_type) || List.length arguments <> List.length operands then None
        else List.fold_left2 (fun found pattern target ->
            match found, compatible ~inside:false pattern target with
            | Some (parts, written), Some (more, target') -> Some (parts @ more, target' :: written)
            | _ -> None)
            (Some ([], [])) arguments operands in
      (match found with
       | None -> None
       | Some (parts, written) ->
           let written = List.rev written in
           if not (List.for_all2 ( == ) written operands) then
             (* The rule meets the target as the rule writes it, and the
                dictionaries bridge the two. *)
             let tm' = make_applications (target, written) in
             match dictionaries_equal ss.ss_dictionaries tm tm' with
             | None -> None
             | Some bridge -> (
                 (* The bridge is weighed as the instance is, once the rule
                    is known to fire through it. *)
                 match try_rule_pattern ~prepare ss rule tm' with
                 | Some th when instance_within ss (fun () -> show (conclusion th) ^ " through " ^ show (conclusion bridge)) [ bridge ] ->
                     Some (transitivity bridge th)
                 | Some _ | None -> None)
           else
             match match parts with _ :: _ -> prepare_rule ss rule parts | [] -> None with
             | None -> None
             | Some prepared -> try_rule_pattern ~prepare:false ss prepared tm)
  | Some subst -> (
      match settle ss rule subst with
      | None -> None
      | Some subst ->
      Proof_trace.matched stat;
      let instantiate subst = let th = instantiate_substitution subst rule.rule_thm in if rule.higher then beta_rule th else th in
      let names_term th = let _, eq = strip_n_implications (List.length rule.rule_conds) (conclusion th) in eta_equal (left_side eq) tm in
      let th = instantiate subst in
      (* A match through a dictionary equation leaves the instance's
         dictionaries to be reduced before it says what the term says, and
         a dictionary variable instantiated at the target's own dictionary
         may reach an ancestor along another route than the elaborator's. *)
      let th = match canonical_dictionaries ~settled:(List.map fst (fst subst)) ss.ss_dictionaries (conclusion th) with
        | Some canonical -> equality_modus_ponens canonical th
        | None -> th in
      (* Only the instance's coercions are reduced in the rule: an
         operation's own equation, such as [1 = Suc 0] at ℕ, would rewrite
         the terms matching took from the target too, which a higher-order
         match puts anywhere in the instance. A match that used such an
         equation meets the target once both sides are normalised, and the
         two normal forms bridge the target to the instance. *)
      let th =
        if names_term th then th
        else
          (* The rule's own dictionaries are reduced before the target's
             subterms are put in: reducing the whole instance would rewrite
             those subterms too (a natural 1 to Suc Zero), and the instance
             would no longer name the term. *)
          let tmi, tyi = subst in
          let dictionaries, terms = List.partition (fun (_, v) -> is_dictionary ss.ss_dictionaries (var_term v)) tmi in
          let own =
            try
              let th = instantiate_substitution (dictionaries, tyi) rule.rule_thm in
              let th = conversion_rule (normalise_dictionaries_conversion ss.ss_dictionaries) th in
              let th = instantiate_theorem terms th in
              let th = if rule.higher then beta_rule th else th in
              if names_term th then Some th else None
            with Refusal.Refused _ -> None in
          match own with
          | Some th -> th
          | None -> conversion_rule (ground_dictionaries_conversion ss.ss_dictionaries) th in
      let conds, eq = strip_n_implications (List.length rule.rule_conds) (conclusion th) in
      let l, r = destruct_equation eq in
      let bridge =
        (* Matching is up to eta, so the instance may name the term
           otherwise than it is written. *)
        if alpha_equal l tm then Some None
        else Option.map Option.some (dictionaries_equal ss.ss_dictionaries tm l) in
      match bridge with
      | None -> None
      | Some bridge ->
      if eta_equal l r then None
      else if rule.permutative && term_ord r l >= 0 then None
      (* The rule was weighed before matching; its instance, with the
         dictionaries the match chose and the equations that normalised
         them, may be beyond the bound, and is then passed over for the
         rules after it. *)
      else if not (instance_within ss (fun () -> show (conclusion th) ^ ", an instance of " ^ show (conclusion rule.rule_thm))
                     (th :: Option.to_list bridge)) then None
      else
        let rec discharge th = function
          | [] -> Some th
          | c :: rest -> ( match solve ss c with None -> None | Some cth -> discharge (modus_ponens th cth) rest)
        in
        let before = if Option.is_some stat && not (List.is_empty conds) then Proof_trace.steps_now () else 0 in
        match discharge th conds with
        | None ->
            Proof_trace.conditions_failed stat ~steps:(Proof_trace.steps_now () - before);
            None
        | Some th ->
            if tracing ss then report ss "%s ~> %s" (show l) (show r);
            if Option.is_some stat then (
              if not (List.is_empty conds) then Proof_trace.conditions_steps stat ~steps:(Proof_trace.steps_now () - before);
              Proof_trace.rewritten stat ~show l r);
            Some (match bridge with None -> th | Some bridge -> transitivity bridge th))

(** Goals simplify their arguments before matching at the head. A fixed
    argument of a rule must have the same normal form: a rule at numeral
    [27] otherwise cannot meet a goal whose numeral has become successors,
    nor a rule in successors, as [(n + n) mod Suc (Suc Zero) = Zero], a
    goal whose numeral the procedures keep whole.
    Normalize only closed natural-number parts of proper arguments, leaving the head,
    pattern variables, conditions and right side unchanged. Preparation uses
    only unconditional rules without hypotheses, not the goal's local facts.
    Every change is
    certified, uses no new hypotheses or parameters, and is rechecked for
    admissibility and grade before the rule can fire. *)
and prepare_rule ss rule parts =
  if List.memq rule.rule_thm ss.ss_preparing then None else
  let entries = match ss.ss_prepared with Some memo -> !memo | None -> [] in
  match List.find_opt (fun (scope, theorem, selected, _) -> scope == ss && theorem == rule.rule_thm
      && List.equal ( == ) selected parts) entries with
  | Some (_, _, _, prepared) -> prepared
  | None ->
      let guarded = {ss with ss_preparing = rule.rule_thm :: ss.ss_preparing} in
      let rec closed tm =
        if List.memq tm parts then outcome_theorem tm (normalise guarded tm)
        else match tm with
          | Application (f, x, _) -> application_congruence (closed f) (closed x)
          | Abstraction (v, body, _) -> abstraction_congruence (var_term v) (closed body)
          | Variable _ | Constant _ -> reflexive tm in
      let head, arguments = strip_applications rule.rule_lhs in
      let bridge = List.fold_left (fun th argument -> application_congruence th (closed argument))
          (reflexive head) arguments in
      let prepared =
        if alpha_equal (left_side (conclusion bridge)) (right_side (conclusion bridge)) || not (List.is_empty (hypotheses bridge))
           || not (List.for_all (fun v -> term_member v (context rule.rule_thm)) (context bridge))
        then None
        else
          let rec under count conv = if count = 0 then left_operand_conversion conv else operand_conversion (under (count - 1) conv) in
          let theorem = conversion_rule (under (List.length rule.rule_conds) (fun _ -> bridge)) rule.rule_thm in
          match admissible ss (rule.protected, rule.rule_conds, theorem) with
          | Ok prepared -> Some prepared | Error _ -> None in
      Option.iter (fun memo -> memo := (ss, rule.rule_thm, parts, prepared) :: !memo) ss.ss_prepared;
      prepared

(** Prove a side-condition: with the simpset's solver, or by simplifying
    it to [⊤], one level deeper. *)
and solve ss c =
  looked_for ss c;
  if List.exists (alpha_equal c) ss.ss_conditions then (
    stack_bound ss;
    Proof_trace.condition_failure "already being discharged";
    None)
  else if ss.ss_depth >= ss.ss_limit then (
    stack_bound ss;
    if tracing ss then report ss "depth limit reached on %s" (show c);
    Proof_trace.condition_failure "conditional rewriting depth limit";
    None)
  else if Proof_trace.events () then
    Proof_trace.span Proof_trace.Condition "" ~detail:(fun () -> show c) (fun () -> discharge_condition ss c)
  else discharge_condition ss c

and discharge_condition ss c =
    let ss = { ss with ss_depth = ss.ss_depth + 1; ss_conditions = c :: ss.ss_conditions } in
    if tracing ss then report ss "condition %s" (show c);
    let solver = match ss.ss_solver ss c with
      | Some th when alpha_equal (conclusion th) c && not (within ss (Tactics.support th)) ->
          skipped_for_grade ss (fun () -> "the solver's proof of " ^ show c) (Tactics.support th);
          None
      | found -> found in
    let solved =
      match solver with
      | Some th when alpha_equal (conclusion th) c -> Some th
      | Some _ -> invalid_arg "simp solver: wrong conclusion"
      | None ->
          (* A side-condition is to be proved. *)
          let outcome = standing ss Positive (fun () -> normalise ss c) in
          let result = outcome_result c outcome in
          if alpha_equal result truth_term then Some (from_equals_truth (outcome_theorem c outcome))
          else (
            if Proof_trace.on () then
              Proof_trace.condition_failure
                (if alpha_equal result falsity_term then "simplified to ⊥"
                 else if alpha_equal result c then "left unchanged" else "simplified, not to ⊤");
            None)
    in
    if tracing ss then report ss "condition %s" (match solved with None -> "failed" | Some _ -> "proved");
    solved

(** Simplify the subterms a congruence rule selects, each with whatever
    local assumption the rule grants it. *)
and cong_step ss tm =
  match Buckets.find_opt (head_name tm) ss.ss_congs with
  | None -> None
  | Some cong when not (within ss (Tactics.support cong)) ->
      (* The subterms are then simplified structurally, without the
         assumptions the rule would have granted. *)
      skipped_for_grade ss (fun () -> "congruence " ^ show (conclusion cong) ^ " under " ^ show tm) (Tactics.support cong);
      None
  | Some cong ->
      let _, sth = specialise_all_variables (free_variables tm @ ss.ss_avoid) cong in
      let prems, conc = strip_implications (conclusion sth) in
      match term_match_opt ~fixed:(hypothesis_types cong) (free_variables_of_list (hypotheses cong)) (left_side conc) tm with
      | None -> None
      | Some subst ->
          let descend () =
            let th = cong_prems ss (head_name tm) (instantiate_substitution subst sth) 1 (List.length prems) in
            let l = left_side (conclusion th) in
            if alpha_equal l tm then th else transitivity (transitivity (eta_conversion tm) (sym (eta_conversion l))) th in
          if Proof_trace.events () then
            Some (Proof_trace.span Proof_trace.Congruence ("under " ^ head_name tm) ~detail:(fun () -> show tm) descend)
          else Some (descend ())

(** Discharge the first [n] premises of an instance of a congruence rule
    for a term headed by [head], the first of them its [index]th.
    A premise [∀xs. a1 ⇒ ... ⇒ ak ⇒ l = r xs] is proved by simplifying [l],
    at fresh variables for [xs], under the guards [ai] as local assumptions,
    to [l'], and then taking [r] to be [λxs. l'], or the function [l'] applies
    to [xs] when it is one.  The [i]th premise simplifies the term's [i]th
    operand, as the logical congruences' premises do, and stands where that
    operand does ({!operand}); a guard is assumed. *)
and cong_prems ss head th index n =
  if n = 0 then th
  else
    let prem, _ = destruct_implication (conclusion th) in
    let { bound; guards; subterm; result; parameters } = congruence_premise prem in
    let avoid = ss.ss_avoid @ ss.ss_scope @ free_variables (conclusion th) @ free_variables_of_list (hypotheses th) in
    let fresh = List.rev (List.fold_left (fun fresh v -> variant (fresh @ avoid) v :: fresh) [] bound) in
    let renamed = substitute (List.map2 (fun v' v -> (v', to_variable v)) fresh bound) in
    let guards = List.map renamed guards and parameters = List.map renamed parameters in
    (* Each guard is simplified, under those before it, and assumed in the
       form its normal form has, which is the form a side-condition about
       it is simplified to. *)
    let inner, simplified_guards = List.fold_left (fun (inner, simplified) guard ->
        let th = outcome_theorem guard (standing inner Negative (fun () -> normalise inner guard)) in
        add_thm inner (assumption (right_side (conclusion th))), th :: simplified) (ss, []) guards in
    let subterm = renamed subterm in
    let sub = outcome_theorem subterm (operand inner head index (fun () -> normalise inner subterm)) in
    (* The equation under the guards as they are written. *)
    let sub = List.fold_left (fun sub guard ->
        let assumed = right_side (conclusion guard) in
        if alpha_equal assumed (left_side (conclusion guard)) then sub
        else modus_ponens (discharge assumed sub) (equality_modus_ponens guard (assumption (left_side (conclusion guard)))))
        sub simplified_guards in
    let simplified = right_side (conclusion sub) in
    (* The function the result stands for, eta-contracted when the
       simplified subterm applies one to the parameters, so that a
       premise left unchanged gives the rule's own function back. *)
    let rec contract reversed body =
      (* Any other body cannot lose the bound variable. *)
      match[@warning "-4"] reversed, body with
      | [], _ -> Some body
      | last :: earlier, Application (h, a, _) when term_equal a last && not (is_free_in last h) -> contract earlier h
      | _ -> None in
    let value = match contract (List.rev parameters) simplified with
      | Some h -> h
      | None -> make_abstractions (parameters, simplified) in
    let applied = make_applications (value, parameters) in
    let sub = if term_equal applied simplified then sub else transitivity sub (sym (list_beta_conversion applied)) in
    let th = instantiate_theorem [ (value, to_variable result) ] th in
    cong_prems ss head (modus_ponens th (generalise_list fresh (List.fold_right discharge guards sub))) (index + 1) (n - 1)

(** {2 Congruence rules}

    A congruence rule [⊢ ∀vs. (a1 ⇒ l1 = r1) ⇒ ... ⇒ (an ⇒ ln = rn) ⇒
    (l = r)] says how to simplify the subterms [li] of a term matching [l]:
    each in turn, under its guard [ai], which may mention the results
    [rj] of the earlier premises.  A premise may also be a bare equation,
    or have several guards, and it may bind variables, as
    [∀x. x ∈ ys ⇒ f x = g x] does: its subterm is then simplified at a
    fresh variable, under the guards, and its result is a function of the
    bound variables. *)

let pvar = make_variable ("p", prop_type)

let pvar' = make_variable ("p'", prop_type)

let qvar = make_variable ("q", prop_type)

let qvar' = make_variable ("q'", prop_type)

(** [⊢ ∀p p' q q'. (p = p') ⇒ (p' ⇒ (q = q')) ⇒ ((p ∧ q) = (p' ∧ q'))]. *)
let conj_cong =
  let same = assumption (make_equation (pvar, pvar')) in
  let under = assumption (make_implication (pvar', make_equation (qvar, qvar'))) in
  let forward th =
    let p, q = conjunct_pair th in
    let p' = equality_modus_ponens same p in
    conj p' (equality_modus_ponens (modus_ponens under p') q)
  in
  let backward th =
    let p', q' = conjunct_pair th in
    conj (equality_modus_ponens (sym same) p') (equality_modus_ponens (sym (modus_ponens under p')) q')
  in
  generalise_list [ pvar; pvar'; qvar; qvar' ]
    (discharge (conclusion same)
       (discharge (conclusion under) (prove_iff (make_conjunction (pvar, qvar)) (make_conjunction (pvar', qvar')) forward backward)))

(** [⊢ ∀p p' q q'. (p = p') ⇒ (p' ⇒ (q = q')) ⇒ ((p ⇒ q) = (p' ⇒ q'))]. *)
let imp_cong =
  let same = assumption (make_equation (pvar, pvar')) in
  let under = assumption (make_implication (pvar', make_equation (qvar, qvar'))) in
  let forward th =
    discharge pvar'
      (let p' = assumption pvar' in
       equality_modus_ponens (modus_ponens under p') (modus_ponens th (equality_modus_ponens (sym same) p')))
  in
  let backward th =
    discharge pvar
      (let p' = equality_modus_ponens same (assumption pvar) in
       equality_modus_ponens (sym (modus_ponens under p')) (modus_ponens th p'))
  in
  generalise_list [ pvar; pvar'; qvar; qvar' ]
    (discharge (conclusion same)
       (discharge (conclusion under) (prove_iff (make_implication (pvar, qvar)) (make_implication (pvar', qvar')) forward backward)))

(** [⊢ ∀p p' q q'. (p = p') ⇒ (¬p' ⇒ (q = q')) ⇒ ((p ∨ q) = (p' ∨ q'))],
    which is classical: the right disjunct is simplified under the
    negation of the left, and a proof needs to know that the left holds or
    does not.  A simpset with this rule simplifies more, at [C]. *)
let classical_disj_cong =
  let same = assumption (make_equation (pvar, pvar')) in
  let under = assumption (make_implication (make_negation pvar', make_equation (qvar, qvar'))) in
  let p = assumption pvar and p' = assumption pvar' and np' = assumption (make_negation pvar') in
  let q = assumption qvar and q' = assumption qvar' in
  let forward th =
    disj_cases th
      (left_disjunction (equality_modus_ponens same p) qvar')
      (disj_cases (Schemas.lem pvar') (left_disjunction p' qvar') (right_disjunction pvar' (equality_modus_ponens (modus_ponens under np') q)))
  in
  let backward th =
    disj_cases th
      (left_disjunction (equality_modus_ponens (sym same) p') qvar)
      (disj_cases (Schemas.lem pvar')
         (left_disjunction (equality_modus_ponens (sym same) p') qvar)
         (right_disjunction pvar (equality_modus_ponens (sym (modus_ponens under np')) q')))
  in
  generalise_list [ pvar; pvar'; qvar; qvar' ]
    (discharge (conclusion same)
       (discharge (conclusion under) (prove_iff (make_disjunction (pvar, qvar)) (make_disjunction (pvar', qvar')) forward backward)))

(** [⊢ ∀p. (¬¬p) = p], by the excluded middle, at [C]. *)
let not_not =
  let negated = make_negation pvar in
  let twice = make_negation negated in
  let forward th =
    disj_cases (Schemas.lem pvar) (assumption pvar)
      (contradiction pvar (modus_ponens (not_elim th) (assumption negated))) in
  let backward th = not_intro (discharge negated (modus_ponens (not_elim (assumption negated)) th)) in
  generalise pvar (prove_iff twice pvar forward backward)

(** {2 The standard simpsets} *)

(** The propositional simplifications, beta-reduction, the one-point rules
    for existentials and universals, and the congruences for conjunction and implication, all at [I]. *)
let basic_ss =
  let ss = addsimps empty_ss basic_rewrites in
  let ss = add_proc ss "beta" None (fun _ tm ->
      match tm with Application (Abstraction _, _, _) -> beta_conversion tm | Application _ | Variable _ | Constant _ | Abstraction _ -> raise Not_applicable) in
  (* The procedures below are tried after the one-point rules above, and
     each fails, as Not_applicable, on a term it does not fit.  They stand
     for rewrite rules of Isabelle's default simpset, the vacuous cases of
     its [ex_simps] and [all_simps] and its one-point simprocs, so that
     [simp only:] leaves them out as it leaves out those rules. *)
  let fitting conv tm =
    try conv tm with Refusal.Refused {origin = Not_applicable; _} -> raise Not_applicable in
  (* A vacuous quantifier goes where its type has an element over the goal's
     variables: types may be empty, so [∃x. ⊤] says that one exists. *)
  let vacuous conv ss tm =
    (* Only a quantifier binds a variable here. *)
    let x, body = match[@warning "-4"] connective tm with
      | Exists (x, body) | Forall (x, body) -> (x, body)
      | _ -> raise Not_applicable in
    if is_free_in x body then raise Not_applicable
    else match element ss (type_of x) with
      | Some w -> fitting (conv w) tm
      | None -> raise Not_applicable in
  let ss = add_proc ~rule:true ss "forall_vacuous" (Some "!") (vacuous forall_vacuous_conversion) in
  let ss = add_proc ~rule:true ss "exists_vacuous" (Some "?") (vacuous exists_vacuous_conversion) in
  (* An independent conjunct comes out of a universal only when its type
     has an element. Otherwise the universal could be vacuously true while
     that conjunct is false. Exposing it also retains the usable content of
     a particular equation simplified away by this general assumption. *)
  let ss = add_proc ~rule:true ss "forall_independent_conjunct" (Some "!") (fun ss tm ->
      (* Only a universal over a conjunction applies. *)
      match[@warning "-4"] connective tm with
      | Forall (x, body) when is_conjunction body ->
          let a, b = destruct_conjunction body in
          let left = not (is_free_in x a) in
          if not left && is_free_in x b then raise Not_applicable;
          (match element ss (type_of x) with
           | None -> raise Not_applicable
           | Some w ->
               if left then
                 prove_iff tm (make_conjunction (a, make_forall (x, b)))
                   (fun th -> conj (left_conjunct (specialise w th)) (generalise x (right_conjunct (specialise x th))))
                   (fun th -> generalise x (conj (left_conjunct th) (specialise x (right_conjunct th))))
               else
                 prove_iff tm (make_conjunction (make_forall (x, a), b))
                   (fun th -> conj (generalise x (left_conjunct (specialise x th))) (right_conjunct (specialise w th)))
                   (fun th -> generalise x (conj (specialise x (left_conjunct th)) (right_conjunct th))))
      | _ -> raise Not_applicable) in
  (* The one-point rule where the equation lies under an inner existential,
     as Isabelle's reaches through nested ones: the rule above takes the
     equations among the body's own conjuncts. *)
  let ss = add_proc ~rule:true ss "exists_nested_one_point" (Some "?") (fun _ tm ->
      (* Only an existential applies. *)
      let applicable = match[@warning "-4"] connective tm with
        | Exists (x, body) ->
            (* Only a conjunction or an existential has parts to look inside. *)
            let rec inside under p = match[@warning "-4"] connective p with
              | Conj (a, b) -> inside under a || inside under b
              | Exists (y, q) -> (not (term_equal y x)) && inside true q
              | _ -> under && is_equation p && (let l, r = destruct_equation p in
                  (term_equal l x && not (is_free_in x r)) || (term_equal r x && not (is_free_in x l))) in
            inside false body
        | _ -> false in
      if applicable then fitting exists_leaf_conversion tm else raise Not_applicable) in
  let ss = add_proc ss "one_point" (Some "?") (fun _ tm ->
      (* Only an existential applies. *)
      let applicable = match[@warning "-4"] connective tm with
        | Exists (x, body) ->
            let rec contains = function
              | [] -> false
              | p :: rest when is_conjunction p ->
                  let l, r = destruct_conjunction p in contains (l :: r :: rest)
              | p :: rest ->
                  (is_equation p && (let l, r = destruct_equation p in
                    (term_equal l x && not (is_free_in x r)) || (term_equal r x && not (is_free_in x l))))
                  || contains rest
            in contains [body]
        | _ -> false in
      if applicable then exists_equation_conversion tm else raise Not_applicable) in
  let ss = add_proc ss "exists_disjunct_one_point" (Some "?") (fun _ tm ->
      fitting exists_disjunction_conversion tm) in
  let ss = add_proc ss "forall_one_point" (Some "!") (fun _ tm ->
      fitting forall_equation_conversion tm) in
  (* A double negation goes where it is assumed and the goal's bound
     admits the excluded middle.  Where it is to be proved, or read both
     ways, it stays: [¬¬p] is proved by refuting [¬p], which the
     intuitionistic search does, where [p] would need the excluded middle
     ({!polarity}).  Under a constructive bound, or none, the procedure
     does not apply at all, so nothing is passed over and nothing said
     about it. *)
  let ss = add_proc ~rule:true ss "not_not" (Some "~") (fun ss tm ->
      (* Where the term stands is read only of a double negation. *)
      match Option.bind (as_negation tm) as_negation with
      | Some p when admits ss World.classical && polarity ss = Negative -> specialise p not_not
      | Some _ | None -> raise Not_applicable) in
  addcongs ss [ conj_cong; imp_cong ]

(** {2 Simplifying terms and theorems} *)

let simp_conversion ss tm =
  Mechanism_usage.(note_engine Simplifier);
  (* Rewriting an associative expression repeatedly revisits unchanged
     subterms. Share their certified results within this conversion only.
     Physical simpset identity separates conditional assumptions, solvers
     and rule sets, and what a result read of the side-conditions under
     discharge decides which stacks share it; unfinished conversions are
     never cached. *)
  let ss = match ss.ss_memo with
    | Some _ -> ss
    | None -> {ss with ss_memo = Some (Term_table.create 128); ss_watch = Some {conditions = Term_set.empty; pinned = false; deepest = -1}} in
  let ss = match ss.ss_prepared with
    | Some _ -> ss
    | None -> {ss with ss_prepared = Some (ref [])} in
  let ss = match ss.ss_dictionary_forms with
    | Some _ -> ss
    | None -> {ss with ss_dictionary_forms = Some (Term_table.create 16)} in
  let ss = match ss.ss_work with
    | Some _ -> ss
    | None -> { ss with ss_work = Some (Search_control.start ss.ss_control) } in
  let control = match ss.ss_work with
    | Some control -> control
    | None -> Internal_error.violated "simplifier conversion has no control" in
  Search_control.observe control @@ fun () ->
  let ss = match ss.ss_remaining with
    | Some _ -> ss
    | None -> {ss with ss_remaining = Some (ref ss.ss_control.max_steps)} in
  let ss = match ss.ss_split_done with
    | Some _ -> ss
    | None -> { ss with ss_split_done = Some (ref []) } in
  (* Splitting is a step on the whole proposition, not one taken during the
     descent: a scrutinee is only worth a case analysis where the variables
     it is made of are in scope, and inside the descent a binder's body is
     simplified on its own, with its binders no longer visible. *)
  let rec go th n =
    if n >= ss.ss_split_limit then th
    else
      match split_step ss (right_side (conclusion th)) with
      | None -> th
      | Some step -> go (theorem_then (transitivity th step) (normalise ss (right_side (conclusion step)))) (n + 1)
  in
  if Proof_trace.on () then
    Proof_trace.span Proof_trace.Conversion "simp" ~detail:(fun () -> show tm) (fun () -> go (outcome_theorem tm (normalise ss tm)) 0)
  else go (outcome_theorem tm (normalise ss tm)) 0

let simp_rule ss th = conversion_rule (simp_conversion ss) th

let simplify ss ths th = simp_rule (addsimps ss ths) th

(** {2 Tactics} *)

open Tactics

let admit gl th = Tactics.admit "simp" gl th

(** The rules of the simpset made from the assumption [th]: those that say
    what one of its rules says and rest on it. A global rule with the same
    statement rests on nothing, and a fact derived from the assumption says
    something else, so neither is one of them. *)
let assumption_rules ss th =
  let a = conclusion th in
  let made = made_rules th in
  let from_assumption rule =
    List.exists (alpha_equal a) (hypotheses rule.rule_thm) && List.exists (alpha_equal (conclusion rule.rule_thm)) made in
  (* A rule saying what a made rule says has its left side, and so is
     filed under the same head: only those buckets are looked through. *)
  let head made = match strip_implications made with
    | _, body when is_equation body -> Some (head_name (left_side body))
    | _ -> None in
  let heads = List.map head made in
  let buckets =
    if List.for_all Option.is_some heads then
      List.map (fun key -> rules_under key ss.ss_rules) (List.sort_uniq String.compare (List.filter_map Fun.id heads))
    else List.map (fun (_, bucket) -> bucket.rules) (Buckets.bindings ss.ss_rules) in
  List.concat_map (List.filter from_assumption) buckets

(** The simpset without the given rules, which are those of its own
    records it should no longer try.  Only their buckets change. *)
let without_rules ss rules =
  let keys = List.sort_uniq String.compare (List.map (fun rule -> head_name rule.rule_lhs) rules) in
  let filter table key = match Buckets.find_opt key table with
    | Some bucket -> Buckets.add key (filter_bucket (fun rule -> not (List.memq rule rules)) bucket) table
    | None -> table in
  if List.is_empty rules then ss else with_rules ss (List.fold_left filter ss.ss_rules keys)

(** Whether an assumption is general: some conjunct of it is universally
    quantified, so that it is instantiated by rewriting. *)
let rec general tm =
  is_forall tm || (is_conjunction tm && (general (fst (destruct_conjunction tm)) || general (snd (destruct_conjunction tm))))

(** Whether a term binds nothing. *)
let rec quantifier_free tm =
  match tm with
  | Abstraction _ -> false
  | Application (f, x, _) -> quantifier_free f && quantifier_free x
  | Variable _ | Constant _ -> true

(* Reintroducing a data rewrite must not change the normalised fact that
   replaces it: projections, for example, still refer to the old value.
   Walk explicitly so a deep normal form has no additional stack bound. *)
let contains_rule_subject control rules term =
  Search_control.observe control @@ fun () ->
  let rec visit = function
    | [] -> false
    | term :: rest ->
        Search_control.step control;
        List.exists (fun rule -> alpha_equal rule.rule_lhs term) rules ||
        (match term with
         | Application (f, x, _) -> visit (f :: x :: rest)
         | Abstraction (_, body, _) -> visit (body :: rest)
         | Variable _ | Constant _ -> visit rest) in
  visit [term]

(** Simplify the assumptions, each with the others, and the conclusion
    with whatever the flags allow. *)
let generic_simp_tactic ~use ~full ss : tactic =
 fun gl ->
  Mechanism_usage.(note_engine Simplifier);
  let ss = with_bound (with_scope ss gl.ctx) gl.bound in
  let asms = Array.of_list gl.asl in
  let changed = ref [] in
  let retained = ref [] in
  let absurd = ref None in
  if full then begin
    let base = clear_splits ss in
    let retention_control = match ss.ss_work with
      | Some control -> control
      | None -> Search_control.start ss.ss_control in
    let originals = Array.copy asms in
    let count = Array.length asms in
    (* As Isabelle's mutual simplification of premises, the rules of every
       assumption are added once, to one simpset kept as the assumptions
       change: each assumption is simplified with it less its own rules,
       and once simplified, its rules there give way to those of what it
       has become, retaining a data equation if its selector is lost.
       Adding the others' rules afresh for each assumption
       would prepare quadratically many rules.  As Isabelle's
       (no_asm_use), assumptions that are not used are simplified by the
       rules alone, not by each other. *)
    let shared = ref base in
    let rules = Array.make count [] in
    let original_rules = Array.make count None in
    let sources j = match original_rules.(j) with
      | None -> [snd asms.(j)]
      | Some original -> [original; snd asms.(j)] in
    (* Whether an assumption is an equation that class-operation matching
       would record for inversion, as {!addsimps} records it. *)
    let recorded th = records base.ss_dictionaries th in
    let records = Array.make count false in
    let enter j =
      let ss, added = List.fold_left (fun (ss, added) theorem ->
          let ss, rules = add_thm_rules ss theorem in ss, rules @ added)
          (without_rules !shared rules.(j), []) (sources j) in
      shared := ss;
      rules.(j) <- added;
      records.(j) <- List.exists recorded (sources j) in
    (* Entered last to first, so that the first assumption's rules are
       tried first. *)
    if use then for j = count - 1 downto 0 do enter j done;
    for i = 0 to count - 1 do
      let name, th = asms.(i) in
      match !absurd with
      | Some _ -> ()
      (* A sort's coherence premise is kept as it is: the others may make
         it ⊤, but matching reads it as an equation in the goals to come,
         whose proofs may rest on it. *)
      | None when local_coherence base.ss_dictionaries th -> ()
      | None -> (
          (* A copy of a named assumption that is only the current fact,
             or anonymous, would reduce the named one to ⊤ and lose the
             name a later method refers to it by; it is not one of the
             others.  The copy itself may still go. *)
          let anonymous label = label = "this" || String.equal label "" in
          let copy j =
            let label_j, original_j = originals.(j) in
            (not (anonymous name)) && anonymous label_j && alpha_equal (conclusion original_j) (conclusion (snd originals.(i))) in
          let others = if not use then [] else
              List.filter (fun j -> j <> i && not (copy j)) (List.init count (fun j -> count - 1 - j)) in
          let withheld = List.filter (fun j -> j <> i && copy j) (List.init count Fun.id) in
          (* An assumption is not rewritten by itself, even when it was
             also named as a rewrite: that would only reduce it to ⊤ and
             lose it. *)
          let declared = assumption_rules base th in
          let own_ss = without_rules !shared (List.concat (declared :: rules.(i) :: List.map (Array.get rules) withheld)) in
          let own_ss = match List.filter (Array.get records) others with
            | [] -> own_ss
            | recording ->
                { own_ss with ss_dictionaries =
                    add_equations base.ss_dictionaries (List.concat_map sources recording) } in
          (* An assumption stands negative ({!polarity}). *)
          let simplify () =
            let assumed = with_polarity own_ss Negative in
            let eq = simp_conversion assumed (conclusion th) in
            match asm_split_step ss (right_side (conclusion eq)) with
            | None -> eq
            | Some split ->
                let eq = transitivity eq split in
                transitivity eq (simp_conversion assumed (right_side (conclusion eq))) in
          let eq = if Proof_trace.on () then
              Proof_trace.span Proof_trace.Phase ("assumption " ^ (if String.equal name "" then "(anonymous)" else name))
                ~detail:(fun () -> show (conclusion th)) simplify
            else simplify () in
          (* Nor is it lost because a general assumption reduces it to ⊤.
             It follows from the general one, but what it says, once
             simplified, may be out of that one's reach, for rewrites run
             one way: [∀X b. S X b ⇒ b ∈ X] makes [u ∈ {b | b = True ∨ p}] ⊤
             by rewriting the membership away before [in_collect] can say
             what it means, and [∀x. m x (h # t) ⇔ m x (k # u)] makes
             [m h (h # t) ⇔ m h (k # u)] ⊤ although it rewrites nothing to
             [h = k ∨ m h u].  So a particular assumption is simplified
             by the other particular ones, and kept if that leaves a
             fact that binds nothing and is not an equation, beside ⊤:
             kept, it rewrites only itself to ⊤, where an equation that
             is an instance of a general one could rewrite against it
             for ever, and a quantified one would be a rule of its own. *)
          let eq =
            if not (alpha_equal (right_side (conclusion eq)) truth_term) then eq
            else
              match List.partition (fun th' -> general (conclusion th')) (List.map (fun j -> snd asms.(j)) others) with
              | [], _ -> eq
              | _, _ when general (conclusion th) -> eq
              | _, particular ->
                  let kept = simp_conversion (with_polarity (addsimps (without_rules base declared) particular) Negative) (conclusion th) in
                  let result = right_side (conclusion kept) in
                  if alpha_equal result truth_term || is_equation result || not (quantifier_free result) then eq else kept
          in
          if not (alpha_equal (right_side (conclusion eq)) (conclusion th)) then (
              let th' = equality_modus_ponens eq th in
              admit gl th';
              changed := th' :: !changed;
              (* Keep a lost selector rewrite, such as a false Boolean test,
                 but do not change a subject still used by its normal form.
                 Otherwise descent rewrites a projection's argument before
                 its normalised equation can match. Nor keep one whose
                 subject the other premises rewrite: then the equation was
                 not lost but used, [x = t] with [x = 0] becoming [0 = t],
                 and its rule would compete with the one that rewrote it.
                 A subject the simpset's own rules rewrite no differently
                 without the premises, as the [1] of [(n ≤? n - 1) = False]
                 becoming [Suc Zero], was not used so, and its lost test
                 is kept. Nor keep one whose sides the rules of its normal
                 form join, as [[0; d] = n # xs] becoming [0 = n ∧ [d] = xs]:
                 that still says it, and its rule would rewrite the
                 [[0; d]] those rules make of [n # xs] back again, until
                 the work budget ran out. *)
              let data_equation = match as_equation (conclusion th) with
                | Some (left, _) -> not (type_equal (type_of left) prop_type)
                | None -> false in
              let result = conclusion th' in
              let irreducible rule =
                let normal ss = right_side (conclusion (simp_conversion ss rule.rule_lhs)) in
                let premised = normal own_ss in
                alpha_equal premised rule.rule_lhs
                || alpha_equal premised (normal (without_rules base declared)) in
              let joined () =
                let normal_ss = addsimps own_ss [th'] in
                let normal side = right_side (conclusion (simp_conversion normal_ss side)) in
                let left, right = destruct_equation (conclusion th) in
                alpha_equal (normal left) (normal right) in
              if use && data_equation && not (is_equation result)
                 && not (alpha_equal result truth_term || alpha_equal result falsity_term)
                 && not (List.is_empty rules.(i))
                 && not (contains_rule_subject retention_control rules.(i) result)
                 && List.for_all irreducible rules.(i)
                 && not (joined ()) then begin
                original_rules.(i) <- Some th;
                retained := th :: !retained
              end;
              asms.(i) <- (name, th');
              if use then enter i;
              if alpha_equal (conclusion th') falsity_term then absurd := Some th'))
    done
  end;
  let kept = List.filter (fun (_, th) -> not (alpha_equal (conclusion th) truth_term)) (Array.to_list asms) in
  let discharge th = List.fold_left (fun th used -> cut_hypothesis used th) th !changed in
  match !absurd with
  | Some th -> ([], fun _ -> discharge (contradiction gl.w th))
  | None ->
      let ss = if use then addsimps ss (!retained @ List.map snd kept) else ss in
      let eq = if Proof_trace.on () then
          Proof_trace.span Proof_trace.Phase "conclusion" ~detail:(fun () -> show gl.w) (fun () -> simp_conversion (with_polarity ss Positive) gl.w)
        else simp_conversion (with_polarity ss Positive) gl.w in
      let w' = right_side (conclusion eq) in
      if alpha_equal w' gl.w && List.is_empty !changed then begin
        (* Nothing came of it; if something beyond the bound would have,
           that is the reason to give. *)
        Option.iter (fun bound -> Option.iter (Tactics.admit_grade "simp" gl) bound.skipped) ss.ss_bound;
        Refusal.refuse "simp: nothing to simplify"
      end
      else begin
        admit gl eq;
        if alpha_equal w' truth_term then ([], fun _ -> discharge (equality_modus_ponens (sym eq) truth))
        else
          let ctx =
            context_union gl.ctx (variable_set (free_variables_of_list (w' :: List.map (fun (_, th) -> conclusion th) kept)))
          in
          ([ { gl with ctx; asl = kept; w = w' } ], fun ths -> discharge (equality_modus_ponens (sym eq) (one_just ths)))
      end

let simp_tac_ss ss = generic_simp_tactic ~use:false ~full:false ss

let asm_simp_tac_ss ss = generic_simp_tactic ~use:true ~full:false ss

let full_simp_tac_ss ss = generic_simp_tactic ~use:false ~full:true ss

let asm_full_simp_tac_ss ss = generic_simp_tactic ~use:true ~full:true ss

let simp_tactic ss ths = simp_tac_ss (addsimps ss ths)

let assumptions_simp_tactic ss ths = asm_simp_tac_ss (addsimps ss ths)

let full_simp_tactic ss ths = full_simp_tac_ss (addsimps ss ths)

let assumptions_full_simp_tactic ss ths = asm_full_simp_tac_ss (addsimps ss ths)

let simp ss ths = assumptions_full_simp_tactic ss ths


(* The join of [simpsets], the first's fields kept where no other is
   joined. With [previous], [(before, joined)] where [joined] is the join of
   [before] with the same simpsets after the first, a field the first shares
   physically with [before] is [joined]'s, which is what joining it again
   would give: each field of a join is read off that field of each simpset
   alone. The rules are joined again only at the heads where the first's
   differ from [before]'s. *)
let join ?previous simpsets =
  match simpsets with
  | [] -> invalid_arg "Simp.merge: no simpset to join"
  | first :: rest ->
      List.iter (fun ss ->
          if Option.is_some ss.ss_work || Option.is_some ss.ss_split_done then
            invalid_arg "cannot import an active simplifier invocation";
          if ss.ss_depth <> 0 then invalid_arg "cannot import a nested simplifier invocation";
          if ss.ss_solver != first.ss_solver then Context_merge.refuse "simplifier" "solvers";
          if ss.ss_control.cancelled != first.ss_control.cancelled then
            Context_merge.refuse "simplifier" "cancellation policies";
          match first.ss_control.trace, ss.ss_control.trace with
          | None, None -> ()
          | Some a, Some b when a == b -> ()
          | _ -> Context_merge.refuse "simplifier" "trace callbacks") simpsets;
      (* [joined]'s [value] where the first shares [part] with [before]. *)
      let kept_by : type a b. (simpset -> a) -> (simpset -> b) -> (unit -> b) -> b = fun part value compute ->
        match previous with
        | Some (before, joined) when part first == part before -> value joined
        | Some _ | None -> compute () in
      let kept part compute = kept_by part part compute in
      let every part = List.map part simpsets in
      let least part = List.fold_left (fun least ss -> min least (part ss)) max_int simpsets in
      let ss_procs = kept (fun ss -> ss.ss_procs) (fun () ->
          Context_merge.named ~kind:"simplification procedure" ~key:(fun procedure -> procedure.proc_name)
            ~equal:(fun a b -> a.proc_key = b.proc_key && a.proc_operand = b.proc_operand && a.proc_rule = b.proc_rule
                               && a.proc_early = b.proc_early && a.proc_cited = b.proc_cited
                               && a.proc_offered = b.proc_offered && a.proc_conv == b.proc_conv)
            (every (fun ss -> ss.ss_procs))) in
      (* Rules, split rules and congruences are told apart by what their
         theorems say; every other field of a rule is read off its theorem. *)
      let rules = match previous, rest with
        | Some (before, joined), [other] ->
            rejoin_rule_buckets ~before:before.ss_rules ~joined:joined.ss_rules first.ss_rules other.ss_rules
        | _ -> merge_rule_buckets (every (fun ss -> ss.ss_rules)) in
      let ss_congs = kept (fun ss -> ss.ss_congs) (fun () ->
          buckets_of_list (Context_merge.named ~kind:"congruence" ~key:fst
                             ~equal:(fun (k, a) (k', b) -> String.equal k k' && Syntax.compare_thm a b = 0)
                             (every (fun ss -> Buckets.bindings ss.ss_congs)))) in
      { first with
        ss_proc_index = kept_by (fun ss -> ss.ss_procs) (fun ss -> ss.ss_proc_index) (fun () -> index_procs ss_procs);
        ss_rules = rules;
        ss_closed_rules = rules;
        ss_splits = kept (fun ss -> ss.ss_splits) (fun () ->
            buckets_of_list (Context_merge.grouped ~compare:(fun a b -> Syntax.compare_thm a.split_thm b.split_thm)
                               (every (fun ss -> Buckets.bindings ss.ss_splits))));
        ss_procs; ss_congs;
        ss_readings = kept (fun ss -> ss.ss_readings) (fun () ->
            List.fold_left (fun known ss ->
                known @ List.filter (fun law -> not (List.exists (fun k -> alpha_equal (conclusion k) (conclusion law)) known))
                  ss.ss_readings) [] simpsets);
        ss_scope = kept (fun ss -> ss.ss_scope) (fun () ->
            List.fold_left (fun scope ss -> Syntax.context_union scope ss.ss_scope) [] simpsets);
        ss_elements = List.find_map (fun ss -> ss.ss_elements) simpsets;
        ss_avoid = kept (fun ss -> ss.ss_avoid) (fun () ->
            List.fold_left (fun avoid ss -> Syntax.context_union avoid ss.ss_avoid) [] simpsets);
        ss_dictionary_types = kept (fun ss -> ss.ss_dictionary_types) (fun () ->
            let met = Hashtbl.create 64 in
            List.fold_left (fun known ss ->
                List.fold_left (fun known name ->
                    if Hashtbl.mem met name.stamp then known else (Hashtbl.replace met name.stamp (); name :: known))
                  known ss.ss_dictionary_types) [] simpsets);
        ss_dictionaries = kept (fun ss -> ss.ss_dictionaries) (fun () -> merge_dictionaries (every (fun ss -> ss.ss_dictionaries)));
        ss_control = {first.ss_control with max_steps = least (fun ss -> ss.ss_control.max_steps)};
        ss_limit = least (fun ss -> ss.ss_limit);
        ss_split_limit = least (fun ss -> ss.ss_split_limit);
      }

let merge simpsets = join simpsets

let rejoin ~before ~joined simpset other =
  if simpset == before then joined else join ~previous:(before, joined) [simpset; other]

let disagreement left right =
  let same_lists equal left right = List.equal equal left right in
  let same_table equal left right =
    same_lists (fun (key, value) (key', value') -> String.equal key key' && equal value value')
      (Buckets.bindings left) (Buckets.bindings right) in
  let same_rules = same_table (fun bucket bucket' -> same_lists ( == ) bucket.rules bucket'.rules) in
  let same_index left right =
    same_lists ( == ) left.headless right.headless
    && same_table (same_lists ( == )) left.by_head right.by_head
    && same_table (same_table (same_lists ( == ))) left.by_operand right.by_operand in
  let control ss = ss.ss_control.max_steps, ss.ss_limit, ss.ss_split_limit in
  List.find_map (fun (field, same) -> if same then None else Some field) [
    "rules", same_rules left.ss_rules right.ss_rules;
    "closed rules", same_rules left.ss_closed_rules right.ss_closed_rules;
    "congruences", same_table ( == ) left.ss_congs right.ss_congs;
    "split rules", same_table (same_lists ( == )) left.ss_splits right.ss_splits;
    "procedures", same_lists ( == ) left.ss_procs right.ss_procs;
    "procedure index", same_index left.ss_proc_index right.ss_proc_index;
    "readings", same_lists ( == ) left.ss_readings right.ss_readings;
    "scope", same_lists ( == ) left.ss_scope right.ss_scope;
    "elements", Option.equal ( == ) left.ss_elements right.ss_elements;
    "avoided variables", same_lists ( == ) left.ss_avoid right.ss_avoid;
    "dictionary types", same_lists symbol_equal left.ss_dictionary_types right.ss_dictionary_types;
    "dictionaries", same_dictionaries left.ss_dictionaries right.ss_dictionaries;
    "limits", control left = control right;
  ]

let forget_indexes ss =
  Buckets.iter (fun _ bucket -> if Option.is_some (Atomic.get bucket.index) then Atomic.set bucket.index None) ss.ss_rules

let difference left right =
  let itself = left == right in
  let procs = if itself then [] else
      Context_merge.named_difference ~key:(fun procedure -> procedure.proc_name) left.ss_procs right.ss_procs in
  let rules = rule_buckets_of_list (if itself then [] else Context_merge.grouped_difference ~compare:compare_rule
      (rule_bindings left.ss_rules) (rule_bindings right.ss_rules)) in
  { left with
    ss_rules = rules;
    ss_closed_rules = rules;
    ss_splits = buckets_of_list (if itself then [] else
        Context_merge.grouped_difference ~compare:(fun a b -> Syntax.compare_thm a.split_thm b.split_thm)
          (Buckets.bindings left.ss_splits) (Buckets.bindings right.ss_splits));
    ss_procs = procs;
    ss_proc_index = index_procs procs;
    ss_congs = buckets_of_list (if itself then [] else Context_merge.difference ~compare:(fun (k, a) (k', b) ->
        match String.compare k k' with 0 -> Syntax.compare_thm a b | order -> order)
        (Buckets.bindings left.ss_congs) (Buckets.bindings right.ss_congs));
    ss_readings = if itself then [] else List.filter (fun law ->
        not (List.exists (fun known -> alpha_equal (conclusion known) (conclusion law)) right.ss_readings)) left.ss_readings;
    ss_dictionaries = difference_dictionaries left.ss_dictionaries right.ss_dictionaries }

let same_whole left right =
  let names symbols = List.map (fun (symbol : _ symbol) -> symbol.name) symbols in
  List.equal String.equal (names left.ss_dictionary_types) (names right.ss_dictionary_types)
  && List.equal String.equal (names (Dictionary_matching.operations left.ss_dictionaries))
    (names (Dictionary_matching.operations right.ss_dictionaries))

let same_registrations left right =
  let same_thm a b = Syntax.compare_thm a b = 0 in
  List.equal (fun (key, rules) (key', rules') -> key = key' && List.equal (fun a b -> compare_rule a b = 0) rules rules')
    (rule_bindings left.ss_rules) (rule_bindings right.ss_rules)
  && List.equal (fun (key, splits) (key', splits') ->
      key = key' && List.equal (fun a b -> same_thm a.split_thm b.split_thm) splits splits')
    (Buckets.bindings left.ss_splits) (Buckets.bindings right.ss_splits)
  && List.equal (fun (key, a) (key', b) -> key = key' && same_thm a b)
    (Buckets.bindings left.ss_congs) (Buckets.bindings right.ss_congs)
  && List.equal (fun a b -> String.equal a.proc_name b.proc_name) left.ss_procs right.ss_procs
  && List.equal same_thm left.ss_readings right.ss_readings
  && List.equal same_thm (Dictionary_matching.dictionary_equations left.ss_dictionaries)
    (Dictionary_matching.dictionary_equations right.ss_dictionaries)
