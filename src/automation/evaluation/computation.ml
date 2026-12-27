[@@@warning "+4"]

(** Proof-producing evaluation of closed data computations.  See the
    interface for what is evaluated; the comments here say how each step is
    justified and how the work is kept small. *)

open Kernel
open Syntax
open Conversion

type environment = {
  algebra : Algebra_laws.environment;
  definitions : string -> thm list;
  visible_definitions : string -> thm list;
  explicit : bool;
  constructor : constant symbol -> bool;
  simplifier : Simp.simpset;
  equality_test : simple_type -> Literal_equality.t option;
}

let protect_callbacks environment action =
  Callback_guard.scoped @@ fun scope ->
  let algebra = Algebra_laws.guard_callbacks scope environment.algebra in
  action {environment with algebra;
      definitions = scope.wrap environment.definitions;
      visible_definitions = scope.wrap environment.visible_definitions;
      constructor = scope.wrap environment.constructor;
      equality_test = scope.wrap environment.equality_test}

let equation_suffixes = [".code"; ".instance_code"; ".simps"; ".def"; ".spec"; ".unfoldings"]

let visible_only ?(exported = fun _ -> []) environment =
  let visible = environment.visible_definitions in
  {environment with explicit = true;
     visible_definitions = (fun key -> match visible key with [] -> exported key | theorems -> theorems)}

(* The refusal of this module itself, where a computation cannot go on.  A
   step that it tries and that is refused leaves the step's rule unused; this
   refusal is its own exception, so that those handlers let it pass, and every
   entry point refuses with its reason. *)
exception Halted of string

let fail fmt = Printf.ksprintf (fun message -> raise (Halted ("compute: " ^ message))) fmt

let refusing action = try action () with Halted reason -> Refusal.refuse reason

let ( >> ) = transitivity

(** {1 Memos}

    A computed value shares its parts: the fields of a constructor stay
    computations, which later values mention again, so that a value can be
    exponentially larger as a tree than as the graph of its nodes, as the
    arrays of a hash map are once it has been rehashed.  Two copies of such
    a value built apart share none of each other's nodes, and comparing them
    walks both as trees: the memo lookup, and every inference that would then
    join the copies, would run unmetered and deaf to cancellation.  So the memos compare two distinct keys of equal hash for
    at most [memo_comparison] node pairs, each a step of work, and keep the
    copies of a larger value apart; the second is computed again, its
    rewrites counted. *)

let memo_comparison = 4096

module Memo_key = struct
  type t = term
  let hash = term_hash
  let equal a b =
    a == b
    || term_hash a = term_hash b
       && (let budget = ref memo_comparison in
           let rec same a b =
             a == b
             || (Work_budget.step ();
                 decr budget;
                 !budget >= 0 && term_hash a = term_hash b
                 && match a, b with
                    | Application (f, x, _), Application (g, y, _) -> same f g && same x y
                    | Abstraction (v, x, _), Abstraction (w, y, _) -> term_equal (var_term v) (var_term w) && same x y
                    | (Variable _ | Constant _), _ -> term_equal a b
                    | (Application _ | Abstraction _), _ -> false) in
           same a b)
end

module Memo = Hashtbl.Make (Memo_key)

(* An evaluator can serve many conversions. Intermediate reductions must not
   keep every discarded input alive for its whole lifetime. A live input
   still owns its cached proof, and a bounded number of the latest reductions
   are kept whatever their inputs' lifetimes, so that a term rebuilt equal
   to one just discarded is found again ({!Term_memo}); what the memo finds,
   and so the work charged, does not depend on what collection reclaimed. *)
module Transient_memo = Term_memo.Make (Memo_key)

(* The memos of single heads and literals, of which an evaluator may make
   many, each meeting only the terms demanded towards its head: fewer recent
   entries each. *)
let head_recent = 1 lsl 12

(* A result is retained, for the whole invocation, when its own cost, the
   rewrites certified while computing it other than those of results already
   retained within it, is at least the node pairs one lookup may compare:
   each rewrite is at least a step of work, so finding such a result again by
   an equal key built apart costs less than computing it again. Each result
   retained so claims rewrites that no other claims, so at most the rewrite
   limit over [retained_cost] are retained, in all the memos of an evaluator
   together, and none ever gives way. A result not retained cost fewer than
   [retained_cost] rewrites of its own, so computing an equal term again
   costs fewer than that before it meets results retained, as a certificate
   check that rebuilds a closed table at each of its leaves, from far more
   terms than the recent entries hold between them, computes the table once.
   Which results are retained depends only on the rewrites counted, so what a
   memo answers still depends only on the terms met in order. *)
let retained_cost = memo_comparison

let retained_count limit = max 1 (limit / retained_cost)

(** {1 Chains of equations}

    A step that changes nothing is [None], so that no reflexivity theorem is
    built for a term already evaluated: most of the terms met are.  A
    reflexivity that a step does return is left out of a chain that it
    joins: the other equation's context, hypotheses and grade already cover
    its term, so the chain proves what transitivity would. *)

let unchanged th = let l, r = destruct_equation (conclusion th) in l == r

let chain first second =
  match first, second with
  | None, x | x, None -> x
  | Some a, Some b when (unchanged a || unchanged b)
                        && alpha_equal (right_side (conclusion a)) (left_side (conclusion b)) ->
      if unchanged a then Some b else Some a
  | Some a, Some b -> Some (a >> b)

let result t = function None -> t | Some th -> right_side (conclusion th)

(** [⊢ u = r] from [⊢ u' = r] with [u'] the term [u] up to alpha
    equivalence, or [⊢ u = u] for [None]: an equation about the very node
    [u].  Where the equation is about [u] already, as nearly every one the
    evaluator builds is, it is returned as it is. *)
let about u = function
  | None -> reflexive u
  | Some th when left_side (conclusion th) == u -> th
  | Some th -> reflexive u >> th

(** [⊢ f a = g b] from [⊢ f = g] and [⊢ a = b], either [None] where that
    side is unchanged, with the application node [t] of [f a] itself as its
    left side.  The equations the evaluator builds keep the terms they are about as
    their left sides, physically, so that a congruence over the result of
    another rebuilds no copy of its arguments.  A copy rebuilt at every
    level of a deep argument, from the left side of the equation one level
    down, as an equation instance's or a memo's may be, would be walked
    whole by every later transitivity that meets the original; it is put
    back to the original once, where it is first met. *)
let congruent t p q =
  match t with
  | Application (g, a, _) -> application_congruence_at t (about g p) (about a q)
  | Variable _ | Constant _ | Abstraction _ -> invalid_arg "compute: congruence at a term that is not an application"

(** [⊢ t = t'] where [t = h a1 … an] and [ths] holds, last argument first,
    the equation for each argument that changed: the application congruence
    over the spine of [t], which reuses the prefixes [t] already has. *)
let rec congruence t ths =
  match t, ths with
  | Application (g, _, _), th :: rest ->
      (match congruence g rest, th with
       | None, None -> None
       | p, q -> Some (congruent t p q))
  | _, [] -> None
  | (Variable _ | Constant _ | Abstraction _), _ :: _ -> invalid_arg "compute: congruence over a spine too short"

(** The nodes of a spine, outermost last: each application, its function
    part and its argument. *)
let spine t =
  let rec go t acc =
    match t with
    | Application (g, a, _) -> go g ((t, a) :: acc)
    | (Variable _ | Constant _ | Abstraction _) as head -> (head, acc) in
  go t []

(** {1 Rules}

    A rule is a computation equation [⊢ ∀xs. f p1 … pn = r], specialised so
    that its variables are free.  It is made once, and made again at each
    instance of the type of [f] that a call has, since instantiating its
    type variables is one kernel inference however often it is then used. *)

module Pattern_heads = Hashtbl.Make (struct
  type t = term list
  let equal = List.equal term_equal
  let hash = List.fold_left (fun hash head -> ((hash * 65599) lxor term_hash head) land max_int) 0
end)

type instance = { equation : thm; patterns : term list }

type rule = {
  source : thm;
  parameters : term list;
  statement : term;
  equation : term;
      (** The equation [statement] concludes: [statement] itself, or below
          the premises of a conditional rule, which apply it only where
          they compute to [⊤]. *)
  mutable generic : thm option;
  shortcut : bool;
  mutable observer : bool option;
  name : string;
  head : term;
  arity : int;
  instances : instance option Term_table.t;
}

type state = {
  env : environment;
  goal : Tactics.goal;
  numerals : Evaluation.numerals option;
  rules : (string, rule list) Hashtbl.t;
  supplied : (string, rule list) Hashtbl.t;
      (** The rules of the facts the caller supplied, by the constant they
          are of: all that computes an application of a cutpoint operation. *)
  loaded : (string, unit) Hashtbl.t;
  definitional : (string, rule list) Hashtbl.t;
  declared : (string, bool) Hashtbl.t;
      (** Whether each constant asked about has a definition in the
          ancestry, visible or not. *)
  dictionaries : unit Term_table.t;
  grounded : thm option Term_table.t;
      (** Each dictionary met, with its equation to the instance it reaches. *)
  constructors : (string, unit) Hashtbl.t;
  weak : thm option Transient_memo.t;
  exposed : thm option Transient_memo.t Pattern_heads.t;
  unfolded : thm option Transient_memo.t Pattern_heads.t;
      (** The unfoldings of literals by their own equations, by the
          constructors they were unfolded towards, [[]] for none: a literal
          met twice, as the two halves of [numeral (Bit0 n)] are, is
          unfolded once. *)
  strong : thm option Transient_memo.t;
  cutpoints : unit Term_table.t option;
  limit : int;
  simplifier_work : int option;
  started : float;
  mutable rewrites : int;
  mutable claimed : int;
      (** The rewrites claimed by the results retained so far: each claims
          its own cost, which no other result claims. *)
  mutable betas : int;
  mutable numeral_operations : int;
  mutable hits : int;
  mutable opaque : string list;
  mutable stronger : string list;
  mutable hidden : string list;
      (** The constants met whose own equations are declared in the ancestry
          but, in explicit evaluation, not visible, most recent first. *)
  mutable successor_numerals : bool;
      (** Whether a numeral has met a [Zero] or [Suc] pattern without the
          evaluator's view of its predecessor, and been unfolded into
          successors by its own equations. *)
  mutable uncertified : string list;
      (** The operations on closed operands, each at its carrier, newest
          first and at most [uncertified_shown] of them, that the numeral
          evaluator could not certify with the laws in reach, so that their
          own equations computed them. *)
  mutable deciding : term list;
      (** The equations being decided by their types' tests: a test whose
          own equations ask for the same equation leaves it as it is. *)
}

type promotion = { rule : rule; mutable installed : bool }

type evaluator = {
  state : state;
  completed : thm Memo.t;
  recent : term option array;
  mutable next_recent : int;
  promoted : promotion Memo.t;
  mutable promotion_count : int;
  mutable promotion_usage : Quotation_bounds.usage;
}

let memo_limit = 128

exception Mismatch

exception Unmet

let rec note_constructors st t =
  match strip_applications t with
  | Constant ({ name; _ }, _), args ->
      Hashtbl.replace st.constructors name ();
      List.iter (note_constructors st) args
  | (Variable _ | Application _ | Abstraction _), _ -> ()

(** What a conjunct of a theorem is to the rules asked for. *)
type verdict =
  | Rule of rule
  | Irrelevant  (** about another constant, or a lemma about a defined function *)
  | Refused of string  (** why it is not a computation equation *)
  | Stronger of string  (** the head it defines: its grade is above the goal's *)
  | Unsupported of string  (** a shape of equation that is not matched *)

(** Where the theorems came from, which decides what is said of a conjunct
    that yields no rule: a fact the call adds is answered for, the
    definitions of a constant are answered for when they are of a shape not
    matched, and the simplifier's lemmas are only a supplement. *)
type origin = Added | Definition | Simplifier

(** Whether each side of an equation is an instance of the other, as in
    [x + y = y + x] or [x + (y + z) = y + (x + z)]: such a rule only
    reorders what it meets, and a computation using it would apply it
    again to its own result without end. *)
let permutative left right =
  let matches pattern target = match Matching.first_order [] pattern target with
    | _ -> true
    | exception Matching.Match_miss _ -> false in
  matches left right && matches right left

(** The variables of the patterns, each with whether it is a whole pattern, as
    the two [x] of [x == x] are, rather than below a constructor. *)
let rec pattern_variables ~whole t =
  match t with
  | Variable _ -> [ (t, whole) ]
  | Abstraction _ -> []
  | Constant _ | Application _ -> List.concat_map (pattern_variables ~whole:false) (snd (strip_applications t))

(** Whether a variable occurs twice with an occurrence below a constructor,
    as in [f (cons x (cons x nil))], which matching does not compare. *)
let nested_repeat patterns =
  let occurrences = List.concat_map (pattern_variables ~whole:true) patterns in
  List.exists (fun (v, _) ->
      let same = List.filter (fun (w, _) -> term_equal v w) occurrences in
      List.length same > 1 && List.exists (fun (_, whole) -> not whole) same) occurrences

(** The own equations of a constant, under the suffix naming their kind:
    [.simps], [.def], [.spec] or [.unfoldings].  Explicit evaluation reads
    only those the imports make visible. *)
let own_equations st name suffix =
  (if st.env.explicit then st.env.visible_definitions else st.env.definitions) (name ^ suffix)

(** In explicit evaluation, remember a constant the computation meets whose
    own equations of one of the [suffixes] are declared in the ancestry but
    hidden, so that a computation stuck on it names what its evidence lacks.
    Only a constant met is remembered: one that a simplifier rule's pattern
    mentions, and that is asked only whether it is defined, is not. *)
let note_hidden st name suffixes =
  if st.env.explicit && not (List.mem name st.hidden)
     && List.exists (fun suffix ->
         st.env.visible_definitions (name ^ suffix) = [] && st.env.definitions (name ^ suffix) <> []) suffixes
  then st.hidden <- name :: st.hidden

(** The rules a theorem yields: each conjunct, with its variables free, that is
    an equation whose left side is a constant applied to patterns and
    mentions every variable of the equation and of its context, other than
    a variable the goal fixes.  Where [conditional], as for a
    definition's own equations, the equation may sit below premises whose
    variables its left side binds, as in a specification by cases
    [0 ≤ x ⇒ abs x = x]; the rule applies where they compute to [⊤]. *)
let rec verdict st ?named ?(conditional = false) ~filter part =
  match Logic.specialise_all_preview [] part with
  | exception Refusal.Refused {reason = message; _} -> Refused ("it cannot be specialised: " ^ message)
  | parameters, statement ->
      let premises, equation = match as_equation statement with
        | Some _ -> [], statement
        | None -> strip_implications statement in
      match as_equation equation with
      | None -> Refused "it is not an equation"
      | Some _ when premises <> [] && not conditional -> Refused "it is conditional on premises"
      | Some (left, right) ->
          match strip_applications left with
          | (Constant ({ name; _ }, _) as head), patterns ->
              if (match named with Some n -> n <> name | None -> false) then Irrelevant
              else if hypotheses part <> [] then Refused "it has hypotheses"
              else if not (World.leq (Tactics.support part) st.goal.bound) then Stronger name
              else if term_equal left right then Refused "its two sides are the same term"
              else if permutative left right then Refused "its right side only permutes the variables of its left side"
              else begin
                let bound = free_variables left in
                let matched v = List.exists (term_equal v) bound in
                (* A variable the goal fixes, and no parameter of the
                   equation, is one matching never binds: a fact proved
                   inside the proof lies over the variables it fixes, and
                   the instance keeps them as they are. *)
                let fixed v = List.exists (term_equal v) st.goal.ctx
                              && not (List.exists (term_equal v) parameters) in
                if List.exists (fun v -> not (matched v)) parameters
                   || List.exists (fun v -> not (matched v || fixed v))
                        (free_variables right @ List.concat_map free_variables premises @ context part)
                then Refused "a variable of it does not occur on its left side"
                else if filter && not (List.for_all (rigid st) patterns) then Irrelevant
                else if nested_repeat patterns then
                  Unsupported "it repeats a variable below a constructor in its left side"
                else begin
                  List.iter (note_constructors st) patterns;
                  Rule { source = part; parameters; statement; equation; generic = None;
                         shortcut = false; observer = None; name; head;
                         arity = List.length patterns; instances = Term_table.create 4 }
                end
              end
          | (Variable _ | Application _ | Abstraction _), _ -> Refused "its left side is not a constant applied to arguments"

(** The rules of the theorems.  [named] restricts the head, and [filter] the
    patterns to those a constructor builds, which is asked of the simplifier's
    rules: a lemma about a defined function, such as one about [append], is
    not a way to compute.  A conjunct that is not a rule
    is reported by failing for what a call adds, and for an equation of a
    shape that is not matched; one whose grade is above the goal's is
    remembered, so that a computation that is stuck says so. *)
and rules_from st ?named ?conditional ~filter ~origin theorems =
  List.concat_map (fun theorem ->
      Search_control.step st.env.algebra.control;
      let admitted = Signature.admits st.env.algebra.signature theorem in
      Search_control.step st.env.algebra.control;
      if not admitted then fail "a computation equation belongs to another signature";
      List.filter_map (fun part ->
          match verdict st ?named ?conditional ~filter part with
          | Rule rule -> Some rule
          | Irrelevant -> None
          | Refused why ->
              if origin = Added then
                fail "the added fact %s is not a computation equation: %s" (st.env.algebra.show (conclusion part)) why;
              None
          | Stronger name ->
              if origin = Added then
                fail "the added fact %s is of a stronger grade than the goal's" (st.env.algebra.show (conclusion part));
              if not (List.mem name st.stronger) then st.stronger <- name :: st.stronger;
              None
          | Unsupported why ->
              if origin <> Simplifier then
                fail "the equation %s is not supported: %s" (st.env.algebra.show (conclusion part)) why;
              None)
        (Logic.conjuncts theorem)) theorems

(** The code equations of a constant, which replace its own equations, or
    else the equations of its [fun] or the body of its [def], preceded by
    its instance code equations, which apply only at their instances.
    Where a reflective checker's registration does not export the code
    equations, the checker computes by the definition's own equations,
    which are no less true. *)
and definitional_rules st name =
  match Hashtbl.find_opt st.definitional name with
  | Some rules -> rules
  | None ->
      let lookup = if st.env.explicit then st.env.visible_definitions else st.env.definitions in
      let code = lookup (name ^ ".code") in
      let equations = lookup (name ^ ".instance_code")
                      @ if code <> [] then code else own_equations st name ".simps" @ own_equations st name ".def" in
      let rules = rules_from st ~named:name ~conditional:true ~filter:false ~origin:Definition equations in
      Hashtbl.add st.definitional name rules;
      rules

(** Whether a constant has a definition to unfold.  A constant that has not is
    a constructor, a dictionary or an opaque constant, and its applications
    are values.  A definition explicit evaluation does not see is still a
    definition: its constant is a function, which the simplifier's lemmas
    about it do not compute, not a constructor they can be matched against.
    So the question is answered alike in either evaluation. *)
and defined st name =
  definitional_rules st name <> []
  || st.env.explicit
     && match Hashtbl.find_opt st.declared name with
       | Some answer -> answer
       | None ->
           let answer = rules_from st ~named:name ~conditional:true ~filter:false ~origin:Definition
               (st.env.definitions (name ^ ".simps") @ st.env.definitions (name ^ ".def")) <> [] in
           Hashtbl.add st.declared name answer;
           answer

and rigid st t =
  match strip_applications t with
  | Constant ({ name; _ }, _), args -> (args = [] || not (defined st name)) && List.for_all (rigid st) args
  | Variable _, [] -> true
  | Variable _, _ :: _ | (Application _ | Abstraction _), _ -> false

let add_rule st rule =
  let existing = Option.value ~default:[] (Hashtbl.find_opt st.rules rule.name) in
  Hashtbl.replace st.rules rule.name (existing @ [ rule ])

(** The equations of the [specification] of a constant, found the first time
    the constant is met.  A specified constant has no equation of its own: its
    specification says what other constants observe of it, as
    [code (char_of n) = …] says what the code of a character named by a number
    is.  Each unconditional equation of the specification is a rule of the
    constant at the head of its left side, so that the observation computes
    wherever the specified constant is met under it; a conjunct of another
    shape is no way to compute, and is passed over. *)
let load_specification st name =
  let key = name ^ ".spec" in
  if not (Hashtbl.mem st.loaded key) then begin
    Hashtbl.add st.loaded key ();
    let parts th = match Logic.specialise_all th with
      | exception Refusal.Refused _ -> []
      | th -> Logic.conjuncts th in
    note_hidden st name [".spec"];
    List.iter (add_rule st)
      (rules_from st ~conditional:true ~filter:false ~origin:Simplifier (List.concat_map parts (own_equations st name ".spec")))
  end

(** The rules for a constant, found the first time it is met: the equations of
    its [fun] or the body of its [def], then the simplifier's rules about it
    that only constructors are matched against, such as those of a
    structure's selectors, and the equations of its specification. *)
let rules_for st name =
  if not (Hashtbl.mem st.loaded name) then begin
    Hashtbl.add st.loaded name ();
    (match definitional_rules st name with
     | [] -> note_hidden st name [".simps"; ".def"]
     | rules -> List.iter (add_rule st) rules);
    List.iter (add_rule st) (rules_from st ~named:name ~filter:true ~origin:Simplifier (Simp.rules_for st.env.simplifier name));
    load_specification st name
  end;
  Option.value ~default:[] (Hashtbl.find_opt st.rules name)

(** [⊢ d = i] for a dictionary [d] reached from an instance through
    superclass coercions, with [i] the instance it reaches, and [None] for
    one that is an instance already or reaches none.  Each dictionary met is
    grounded once.  A value built at a class, as the [0] of a linear ordered
    field at ℚ, is so written as the same value as the [0] written at ℚ. *)
let ground_dictionary st d =
  if not (is_application d) then None
  else match Term_table.find_opt st.grounded d with
    | Some r -> r
    | None ->
        let r = match Rewrite.ground_dictionaries_conversion st.env.algebra.dictionaries d with
          | exception Refusal.Refused _ -> None
          | th when alpha_equal (right_side (conclusion th)) d -> None
          | th -> Some th in
        Term_table.replace st.grounded d r;
        r

(** A literal written at a class with its dictionaries grounded: it is a
    value, but one naming the instance its dictionaries reach, as the literal
    written at the instance does. *)
let ground_literal st t =
  congruence t (List.rev_map (fun (_, a) ->
      if st.env.algebra.is_class (type_of a) then ground_dictionary st a else None) (snd (spine t)))

(** The equations that unfold a class instance, found when a dictionary built
    from it is met: they let a class operation applied to the dictionary reach
    the instance's own function.  A dictionary reached from an instance by
    superclass coercions, as a class-generic [0] at a linear ordered domain
    reaches the zero of ℚ, registers the instance it comes to as well, whose
    operations a pattern such as [fraction p] then meets through it. *)
let rec register_dictionary st t =
  if not (Term_table.mem st.dictionaries t) then begin
    Term_table.add st.dictionaries t ();
    (match ground_dictionary st t with
     | None -> ()
     | Some grounded -> register_dictionary st (right_side (conclusion grounded)));
    match strip_applications t with
    | Constant ({ name; _ }, _), args ->
        note_hidden st name [".unfoldings"];
        let unfoldings = own_equations st name ".unfoldings" in
        List.iter (add_rule st) (rules_from st ~filter:false ~origin:Definition unfoldings);
        List.iter (fun a -> if st.env.algebra.is_class (type_of a) then register_dictionary st a) args
    | (Variable _ | Application _ | Abstraction _), _ -> ()
  end

(* Every rule was checked at admission. Derive its open equation only when
   an actual call needs it, using exactly the validated parameter names. A
   failed or interrupted derivation leaves no cached exception or proof. *)
let specialised_equation rule =
  match rule.generic with
  | Some theorem -> theorem
  | None ->
      let theorem = List.fold_left (fun theorem variable -> Logic.specialise variable theorem)
          rule.source rule.parameters in
      if not (alpha_equal (conclusion theorem) rule.statement) then
        fail "the specialised computation equation differs from its validated statement";
      rule.generic <- Some theorem;
      theorem

let instance_of rule head =
  match Term_table.find_opt rule.instances head with
  | Some i -> i
  | None ->
      let generic = specialised_equation rule in
      let i =
        try
          let theta = type_match (type_of rule.head) (type_of head) [] in
          let equation = if theta = [] then generic else instantiate_type_variables theta generic in
          let left = left_side (snd (strip_implications (conclusion equation))) in
          Some { equation; patterns = snd (strip_applications left) }
        with Refusal.Refused _ -> None in
      Term_table.add rule.instances head i;
      i

(** {1 Evaluation}

    Evaluation is lazy and shares its work.  A term is brought to weak head
    normal form only when a rule's pattern asks for its head, and fully
    normalised only when its value is wanted; both are remembered for each
    term met, so a term the rules duplicate, or that a list shares, is
    evaluated once.  Every result is a theorem [⊢ t = t'] built by the
    kernel from the instance of a rule, a beta reduction, an operation on
    numerals certified by {!Evaluation}, and the congruence rules. *)

(* Keep the actual input node when looking up an equation. Replacing it by
   an interned copy changes no syntax, but the next transitivity then has to
   compare separately built copies of a shared graph. It can revisit that
   graph exponentially even though the evaluation itself is memoised. *)
let charge st =
  st.rewrites <- st.rewrites + 1;
  if st.rewrites > st.limit then
    Search_control.exceeded
      (Printf.sprintf "compute: more than %d certified rewrites; raise the bound with (limit n), \
                       though a deeply nested computation may exhaust the stack or the work budget first" st.limit);
  if st.rewrites land 255 = 0 then Search_control.step st.env.algebra.control

(* Datatype patterns need the ordinary weak-head evaluator. Only an
   explicit observation of a nonconstructor operation needs the additional
   intermediate-head search. The source registry answers this metadata
   question without fetching or unfolding the operation's implementation. *)
let needs_exposure st rule =
  match rule.observer with
  | Some answer -> answer
  | None ->
      let rec observer pattern =
        Work_budget.step ();
        match pattern with
        | Variable _ | Abstraction _ -> false
        | _ when st.env.algebra.is_class (type_of pattern) -> false
        | Constant _ | Application _ ->
            match strip_applications pattern with
            | Constant (constant, _), arguments ->
                not (st.env.constructor constant) || List.exists observer arguments
            | (Variable _ | Application _ | Abstraction _), _ -> false in
      let answer = List.exists observer (snd (strip_applications (left_side rule.equation))) in
      rule.observer <- Some answer;
      answer

let literal st t = match st.numerals with Some n -> Evaluation.numeral_literal n t | None -> false

(* A closed numeral value: a literal, or an operation of the numeral
   evaluator on such values, as it writes [-1] or [3 ⋅ 4⁻¹]; dictionaries
   aside. *)
let rec numeral_value st t = literal st t || match st.numerals with
  | Some numerals when Evaluation.numeral_operation numerals t ->
      List.for_all (fun argument -> st.env.algebra.is_class (type_of argument) || numeral_value st argument)
        (snd (strip_applications t))
  | Some _ | None -> false

(** [⊢ t = t'] for an operation [t] on numeral values with its dictionaries
    and those of its literal operands that are reached through superclass
    coercions written as the instances they come to, as a class-generic
    [-x] or [0] is at ℤ once the generic definition giving it unfolds.  The
    numeral evaluator knows an operation and a literal by its instance, and
    would otherwise leave the operation to its equations, which unfold it
    into the carrier's representation.  [None] when nothing is coerced. *)
let grounded_operands st t =
  let coerced a = st.env.algebra.is_class (type_of a) && is_application a in
  let ground (_, a) =
    if coerced a then ground_dictionary st a
    else if literal st a && List.exists coerced (snd (strip_applications a)) then ground_literal st a
    else None in
  congruence t (List.rev_map ground (snd (spine t)))

let cutpoint st t = match st.cutpoints with None -> false | Some values -> Term_table.mem values t

(* An observer pattern may name a defined operation, not just a constructor.
   Expose that head without reducing past it. Ordinary weak memo entries may
   already have skipped it, so each requested head has its own memo table. *)
let requested_head until t =
  match until, fst (strip_applications t) with
  | Some heads, Constant (actual, _) ->
      List.exists (function Constant (wanted, _) -> symbol_equal wanted actual | Variable _ | Application _ | Abstraction _ -> false) heads
  | None, _ | Some _, (Variable _ | Application _ | Abstraction _) -> false

let primary_head = function Some (head :: _) -> Some [head] | _ -> None

(* The constructors a natural-number pattern meets a numeral by, and a term
   with the successor at its head, which tells whether they are requested. *)
let successor_probe = make_successor zero_term
let successor_heads = [ zero_term; fst (strip_applications successor_probe) ]

(* The operations that a note of an exhausted budget names as computed
   without the numeral evaluator's certificate. *)
let uncertified_shown = 8

(** The dictionaries among the arguments of a call registered, with the
    equations of the instances they are built from. *)
let register_dictionaries st nodes =
  List.iter (fun (_, a) ->
      if not (cutpoint st a) && st.env.algebra.is_class (type_of a) then register_dictionary st a) nodes

(* The rewrites certified and claimed when a computation began. *)
type mark = { certified : int; claimed : int }

let mark st = { certified = st.rewrites; claimed = st.claimed }

(* Record the result of [t], computed since [mark], in [memo], retaining it
   if its own cost is [retained_cost] rewrites: it then claims that cost. *)
let record st memo t mark r =
  let own = st.rewrites - mark.certified - (st.claimed - mark.claimed) in
  if own >= retained_cost then begin
    st.claimed <- st.claimed + own;
    Transient_memo.retain memo t r
  end
  else Transient_memo.replace memo t r

(* What remains of a reduction once the term it reached is evaluated: the
   reduction of [t] to weak head normal form is a sequence of steps, each
   evaluated further, and its equation is built as the sequence unwinds.
   The evaluator keeps the frames of that sequence on a list of its own
   rather than on the stack, so that a computation of many steps needs no
   more stack than one of a few. *)
type frame =
  | Remember of thm option Transient_memo.t * term * mark
      (** Record the equation for the term in the memo, retaining it there
          if computing it since the mark cost enough rewrites of its own. *)
  | Then of thm  (** Prefix the step [⊢ t = t'] to the equation for [t']. *)
  | Operands of thm option
      (** Prefix the operands' evaluation to an operation's own step, or
          give the operands' alone where it has none ({!numeric}). *)
  | Or_closed of term
      (** Decide the term as a closed equation where nothing reduced it. *)

(* What the evaluator does next: put a term in weak head normal form,
   reduce it by a step, compute an operation on numerals, or apply the
   first rule of the constant a call calls. *)
and task =
  | Whnf of term
  | Reduce of term
  | Numeric of Evaluation.numerals * term
  | By_rules of term

let rec whnf ?until st t : thm option = evaluate until st [] (Whnf t)

and by_rules ?until st t = evaluate until st [] (By_rules t)

(* Each task either ends in an equation, which the frames then complete,
   or pushes frames and goes on with the next task. *)
and evaluate until st frames task =
  match task with
  | Whnf t ->
      (match t with
       | _ when cutpoint st t || requested_head until t -> unwind st frames None
       | Variable _ | Abstraction _ -> unwind st frames None
       | _ when literal st t -> unwind st frames None
       | Constant _ | Application _ ->
           let memo = match until with
             | Some head ->
                 (match Pattern_heads.find_opt st.exposed head with
                  | Some memo -> memo
                  | None ->
                      let memo = Transient_memo.create ~recent:head_recent ~retained:(retained_count st.limit) () in
                      Pattern_heads.add st.exposed head memo;
                      memo)
             | None -> st.weak in
           match Transient_memo.find_opt memo t with
           | Some r -> st.hits <- st.hits + 1; unwind st frames r
           | None -> evaluate until st (Remember (memo, t, mark st) :: frames) (Reduce t))
  | Reduce t ->
      (match spine t with
       | Abstraction (_, _, _) as head, ((_ :: _) as nodes) ->
           (* A beta redex, with as many arguments as the abstraction has
              binders. *)
           let binders = List.length (fst (strip_abstractions head)) in
           let k = min binders (List.length nodes) in
           let redex = fst (List.nth nodes (k - 1)) in
           charge st;
           st.betas <- st.betas + 1;
           let th = list_beta_conversion redex in
           let th = List.fold_left (fun th (node, _) -> congruent node (Some th) None)
               th (List.filteri (fun i _ -> i >= k) nodes) in
           evaluate until st (Then th :: frames) (Whnf (result redex (Some th)))
       | Constant _, nodes ->
           let frames = Or_closed t :: frames in
           (match st.numerals with
            | Some numerals when Evaluation.numeral_operation numerals t -> evaluate until st frames (Numeric (numerals, t))
            | Some numerals ->
                (match grounded st numerals nodes t with
                 | Some th -> evaluate until st (Then th :: frames) (Numeric (numerals, result t (Some th)))
                 | None -> evaluate until st frames (By_rules t))
            | None -> evaluate until st frames (By_rules t))
       | (Variable _ | Application _ | Abstraction _), _ -> unwind st frames None)
  | Numeric (numerals, t) ->
      (match numeric until st numerals t with
       | `Value r -> unwind st frames r
       | `Rules (operands, t') -> evaluate until st (Operands operands :: frames) (By_rules t'))
  | By_rules t ->
      (match rule_step ?until st t with
       | None -> unwind st frames None
       | Some step -> evaluate until st (Then step :: frames) (Whnf (result t (Some step))))

and unwind st frames r =
  match frames with
  | [] -> r
  | Remember (memo, t, since) :: frames -> record st memo t since r; unwind st frames r
  | Then th :: frames -> unwind st frames (chain (Some th) r)
  | Operands operands :: frames ->
      unwind st frames (match r with Some step -> chain operands (Some step) | None -> operands)
  | Or_closed t :: frames -> unwind st frames (if Option.is_some r then r else closed_equation st t)

(** An equation between closed values at a type with a registered test of
    decidable equality, decided by the test: [l == r] is computed, and where
    it comes to the test's truth or its falsity, the test's law gives
    [⊢ (l = r) = ⊤] or [= ⊥].  Two strings are so compared by the tests of
    lists and of characters, character codes compared as numerals, and not
    by the injectivity of the constructors and of [char_of].  [None] for
    any other term, at a type without a test, for a test whose law is above
    the goal's grade, and where the test does not come to a truth value. *)
and closed_equation st t =
  match as_equation t with
  | Some (left, right) when free_variables left = [] && free_variables right = []
                            && not (List.exists (alpha_equal t) st.deciding) ->
      (match st.env.equality_test (type_of left) with
       | Some test when World.leq (grade test.law) st.goal.bound ->
           st.deciding <- t :: st.deciding;
           Fun.protect ~finally:(fun () -> st.deciding <- List.tl st.deciding) (fun () ->
               decided_equation st test left right)
       | Some _ | None -> None)
  | Some _ | None -> None

and decided_equation st (test : Literal_equality.t) left right =
  let call = make_applications (test.test, [left; right]) in
  let computed = nf st call in
  let value = result call computed in
  let reflects =
    if term_equal value test.truth then Some test.truth_reflects
    else if term_equal value test.falsity then Some test.falsity_reflects
    else None in
  Option.map (fun reflects ->
      charge st;
      (* [reflection (l == r) = (l = r)], and [reflection (l == r)] is
         [reflection] of the test's value, which reflects [⊤] or [⊥]. *)
      let law = Logic.specialise_list [left; right] test.law in
      let at_value = match computed with
        | Some th -> apply_to_term test.reflection th >> reflects
        | None -> reflects in
      sym law >> at_value) reflects

(** [⊢ t = t'] with [t'] the call [t] with its dictionaries written as the
    instances they are, where one is reached through superclass coercions,
    as a generic law's [0 ≤ x] at a linear ordered ring reaches the order
    of ℤ: the numeral evaluator knows an operation by its instance. Where
    the call with its own dictionaries so grounded is such an operation, its
    literal operands are grounded too, as the ring's [0] is
    ({!grounded_operands}); an operand that is itself an operation is
    grounded when it is reduced. [None] otherwise. Only dictionaries are
    rewritten, each once ({!ground_dictionary}), so neither a call of any
    other operation nor the large values an operation's operands may hold
    are traversed at every reduction. *)
and grounded st numerals nodes t =
  let ground (_, a) = if st.env.algebra.is_class (type_of a) then ground_dictionary st a else None in
  match congruence t (List.rev_map ground nodes) with
  | None -> None
  | Some own ->
      let t' = result t (Some own) in
      if not (Evaluation.numeral_operation numerals t') then None
      else chain (Some own) (grounded_operands st t')

(** An operation on numerals: the operands are evaluated here, and the
    operation on their values by the numeral evaluator.  The evaluator
    answers only with the laws the imports give it, such as the order laws a
    comparison or a Boolean test is decided by; where it cannot certify the
    operation, the equations of the constant decide it, as they do a call the
    evaluator does not know, so that [m == n] at ℕ is the test's own recursion
    wherever the laws of its evaluation are not visible: [`Rules] with the
    operands' equation and the operation on their values, which the caller
    goes on to reduce by its rules, and otherwise the equation, [`Value]. *)
and numeric until st numerals t =
  let operands = descend st t in
  (* A numeral that is meeting [Zero] or [Suc m] is unfolded towards a
     successor; folding the operation back into a literal would only give
     the matcher the numeral it began with. *)
  let value t' = if requested_head until successor_probe then None else Evaluation.numeral_value numerals t' in
  let operands, value = match value (result t operands) with
    | Some _ as known -> operands, known
    | None ->
        match grounded_operands st (result t operands) with
        | None -> operands, None
        | Some grounded ->
            let operands = chain operands (Some grounded) in
            operands, value (result t operands) in
  let t' = result t operands in
  match value with
  | Some value when not (alpha_equal (right_side (conclusion value)) t') ->
      st.numeral_operations <- st.numeral_operations + 1;
      charge st;
      `Value (chain operands (Some value))
  | Some _ -> `Value operands
  | None ->
      let head, nodes = spine t' in
      let name = match head with Constant (c, _) -> c.name | Variable _ | Application _ | Abstraction _ -> "" in
      (* The equations of a class operation, as [x ≤? y], come with the
         instance its dictionary is built from. *)
      register_dictionaries st nodes;
      if rules_for st name = [] then `Value operands
      else begin
        if not (requested_head until successor_probe) then uncertified st name nodes;
        `Rules (operands, t')
      end

(* An operation that the numeral evaluator could not certify on closed
   operands lacks a law it needs, and its own equations compute it instead,
   in unary at the naturals: an exhausted budget names it. *)
and uncertified st name nodes =
  if List.length st.uncertified < uncertified_shown then
    let operands = List.filter (fun (_, a) -> not (st.env.algebra.is_class (type_of a))) nodes in
    match operands with
    | (_, first) :: _ when List.for_all (fun (_, a) -> free_variables a = []) operands ->
        let label = name ^ " at " ^ st.env.algebra.show_type (type_of first) in
        if not (List.mem label st.uncertified) then st.uncertified <- label :: st.uncertified
    | _ -> ()

(** [⊢ t = r] by the first rule of the constant [t] calls that applies, with
    [r] its instance, not yet evaluated. *)
and rule_step ?until st t =
  let head, nodes = spine t in
  (* A cutpoint operation is not unfolded where it is applied either: with
     [f] or [f d] a cutpoint, [f d x] is computed only by the equations the
     caller supplied about [f], never by its own definition. *)
  let operation = Option.is_some st.cutpoints
     && (cutpoint st head || List.exists (fun (prefix, _) -> prefix != t && cutpoint st prefix) nodes) in
  let name, logical = match head with
    | Constant (c, _) -> c.name, (is_logical_symbol c || term_equal head truth_term || term_equal head falsity_term)
    | Variable _ | Application _ | Abstraction _ -> "", true in
  register_dictionaries st nodes;
  (* The logical constants are the simplifier's, applied once the data is
     computed.  The specification of a constant an argument is built by may
     say what this call computes to. *)
  let rules =
    if logical then []
    else if operation then Option.value ~default:[] (Hashtbl.find_opt st.supplied name)
    else begin
      ignore (rules_for st name);
      List.iter (fun (_, a) ->
          if not (cutpoint st a) then match fst (strip_applications a) with
            | Constant ({ name; _ }, _) -> load_specification st name
            | Variable _ | Application _ | Abstraction _ -> ()) nodes;
      Option.value ~default:[] (Hashtbl.find_opt st.rules name)
    end in
  (* A constant matched by name in some rule's patterns is recorded as met
     too: whether it is a value or a function whose equations are out of
     reach is decided only if the computation is stuck. *)
  if rules = [] && nodes <> [] && not logical && not operation && not (List.mem name st.opaque) then
    st.opaque <- name :: st.opaque;
  let observe = List.exists (needs_exposure st) rules in
  let alternatives = if observe then List.filter_map (fun rule ->
      Option.map (fun instance -> instance.patterns) (instance_of rule head)) rules else [] in
  let rec first ~expose = function
    | [] -> None
    (* A completed shortcut may skip the head of this priority pattern, even
       when it reaches a constructor that a later alternative accepts. *)
    | rule :: rest when rule.shortcut && Option.is_some until &&
                        not (requested_head (primary_head until)
                               (right_side rule.equation)) ->
        first ~expose rest
    | rule :: rest ->
        (match apply st ~expose ~alternatives rule head nodes with
         | Some th -> Some th
         | None -> first ~expose rest) in
  (* A stopped operation can fail the rest of an observer's pattern. Only
     after every observer has had its chance do ordinary forcing again;
     this preserves lazy constructor cases without descending unused args. *)
  if observe then
    match first ~expose:true rules with
    | Some step -> Some step
    | None -> first ~expose:false rules
  else first ~expose:false rules

(** [⊢ v = r] for a numeral value [v] that a constructor pattern meets, by
    its own equations, as [numeral (Bit0 n) = numeral n + numeral n], the
    instance's definition of [0] or that of negation, and then by the
    equations of the operation they give, which force its numeral
    arguments in turn.  The numeral evaluator would fold
    [numeral n + numeral n] back into [v]; an operation without equations
    of its own leaves [v] unmet.  With [until] the constructors a pattern
    meets, the unfolding stops at the first of them, and no operation on
    the way is folded back into a literal.  An unfolding that evaluation
    folds back into [v] itself meets nothing, and leaves [v] unmet rather
    than unfolded again. *)
and unfold_literal ?until st value =
  let heads = Option.value until ~default:[] in
  let memo = match Pattern_heads.find_opt st.unfolded heads with
    | Some memo -> memo
    | None ->
        let memo = Transient_memo.create ~recent:head_recent ~retained:(retained_count st.limit) () in
        Pattern_heads.add st.unfolded heads memo;
        memo in
  match Transient_memo.find_opt memo value with
  | Some r -> st.hits <- st.hits + 1; r
  | None ->
      let since = mark st in
      let r = unfold_literal_once ?until st value in
      record st memo value since r;
      r

and unfold_literal_once ?until st value =
  match rule_step ?until st value with
  | None -> None
  | Some step ->
      let unfolded = result value (Some step) in
      let unfolding = match st.numerals with
        | Some numerals when Evaluation.numeral_operation numerals unfolded && not (literal st unfolded) ->
            Option.map (fun rest -> step >> rest) (by_rules ?until st unfolded)
        | _ -> chain (Some step) (whnf ?until st unfolded) in
      match unfolding with
      | Some th when alpha_equal (result value (Some th)) value -> None
      | unfolding -> unfolding

(** [⊢ t = r] by one rule, where [t] is the call [head a1 … am] with [m]
    at least the arity of the rule: the first [n] arguments are matched, the
    rest applied to the right side. *)
and apply st ~expose ~alternatives rule head nodes =
  let n = rule.arity in
  if List.length nodes < n then None
  else
    match instance_of rule head with
    | None -> None
    | Some instance ->
        (* A step that is refused, as a rule whose instance does not fit the
           call, leaves the rule unused; the refusals of this module itself
           ({!Halted}) and faults go on. *)
        match match_patterns st ~expose ~alternatives instance.patterns (List.filteri (fun i _ -> i < n) (List.map snd nodes)) with
        | exception Mismatch -> None
        | exception Refusal.Refused {origin = Kernel_condition | Not_applicable | Grade_exceeded; _} -> None
        | ths, substitution ->
            let call = if n = 0 then head else fst (List.nth nodes (n - 1)) in
            match
              let equation = discharge st (instantiate_variables substitution instance.equation) in
              let rewritten = Internal_error.expected "a chained equation" (chain (congruence call (List.rev ths)) (Some equation)) in
              List.fold_left (fun th (node, _) -> congruent node (Some th) None)
                rewritten (List.filteri (fun i _ -> i >= n) nodes)
            with
            | exception Unmet -> None
            | exception Refusal.Refused {origin = Kernel_condition | Not_applicable | Grade_exceeded; _} -> None
            | step -> charge st; Some step

(** The equation of a conditional rule's instance with its premises
    discharged, each computed to [⊤] or to an equation of a value with
    itself, as a guard's test [(x == y) = False] comes to [False = False];
    [Unmet] where one computes to anything else, and the rule does not
    apply. *)
and discharge st equation =
  match strip_implications (conclusion equation) with
  | [], _ -> equation
  | premise :: _, _ ->
      let proof = nf st premise in
      let computed = result premise proof in
      let established =
        if term_equal computed truth_term then Logic.truth
        else match as_equation computed with
          | Some (left, right) when alpha_equal left right -> reflexive left
          | Some _ | None -> raise Unmet in
      let holds = match proof with
        | None -> established
        | Some proof -> equality_modus_ponens (sym proof) established in
      discharge st (Logic.modus_ponens equation holds)

(** Match the patterns of a rule against the arguments of a call, evaluating
    an argument to weak head normal form only where a pattern asks for a
    constructor and the argument does not show one.  The arguments as
    evaluated, the equation for each that changed, and the substitution for
    the rule's variables. *)
and match_patterns st ~expose ~alternatives patterns args =
  let n = List.length patterns in
  let forced = Array.of_list args and ths = Array.make n None in
  let binds = ref [] in
  let rec m ~position ~alternatives pat actual : term * thm option =
    match pat with
    | Variable _ ->
        (match List.find_opt (fun (v, _, _) -> term_equal v pat) !binds with
         | None -> binds := (pat, actual, position) :: !binds; (actual, None)
         | Some (_, bound, _) when term_equal bound actual -> (actual, None)
         | Some (_, bound, earlier) ->
             (* A variable repeated in the patterns, as in [x == x]: both
                arguments are evaluated and must agree. *)
             (match position, earlier with
              | Some _, Some j ->
                  let new_th = nf st actual and old_th = nf st bound in
                  let new_value = result actual new_th and old_value = result bound old_th in
                  if alpha_equal new_value old_value then begin
                    forced.(j) <- old_value;
                    ths.(j) <- chain ths.(j) old_th;
                    binds := List.map (fun (v, a, p) -> if term_equal v pat then (v, old_value, p) else (v, a, p)) !binds;
                    (new_value, new_th)
                  end else raise Mismatch
              | _ -> raise Mismatch))
    | _ when cutpoint st actual -> raise Mismatch
    | Abstraction _ -> if alpha_equal pat actual then (actual, None) else raise Mismatch
    | _ when st.env.algebra.is_class (type_of pat) && not (alpha_equal pat actual) -> dictionary pat actual
    | Constant _ | Application _ ->
        let pattern_head, pattern_args = strip_applications pat in
        let constant = match pattern_head with Constant (c, _) -> c | Variable _ | Application _ | Abstraction _ -> raise Mismatch in
        let structural a =
          match strip_applications a with
          | Constant (c, _), actual_args
            when symbol_equal constant c && List.length actual_args = List.length pattern_args ->
              let parts = if not expose then
                  List.map2 (fun p x -> m ~position:None ~alternatives:[] p x) pattern_args actual_args
                else
                  let children = List.filter_map (fun pattern ->
                      match strip_applications pattern with
                      | Constant (c, _), args when symbol_equal constant c -> Some args
                      | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None) alternatives in
                  List.mapi (fun index p ->
                      let alternatives = List.filter_map (fun args -> List.nth_opt args index) children in
                      m ~position:None ~alternatives p (List.nth actual_args index)) pattern_args in
              if List.for_all (fun (_, th) -> Option.is_none th) parts then Some (a, None)
              else
                (* Reuse the exact rebuilt syntax the checked congruence
                   already owns, rather than allocate a second equal spine. *)
                let proof = congruence a (List.rev_map snd parts) in
                Some (result a proof, proof)
          | (Variable _ | Constant _ | Application _ | Abstraction _), _ -> None in
        match structural actual with
        | Some found -> found
        | None ->
            let evaluated =
              if expose then
                let heads = List.fold_left (fun heads pattern ->
                    Work_budget.step ();
                    match fst (strip_applications pattern) with
                    | Constant _ as head when not (List.exists (term_equal head) heads) -> heads @ [head]
                    | Variable _ | Constant _ | Application _ | Abstraction _ -> heads) [pattern_head] alternatives in
                whnf ~until:heads st actual
              else whnf st actual in
            let value = result actual evaluated in
            if cutpoint st value then raise Mismatch;
            match structural value with
            | Some (a', th) -> (a', chain evaluated th)
            | None ->
                (* A numeral meets the patterns [Zero] and [Suc m] by its
                   predecessor, written as a numeral too.  Where the laws
                   relating numerals to [Suc] are not visible, the numeral is
                   unfolded by its own equations, as [numeral (Bit0 n) =
                   numeral n + numeral n], until a constructor shows. *)
                match st.numerals with
                | Some numerals when alpha_equal pat zero_term || Algebra_terms.is_suc pat ->
                    let view = match Evaluation.natural_view numerals value with
                      | Some view -> Some view
                      | None when literal st value ->
                          st.successor_numerals <- true;
                          unfold_literal ~until:successor_heads st value
                      | None -> None in
                    (match view with
                     | Some view ->
                         let successor = right_side (conclusion view) in
                         (match structural successor with
                          | Some (a', th) -> (a', chain evaluated (chain (Some view) th))
                          | None -> raise Mismatch)
                     | None -> raise Mismatch)
                (* A numeral value of another type meets a constructor
                   pattern by its own equations, as [0 : ℚ] meets
                   [fraction p] by the instance's definition of zero, and
                   [-1] by those of negation and of one: it is otherwise a
                   value, which evaluation leaves as it is.  An operation on
                   numerals left unevaluated because an observer pattern
                   names its head, as [lift (x == y)] does [==], meets the
                   other patterns by its value, never by its own equations,
                   which would recurse along the numerals. *)
                | Some numerals when numeral_value st value ->
                    (match Evaluation.numeral_value numerals value with
                     | Some computed when not (alpha_equal (right_side (conclusion computed)) value) ->
                         st.numeral_operations <- st.numeral_operations + 1;
                         charge st;
                         let a', th = m ~position:None ~alternatives pat (right_side (conclusion computed)) in
                         (a', chain evaluated (chain (Some computed) th))
                     | Some _ | None ->
                         match unfold_literal st value with
                         | Some step ->
                             let a', th = m ~position:None ~alternatives pat (result value (Some step)) in
                             (a', chain evaluated (chain (Some step) th))
                         | None -> raise Mismatch)
                | _ -> raise Mismatch
  (* A dictionary is matched up to the coherence of instances, as the
     simplifier matches it: a class-generic equation stated at a subclass,
     as [max x y = (if x ≤? y then y else x)] is at a decidable order,
     carries [max] at the linear order projected from the decidable one,
     and a call carries it at the instance of the type, which is the same
     dictionary once both are normalised. *)
  and dictionary pat actual =
    let dictionaries = st.env.algebra.dictionaries in
    match Dictionary_matching.term_match_opt ~dictionaries [] pat actual with
    | Some (theta, []) ->
        List.iter (fun (value, (variable : var)) ->
            let v = var_term variable in
            match List.find_opt (fun (w, _, _) -> term_equal w v) !binds with
            | None -> binds := (v, value, None) :: !binds
            | Some (_, bound, _) when alpha_equal bound value -> ()
            | Some _ -> raise Mismatch) theta;
        let instance = substitute theta pat in
        (match Rewrite.dictionaries_equal dictionaries actual instance with
         | Some bridge when World.leq (Tactics.support bridge) st.goal.bound -> (instance, Some bridge)
         | _ -> raise Mismatch)
    | _ -> raise Mismatch in
  List.iteri (fun i pat ->
      let alternatives = if expose then
          List.filter_map (fun patterns -> List.nth_opt patterns i) alternatives else [] in
      let a', th = m ~position:(Some i) ~alternatives pat forced.(i) in
      forced.(i) <- a';
      ths.(i) <- chain ths.(i) th) patterns;
  (Array.to_list ths,
   List.map (fun (v, a, _) -> (a, to_variable v)) !binds)

(** Full normal form: the weak head normal form, then the arguments, and the
    head again if evaluating them has let it move. *)
and nf st t : thm option =
  match t with
  | _ when cutpoint st t -> None
  | Variable _ | Abstraction _ -> None
  | _ when literal st t -> ground_literal st t
  | Constant _ | Application _ ->
      match Transient_memo.find_opt st.strong t with
      | Some r -> st.hits <- st.hits + 1; r
      | None ->
          let since = mark st in
          let r = normalise st t in
          record st st.strong t since r;
          r

and normalise st t =
  let first = whnf st t in
  let t1 = result t first in
  let second = descend st t1 in
  match second with
  | None -> first
  | Some _ ->
      let t2 = result t1 second in
      let again = whnf st t2 in
      (match again with
       | None -> chain first second
       | Some _ ->
           let t3 = result t2 again in
           chain (chain first second) (chain again (nf st t3)))

(** The arguments of an application evaluated, except dictionaries, which
    are only written as the instances they reach: a value built at a class,
    as the [0] of a linear ordered field, is then the same value as the one
    written at the instance, the [0] of ℚ.  The body of a quantified
    proposition is evaluated with its binder free, as in the cases
    [∀x y. "%addint" ∈ names] a rule induction leaves; the bodies of other
    abstractions, values in their own right, stay as they are. *)
and descend st t =
  match t with
  | _ when cutpoint st t -> None
  | Application (quantifier, (Abstraction _ as predicate), _) when is_forall t || is_exists t ->
      let v, body = destruct_abstraction predicate in
      (match nf st body with
       | Some th when not (List.exists (is_free_in v) (hypotheses th)) ->
           Some (apply_to_term quantifier (abstraction_congruence v th))
       | Some _ | None -> None)
  | Application (g, a, _) ->
      let rest = descend st g in
      let argument = if st.env.algebra.is_class (type_of a) then ground_dictionary st a else nf st a in
      (match rest, argument with
       | None, None -> None
       | p, q -> Some (congruent t p q))
  | Variable _ | Constant _ | Abstraction _ -> None

(** {1 Entry points} *)

let default_limit = 5_000_000

let make ?(limit = default_limit) ?simplifier_work ?(opaque = []) env goal facts =
  let cutpoints = match opaque with
    | [] -> None
    | values -> let table = Term_table.create 16 in
        List.iter (fun term -> Search_control.step env.algebra.control; Term_table.replace table term ()) values;
        Some table in
  let st = {
    env; goal;
    (* Compute certifies closed arithmetic by the numerals' own laws
       wherever the ancestry registers them. *)
    numerals = Evaluation.numerals ~atoms:env.algebra.simplifier (Algebra_laws.with_ancestry env.algebra) goal;
    rules = Hashtbl.create 64;
    supplied = Hashtbl.create 16;
    loaded = Hashtbl.create 64;
    definitional = Hashtbl.create 64;
    declared = Hashtbl.create 64;
    dictionaries = Term_table.create 16;
    grounded = Term_table.create 16;
    constructors = Hashtbl.create 64;
    exposed = Pattern_heads.create 16;
    unfolded = Pattern_heads.create 4;
    weak = Transient_memo.create ~retained:(retained_count limit) ();
    strong = Transient_memo.create ~retained:(retained_count limit) ();
    cutpoints;
    limit; simplifier_work; started = Unix.gettimeofday ();
    rewrites = 0; claimed = 0; betas = 0; numeral_operations = 0; hits = 0;
    opaque = []; stronger = []; hidden = []; successor_numerals = false; uncertified = []; deciding = [] } in
  List.iter (add_rule st) (rules_from st ~filter:false ~origin:Added facts);
  Hashtbl.iter (Hashtbl.replace st.supplied) st.rules;
  st

let summary st =
  let seconds = Unix.gettimeofday () -. st.started in
  Printf.sprintf "%d certified rewrites (%d beta reductions, %d numeral operations), %d remembered terms reused, %.3fs, %.0f rewrites/s"
    st.rewrites st.betas st.numeral_operations st.hits seconds (float_of_int st.rewrites /. Float.max seconds 1e-6)

(* Nodes by identity: a structural hash would put the copies of one
   structure, which a value built afresh at each occurrence has many of, at
   one place. *)
module Physical_terms = Hashtbl.Make (struct
  type t = term
  let equal = ( == )
  let hash = node_hash
end)

(* A dictionary can have been observed before explicit supplied equations
   eliminated it. Only constants in the remaining, nonopaque syntax can
   justify an unfinished-computation diagnostic. Preserve DAG sharing and
   the caller's cutpoints while bounding this diagnostic traversal. *)
let remaining_constants st value =
  let names = Hashtbl.create 16 and seen = Physical_terms.create 64 in
  let pending = ref [value] and count = ref 0 in
  while !pending <> [] do
    Search_control.step st.env.algebra.control;
    match !pending with
    | [] -> ()
    | value :: rest ->
        pending := rest;
        if not (cutpoint st value || Physical_terms.mem seen value) then begin
          incr count;
          if !count > st.limit then
            Search_control.exceeded "compute: remaining-syntax diagnostics exceed the node limit";
          Physical_terms.add seen value ();
          match value with
          | Constant (symbol, _) -> Hashtbl.replace names symbol.name ()
          | Application (left, right, _) -> pending := left :: right :: !pending
          | Abstraction (binder, right, _) -> pending := var_term binder :: right :: !pending
          | Variable _ -> ()
        end
  done;
  names

(** What a computation says of the constants it could not unfold that
    [present] accepts, each clause beginning ["; "].  The first part is of the
    constants whose equations exist but have a stronger grade than the
    goal's, or, in explicit evaluation, are hidden from it.  The second is of
    those with no equation at all, which a goal with free variables has as a
    matter of course. *)
let opaque_notes st present =
  (* A constant some rule matches by name, as a constructor is matched, is a
     value. *)
  let value name = Hashtbl.mem st.constructors name in
  let absent = List.rev (List.filter (fun name ->
      present name && not (value name) && not (List.mem name st.stronger) && not (List.mem name st.hidden)) st.opaque) in
  let more names shown = if List.length names > shown then Printf.sprintf " and %d more" (List.length names - shown) else "" in
  let missing = match absent with
    | [] -> ""
    | names ->
        let shown = List.filteri (fun i _ -> i < 5) names in
        Printf.sprintf "; no computation equation for %s%s" (String.concat ", " shown) (more names 5) in
  let graded = match List.filter (fun name -> present name && List.mem name st.opaque) (List.rev st.stronger) with
    | [] -> ""
    | names ->
        let shown = List.filteri (fun i _ -> i < 5) names in
        Printf.sprintf "; the equations for %s%s have a grade above the goal's, so they are not used"
          (String.concat ", " shown) (more names 5) in
  (* A constant whose equations the caller supplied is not hidden from it,
     though its own equations are. *)
  let hidden = match List.filter (fun name -> present name && not (Hashtbl.mem st.supplied name)) (List.rev st.hidden) with
    | [] -> ""
    | names ->
        let shown = List.filteri (fun i _ -> i < 5) names in
        Printf.sprintf "; the equations of %s%s are declared where the imports do not make them visible, \
                        and a reflective checker computes only with visible equations and those its \
                        registration exports" (String.concat ", " shown) (more names 5) in
  (graded ^ hidden, missing)

(** What a computation that is stuck says of the constants it could not
    unfold and that remain in its result. *)
let stuck_notes st remaining =
  let names = if st.opaque = [] && st.hidden = [] then None else Some (remaining_constants st remaining) in
  opaque_notes st (fun name -> match names with None -> false | Some names -> Hashtbl.mem names name)

(** [f ()], where a budget it exhausts says what lengthened the computation
    as far as it went: the calls it met whose equations are out of reach,
    which leave conditions and cases stuck for the normal form to descend
    into, numerals unfolded into successors, and the operations on closed
    operands that the numeral evaluator could not certify, for want of a law
    in reach, and that their own equations computed.  The budget is
    spent, so the note is read off what the computation recorded, without
    traversing its result; a note that needs work of its own is dropped.
    A deadline or cancellation that stops [f] leaves the same note on the
    request ({!Search_control.explain_stop}), for the report of the stop. *)
let explaining_exhaustion st f =
  let notes () =
    try
      let blocked, _ = opaque_notes st (fun _ -> true) in
      let numerals =
        if not st.successor_numerals then ""
        else "; numerals met Zero and Suc patterns without the numeral evaluator's view of their predecessors, and were unfolded into successors" in
      let uncertified = match st.uncertified with
        | [] -> ""
        | labels ->
            Printf.sprintf "; the numeral evaluator could not certify %s on closed operands with the laws in reach, \
                            so their own equations computed them" (String.concat ", " (List.rev labels)) in
      blocked ^ numerals ^ uncertified
    with Search_control.Resource_limit _ | Search_control.Cancelled | Refusal.Refused _ | Halted _ -> "" in
  try f () with
  | Search_control.Resource_limit limit when limit.Control_exception.cause <> Control_exception.Memory ->
      raise (Search_control.Resource_limit (Control_exception.extend limit (notes ())))
  (* A deadline or cancellation stops the computation where it is; what it
     met is recorded for the report of the stop. *)
  | Search_control.Cancelled ->
      let backtrace = Printexc.get_raw_backtrace () in
      (match notes () with "" -> () | notes -> Search_control.explain_stop st.env.algebra.control notes);
      Printexc.raise_with_backtrace Search_control.Cancelled backtrace

let conversion ?(allow_unchanged = false) st t =
  let env = st.env in
  let outcome = Fun.protect (fun () ->
      Proof_trace.span Proof_trace.Phase "compute normal form" (fun () ->
          explaining_exhaustion st (fun () -> nf st t))) ~finally:(fun () ->
      let control = env.algebra.control in
      if Search_control.tracing control then Search_control.report control ~engine:"compute" (summary st)) in
  match outcome with
  | None when allow_unchanged ->
      let blocked, _ = stuck_notes st t in
      if blocked <> "" then fail "the computation is stuck%s" blocked;
      reflexive t
  | None -> let blocked, missing = stuck_notes st t in fail "nothing here computes%s%s" blocked missing
  | Some th ->
      let control = env.algebra.control in
      (* A proposition that came to [t = t] is closed by reflexivity here:
         the simplifier would walk the whole of a large normal form to see
         it, and give up first. *)
      let th = match as_equation (right_side (conclusion th)) with
        | Some (left, right) when alpha_equal left right -> th >> Logic.to_equals_truth (reflexive left)
        | _ -> th in
      let value = right_side (conclusion th) in
      (* Truth values need no logical simplification. With cutpoints, leave
         any remaining logical redexes for the caller's controlled transport
         so that the unrestricted simplifier cannot inspect opaque payloads. *)
      let th =
        if Option.is_some st.cutpoints || alpha_equal value truth_term || alpha_equal value falsity_term then th
        else
          let tidy = Proof_trace.span Proof_trace.Phase "compute logical tidy" (fun () ->
            (* The simplifier walks the normal form the rewrites built, so
               it may do as much work as they were allowed. *)
            let work = Option.value st.simplifier_work ~default:st.limit in
            let rules = Simp.configure Simp.basic_ss {Search_control.default with max_steps = work} in
            Simp.simp_conversion (Simp.with_control rules control) value) in
          th >> tidy in
      let value = right_side (conclusion th) in
      if alpha_equal value falsity_term then fail "the goal computes to false";
      (* A computation left unfinished for want of equations it could have
         had says what they need, rather than leaving the goal to explain. *)
      if not (alpha_equal value truth_term) then begin
        match stuck_notes st value with
        | "", _ -> ()
        | blocked, _ -> fail "the computation is stuck%s" blocked
      end;
      th

let compute_conversion ?limit ?opaque env goal facts =
  let st = refusing (fun () -> make ?limit ?opaque env goal facts) in
  fun t -> Mechanism_usage.(note_engine Computation); refusing (fun () -> conversion st t)

let evaluator ?limit ?simplifier_work ?opaque env goal facts =
  {state = refusing (fun () -> make ?limit ?simplifier_work ?opaque env goal facts);
   completed = Memo.create memo_limit; recent = Array.make memo_limit None; next_recent = 0;
   promoted = Memo.create memo_limit; promotion_count = 0; promotion_usage = Quotation_bounds.empty_usage}

let numerals evaluator =
  Search_control.poll evaluator.state.env.algebra.control;
  evaluator.state.numerals

let exhausted evaluator = evaluator.state.rewrites > evaluator.state.limit

let evaluate ?(allow_unchanged = false) evaluator input =
  Mechanism_usage.(note_engine Computation);
  let proof = refusing (fun () -> conversion ~allow_unchanged evaluator.state input) in
  let saved = Some input in
  if Memo.mem evaluator.completed input then
    Memo.replace evaluator.completed input proof
  else begin
    let position = evaluator.next_recent in
    Option.iter (Memo.remove evaluator.completed) evaluator.recent.(position);
    Memo.replace evaluator.completed input proof;
    evaluator.recent.(position) <- saved;
    evaluator.next_recent <- (position + 1) mod memo_limit
  end;
  proof

let decide_equation evaluator (test : Literal_equality.t) left right =
  Mechanism_usage.(note_engine Computation);
  let st = evaluator.state in
  Search_control.poll st.env.algebra.control;
  if free_variables left <> [] || free_variables right <> [] || not (World.leq (grade test.law) st.goal.bound) then None
  else refusing (fun () -> decided_equation st test left right)

let evaluate_head ?(allow_unchanged = false) evaluator input =
  Mechanism_usage.(note_engine Computation);
  refusing @@ fun () ->
  let st = evaluator.state in
  Search_control.step st.env.algebra.control;
  (* A step polls only on a cadence, and a cached head does no further work
     that could notice a cancelled request. Each call is a checkpoint. *)
  Search_control.poll st.env.algebra.control;
  if not (Signature.admits_term st.env.algebra.signature input) then
    fail "the head computation input belongs to another signature";
  let outcome = Proof_trace.span Proof_trace.Phase "compute weak head" (fun () ->
      explaining_exhaustion st (fun () -> whnf st input)) in
  let value = result input outcome in
  (* A constructor's fields deliberately remain computations. Missing-equation
     diagnostics below that head would force the work this interface defers. *)
  let at_value = cutpoint st value || literal st value || match fst (spine value) with
    | Variable _ | Abstraction _ -> true
    | Constant (symbol, _) -> st.env.constructor symbol
    | Application _ -> false in
  let blocked, missing = if at_value then "", "" else stuck_notes st value in
  if blocked <> "" then fail "the computation is stuck%s" blocked;
  let proof = match outcome with
    | Some proof -> proof
    | None when allow_unchanged -> reflexive input
    | None -> fail "nothing here computes%s" missing in
  if alpha_equal value falsity_term then fail "the goal computes to false";
  if not (alpha_equal (left_side (conclusion proof)) input) then
    fail "the head conversion does not start at its original input";
  (* Weak-head results never enter completed/recent/promotion eligibility.
     They still belong to the exact receiving environment and proof frame. *)
  let proof = Proof_state.certify st.env.algebra.signature {st.goal with Tactics.w = conclusion proof}
      ~operation:"compute head" proof in
  if Search_control.tracing st.env.algebra.control then
    Search_control.report st.env.algebra.control ~engine:"compute" (summary st);
  proof

let remember evaluator input =
  refusing @@ fun () ->
  let st = evaluator.state in
  let control = st.env.algebra.control in
  Search_control.poll control;
  Search_control.observe control @@ fun () ->
  let install promotion =
    if not promotion.installed then begin
      let previous = Option.value ~default:[] (Hashtbl.find_opt st.rules promotion.rule.name) in
      if not (List.exists (fun rule -> rule == promotion.rule) previous) then begin
        let updated = promotion.rule :: previous in
        Hashtbl.replace st.rules promotion.rule.name updated
      end;
      promotion.installed <- true
    end in
  match Memo.find_opt evaluator.promoted input with
  | Some promotion -> install promotion
  | None ->
      if Option.is_some st.cutpoints then fail "memo promotion is unavailable with opaque cutpoints";
      if evaluator.promotion_count = memo_limit then
        Search_control.exceeded "compute: more than 128 promoted conversions";
      let proof = match Memo.find_opt evaluator.completed input with
        | Some proof -> proof
        | None -> fail "memo promotion needs a recent successful conversion of this exact input" in
      if context proof <> [] || hypotheses proof <> [] then fail "a promoted conversion must be closed without hypotheses";
      if not (Signature.admits st.env.algebra.signature proof) then fail "a promoted conversion belongs to another signature";
      Tactics.admit "compute memo conversion" st.goal proof;
      let usage =
        try Quotation_bounds.measure ~initial:evaluator.promotion_usage
            ~step:(fun () -> Work_budget.step (); Search_control.step control) [conclusion proof]
        with Quotation_bounds.Limit_exceeded message ->
          Search_control.exceeded ("compute memo conversions: " ^ message) in
      let rule = match verdict st ~filter:false proof with
        | Rule rule -> rule
        | Irrelevant | Refused _ | Stronger _ | Unsupported _ -> fail "the completed conversion is not a closed constant-headed computation rule" in
      let promotion = {rule = {rule with shortcut = true}; installed = false} in
      (* Reserve the bounded entry before installing its rule. If allocation
         fails while replacing a rule bucket, a retry completes this same
         reservation rather than adding an uncharged duplicate. *)
      Memo.add evaluator.promoted input promotion;
      evaluator.promotion_count <- evaluator.promotion_count + 1;
      evaluator.promotion_usage <- usage;
      install promotion

let compute_tactic ?limit ?opaque env facts goal =
  Proof_trace.span Proof_trace.Engine "compute" ~detail:(fun () -> Trace_printing.summary goal.Tactics.w) @@ fun () ->
  (* A kernel refusal that reaches the method is a defect of the evaluator,
     not an answer about the goal, and says so under the method's name. *)
  try Tactics.conv_as "compute" (compute_conversion ?limit ?opaque env goal facts) goal with
  | Refusal.Refused {origin = Kernel_condition; reason} ->
      Refusal.refuse_as Fault ("compute: internal inference failed: " ^ reason)
