(* The superposition prover: the term order, the calculus, and what a
   refutation records in the grade. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Prelude.Nat"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

(* Every clause the calculus tests derive is checked against its theorem, so
   a literal quietly discharged by an inference is caught where it happens. *)
module Clause = struct
  include Clause
  let checked c = verify c; c
  let of_thm variables types th = checked (of_thm variables types th)
  let instantiate substitution c = checked (instantiate substitution c)
  let rename ?avoid_types variables c = let c, substitution = rename ?avoid_types variables c in checked c, substitution
  let resolve order c l d m = Option.map checked (resolve order c l d m)
  let factor c l m = Option.map checked (factor c l m)
  let eq_resolve c l = Option.map checked (eq_resolve c l)
  let superpose order c l d m positions = List.map checked (superpose order c l d m positions)
  let eq_factor c l m = List.map checked (eq_factor c l m)
  let inferences order ?step ?fixed c d = List.map checked (inferences order ?step ?fixed c d)
end

(* A derived clause rests on its literals and on the formulae its premises
   were stated in, and on nothing else: a hypothesis beyond those is a
   literal the clause has lost while its derivation still depends on it. *)
let rests_on sources c =
  let th = Clause.theorem c in
  let literal h = List.exists (fun l -> alpha_equal (Clause.hypothesis l) h) (Clause.literals c) in
  List.for_all (fun h -> literal h || List.exists (alpha_equal h) sources) (hypotheses th)

(* A clause whose derivation must never be built. *)
let unforced vars type_variables terms =
  Clause.make vars type_variables (List.map Clause.literal_of_term terms)
    (lazy (failwith "the derivation was forced"))

let tm s = Parser.parse_term ~scope:set_scope (Environment.syntax environment) s

let n = make_variable ("n", nat_type)

let m = make_variable ("m", nat_type)

let prop s = Parser.parse_prop ~scope:set_scope (Environment.syntax environment) s

(* A clause from an assumed universal, specialised at a variable the
   inferences may instantiate.  The assumption itself stays closed, so a
   substitution reaches the literals without disturbing what they rest on. *)
let universal text v =
  Clause.of_thm [ v ] [] (Logic.specialise v (Conversion.assumption (prop text)))

let closed text = Clause.of_thm [] [] (Conversion.assumption (prop text))

let () =
  run "direct resolution observes cancellation during kernel work" (fun () ->
      let cancelled = ref false and completed = ref false in
      let trace _ =
        cancelled := true;
        for _ = 1 to 200 do Work_budget.step () done;
        completed := true in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled); trace = Some trace} in
      let outcome = match Tactics.prove ~bound:(World.classical) (prop "(p:prop) ⇒ p") (Resolution.resolution ~control []) with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      check (Printf.sprintf "kernel work is interrupted before the callback completes (cancelled=%b completed=%b)" outcome !completed)
        (outcome && not !completed));
  run "clause occurs checks respect binders and prior substitutions" (fun () ->
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      let p = make_variable ("p", prop_type) in
      let bound_only = make_application (make_abstraction (x, x), p) in
      let substitution = Clause.unify [x] [] x bound_only in
      check "a bound occurrence is not a cyclic substitution" (Option.is_some substitution);
      let clause = Clause.of_thm [x] [] (Conversion.assumption x) in
      let instance = Clause.instantiate (Option.get substitution) clause in
      check "the substituted clause reconstructs with the bound occurrence intact"
        (List.exists (alpha_equal bound_only) (Clause.terms instance)
         && alpha_equal (conclusion (Clause.theorem instance)) falsity_term);
      let free_occurrence = make_application (make_abstraction (y, x), p) in
      check "a free occurrence under a binder is still cyclic"
        (Option.is_none (Clause.unify [x] [] x free_occurrence));
      let prior = make_conjunction (y, x) in
      let exposed = make_conjunction (x, make_application (make_abstraction (x, y), p)) in
      check "earlier substitutions cannot hide a free occurrence behind capture"
        (Option.is_none (Clause.unify [x; y] [] prior exposed)));
  run "subsumption is selective, bounded and charged without an observation wrapper" (fun () ->
      let count = 10 in
      let xs = List.init count (fun i -> make_variable (Printf.sprintf "x%02d" i, nat_type)) in
      let values = List.init count (fun i -> make_variable (Printf.sprintf "a%02d" i, nat_type)) in
      let p = make_variable ("P", make_function_type (nat_type, prop_type)) in
      let q = make_variable ("Q", List.fold_right (fun _ ty -> make_function_type (nat_type, ty)) xs prop_type) in
      let clause variables arguments tuple =
        unforced variables [] (List.map (fun x -> make_application (p, x)) arguments @ [make_applications (q, tuple)]) in
      let general = clause xs xs xs in
      let last = List.hd (List.rev values) in
      let instance = clause [] values (List.init count (fun _ -> last)) in
      check "canonical ordering retains every flexible unary literal before the tuple"
        (List.length (Clause.literals general) = count + 1
         && Kernel.alpha_equal (List.hd (List.rev (Clause.terms general))) (make_applications (q, xs)));
      let attempts = ref 0 in
      check "the restrictive tuple settles all variables before unary enumeration"
        (Clause.subsumes ~step:(fun () -> incr attempts) general instance && !attempts < 300);
      attempts := 0;
      check "the local heuristic cap safely keeps a redundant clause"
        (not (Clause.subsumes ~limit:5 ~step:(fun () -> incr attempts) general instance) && !attempts = 5);
      let control = Search_control.start {Search_control.default with max_steps = 5} in
      check "the shared budget escapes instead of looking like a failed match"
        (try ignore (Clause.subsumes ~step:(fun () -> Search_control.step control) general instance); false
         with Search_control.Resource_limit _ -> Search_control.used control = 5);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let tick () = Search_control.step control; if Search_control.used control = 5 then cancelled := true in
      check "cancellation during prefiltering escapes directly"
        (try ignore (Clause.subsumes ~step:tick general instance); false with Search_control.Cancelled -> true);
      let source = make_iterated_forall (xs, make_disjunctions (Clause.terms general)) in
      let target = make_disjunctions (Clause.terms instance) in
      let goal = Tactics.mk_goal ~bound:(World.classical)
          ~ctx:(variable_set (free_variables source @ free_variables target @ [pv])) pv in
      let goal = {goal with asl = ["general", Conversion.assumption source; "instance", Conversion.assumption target]} in
      let control = Search_control.start {Search_control.default with max_steps = 50} in
      check "the direct resolution entry charges subsumption to its own control"
        (try ignore (Resolution.resolution ~control [] goal); false
         with Search_control.Resource_limit _ -> Search_control.used control = 50);
      invalid_with "a malformed heuristic limit is refused" "clause subsumption limit must be positive"
        (fun () -> Clause.subsumes ~limit:0 general instance));
  run "the subsumption index keeps what asking every active clause keeps, asking fewer" (fun () ->
      let predicates = List.init 12 (fun i -> make_variable (Printf.sprintf "P%02d" i, make_function_type (nat_type, prop_type))) in
      let values = List.init 6 (fun i -> make_variable (Printf.sprintf "a%02d" i, nat_type)) in
      let x = make_variable ("x", nat_type) and flexible = make_variable ("F", make_function_type (nat_type, prop_type)) in
      let at p v = make_application (p, v) in
      let next i = List.nth predicates ((i + 1) mod List.length predicates) in
      (* Specific clauses first, then the general ones that subsume them, then
         more specific ones they subsume as they arrive; a clause whose head
         its own variable instantiates, and negative literals, besides. *)
      let specific = List.concat (List.mapi (fun i p -> List.mapi (fun j v ->
          if j mod 2 = 0 then unforced [] [] [at p v; at (next i) v]
          else unforced [] [] [make_negation (at p v); at (next i) v]) values) predicates) in
      let general = List.mapi (fun i p ->
          if i mod 3 = 0 then unforced [x] [] [at p x] else unforced [x] [] [make_negation (at p x); at (next i) x]) predicates in
      let late = List.concat_map (fun p -> List.map (fun v -> unforced [] [] [at p v]) values) predicates in
      let stream = specific @ general @ late @ [unforced [flexible] [] [at flexible (List.hd values)]] @ specific in
      let calls = ref 0 in
      let subsumes c d = incr calls; Clause.subsumes c d in
      (* The given-clause loop's bookkeeping, asking every active clause. *)
      let every = List.fold_left (fun active c ->
          if List.exists (fun a -> subsumes a c) active then active
          else c :: List.filter (fun a -> not (subsumes c a)) active) [] stream in
      let asked_every = !calls in
      calls := 0;
      let index = Clause.Index.create () in
      List.iter (fun c ->
          if not (Clause.Index.subsumed index ~subsumes c) then (
            Clause.Index.remove_subsumed index ~subsumes c;
            Clause.Index.add index c)) stream;
      let asked_index = !calls in
      check "the same clauses are kept, in the same order"
        (List.equal ( == ) every (Clause.Index.clauses index));
      check "some clauses were subsumed on arrival and some removed later"
        (List.length every < List.length stream - List.length specific
         && not (List.exists (fun c -> List.memq c every) specific));
      check (Printf.sprintf "the index asks %d subsumption questions where asking every clause asks %d" asked_index asked_every)
        (asked_index * 4 < asked_every));
  run "inference prefiltering and positions share the request budget" (fun () ->
      let p = make_variable ("P", make_function_type (nat_type, prop_type))
      and q = make_variable ("Q", make_function_type (nat_type, prop_type)) in
      let values = List.init 20 (fun i -> make_variable ("a" ^ string_of_int i, nat_type)) in
      let positive = unforced [] [] (List.map (fun x -> make_application (p, x)) values) in
      let negative = unforced [] [] (List.map (fun x -> make_negation (make_application (q, x))) values) in
      let order = Order.make ~fixed:[p; q] (Clause.terms positive @ Clause.terms negative) in
      let control = Search_control.start {Search_control.default with max_steps = 5} in
      check "unsuccessful literal pairs consume the shared budget"
        (try ignore (Clause.inferences order ~step:(fun () -> Search_control.step control) positive negative); false
         with Search_control.Resource_limit _ -> Search_control.used control = 5);
      let cancelled = ref false and visits = ref 0 in
      (* Steps poll on a cadence unless asked otherwise; this asserts the very
         step after the cancellation, so it asks for every step. *)
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let step () = Search_control.step control; incr visits; if !visits = 5 then cancelled := true in
      let nested = List.fold_left (fun term _ -> make_successor term) zero_term values in
      check "cancellation interrupts position enumeration"
        (try ignore (Clause.positions ~step nested); false with Search_control.Cancelled -> !visits = 5));
  run "clauses stand on their theorems" (fun () ->
      let c = closed "(p:prop) ∨ q" in
      check "a disjunction becomes one literal for each disjunct" (List.length (Clause.literals c) = 2);
      check "whose denials are the theorem's hypotheses, and whose conclusion is ⊥"
        (let th = Clause.theorem c in
         alpha_equal (conclusion th) falsity_term
         && List.for_all (fun l -> List.exists (alpha_equal (Clause.hypothesis l)) (hypotheses th)) (Clause.literals c));
      check "and the derivation asks for nothing classical" (is_constructive (Clause.theorem c));
      let neg = closed "¬(p:prop)" in
      check "a negated atom is one negative literal"
        (match Clause.literals neg with [ l ] -> (not l.Clause.sign) && alpha_equal l.Clause.atom pv | _ -> false));
  run "clause weights do not overflow on shared terms" (fun () ->
      let binary = make_variable ("f", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let shared = List.fold_left (fun term _ -> make_applications (binary, [term; term])) pv (List.init 100 Fun.id) in
      let clause = unforced [] [] [shared] in
      check "an unrepresentable occurrence count saturates" (Clause.weight clause = max_int));
  run "the calculus" (fun () ->
      let order = Order.make [ tm "(P:nat → prop) (Suc n)"; tm "(Q:nat → prop) n"; tm "Zero" ] in
      let one = List.hd in
      (* A unit clause against its own denial: the empty clause, and with it
         the refutation the whole search exists to reach. *)
      let fact = universal "∀k. (P:nat → prop) k" n in
      let denial = closed "¬(P:nat → prop) Zero" in
      let empty = Clause.resolve order fact (one (Clause.literals fact)) denial (one (Clause.literals denial)) in
      check "resolving a unit clause with its denial closes the clause set"
        (match empty with Some e -> Clause.is_empty e | None -> false);
      check "and the refutation it carries is constructive"
        (match empty with
        | Some e -> alpha_equal (conclusion (Clause.theorem e)) falsity_term && is_constructive (Clause.theorem e)
        | None -> false);
      check "resting on the two formulae it came from, and nothing else"
        (match empty with
        | Some e ->
            List.length (hypotheses (Clause.theorem e)) = 2
            && List.exists (alpha_equal (prop "∀k. (P:nat → prop) k")) (hypotheses (Clause.theorem e))
        | None -> false);
      (* Unification does the work here: the clause is about every [k]. *)
      let mixed = universal "∀k. (P:nat → prop) (Suc k) ∨ (Q:nat → prop) k" n in
      let denial = closed "¬(P:nat → prop) (Suc Zero)" in
      let big = List.find (fun l -> not (alpha_equal l.Clause.atom (tm "(Q:nat → prop) n"))) (Clause.literals mixed) in
      let step = Clause.resolve order mixed big denial (one (Clause.literals denial)) in
      check "resolution instantiates the clause it uses"
        (match step with
        | Some r -> ( match Clause.literals r with [ l ] -> alpha_equal l.Clause.atom (tm "(Q:nat → prop) Zero") | _ -> false)
        | None -> false);
      (* The surviving literal is denied among the hypotheses, and what is
         left over is the two formulae the clauses came from.  Note that one
         of those is [¬P (Suc Zero)], which is also the hypothesis the
         resolution discharged: discharging it against the denial's own
         theorem puts it straight back, so a clause's literals are never
         simply its theorem's hypotheses. *)
      check "the surviving literal is denied, over the formulae it rests on"
        (match step with
        | Some r ->
            let hs = hypotheses (Clause.theorem r) in
            List.length hs = 3
            && List.exists (alpha_equal (prop "¬(Q:nat → prop) Zero")) hs
            && List.exists (alpha_equal (prop "∀k. (P:nat → prop) (Suc k) ∨ (Q:nat → prop) k")) hs
        | None -> false);
      let pair = universal "∀k. (P:nat → prop) k ∨ (P:nat → prop) Zero" n in
      check "factoring merges two literals into one"
        (match Clause.literals pair with
        | [ a; b ] -> (
            match Clause.factor pair a b with Some f -> List.length (Clause.literals f) = 1 | None -> false)
        | _ -> false);
      let guarded = universal "∀k. ¬(k = Zero) ∨ (Q:nat → prop) k" n in
      let equation = List.find (fun l -> not l.Clause.sign) (Clause.literals guarded) in
      check "equality resolution discharges a denied equation against reflexivity"
        (match Clause.eq_resolve guarded equation with
        | Some r -> (
            is_constructive (Clause.theorem r)
            && match Clause.literals r with [ l ] -> alpha_equal l.Clause.atom (tm "(Q:nat → prop) Zero") | _ -> false)
        | None -> false);
      (* [Suc Zero] outweighs [Zero], so the equation may only be used to
         make the term smaller, and the other orientation is refused. *)
      let equation = closed "Suc Zero = Zero" in
      let holds = closed "(P:nat → prop) (Suc Zero)" in
      let rewritten =
        Clause.superpose order equation (one (Clause.literals equation)) holds (one (Clause.literals holds)) [ 1 ]
      in
      check "superposition rewrites under a predicate, in one direction only"
        (match rewritten with
        | [ r ] -> ( match Clause.literals r with [ l ] -> alpha_equal l.Clause.atom (tm "(P:nat → prop) Zero") | _ -> false)
        | _ -> false);
      check "and the congruence it builds asks for nothing classical"
        (match rewritten with [ r ] -> is_constructive (Clause.theorem r) | _ -> false);
      check "the clause it leaves denies what it rewrote to"
        (match rewritten with
        | [ r ] -> List.exists (alpha_equal (prop "¬(P:nat → prop) Zero")) (hypotheses (Clause.theorem r))
        | _ -> false);
      (* Only the whole application is offered: its head and its argument
         are both variables, and rewriting at a variable is neither needed
         nor affordable. *)
      check "a position holding a variable is never offered"
        (Clause.positions (tm "(P:nat → prop) n") = [ [] ]);
      let alternatives = universal "∀k. k = Zero ∨ k = Suc Zero" n in
      let side text = List.find (fun l -> alpha_equal l.Clause.atom (prop text)) (Clause.literals alternatives) in
      check "equality factoring denies the difference of two right sides"
        (List.exists
           (fun r ->
             is_constructive (Clause.theorem r)
             && List.exists
                  (fun l -> (not l.Clause.sign) && alpha_equal l.Clause.atom (prop "Zero = Suc Zero"))
                  (Clause.literals r))
           (Clause.eq_factor alternatives (side "n = Zero") (side "n = Suc Zero")));
      check "a clause holding a literal and its denial says nothing"
        (Clause.tautology (closed "(p:prop) ∨ ¬p"));
      check "and one is not called a tautology for less" (not (Clause.tautology (closed "(p:prop) ∨ q")));
      (* Subsumption is one-way: the general clause swallows the instance,
         and a clause never swallows one saying less than it does. *)
      let general = universal "∀k. (P:nat → prop) k" n in
      let instance = closed "(P:nat → prop) Zero" in
      check "a general clause subsumes its own instance" (Clause.subsumes general instance);
      check "and the instance does not subsume the general clause"
        (not (Clause.subsumes instance general));
      check "a clause subsumes one holding more literals"
        (Clause.subsumes instance (closed "(P:nat → prop) Zero ∨ (Q:nat → prop) Zero"));
      check "but not one that merely resembles it"
        (not (Clause.subsumes instance (closed "(Q:nat → prop) Zero"))));
  run "polymorphic substitutions compose through terms and kernel derivations" (fun () ->
      let a = make_type_variable "alpha" and b = make_type_variable "beta" in
      let x = make_variable ("x", a) and y = make_variable ("y", b) in
      let zero = tm "Zero" in
      let pair = make_variable ("pair", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let two first second = make_applications (pair, [first; second]) in
      let xx = make_equation (x, x) and yy = make_equation (y, y) and zz = make_equation (zero, zero) in
      let left = two xx yy and right = two yy zz in
      let subst = match Clause.unify [x; y] [a; b] left right with
        | Some subst -> subst | None -> failwith "expected chained polymorphic unification" in
      let instance term = Clause.instantiate subst (Clause.of_thm [x; y] [a; b] (Conversion.assumption term)) in
      let lhs = instance left and rhs = instance right in
      let expected = two zz zz in
      check "both sides have the same fully instantiated literal"
        (List.equal term_equal (Clause.terms lhs) [expected] && List.equal term_equal (Clause.terms rhs) [expected]);
      List.iter (fun (side, c) ->
          let theorem = Clause.theorem c in
          check ("the kernel proof of the " ^ side ^ " side has the instantiated source assumption and denial")
            (List.exists (alpha_equal expected) (hypotheses theorem)
             && List.exists (alpha_equal (make_negation expected)) (hypotheses theorem)
             && alpha_equal (conclusion theorem) falsity_term && is_constructive theorem);
          check ("ground substitutions leave no flexible variables on the " ^ side ^ " side") (List.is_empty (Clause.variables c)))
        ["left", lhs; "right", rhs];
      (* A type range can itself contain a variable which is bound later. *)
      let f = make_variable ("f", make_function_type (b, b)) in
      let id = make_abstraction (n, n) in
      let left = two xx (make_equation (f, f)) and right = two (make_equation (f, f)) (make_equation (id, id)) in
      let subst = match Clause.unify [x; f] [a; b] left right with
        | Some subst -> subst | None -> failwith "expected nested type substitution" in
      let c = Clause.instantiate subst (Clause.of_thm [x; f] [a; b] (Conversion.assumption left)) in
      check "composition descends into type constructors"
        (List.equal term_equal (Clause.terms c) [two (make_equation (id, id)) (make_equation (id, id))]);
      ignore (Clause.theorem c));
  run "type instantiation retains flexible variables but never generalises rigid replacements" (fun () ->
      let a = make_type_variable "alpha" in
      let x = make_variable ("x", a) and y = make_variable ("y", a) in
      let zero = tm "Zero" in
      let equation = make_equation (x, y) in
      let poly_head, _ = strip_applications equation and ground_head, _ = strip_applications (make_equation (zero, zero)) in
      let subst = Option.get (Clause.unify [] [a] poly_head ground_head) in
      let c = Clause.instantiate subst (Clause.of_thm [x; y] [a] (Conversion.assumption equation)) in
      check "unbound variables acquire the instantiated type"
        (List.equal term_equal (Clause.variables c) [make_variable ("x", nat_type); make_variable ("y", nat_type)]);
      let negative = Clause.of_thm [] [] (Conversion.assumption (make_negation (make_equation (zero, zero)))) in
      let order = Order.make (Clause.terms c @ Clause.terms negative) in
      let resolved = Clause.resolve order c (List.hd (Clause.literals c)) negative (List.hd (Clause.literals negative)) in
      check "a later resolution can still instantiate them"
        (match resolved with Some c -> Clause.is_empty c && alpha_equal (conclusion (Clause.theorem c)) falsity_term | None -> false);
      let rigid = make_variable ("rigid", nat_type) in
      let subst = Option.get (Clause.unify [x] [a] x rigid) in
      let c = Clause.instantiate subst (Clause.of_thm [x] [a] (Conversion.assumption (make_equation (x, x)))) in
      check "a rigid replacement remains free but not flexible"
        (List.is_empty (Clause.variables c) && List.equal term_equal (Clause.terms c) [make_equation (rigid, rigid)]);
      ignore (Clause.theorem c);
      let same_name = make_variable ("x", nat_type) in
      let subst = Option.get (Clause.unify [x] [a] x same_name) in
      let c = Clause.instantiate subst (Clause.of_thm [x] [a] (Conversion.assumption (make_equation (x, x)))) in
      check "type instantiation alone cannot turn a rigid variable into a flexible one"
        (List.is_empty (Clause.variables c) && List.equal term_equal (Clause.terms c) [make_equation (same_name, same_name)]);
      ignore (Clause.theorem c));
  run "type-induced variable collisions neither loop nor discard constraints" (fun () ->
      let a = make_type_variable "alpha" and b = make_type_variable "beta" in
      let x = make_variable ("x", a) and other_x = make_variable ("x", b) in
      let subst = Option.get (Clause.unify [x; other_x] [a; b] x other_x) in
      let c = Clause.instantiate subst (Clause.of_thm [x] [a] (Conversion.assumption (make_equation (x, x)))) in
      check "a type-induced identity is not a self-binding"
        (List.equal term_equal (Clause.terms c) [make_equation (other_x, other_x)]);
      ignore (Clause.theorem c);
      let r = make_variable ("r", a) and s = make_variable ("s", b) in
      let pair = make_variable ("pair", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let two first second = make_applications (pair, [first; second]) in
      let eq t = make_equation (t, t) in
      let left = two (eq x) (two (eq other_x) (eq x)) in
      let right = two (eq r) (two (eq s) (eq s)) in
      check "merging the types rechecks conflicting earlier bindings of the same name"
        (Clause.unify [x; other_x] [a; b] left right = None);
      let arrow = make_function_type (a, a) in
      check "the type occurs check still rejects recursive types"
        (Clause.unify [x] [a] x (make_variable ("f", arrow)) = None);
      let f = make_variable ("f", make_function_type (a, a)) in
      check "the term occurs check still rejects cyclic replacements"
        (Clause.unify [x] [a] x (make_application (f, x)) = None));
  run "binary clause inferences freshen type parameters, including constant-only occurrences" (fun () ->
      let a = make_type_variable "alpha" and b = make_type_variable "beta" in
      let x = make_variable ("x", a) in
      let positive = Clause.of_thm [x] [a] (Conversion.assumption (make_equation (x, x))) in
      List.iter (fun ty ->
          let f = make_variable ("f", make_function_type (ty, ty)) in
          let negative = Clause.of_thm [f] [ty] (Conversion.assumption (make_negation (make_equation (f, f)))) in
          let order = Order.make (Clause.terms positive @ Clause.terms negative) in
          let result = Clause.resolve order positive (List.hd (Clause.literals positive)) negative (List.hd (Clause.literals negative)) in
          check ("resolution is independent of the other clause's type parameter spelling, as "
                 ^ destruct_type_variable ty)
            (match result with Some c -> Clause.is_empty c && is_constructive (Clause.theorem c) | None -> false)) [a; b];
      let eq_a = fst (strip_applications (make_equation (x, x))) in
      let atom = make_equation (eq_a, eq_a) in
      let c = Clause.of_thm [] [a] (Conversion.assumption atom) in
      let renamed, _ = Clause.rename [atom] c in
      check "a clause with no flexible term variables still freshens its type parameters"
        (not (List.mem a (List.concat_map term_type_variables (Clause.terms renamed))));
      ignore (Clause.theorem renamed);
      let rigid = Clause.of_thm [] [] (Conversion.assumption atom) in
      check "freshening avoids types occurring only in constants during subsumption"
        (Clause.subsumes c rigid);
      check "a rigid target type is not instantiated by subsumption"
        (not (Clause.subsumes rigid (closed "Zero = Zero")));
      let hidden_ty = make_type_variable "alpha'" in
      let hidden = make_variable ("hidden", hidden_ty) in
      let c = Clause.of_thm [] [a] (Conversion.weaken [hidden] (Conversion.assumption atom)) in
      let renamed, _ = Clause.rename [] c in
      check "fresh types also avoid variables present only in the derivation"
        (not (List.mem hidden_ty (List.concat_map term_type_variables (Clause.terms renamed)))
         && List.exists (alpha_equal hidden) (context (Clause.theorem renamed))));
  run "polymorphic superposition and multi-literal subsumption respect clause-local types" (fun () ->
      let a = make_type_variable "alpha" and b = make_type_variable "beta" in
      let x = make_variable ("x", a) and y = make_variable ("y", a) in
      let eq_a = fst (strip_applications (make_equation (x, x))) in
      let always_true = make_abstraction (x, make_abstraction (y, truth_term)) in
      let equation = Clause.of_thm [] [a] (Conversion.assumption (make_equation (eq_a, always_true))) in
      List.iter (fun ty ->
          let f = make_variable ("f", make_function_type (ty, ty)) in
          let into = Clause.of_thm [] [ty] (Conversion.assumption (make_equation (f, f))) in
          let order = Order.make (Clause.terms equation @ Clause.terms into) in
          let results = Clause.superpose order equation (List.hd (Clause.literals equation))
              into (List.hd (Clause.literals into)) [0; 0] in
          check ("superposition has the same result with shared or distinct type parameter names, as "
                 ^ destruct_type_variable ty)
            (match results with
             | [result] ->
                 is_constructive (Clause.theorem result)
                 && (match Clause.terms result with
                     | [term] -> let head, arguments = strip_applications term in
                         is_abstraction head && List.length arguments = 2
                         && alpha_equal (List.hd arguments) (List.nth arguments 1)
                     | _ -> false)
             | _ -> false)) [a; b];
      let general = Clause.of_thm [x; y] [a]
          (Conversion.assumption (make_disjunction (make_equation (x, x), make_negation (make_equation (x, y))))) in
      let f = make_variable ("f", make_function_type (a, a)) and g = make_variable ("g", make_function_type (a, a)) in
      let instance = Clause.of_thm [] []
          (Conversion.assumption (make_disjunction (make_equation (f, f), make_negation (make_equation (f, g))))) in
      check "one substitution matches all literals without changing the target's rigid type"
        (Clause.subsumes general instance);
      let inconsistent = Clause.of_thm [] []
          (Conversion.assumption (make_disjunction (make_equation (g, g), make_negation (make_equation (f, g))))) in
      check "independent matches cannot replace a shared substitution"
        (not (Clause.subsumes general inconsistent)));
  run "the term order" (fun () ->
      let terms = [ tm "Suc n"; tm "Prelude.Nat.pred n"; tm "Suc (Suc Zero)"; tm "Zero"; tm "(f:nat → nat) n" ] in
      let prec = Order.make terms in
      let gt s t = Order.compare prec s t = Order.Gt in
      check "a term is greater than its own subterm" (gt (tm "Suc n") n);
      check "and greater than a term it strictly contains" (gt (tm "Suc (Suc Zero)") (tm "Suc Zero"));
      check "the comparison is antisymmetric" (Order.compare prec (tm "Zero") (tm "Suc Zero") = Order.Lt);
      check "a term equals its own alpha-variant" (Order.compare prec (tm "Suc n") (tm "Suc n") = Order.Eq);
      (* Stability under substitution is what makes the order usable as a
         reduction order: an inference refused on the general terms must stay
         refused on every instance of them. *)
      let instance t = substitute [ (tm "Suc Zero", to_variable n) ] t in
      check "an order between terms survives substitution into them"
        (gt (tm "Suc n") n && gt (instance (tm "Suc n")) (instance n));
      (* Ground terms of the same weight are separated by the precedence
         alone, and that is what makes the order total on them. *)
      check "two ground terms of equal weight are still ordered"
        (match Order.compare prec (tm "Prelude.Nat.pred Zero") (tm "Suc Zero") with
        | Order.Gt | Order.Lt -> true
        | _ -> false);
      check "where two distinct variables are not, since either may become the other"
        (Order.compare prec n m = Order.Un);
      check "nor is a variable ordered against a term that does not hold it"
        (Order.compare prec n (tm "Zero") = Order.Un);
      (* Weight alone would make this one greater.  It is the variable count
         that refuses it, and must: [n] may yet become something enormous. *)
      check "and a heavier term is not greater than a variable it does not hold"
        (Order.compare prec (tm "Suc (Suc Zero)") n = Order.Un);
      (* The fragment the order is over: neither of these belongs to it, and
         the prover must fall back to making every inference rather than
         trusting a judgement that would not be stable. *)
      check "a λ-abstraction is declined rather than guessed at"
        (Order.compare prec (tm "λk:nat. Suc k") (tm "λk:nat. k") = Order.Un);
      check "and so is a variable applied to an argument"
        (Order.compare prec (tm "(f:nat → nat) n") (tm "Suc n") = Order.Un);
      check "the precedence does not depend on the order the problem arrived in"
        (let reversed = Order.make (List.rev terms) in
         Order.compare reversed (tm "Prelude.Nat.pred Zero") (tm "Suc Zero")
         = Order.compare prec (tm "Prelude.Nat.pred Zero") (tm "Suc Zero")));
  run "the term order charges construction and comparison" (fun () ->
      let nested = List.fold_left (fun term _ -> make_successor term) zero_term (List.init 30 Fun.id) in
      let control = Search_control.start {Search_control.default with max_steps = 5} in
      check "precedence construction stops at the shared budget"
        (try ignore (Order.make ~step:(fun () -> Search_control.step control) [nested]); false
         with Search_control.Resource_limit _ -> Search_control.used control = 5);
      let cancelled = ref false and visits = ref 0 in
      (* Steps poll on a cadence unless asked otherwise; this asserts the very
         step after the cancellation, so it asks for every step. *)
      let control = Search_control.worker ~every_step:true (Search_control.start Search_control.default)
          ~cancelled:(fun () -> !cancelled) ~trace:None in
      let step () = Search_control.step control; incr visits; if !visits = 5 then cancelled := true in
      let order = Order.make ~step [zero_term] in
      visits := 0; cancelled := false;
      check "comparison polls while measuring its terms"
        (try ignore (Order.compare order nested zero_term); false with Search_control.Cancelled -> !visits = 5));
  run "a literal the unifier merges with the resolved one is discharged with it" (fun () ->
      (* Resolving [¬R y c] against [R y' y'] makes both clauses' other
         literals, [¬R c c] and [R c c], the very literals resolved upon; the
         kernel's hypotheses are a set, so they are discharged too and the
         result is the empty clause, not one claiming them. *)
      let y = make_variable ("y", nat_type) and y' = make_variable ("y'", nat_type) in
      let negative = Clause.of_thm [ y ] [] (Logic.specialise y (Conversion.assumption (prop "∀y. ¬(R:nat → nat → prop) y c ∨ ¬R y y"))) in
      let positive = Clause.of_thm [ y' ] [] (Logic.specialise y' (Conversion.assumption (prop "∀y. (R:nat → nat → prop) y c ∨ R y y"))) in
      let order = Order.make (Clause.terms negative @ Clause.terms positive) in
      let literal c text = List.find (fun l -> alpha_equal l.Clause.atom (tm text)) (Clause.literals c) in
      match
        Clause.resolve order negative (literal negative "(R:nat → nat → prop) y c") positive
          (literal positive "(R:nat → nat → prop) y' y'")
      with
      | Some e -> check "the result is the empty clause" (Clause.is_empty e && alpha_equal (conclusion (Clause.theorem e)) falsity_term)
      | None -> check "the clauses resolve" false);
  run "equality factoring rests on exactly the literals it claims" (fun () ->
      (* Unifying [x] with [y] also makes the right sides the same, so the
         two equations become one literal.  Denying [Zero = Zero] beside it
         would leave the derivation resting on [¬(y = Zero)], a literal the
         clause no longer claims, and equality resolution would then refute
         a satisfiable clause set. *)
      let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
      let source = prop "∀x y. ¬(P:nat → nat → prop) x y ∨ x = Zero ∨ y = Zero" in
      let c = Clause.of_thm [ x; y ] [] (Logic.specialise y (Logic.specialise x (Conversion.assumption source))) in
      let side text = List.find (fun l -> alpha_equal l.Clause.atom (prop text)) (Clause.literals c) in
      let results = Clause.eq_factor c (side "x = Zero") (side "y = Zero") @ Clause.eq_factor c (side "y = Zero") (side "x = Zero") in
      check "every conclusion rests on its literals and its source alone" (List.for_all (rests_on [ source ]) results);
      check "and none denies a reflexivity"
        (not
           (List.exists
              (fun r ->
                List.exists
                  (fun l -> (not l.Clause.sign) && match Clause.dest_equation l with Some (a, b) -> alpha_equal a b | None -> false)
                  (Clause.literals r))
              results));
      (* [f x] and [f y] unify although one is a left side and the other a
         right side, so the equations must be read both ways round. *)
      let u = make_variable ("u", nat_type) and v = make_variable ("v", nat_type) in
      let source = prop "∀u v. (f:nat → nat) u = c ∨ d = f v" in
      let c = Clause.of_thm [ u; v ] [] (Logic.specialise v (Logic.specialise u (Conversion.assumption source))) in
      let side text = List.find (fun l -> alpha_equal l.Clause.atom (prop text)) (Clause.literals c) in
      let results = Clause.eq_factor c (side "(f:nat → nat) u = c") (side "d = (f:nat → nat) v") in
      check "an equation factors against one written the other way round"
        (List.exists
           (fun r ->
             List.exists
               (fun l ->
                 (not l.Clause.sign)
                 && (alpha_equal l.Clause.atom (prop "(c:nat) = d") || alpha_equal l.Clause.atom (prop "(d:nat) = c")))
               (Clause.literals r))
           results);
      check "and rests on its literals and its source alone" (List.for_all (rests_on [ source ]) results));
  run "a type variable flexible in one clause and rigid in another is renamed apart" (fun () ->
      (* An existential eliminated from a polymorphic theorem fixes its type
         variable, while a sibling clause from the same theorem keeps it
         flexible under the same name.  Unless the flexible one is renamed,
         the unifier would instantiate the rigid type as well. *)
      let a = make_type_variable "α" in
      let x = make_variable ("x", a) and f = make_variable ("f", make_function_type (a, a)) in
      let flexible = Clause.of_thm [ x ] [ a ] (Conversion.assumption (make_equation (x, x))) in
      let denial = make_negation (make_equation (f, f)) in
      let rigid = Clause.of_thm [] [] (Conversion.assumption denial) in
      let order = Order.make (Clause.terms flexible @ Clause.terms rigid) in
      let one c = List.hd (Clause.literals c) in
      List.iter
        (fun (name, result) ->
          check (name ^ ": the clauses resolve to the empty clause")
            (match result with Some e -> Clause.is_empty e | None -> false);
          check (name ^ ": and the rigid clause's formula is untouched")
            (match result with Some e -> List.exists (alpha_equal denial) (hypotheses (Clause.theorem e)) | None -> false))
        [ ("the flexible clause first", Clause.resolve order flexible (one flexible) rigid (one rigid));
          ("the rigid clause first", Clause.resolve order rigid (one rigid) flexible (one flexible));
          ("all inferences at once", List.find_opt Clause.is_empty (Clause.inferences order flexible rigid)) ]);
  run "inferences keep to the selected literal and to first-order positions" (fun () ->
      (* [¬Q Zero ∨ P Zero] has its negative literal selected, and takes
         part in an inference only through it: its [P Zero] is not
         resolved against [¬P Zero] before [Q Zero] is refuted. *)
      let guarded = closed "¬(Q:nat → prop) Zero ∨ (P:nat → prop) Zero" in
      let plain = closed "(P:nat → prop) Zero" in
      let denial = closed "¬(P:nat → prop) Zero" in
      let order = Order.make (Clause.terms guarded @ Clause.terms denial) in
      let positive c = List.find (fun l -> l.Clause.sign) (Clause.literals c) in
      let negative c = List.find (fun l -> not l.Clause.sign) (Clause.literals c) in
      check "a clause with a selected literal is not the positive side of a resolution"
        (Option.is_none (Clause.resolve order guarded (positive guarded) denial (negative denial)));
      check "while a clause with none is"
        (Option.is_some (Clause.resolve order plain (positive plain) denial (negative denial)));
      check "neither the head of an application nor a partial application is a position"
        (Clause.positions (tm "Suc (Suc Zero) = Zero") = [ []; [ 1 ]; [ 0; 1 ]; [ 0; 1; 1 ]; [ 0; 1; 1; 1 ] ]));
  run "deciding subsumption and prefiltering never force a derivation" (fun () ->
      let a = make_type_variable "α" in
      let x = make_variable ("x", a) and f = make_variable ("f", make_function_type (a, a)) in
      let general = unforced [ x ] [ a ] [ make_equation (x, x) ] in
      let instance = unforced [] [] [ make_equation (f, f); prop "(p:prop)" ] in
      check "a polymorphic clause subsumes its instance" (Clause.subsumes general instance);
      check "and not the other way round" (not (Clause.subsumes instance general));
      let p = unforced [] [] [ prop "(P:nat → prop) Zero" ] and q = unforced [] [] [ prop "¬(Q:nat → prop) Zero" ] in
      let order = Order.make (Clause.terms p @ Clause.terms q) in
      check "clauses whose literals are headed apart draw no inference" (List.is_empty (Clause.inferences order p q)));
  run "renaming apart avoids variables hidden in either derivation" (fun () ->
      (* [c1] mentions the rigid [x] in its literal and the rigid [x'] only in
         a hypothesis.  Renaming [c2]'s flexible [x] away from the literals
         alone would choose [x'], and the unifier's [x' := x] would then be
         applied to that hypothesis. *)
      let x = make_variable ("x", nat_type) in
      let hidden = prop "(Q:nat → prop) x'" in
      let rule = prop "(Q:nat → prop) x' ⇒ (P:nat → prop) x" in
      let c1 = Clause.of_thm [] [] (Logic.modus_ponens (Conversion.assumption rule) (Conversion.assumption hidden)) in
      let c2 = Clause.of_thm [ x ] [] (Logic.specialise x (Conversion.assumption (prop "∀z. ¬(P:nat → prop) z"))) in
      let order = Order.make (Clause.terms c1 @ Clause.terms c2) in
      let one c = List.hd (Clause.literals c) in
      let check_refutation name result =
        match result with
        | Some e ->
            let hs = hypotheses (Clause.theorem e) in
            check (name ^ ": the source hypothesis is untouched") (List.exists (alpha_equal hidden) hs);
            check (name ^ ": and nothing was substituted into it")
              (not (List.exists (alpha_equal (prop "(Q:nat → prop) x")) hs))
        | None -> check (name ^ ": the clauses resolve") false
      in
      check_refutation "the flexible clause second" (Clause.resolve order c1 (one c1) c2 (one c2));
      (* The other way round, the first clause's flexible [x] is a rigid
         variable of the second's derivation, so it is the first clause that
         is renamed. *)
      check_refutation "the flexible clause first" (Clause.resolve order c2 (one c2) c1 (one c1)));
  run "a fixed variable is a symbol of the term order" (fun () ->
      let f = make_variable ("f", make_function_type (nat_type, nat_type)) and c = make_variable ("c", nat_type) in
      let terms = [ tm "(f:nat → nat) n"; tm "Suc n"; tm "(c:nat)" ] in
      let prec = Order.make ~fixed:[ f; c ] terms in
      let show = function Order.Lt -> "Lt" | Order.Eq -> "Eq" | Order.Gt -> "Gt" | Order.Un -> "Un" in
      check "an application of a fixed variable is ordered against a constant's"
        (match Order.compare prec (tm "(f:nat → nat) n") (tm "Suc n") with Order.Gt | Order.Lt -> true | _ -> false);
      check "a fixed variable is not a variable the other term must hold"
        (Order.compare prec (tm "Suc (c:nat)") (tm "(c:nat)") = Order.Gt
         && Order.compare prec (tm "Suc (Suc Zero)") (tm "(c:nat)") = Order.Gt);
      check_eq "while one that is not fixed still is" ~show Order.Un
        (Order.compare prec (tm "Suc (Suc Zero)") n);
      check_eq "and a variable that is not fixed still may not head an application" ~show Order.Un
        (Order.compare (Order.make terms) (tm "(f:nat → nat) n") (tm "Suc n")));
  run "the term order separates type instances" (fun () ->
      (* One polymorphic constant at two ground types is two symbols: [Eq]
         is alpha-equivalence and nothing coarser. *)
      let nil_nat = tm "(∅:set nat)" and nil_prop = tm "(∅:set prop)" in
      let prec = Order.make [ nil_nat; nil_prop ] in
      let show = function Order.Lt -> "Lt" | Order.Eq -> "Eq" | Order.Gt -> "Gt" | Order.Un -> "Un" in
      let forwards = Order.compare prec nil_nat nil_prop and backwards = Order.compare prec nil_prop nil_nat in
      check (Printf.sprintf "two ground instances are ordered, not equal (%s)" (show forwards))
        (forwards = Order.Gt || forwards = Order.Lt);
      check_eq "and antisymmetrically" ~show
        (match forwards with Order.Gt -> Order.Lt | Order.Lt -> Order.Gt | other -> other) backwards;
      let eq_nat = tm "(Zero = Zero)" and eq_prop = tm "(⊤ = ⊤)" in
      let prec = Order.make [ eq_nat; eq_prop ] in
      check "equations at different types are ordered too"
        (match Order.compare prec eq_nat eq_prop with Order.Gt | Order.Lt -> true | _ -> false);
      (* A type variable may yet become the other type, so ordering the two
         now would not survive the type substitution. *)
      check_eq "an instance with a type variable is left unordered" ~show Order.Un
        (Order.compare prec (tm "(∅:set α)") nil_nat);
      check_eq "and an instance equals itself" ~show Order.Eq
        (Order.compare prec (tm "(∅:set α)") (tm "(∅:set α)"));
      (* A rigid type variable is never substituted, so it is a type
         constant like any other, and the instances it tells apart stay
         ordered under every substitution the search can make. *)
      let alpha = make_type_variable "α" and beta = make_type_variable "β" in
      let rigid = Order.compare prec ~flexible_types:[] (tm "(∅:set α)") nil_nat in
      check (Printf.sprintf "an instance at a rigid type variable is ordered (%s)" (show rigid))
        (rigid = Order.Gt || rigid = Order.Lt);
      check_eq "antisymmetrically" ~show
        (match rigid with Order.Gt -> Order.Lt | Order.Lt -> Order.Gt | other -> other)
        (Order.compare prec ~flexible_types:[] nil_nat (tm "(∅:set α)"));
      check "two rigid type variables are ordered apart"
        (match Order.compare prec ~flexible_types:[] (tm "(∅:set α)") (tm "(∅:set β)") with
         | Order.Gt | Order.Lt -> true | _ -> false);
      check_eq "while one that is flexible still is not" ~show Order.Un
        (Order.compare prec ~flexible_types:[ beta ] (tm "(∅:set α)") (tm "(∅:set β)"));
      check_eq "nor is an instance at a flexible type variable" ~show Order.Un
        (Order.compare prec ~flexible_types:[ alpha ] (tm "(∅:set α)") nil_nat));
  (* The prover itself.  The calculus above is checked at every inference;
     from here on the kernel's own final checks are what vouch for a proof. *)
  let classical = World.classical and choice = World.choice in
  let res ?(bound = classical) ?limits ?control ?(ths = []) text =
    Tactics.prove ~bound (prop text) (Resolution.resolution ?limits ?control ths)
  in
  run "the prover fails cleanly on non-theorems" (fun () ->
      List.iter
        (fun (text, expected) -> refused_with text expected (fun () -> res text))
        [ ("(p:prop) ⇒ q", "resolution: no proof found; the clause set is saturated");
          ("(a:nat) = b ⇒ a = c", "resolution: no proof found; the clause set is saturated");
          (* [b] and [c] are of a type of their own, which [x] does not range over. *)
          ("(∀x:nat. x = a) ⇒ b = c", "resolution: no proof found; the clause set is saturated");
          (* The drinker's paradox needs an element of the type. *)
          ("∃x:α. P x ⇒ (∀y:α. P y)", "resolution: the refutation needs an element of type α, which may be empty") ];
      check "while with an element of the type in scope it is a theorem"
        (at World.classical (res "(k:nat) = k ⇒ ∃x:nat. P x ⇒ (∀y:nat. P y)")));
  run "the grade records the reasoning" (fun () ->
      refused_with "the method is refused under a constructive bound"
        "resolution: grade C exceeds the goal's grade I"
        (fun () -> res ~bound:World.intuitionistic "(p:prop) ∨ ¬p");
      check "a goal ending in a denial is refuted without a classical step"
        (is_constructive (res "(∃x:α. P x) ⇒ ¬(∀x. ¬P x)"));
      check "a refutation's classical step gives way to an intuitionistic proof from the same facts"
        (is_constructive (res "(∀x:α. P x ⇒ Q x) ⇒ P a ⇒ Q a"));
      check "even beside a classical fact it was offered and did not use"
        (let r = prop "(r:prop)" in
         let denied = make_negation (make_negation r) in
         (* ⊢ ¬¬r ⇒ r, at C: a fact the goal has no use for. *)
         let stable = Logic.discharge denied (Schemas.reductio r
             (Logic.modus_ponens (Logic.not_elim (Conversion.assumption denied)) (Conversion.assumption (make_negation r)))) in
         is_constructive (res ~ths:[ stable ] "(∀x:α. P x ⇒ Q x) ⇒ P a ⇒ Q a"));
      check "while a goal that needs the excluded middle keeps it"
        (at World.classical (res "((p:prop) ⇒ q) ∨ (q ⇒ p)"));
      (* A Skolem function is choice, at [Ch], and taken only where the
         bound admits it; below that the clause needing it is left out. *)
      let skolem = "(∀x:α. ∃y:β. R x y) ⇒ (∀x. ∃y. R x y)" in
      refused_with "a Skolem function is not taken under a classical bound"
        "resolution: no proof found; the clause set is saturated (1 clauses were left out)"
        (fun () -> res skolem);
      check "and is taken, and recorded, where the bound admits choice"
        (World.equal (grade (res ~bound:choice "(∀x:α. ∃y:β. R x y) ⇒ (∀x. ∃y. R x y ∧ ((q:prop) ∨ ¬q))")) choice);
      check "though not kept where the goal has an intuitionistic proof"
        (is_constructive (res ~bound:choice skolem));
      check "an unused Skolem function costs nothing"
        (at World.classical (res ~bound:choice "(∀x:α. ∃y:β. R x y) ⇒ (p:prop) ∨ ¬p")));
  run "the prover's budgets" (fun () ->
      let induction = "(∀x:nat. P x ⇒ P (Suc x)) ⇒ P Zero ⇒ P a" in
      refused_with "the given-clause budget ends the search as an ordinary failure"
        "resolution: no proof found within the budget of 20 given clauses"
        (fun () -> res ~limits:{ Resolution.given = 20; retained = 5000 } induction);
      refused_with "and so does the budget of kept clauses"
        "resolution: no proof found within the budget of 3 kept clauses"
        (fun () -> res ~limits:{ Resolution.given = 300; retained = 3 } induction);
      refused_with "while a formula making more clauses than may be kept is too big to clausify"
        "resolution: clausification made more than the 3 clauses the search may keep"
        (fun () -> res ~limits:{ Resolution.given = 300; retained = 3 } "a ∧ b ∧ c ∧ d ⇒ a");
      let control = Search_control.start { Search_control.default with max_steps = 50 } in
      check "the shared step budget is a resource limit, not a failure"
        (match res ~control induction with
         | _ -> false
         | exception Search_control.Resource_limit _ -> true);
      let polls = ref 0 in
      let control = Search_control.start { Search_control.default with cancelled = (fun () -> incr polls; !polls > 100) } in
      check "and cancellation is polled as the search goes"
        (match res ~control induction with
         | _ -> false
         | exception Search_control.Cancelled -> true));
  run "a wide disjunction is clausified in work near linear in its width" (fun () ->
      (* Rebuilding the clause's proof for each disjunct split off made it
         cubic: four times the width cost fifty times the work. *)
      let wide k =
        let disjunction = String.concat " ∨ " (List.init k (fun i -> Printf.sprintf "(a%d:prop)" i)) in
        snd (Work_budget.measured (fun () -> res (disjunction ^ " ⇒ (b:prop) ⇒ b"))) in
      let narrow = wide 50 and broad = wide 200 in
      check (Printf.sprintf "four times the width costs %d, against %d" broad narrow) (broad < 8 * narrow));
  run "a disjunction of conjunctions is clausified by naming one" (fun () ->
      (* Distributed, the six conjunctions make 2⁶ clauses.  Naming the
         first makes 2⁵ + 2 of them, and the denied goal six more. *)
      let lines = ref [] in
      let control = Search_control.start
          { Search_control.default with trace = Some (fun event -> lines := event.Search_control.message :: !lines) } in
      let theorem =
        res ~control "(a1 ∧ b1) ∨ (a2 ∧ b2) ∨ (a3 ∧ b3) ∨ (a4 ∧ b4) ∨ (a5 ∧ b5) ∨ (a6 ∧ b6) ⇒ a1 ∨ a2 ∨ a3 ∨ a4 ∨ a5 ∨ a6" in
      check "the proof is found, rests on nothing, and needs no classical step"
        (List.is_empty (hypotheses theorem) && is_constructive theorem);
      check "the trace says a disjunct was named" (List.exists (fun line -> contains line "naming") !lines);
      let made = List.find_map (fun line -> Scanf.sscanf_opt line "%d clauses, %d left out" (fun made _ -> made)) !lines in
      check_eq "and how many clauses that made" ~show:(function Some n -> string_of_int n | None -> "none") (Some 40) made);
  run "clausification counts shared formulae within the request budget" (fun () ->
      let shared = List.fold_left (fun term _ -> make_conjunction (term, term)) pv (List.init 16 Fun.id) in
      let source = make_disjunction (shared, make_conjunction (rv, qv)) in
      let goal = { (Tactics.mk_goal ~bound:classical qv) with asl = ["source", Conversion.assumption source] } in
      let events = ref [] in
      let control = Search_control.start {Search_control.default with max_steps = 10_000;
          trace = Some (fun event -> events := event.Search_control.message :: !events)} in
      let result = match Resolution.resolution ~control ~limits:{given = 10; retained = 2} [] goal with
        | _ -> "proved"
        | exception Refusal.Refused {reason = message; _} -> message
        | exception Search_control.Resource_limit _ -> "shared budget exhausted" in
      check ("the shared formula is counted and named before the clause cap: " ^ result)
        (contains result "clausification made more than the 2 clauses"
         && List.exists (fun event -> contains event "naming") !events));
  run "the prover uses the goal's assumptions and the supplied facts" (fun () ->
      let goal = prop "(P:nat → prop) (Suc (Suc Zero))" in
      let step = prop "∀x:nat. P x ⇒ P (Suc x)" and base = prop "(P:nat → prop) Zero" in
      let g = { (Tactics.mk_goal ~bound:classical goal) with Tactics.asl = [ ("step", Conversion.assumption step); ("base", Conversion.assumption base) ] } in
      check "the assumptions are clauses"
        (match Resolution.resolution [] g with [], justify -> not (List.is_empty (hypotheses (justify []))) | _ -> false);
      refused_with "and a supplied theorem may not rest on anything the goal does not assume"
        "resolution: the proof rests on an assumption the goal does not make"
        (fun () -> Resolution.resolution [ Conversion.assumption step; Conversion.assumption base ] (Tactics.mk_goal ~bound:classical goal)));
  run "method bounds and grade refusals" (fun () ->
      let by ?(bound = classical) text method_ =
        Proof_method.prove theory (Tactics.mk_goal ~bound (prop text)) (script method_)
      in
      check "exhausting the clause budget reports the limit"
        (match by "(∀x:nat. P x ⇒ P (Suc x)) ⇒ P Zero ⇒ P a" "resolution (steps 5) (nodes 100)" with
         | Error diagnostic ->
             (* The theory's own rules are offered too, and a failure says
                how many of them the clausifier had to leave out. *)
             let expected = "resolution: no proof found within the budget of 5 given clauses" in
             (Diagnostic.code_name diagnostic.code) = "proof.failed"
             && String.length diagnostic.message >= String.length expected
             && String.sub diagnostic.message 0 (String.length expected) = expected
         | Ok _ -> false);
      check "a bound it does not have is refused"
        (match by "(p:prop) ∨ ¬p" "resolution (depth 3)" with
         | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "proof.argument"
         | Ok _ -> false);
      check "and it is refused under a constructive bound"
        (match by ~bound:World.intuitionistic "(p:prop) ∨ ¬p" "resolution" with
         | Error diagnostic -> diagnostic.message = "resolution: grade C exceeds the goal's grade I"
         | Ok _ -> false));
  finish ()
