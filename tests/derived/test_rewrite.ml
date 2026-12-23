(* Matching: the first-order matcher and the higher-order pattern matcher. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = [] end)
open Fixture

let tm s = Parser.parse_term (Environment.syntax environment) s
let pr s = Parser.parse_prop (Environment.syntax environment) s
let ty s = Parser.parse_type (Environment.syntax environment) s

let () =
  run "private instance projections still ground after coherence matching misses" (fun () ->
      let checked = success (check_document Fixture.theory {|theory DictionaryGrounding where
structure dictionary α =
  value : α

def route : dictionary α → dictionary α where route d = d

def instance_value : dictionary α → dictionary α where instance_value d = d

def anchor : dictionary α → dictionary α where anchor d = d

lemma computation:
  shows ∀d. route (instance_value d) = d
by (simp only: route.def instance_value.def)

lemma coherence:
  shows ∀d. anchor d = anchor d
by simp
|}) in
      let theory = checked.theory in
      let constant name = make_constant (Theory.signature theory) ("DictionaryGrounding." ^ name, []) in
      let fact name = match (Theory.fact theory (Ident.of_string ("DictionaryGrounding." ^ name))).theorems with
        | [theorem] -> theorem | _ -> failwith "expected one dictionary-grounding fact" in
      let route = constant "route" and instance = constant "instance_value" and anchor = constant "anchor" in
      let dictionary_type, _ = destruct_function_type (type_of anchor) in
      let root = make_variable ("d", dictionary_type) in
      let other = make_variable ("other", dictionary_type) in
      let computation = fact "computation" in
      (* Anchor registers the dictionary class and a coherence law. Route is
         deliberately absent from the importing theory's coercions, as a
         private ancestor projection is; the instance still owns its equation. *)
      let dictionaries = Dictionary_matching.add_coercions Dictionary_matching.no_dictionaries [anchor]
        |> fun dictionaries -> Dictionary_matching.add_equations dictionaries [fact "coherence"]
        |> fun dictionaries -> Dictionary_matching.with_unfoldings dictionaries (fun name ->
            if name = "DictionaryGrounding.instance_value" then [computation] else []) in
      let source = make_application (route, make_application (instance, root)) in
      check "the probe has no beta redexes"
        (alpha_equal (Matching.beta_norm source) source);
      check "the proof-producing instance conversion already establishes agreement"
        (Option.is_some (Rewrite.dictionaries_equal dictionaries source root));
      List.iter (fun (name, match_) ->
          let substitution = match_ dictionaries [root] source root in
          check (name ^ " accepts grounded agreement without instantiating the rigid root")
            (substitution = Some ([], []));
          check (name ^ " still rejects an independent dictionary root")
            (match_ dictionaries [root; other] source other = None))
        ["first-order matching", (fun dictionaries fixed source target ->
            Dictionary_matching.term_match_opt ~dictionaries fixed source target);
         "higher-order matching", (fun dictionaries fixed source target ->
            Dictionary_matching.higher_match_opt ~dictionaries fixed source target)];
      let predicate = make_variable ("P", make_function_type (dictionary_type, prop_type)) in
      let premise = make_application (predicate, source) and target = make_application (predicate, root) in
      let proof = Rewrite.dictionaries_bridge dictionaries target
          (assume ~context:(Context.of_terms [root; predicate]) premise) in
      check "agreement is reconstructed by the kernel with the original premise"
        (alpha_equal (conclusion proof) target && List.equal alpha_equal (hypotheses proof) [premise]
         && is_constructive proof));
  run "premise application keeps a rule's open types apart from caller dependencies" (fun () ->
      let beta = make_type_variable "β" and gamma = make_type_variable "γ" in
      let p = make_variable ("p",prop_type) and marker = make_variable ("marker",beta) and z = make_variable ("z",beta) in
      let rule = Logic.generalise p (Logic.discharge p (Logic.generalise z (Conversion.reflexive z))) in
      check "the generic rule is closed and constructive" (closed_constructive rule);
      let quantified = make_forall (z,make_equation (z,z)) in
      let premises = [assume ~context:(Context.of_terms [marker;p]) p;
        Logic.left_conjunct (assume ~context:(Context.of_terms [p]) (make_conjunction (p,quantified)))] in
      List.iter (fun (applied, apply) -> List.iteri (fun index premise ->
          let result = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () ->
              apply rule premise) in
          let variable,_ = destruct_forall (conclusion result) in
          let case = Printf.sprintf " (%s, premise %d)" applied index in
          check ("caller context and hypotheses do not capture the remaining result type" ^ case)
            (not (type_equal (type_of variable) beta));
          let specialised = instantiate_type_variables [gamma,to_type_variable (type_of variable)] result in
          check ("the result type can change without retyping the caller's dependencies" ^ case)
            (List.equal term_equal (context specialised) (context premise)
             && List.equal term_equal (hypotheses specialised) (hypotheses premise)
             && is_constructive specialised)) premises)
        ["matching modus ponens", (fun rule premise -> Rewrite.match_mp rule premise);
         "discharge", (fun rule premise -> Rules.discharge_premise ~fixed:(context premise) rule premise)];
      let local_rule = instantiate_variables ~context:(Context.of_terms [marker]) [] rule in
      List.iter (fun (applied, apply) ->
          let result = apply local_rule (List.hd premises) in
          let variable,_ = destruct_forall (conclusion result) in
          check ("the rule's own contextual type remains rigid under " ^ applied)
            (type_equal (type_of variable) beta && List.exists (term_equal marker) (context result)))
        ["matching modus ponens", (fun rule premise -> Rewrite.match_mp rule premise);
         "discharge", (fun rule premise -> Rules.discharge_premise ~fixed:(context premise) rule premise)]);
  run "a supplied fact's own types are kept apart from a rule's fixed ones" (fun () ->
      (* The rule's context fixes β; the fact is generic in a type it also
         calls β, standing only in the type of the equality constant. The
         match must take the rule's relation type to the fact's own type,
         not to the β the rule's context fixes. *)
      let beta = make_type_variable "β" and gamma = make_type_variable "γ" in
      let marker = make_variable ("marker", beta) in
      let relation = make_variable ("f", make_function_type (gamma, make_function_type (gamma, prop_type))) in
      let premise = make_equation (relation, relation) in
      let rule = Logic.generalise relation (Logic.discharge premise (assume ~context:(Context.of_terms [marker; relation]) premise)) in
      let point = make_variable ("z", beta) in
      let equality, _ = strip_applications (make_equation (point, point)) in
      let fact = Conversion.reflexive equality in
      check "the fact is generic" (List.is_empty (context fact) && List.is_empty (hypotheses fact));
      let result = Rewrite.match_mp rule fact in
      let left, _ = destruct_equation (conclusion result) in
      check "the result keeps the rule's context" (List.exists (term_equal marker) (context result));
      check "the fact's type is not taken for the type the rule's context fixes"
        (not (type_equal (type_of left) (type_of equality))));
  run "a fact proved within a proof meets an antecedent at the type the proof fixes" (fun () ->
      (* The rule's context fixes β and its antecedent holds β; the fact,
         as a local fact of a proof that fixes β, is generic in β because
         its own context does not mention it. The fact must meet the
         antecedent at that β, leaving the rule's context as it is, rather
         than be renamed apart and carry the rule to a fresh type. *)
      let beta = make_type_variable "β" in
      let marker = make_variable ("marker", beta) and s = make_variable ("s", beta) in
      let premise = make_forall (s, make_equation (s, s)) in
      let rule = Logic.discharge premise (assume ~context:(Context.of_terms [marker]) premise) in
      let fact = Logic.generalise s (Conversion.reflexive s) in
      check "the fact is generic" (List.is_empty (context fact) && List.is_empty (hypotheses fact));
      let result = Rewrite.match_mp rule fact in
      check "the result keeps the rule's context exactly"
        (List.equal term_equal (context result) (context rule));
      check "the result is at the type the rule fixes" (alpha_equal (conclusion result) premise));
  run "repeated conversions terminate and share request control" (fun () ->
      List.iter (fun (named, conversion) ->
          let theorem = conversion Conversion.all_conversion truth_term in
          check ("an unchanged " ^ named ^ " terminates") (alpha_equal (conclusion theorem) (make_equation (truth_term, truth_term))))
        ["repeat_conversion", (fun c -> Conversion.repeat_conversion c); "depth_conversion", (fun c -> Conversion.depth_conversion c);
         "redepth_conversion", (fun c -> Conversion.redepth_conversion c); "top_depth_conversion", (fun c -> Conversion.top_depth_conversion c)];
      let equality = assume ~context:(Context.of_terms []) (make_equation (truth_term, falsity_term)) in
      let cycle = Conversion.first_conversion [Rewrite.top_rewrite_conversion equality; Rewrite.top_rewrite_conversion (Conversion.sym equality)] in
      let control = Search_control.start {Search_control.default with max_steps = 16} in
      check "cyclic rewriting exhausts the caller budget" (try
          ignore (Conversion.top_depth_conversion ~control cycle truth_term); false
        with Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let rewrite term = cancelled := true; cycle term in
      check "cancellation interrupts repeated conversions" (try
          ignore (Conversion.repeat_conversion ~control rewrite truth_term); false
        with Search_control.Cancelled -> true));
  run "traversals reach the leaves of a deep term" (fun () ->
      let f = make_variable ("f", make_function_type (alpha_type, alpha_type)) and a = make_variable ("a", alpha_type) in
      let identity = let y = make_variable ("y", alpha_type) in make_abstraction (y, y) in
      let nested = List.fold_left (fun term _ -> make_application (f, make_application (identity, term))) a (List.init 1000 Fun.id) in
      let expected = List.fold_left (fun term _ -> make_application (f, term)) a (List.init 1000 Fun.id) in
      List.iter (fun (named, conversion) ->
          check (named ^ " reduces every redex of a term nested a thousand deep")
            (alpha_equal (right_side (conclusion (conversion Conversion.beta_conversion nested))) expected))
        ["depth_conversion", (fun c -> Conversion.depth_conversion c);
         "top_depth_conversion", (fun c -> Conversion.top_depth_conversion c)];
      (* Going back over each rewrite's result, redepth_conversion takes
         work quadratic in this term's depth; it and once_depth_conversion
         are run over the normal term, where nothing applies. *)
      List.iter (fun (named, conversion) ->
          check (named ^ " traverses a term nested a thousand deep")
            (alpha_equal (right_side (conclusion (conversion Conversion.no_conversion expected))) expected))
        ["redepth_conversion", (fun c -> Conversion.redepth_conversion c);
         "once_depth_conversion", (fun c -> Conversion.once_depth_conversion c)];
      check "beta normalisation reduces it too"
        (alpha_equal (right_side (conclusion (Conversion.beta_normalise_conversion nested))) expected);
      let control = Search_control.start {Search_control.default with max_steps = 16} in
      check "beta normalisation spends the request's steps" (try
          ignore (Conversion.beta_normalise_within control nested); false
        with Search_control.Resource_limit _ -> true));
  run "the traversals differ in whether they revisit what a rewrite produced" (fun () ->
      (* [p] rewrites to [f ((λx. x) q)], whose redex lies below the root where the rewrite fired. *)
      let p = make_variable ("p", prop_type) and q = make_variable ("q", prop_type)
      and f = make_variable ("f", make_function_type (prop_type, prop_type)) in
      let x = make_variable ("x", prop_type) in
      let redex = make_application (make_abstraction (x, x), q) in
      let rule = assume ~context:(Context.of_terms [p; q; f]) (make_equation (p, make_application (f, redex))) in
      let conversion = Conversion.first_conversion [Rewrite.top_rewrite_conversion rule; Conversion.beta_conversion] in
      let outcome traversal = right_side (conclusion (traversal conversion p)) in
      let left = make_application (f, redex) and normal = make_application (f, q) in
      check "depth_conversion leaves the redex the rewrite created below its root"
        (alpha_equal (outcome (fun c -> Conversion.depth_conversion c)) left);
      check "once_depth_conversion does not look inside what a rewrite produced"
        (alpha_equal (outcome (fun c -> Conversion.once_depth_conversion c)) left);
      check "redepth_conversion goes back over what a rewrite produced"
        (alpha_equal (outcome (fun c -> Conversion.redepth_conversion c)) normal);
      check "top_depth_conversion rewrites until nothing changes"
        (alpha_equal (outcome (fun c -> Conversion.top_depth_conversion c)) normal));
  run "beta normalisation handles shared and deeply nested terms" (fun () ->
      let binary = make_variable ("f", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let shared = List.fold_left (fun term _ -> make_applications (binary, [term; term])) pv (List.init 18 Fun.id) in
      let theorem, used = work (fun () -> Conversion.beta_normalise_conversion shared) in
      check "a shared normal term is returned unchanged with bounded work"
        (alpha_equal (conclusion theorem) (make_equation (shared, shared)) && used < 10_000);
      let x = make_variable ("x", prop_type) in
      let redex = make_application (make_abstraction (x, x), pv) in
      let grow term = List.fold_left (fun term _ -> make_applications (binary, [term; term])) term (List.init 12 Fun.id) in
      let source = grow redex and expected = grow pv in
      let theorem, used = work (fun () -> Conversion.beta_normalise_conversion source) in
      check "a shared redex reconstructs the expected normal form with bounded work"
        (alpha_equal (conclusion theorem) (make_equation (source, expected)) && used < 10_000);
      let unary = make_variable ("g", make_function_type (prop_type, prop_type)) in
      let deep = List.fold_left (fun term _ -> make_application (unary, term)) pv (List.init 700 Fun.id) in
      check "a deeply nested normal term remains admissible"
        (alpha_equal (conclusion (Conversion.beta_normalise_conversion deep)) (make_equation (deep, deep)));
      let polls = ref 0 in
      check "an active work-budget cancellation propagates during traversal"
        (try ignore (Work_budget.with_limit ~steps:10000
                       ~poll:(fun () -> incr polls; if !polls = 8 then raise Search_control.Cancelled)
                       (fun () -> Conversion.beta_normalise_conversion shared)); false
         with Search_control.Cancelled -> !polls = 8));
  run "sharing unites structurally equal copies and changes no term" (fun () ->
      let copy () =
        let a = make_variable ("a", prop_type) and b = make_variable ("b", prop_type) in
        make_conjunction (make_implication (a, b), make_implication (a, b)) in
      let first = copy () and second = copy () in
      check "separately built copies are distinct nodes" (first != second);
      let table = Term_sharing.create () in
      let shared = Term_sharing.term table first in
      check "sharing is term_equal to its input" (term_equal shared first);
      check "a later copy of the structure becomes the same node" (Term_sharing.term table second == shared);
      check "and so do the copies of the structure within a term"
        (match shared with
         | Application (Application (_, left, _), right, _) -> left == right
         | Variable _ | Constant _ | Application _ | Abstraction _ -> false);
      check "a term that is already canonical is returned as it is" (Term_sharing.term table shared == shared));
  run "a theorem table keys by identity and hashes grades and hypotheses apart" (fun () ->
      let base = Kernel.reflexivity pv in
      let lifted = List.map (fun grade -> Kernel.lift grade base) World.all in
      check "restating a fact at another grade is a different key"
        (List.for_all (fun theorem -> theorem == base || not (Theorem_identity.membership [base] theorem)) lifted);
      let table = Theorem_identity.create 16 in
      List.iter (fun theorem -> Theorem_identity.replace table theorem (grade theorem)) lifted;
      check "each of the lifted theorems has its own entry, found again by identity"
        (Theorem_identity.length table = List.length lifted
         && List.for_all (fun theorem -> Theorem_identity.find_opt table theorem = Some (grade theorem)) lifted);
      let a = make_variable ("a", prop_type) in
      let first = Kernel.assume ~context:(Context.of_terms [a; pv]) a and second = Kernel.assume ~context:(Context.of_terms [a; pv]) a in
      check "equal statements with different provenance are different keys"
        (Theorem_identity.membership [first] first && not (Theorem_identity.membership [first] second)));
  run "term sizes retain occurrence counts for shared terms" (fun () ->
      let binary = make_variable ("f", make_function_type (prop_type, make_function_type (prop_type, prop_type))) in
      let grow n = List.fold_left (fun term _ -> make_applications (binary, [term; term])) pv (List.init n Fun.id) in
      let shared = grow 20 in
      let size, used = work (fun () -> Syntax.term_size shared) in
      check "shared occurrences have their full size without exponential traversal"
        (size = 2_097_151 && used < 500);
      check "application nodes can be included for the reasoner's cost"
        (Syntax.term_size ~include_applications:true shared = 4_194_301);
      check "limited counting stops at one above the limit" (Syntax.term_size ~limit:100 shared = 101);
      check "unrepresentable sizes saturate without integer overflow" (Syntax.term_size (grow 100) = max_int);
      let calls = ref 0 in
      check "the caller's cancellation interrupts counting"
        (try ignore (Syntax.term_size ~step:(fun () -> incr calls; if !calls = 5 then raise Search_control.Cancelled) shared); false
         with Search_control.Cancelled -> !calls = 5));
  run "the pattern fragment" (fun () ->
      check "a head applied to its own binder is a pattern" (Matching.is_pattern [] (pr "∃x:α. P x"));
      check "and one applied to nothing is too" (Matching.is_pattern [] (pr "(x:α) = y"));
      check "a head applied to a free variable is not" (Matching.is_pattern [] (tm "(P:α → prop) (n:α)") = false);
      check "nor is one applied to the same binder twice"
        (Matching.is_pattern [] (tm "λx:α. (P:α → α → prop) x x") = false));
  run "higher-order matching" (fun () ->
      let pat = tm "λx:α. (P:α → prop) x" in
      let target = tm "λy:α. (f:α → α → prop) y y" in
      let bindings, _ = Dictionary_matching.higher_match [] pat target in
      check "a head under a binder is matched at an abstraction"
        (match replacement bindings (make_variable ("P", ty "α → prop")) with
        | Some t -> alpha_equal t (tm "λy:α. (f:α → α → prop) y y")
        | None -> false);
      check "a binder the head was not applied to may not show through"
        (Option.is_none (Dictionary_matching.higher_match_opt [] (tm "λx:α. λy:α. (P:α → prop) x") (tm "λa:α. λb:α. (g:α → prop) b")));
      check "where one it was applied to may"
        (Option.is_some (Dictionary_matching.higher_match_opt [] (tm "λx:α. λy:α. (P:α → prop) x") (tm "λa:α. λb:α. (g:α → prop) a")));
      let supplied = tm "(R:α → β → prop)" in
      let bindings, _ = Dictionary_matching.higher_match []
          (tm "λx:α. λy:β. (P:α → β → prop) x y")
          (tm "λx:α. λy:β. (R:α → β → prop) x y") in
      check "a supplied relation retains its original shape"
        (match bindings with [value, _] -> alpha_equal value supplied | _ -> false);
      refused_with "a head applied to a repeated binder is refused, not guessed at" "matching: the pattern applies a variable to a repeated bound variable" (fun () ->
          Dictionary_matching.higher_match [] (tm "λx:α. (P:α → α → prop) x x") (tm "λy:α. (h:α → prop) y")));
  run "a split rule's left side is not a pattern" (fun () ->
      (* [P n] with both variables matchable answers equally to every subterm
         of the target, so it is refused outright rather than returning [None]
         as an ordinary mismatch would.  This is why the splitter is given its
         scrutinee instead of matching for it. *)
      refused_with "matching it fails" "matching: the pattern applies a variable to something other than bound variables" (fun () ->
          Dictionary_matching.higher_match [] (tm "(P:α → prop) (n:α)") (pr "(f:α → prop) a"));
      refused_with "and so does the optional form, which is not a mismatch" "matching: the pattern applies a variable to something other than bound variables" (fun () ->
          Dictionary_matching.higher_match_opt [] (tm "(P:α → prop) (n:α)") (pr "(f:α → prop) a")));
  run "traversal" (fun () ->
      let nested = tm "(λx:α. x) ((λy:α. y) (a:α))" in
      check "once_depth_conversion takes the outermost redex and stops there"
        (alpha_equal (right_side (conclusion (Conversion.once_depth_conversion Conversion.beta_conversion nested))) (tm "(λy:α. y) (a:α)"));
      check "where depth_conversion works up from the leaves and finishes the term"
        (alpha_equal (right_side (conclusion (Conversion.depth_conversion Conversion.beta_conversion nested))) (tm "(a:α)"));
      (* Reducing the outer redex puts a new one under [g], below the point
         the traversal has already passed. *)
      let created = tm "(λf:α → α. (g:α → α) (f (a:α))) (λx:α. x)" in
      check "depth_conversion leaves a redex its own rewrite created beneath it"
        (alpha_equal
           (right_side (conclusion (Conversion.depth_conversion Conversion.beta_conversion created)))
           (tm "(g:α → α) ((λx:α. x) (a:α))"));
      check "and redepth_conversion goes back for it"
        (alpha_equal (right_side (conclusion (Conversion.redepth_conversion Conversion.beta_conversion created))) (tm "(g:α → α) (a:α)")));
  run "operands" (fun () ->
      let eq = pr "(λx:α. x) (a:α) = (λy:α. y) b" in
      check "left_operand_conversion reaches the left operand alone"
        (alpha_equal (right_side (conclusion (Conversion.left_operand_conversion Conversion.beta_conversion eq))) (pr "(a:α) = (λy:α. y) b"));
      check "and binary_operands_conversion reaches both"
        (alpha_equal (right_side (conclusion (Conversion.binary_operands_conversion Conversion.beta_conversion eq))) (pr "(a:α) = b")));
  run "rewriting under abstractions avoids local hypothesis variables" (fun () ->
      let x = make_variable ("x",nat_type) and y = make_variable ("y",nat_type) in
      let local = Conversion.assumption (make_equation (y,x)) in
      let source = make_abstraction (x,y) in
      let rewritten = Rewrite.rewrite_conversion [local] source in
      let expected = make_abstraction (make_variable ("z",nat_type),x) in
      check "a free replacement is never captured by the abstraction"
        (alpha_equal (right_side (conclusion rewritten)) expected && List.equal term_equal (hypotheses rewritten) (hypotheses local));
      let shadowed = make_abstraction (y,y) in
      let unchanged = Rewrite.rewrite_conversion [local] shadowed in
      check "a local equation cannot rewrite a shadowing bound variable"
        (alpha_equal (right_side (conclusion unchanged)) shadowed && List.is_empty (hypotheses unchanged)));
  run "rewrite rules apply in the order given" (fun () ->
      let rule text = let p = pr text in assume ~context:(Context.of_terms (free_variables p)) p in
      let to_b = rule "(f:α → α) a = b" and to_c = rule "(f:α → α) a = c"
      and anything = rule "∀g:α → α. g a = d" in
      let result rules = right_side (conclusion (Rewrite.pure_rewrite_conversion rules (tm "(f:α → α) a"))) in
      check "the first of two rules for one head wins" (alpha_equal (result [ to_b; to_c ]) (tm "(b:α)"));
      check "whichever is first" (alpha_equal (result [ to_c; to_b ]) (tm "(c:α)"));
      check "a rule headed by a variable is tried in its place"
        (alpha_equal (result [ anything; to_b ]) (tm "(d:α)") && alpha_equal (result [ to_b; anything ]) (tm "(b:α)")));
  run "the two matchers agree where both apply" (fun () ->
      let pat = pr "(x:α) = y" and target = pr "(a:α) = b" in
      let same_substitution (terms, types) (terms', types') =
        List.equal (fun (t, v) (t', v') -> term_equal t t' && term_equal (var_term v) (var_term v')) terms terms'
        && List.equal (fun (ty, v) (ty', v') -> type_equal ty ty' && type_equal (v : type_variable :> simple_type) (v' : type_variable :> simple_type)) types types' in
      check "a first-order pattern matches identically"
        (same_substitution (Dictionary_matching.term_match [] pat target) (Dictionary_matching.higher_match [] pat target));
      check "and both refuse the same mismatch"
        (Option.is_none (Dictionary_matching.term_match_opt [] (pr "(x:α) = x") target)
        && Option.is_none (Dictionary_matching.higher_match_opt [] (pr "(x:α) = x") target)));
  finish ()
