(* Matching and substitution under binders: shadowing, capture and depth. *)

open Graded
open Kernel
open Syntax
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Basic"; "Sets.Set.Basic"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

let () =
  run "eta normalization observes work limits" (fun () ->
      let f = make_variable ("f", make_function_type (prop_type, prop_type)) in
      let term = List.fold_left (fun term _ -> make_application (f, term))
          truth_term (List.init 40 Fun.id) in
      let exhausted action = match Work_budget.with_limit ~steps:8 ~poll:ignore action with
        | exception Work_budget.Exhausted -> true
        | _ -> false in
      check "normalization charges its traversal" (exhausted (fun () -> Matching.eta_norm term));
      check "proof-producing normalization also charges its traversal"
        (exhausted (fun () -> Matching.binder_eta_conversion term));
      let polls = ref 0 in
      let exception Cancelled in
      check "a traversal polls for cancellation"
        (match Work_budget.with_limit ~steps:1000
                 ~poll:(fun () -> incr polls; if !polls = 8 then raise Cancelled)
                 (fun () -> Matching.eta_norm term) with
         | exception Cancelled -> true
         | _ -> false));
  run "deep eta normalization and proof construction use explicit stacks" (fun () ->
      let ty = make_function_type (prop_type, prop_type) in
      let f = make_variable ("f", ty) and x = make_variable ("x", prop_type) in
      let h = make_variable ("h", make_function_type (ty, ty)) in
      let eta = make_abstraction (x, make_application (f, x)) in
      let wrap depth = List.fold_left (fun term _ -> make_application (h, term)) eta (List.init depth Fun.id) in
      let rec leaf depth term = if depth = 0 then term else match term with
        | Application (_, child, _) -> leaf (depth - 1) child
        | _ -> failwith "the outer applications changed" in
      check "the normal form contracts a deeply nested redex"
        (alpha_equal (leaf 2_000 (Matching.eta_norm (wrap 2_000))) f);
      let theorem = Matching.eta_conversion (wrap 700) in
      check "the conversion proves the same contraction"
        (alpha_equal (leaf 700 (right_side (conclusion theorem))) f));
  run "deep matching beta normalization uses an explicit stack" (fun () ->
      let x = make_variable ("x", prop_type) in
      let identity = make_abstraction (x, x) in
      let nested = make_application (identity, make_application (identity, truth_term)) in
      let f = make_variable ("f", make_function_type (prop_type, prop_type)) in
      let wrap depth term = List.fold_left (fun term _ -> make_application (f, term)) term (List.init depth Fun.id) in
      let rec leaf depth term = if depth = 0 then term else match term with
        | Application (_, child, _) -> leaf (depth - 1) child
        | _ -> failwith "the outer applications changed" in
      check "nested contractions normalize below deep applications"
        (alpha_equal (leaf 2_000 (Matching.beta_norm (wrap 2_000 nested))) truth_term);
      let unchanged = wrap 2_000 truth_term in
      check "a normal term is returned physically unchanged" (Matching.beta_norm unchanged == unchanged));
  run "matching shadowed binders" (fun () ->
      let pat = Parser.parse_term ~scope:set_scope (Environment.syntax environment) "λ(x:prop) (y:prop). x" in
      let target = Parser.parse_term ~scope:set_scope (Environment.syntax environment) "λ(a:prop) (a:prop). a" in
      refused_with "different binding depth" "matching: the pattern and the target bind different variables"
        (fun () -> Dictionary_matching.term_match [] pat target);
      let good = Parser.parse_term ~scope:set_scope (Environment.syntax environment) "λ(a:prop) (b:prop). a" in
      check "renaming matches" (match Dictionary_matching.term_match [] pat good with [], [] -> true | _ -> false);
      let local = make_variable ("a", prop_type) in
      let pat = make_abstraction (make_variable ("x", prop_type), local) in
      let target = make_abstraction (local, local) in
      refused_with "local constant cannot become bound" "matching: a fixed variable of the pattern does not occur in the target"
        (fun () -> Dictionary_matching.term_match [local] pat target));
  run "a repeated pattern variable meets terms equal up to eta" (fun () ->
      (* [r f f] meets [r (λx. X x) X]: the second occurrence of [f] meets
         a term the first's differs from by eta alone, as everything else
         a match compares may, and a rule concluding [same f f] then proves
         [same (λx. X x) X] through the eta bridge to its instance. *)
      let family = make_function_type (prop_type, prop_type) in
      let r = make_variable ("r", make_function_type (family, make_function_type (family, prop_type))) in
      let f = make_variable ("f", family) and family_x = make_variable ("X", family) in
      let x = make_variable ("x", prop_type) in
      let expanded = make_abstraction (x, make_application (family_x, x)) in
      let pattern = make_applications (r, [f; f]) in
      check "the expanded family first" (Option.is_some (Dictionary_matching.term_match_opt [r] pattern
                                                            (make_applications (r, [expanded; family_x]))));
      check "the expanded family second" (Option.is_some (Dictionary_matching.term_match_opt [r] pattern
                                                             (make_applications (r, [family_x; expanded]))));
      check "distinct families still differ"
        (Option.is_none (Dictionary_matching.term_match_opt [r] pattern
                           (make_applications (r, [family_x; make_abstraction (x, x)]))));
      check_ok "a rule over a repeated family" (check_document theory {|theory Families where

def same : (ν → prop) → (ν → prop) → prop where
  same f g = (∀x. f x ⇔ g x)

lemma same_refl:
  fixes f : ν → prop
  shows same f f
  by (simp add: same.def)

lemma expanded_left:
  fixes X : ν → prop
  shows same (λx. X x) X
  by (rule same_refl)

lemma expanded_right:
  fixes X : ν → prop
  shows same X (λx. X x)
  by (rule same_refl)
|}));
  run "substitution and matching across binder depths" (fun () ->
      let x = make_variable ("x", prop_type) and y = make_variable ("y", prop_type) in
      for depth = 1 to 40 do
        let binders = List.init depth (fun i -> make_variable ("b" ^ string_of_int i, prop_type)) in
        let pattern = make_abstractions (y :: binders, x) in
        let expected = make_abstractions (make_variable ("fresh", prop_type) :: binders, y) in
        let result = substitute [y, to_variable x] pattern in
        let at = Printf.sprintf " at binder depth %d" depth in
        check ("capture avoided" ^ at) (alpha_equal result expected);
        check ("alpha-renamed matching" ^ at) (Option.is_some (Dictionary_matching.term_match_opt [] pattern expected));
        check ("term order identifies alpha-equivalence" ^ at) (Simp.term_ord result expected = 0)
      done);
  run "cyclic dictionary equations cannot loop in matching" (fun () ->
      (* Opaque constants over a library type constructor, so that coercions
         lead between class-shaped types: matching never unfolds a definition,
         and the equations between coercion routes follow from the definitions
         of the constants. *)
      let source = type_ "Data.List.Basic.list" [nat_type] in
      let nil = application "Data.List.Basic.Nil" [] source in
      let n = make_variable ("n", source) in
      let define signature name body =
        let signature, definition = new_basic_definition signature
          (make_equation (make_variable (name, type_of body), body)) in
        signature, make_constant signature (name, []), definition in
      let signature, coerce, coerce_definition = define (Theory.signature theory) "Cycle.coerce" (make_abstraction (n, nil)) in
      let _, nest, _ = define signature "Cycle.nest" (make_abstraction (n, application "Data.List.Basic.Cons" [zero_term; n] source)) in
      let a = nil and b = application "Data.List.Basic.Cons" [zero_term; nil] source in
      let unfold term =
        let applied = Conversion.apply_to_theorem coerce_definition term in
        Kernel.transitivity applied (Conversion.beta_conversion (right_side (conclusion applied))) in
      let fa = make_application (coerce, a) and fb = make_application (coerce, b) in
      let first = Kernel.transitivity (unfold a) (Conversion.sym (unfold b))
      and second = Kernel.transitivity (unfold b) (Conversion.sym (unfold a)) in
      let plain = Dictionary_matching.add_coercions Dictionary_matching.no_dictionaries [coerce] in
      let batch = Dictionary_matching.add_equations plain [first; second] in
      let incremental = Dictionary_matching.add_equations (Dictionary_matching.add_equations plain [first]) [second] in
      List.iter (fun dictionaries ->
          check "grounding a cycle is resource exhaustion, not an ordinary mismatch"
            (match Dictionary_matching.term_match_opt ~dictionaries [] fa fb with
             | _ -> false | exception Search_control.Resource_limit message -> message = "dictionary grounding cycle"))
        [batch; incremental];
      let nested x = List.fold_left (fun x _ -> make_application (nest, x)) x (List.init 700 Fun.id) in
      check "deep acyclic dictionary terms remain ordinary mismatches"
        (Option.is_none (Dictionary_matching.term_match_opt ~dictionaries:plain []
                           (make_application (coerce, nested a)) (make_application (coerce, nested b)))));
  run "dictionary settlements are lazy and bounded" (fun () ->
      (* Opaque constants: matching never unfolds a definition. *)
      let source = type_ "Data.List.Basic.list" [nat_type] in
      let n = make_variable ("n", source) in
      let define signature name body =
        let signature, _ = new_basic_definition signature
          (make_equation (make_variable (name, type_of body), body)) in
        signature, make_constant signature (name, []) in
      let _, coerce = define (Theory.signature theory) "Choices.coerce" (make_abstraction (n, n)) in
      let a = application "Data.List.Basic.Nil" [] source
      and b = application "Data.List.Basic.Cons" [zero_term; application "Data.List.Basic.Nil" [] source] source in
      let dictionaries = Dictionary_matching.add_coercions Dictionary_matching.no_dictionaries [coerce] in
      let pattern = make_conjunction (make_equation (a, a), make_equation (b, b)) in
      let variables = List.init 18 (fun i -> make_variable ("d" ^ string_of_int i, source)) in
      let control = Search_control.start {Search_control.default with max_steps = 1000} in
      let choices = Dictionary_matching.settlements ~control dictionaries ~fixed:[] ~flexible:variables
          (Dictionary_matching.roots ~control dictionaries pattern) in
      check "the first of exponentially many choices is available within the budget"
        (match choices () with Seq.Cons ((terms, _), _) -> List.length terms = 18 | Seq.Nil -> false);
      check "consuming choices cannot exceed the caller's budget"
        (try Seq.iter ignore choices; false with Search_control.Resource_limit _ -> Search_control.used control = 1000);
      let polls = ref 0 and limit = ref max_int in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls > !limit)} in
      let choices = Dictionary_matching.settlements ~control dictionaries ~fixed:[] ~flexible:variables
          (Dictionary_matching.roots ~control dictionaries pattern) in
      limit := !polls + 10;
      check "cancellation interrupts choice enumeration"
        (try Seq.iter ignore choices; false with Search_control.Cancelled -> !polls > !limit));
  finish ()
