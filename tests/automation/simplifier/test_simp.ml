(* The simplifier: ordered conditional rewriting and the simp tactics. *)

open Graded
open Kernel
open Syntax
open Tactics
open Simp
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.List.Distinct"; "Sets.Set.Basic"; "Function.Update"; "Foundations.DecidableEquality"] end)
open Fixture

let set_scope = Namespace.open_namespace (Ident.of_string "Sets.Set.Basic") Namespace.empty

let prop s = Parser.parse_prop ~scope:set_scope (Environment.syntax environment) s

(* The normal form of a proposition under a simpset, as it prints. *)
let normal ss s = (Printer.string_of_term (Printer.options (Environment.syntax environment))) (right_side (conclusion (simp_conversion ss (prop s))))

(* [⊢ (q ∧ ⊤) = q] lifted to [C]: a classical rule that the basic rewrites
   also prove at [I], and that, added later, is tried before them. *)
let classical_rule () =
  lift (World.classical) (simp_conversion basic_ss (prop "(q:prop) ∧ ⊤"))

(* A simpset whose trace lines are collected in [lines]. *)
let traced ss lines =
  configure ss { Search_control.default with trace = Some (fun event -> lines := event.Search_control.message :: !lines) }

let () =
  run "direct simplification observes cancellation inside procedures" (fun () ->
      let cancelled = ref false and completed = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let proc _ term =
        cancelled := true;
        for _ = 1 to 200 do Work_budget.step () done;
        completed := true;
        Conversion.reflexive term in
      let ss = Simp.add_proc Simp.empty_ss "cancel during work" None proc |> fun ss -> Simp.with_control ss control in
      let outcome = match Simp.simp_conversion ss (make_variable ("p", prop_type)) with
        | exception Search_control.Cancelled -> true
        | _ -> false in
      check (Printf.sprintf "kernel work stops before the procedure completes (cancelled=%b completed=%b)" outcome !completed)
        (outcome && not !completed));
  run "a rule beyond the goal's bound is skipped, not fatal" (fun () ->
      let lines = ref [] in
      let ss = traced (addsimps basic_ss [ classical_rule () ]) lines in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(q:prop) ∧ ⊤")) with asl = [ ("h", Conversion.assumption (prop "(q:prop)")) ] } in
      (match simp_tac_ss ss goal with
       | [ left ], just ->
           check "the intuitionistic rules still simplify" (alpha_equal left.w (prop "(q:prop)"));
           check "and the result stays constructive" (is_constructive (just [ Conversion.assumption (prop "(q:prop)") ]))
       | _ -> check "simp leaves one goal" false);
      check "the trace says the classical rule was skipped for grade"
        (List.exists (fun line -> contains line "skipped for grade") !lines);
      let goal_at_c = { goal with bound = World.classical } in
      (match simp_tac_ss ss goal_at_c with
       | [ left ], just ->
           check "under a classical bound the classical rule is used" (alpha_equal left.w (prop "(q:prop)"));
           check "and the result says so" (not (is_constructive (just [ Conversion.assumption (prop "(q:prop)") ])))
       | _ -> check "simp leaves one goal" false));
  run "each assumption's rules are prepared once, not once for every other assumption" (fun () ->
      (* As Isabelle's mutual simplification of premises: one simpset holds
         every assumption's rules, and each assumption is simplified with it
         less its own rules.  Preparing the others' rules afresh for each
         assumption made simplifying many assumptions quadratic. *)
      let count = 40 in
      let fact k = prop (Printf.sprintf "(line:α → α → prop) (a%d:α) a%d" k (k + 1)) in
      let asl = List.init count (fun k -> (Printf.sprintf "h%d" k, Conversion.assumption (fact k))) in
      let lines = ref [] in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(line:α → α → prop) (a3:α) a4 ∧ (q:prop)")) with asl } in
      (match asm_full_simp_tac_ss (traced empty_ss lines) goal with
       | [ left ], _ -> check "the conjunct an assumption says goes" (alpha_equal left.w (prop "(q:prop)"))
       | _ -> check "simp leaves one goal" false);
      let prepared = List.length (List.filter (fun line -> String.starts_with ~prefix:"rule: (line" (String.trim line)) !lines) in
      check (Printf.sprintf "%d assumptions prepare %d rules, about one each" count prepared) (prepared <= 2 * count);
      (* What an assumption is simplified to replaces it among the others:
         [h0] becomes [Q x] by [h1], which then simplifies [h2] to [R x]. *)
      let asl = [ "h0", Conversion.assumption (prop "(P:α → prop) x ⇒ (Q:α → prop) x");
                  "h1", Conversion.assumption (prop "(P:α → prop) x");
                  "h2", Conversion.assumption (prop "(Q:α → prop) x ⇒ (R:α → prop) x") ] in
      (match asm_full_simp_tac_ss empty_ss { (mk_goal ~bound:World.intuitionistic (prop "(q:prop)")) with asl } with
       | [ left ], _ ->
           check "an assumption is simplified by a later one, and the result by an earlier one"
             (List.map (fun (_, th) -> conclusion th) left.asl
              |> List.for_all2 alpha_equal [ prop "(Q:α → prop) x"; prop "(P:α → prop) x"; prop "(R:α → prop) x" ])
       | _ -> check "simp leaves one goal" false));
  run "a normalized selector keeps its original scoped rewrite" (fun () ->
      let equation = prop "(selector:α→α) a = b" in
      let reflected = prop "(P:α→prop) a" in
      let law = Conversion.assumption (make_equation (equation, reflected)) in
      let given = Conversion.assumption equation in
      let target = prop "(f:α→α) ((selector:α→α) a) = f b" in
      let ctx = free_variables_of_list [equation; reflected; target] in
      let goal = {(mk_goal ~bound:World.intuitionistic target) with ctx; asl = ["guard", given]} in
      let ss = addsimps basic_ss [law] in
      (match asm_full_simp_tac_ss ss goal with
       | [], reconstruct ->
           let theorem = reconstruct [] in
           check "the original equation suffices, without the auxiliary reflection premise"
             (is_constructive theorem && alpha_equal (conclusion theorem) target
              && List.equal alpha_equal (hypotheses theorem) [equation]
              && List.for_all (fun variable -> term_member variable ctx) (context theorem))
       | _ -> check "the data equation still rewrites applications" false);
      (match full_simp_tac_ss ss goal with
       | [left], _ ->
           check "no_asm_use does not use the retained equation on the goal"
             (alpha_equal left.w target
              && List.exists (fun (_, theorem) -> alpha_equal (conclusion theorem) reflected) left.asl)
       | _ -> check "no_asm_use leaves the original equality goal" false));
  run "retained data rules do not destroy their normalized evidence" (fun () ->
      let retains name equation normal =
        let equation = prop equation and normal = prop normal in
        let law = Conversion.assumption (make_equation (equation, normal)) in
        let given = Conversion.assumption equation in
        let ctx = free_variables_of_list [equation; normal] in
        let goal = {(mk_goal ~bound:World.intuitionistic normal) with ctx; asl = ["given", given]} in
        match asm_full_simp_tac_ss (addsimps basic_ss [law]) goal with
        | [], reconstruct ->
            let theorem = reconstruct [] in
            check (name ^ " still uses its normalized form")
              (is_constructive theorem && alpha_equal (conclusion theorem) normal
               && List.for_all (fun premise -> term_member premise [equation; conclusion law]) (hypotheses theorem)
               && List.for_all (fun variable -> term_member variable ctx) (context theorem))
        | _ -> check (name ^ " closes") false in
      retains "a conjunction of projection equations" "(old:α) = replacement"
        "(left:α→β) old = first ∧ (right:α→γ) old = second";
      retains "a quantified projection equation" "(old:α→β) = replacement"
        "∀x:α. (project:β→γ) (old x) = (expected:α→γ) x";
      retains "a predicate containing the old value" "(old:α) = replacement"
        "(P:α→prop) old");
  run "erasing rewrites retain contextual rule priority" (fun () ->
      (* A class law's dictionary can be unused by its result. The law
         still follows an earlier conditional local rule in the simpset. *)
      let law = Conversion.assumption (prop "∀(d:β) (x:α). (r:β→α→α→prop) d x x ⇔ ⊥") in
      let general = Conversion.assumption (prop "∀x:α. (P:α→prop) x ⇒ (r:β→α→α→prop) d a x") in
      let particular = Conversion.assumption (prop "(P:α→prop) a") in
      let ss = addsimps basic_ss [law; general; particular] in
      let goal = prop "(r:β→α→α→prop) d a a" in
      let normalized = simp_conversion ss goal in
      check "the conditional rule wins over the erasing law"
        (alpha_equal (right_side (conclusion normalized)) (prop "⊤"));
      let theorem = equality_modus_ponens (Conversion.sym normalized) Logic.truth in
      check "the conditional local rule closes the original goal"
        (is_constructive theorem && alpha_equal (conclusion theorem) goal);
      check "its proof retains exactly the premises it used"
        (List.length (hypotheses theorem) = 2
         && List.for_all (fun premise -> term_member premise [conclusion general; conclusion particular]) (hypotheses theorem));
      let without_premise = simp_conversion (addsimps basic_ss [law; general]) goal in
      check "an unproved condition does not suppress the erasing law"
        (alpha_equal (right_side (conclusion without_premise)) (prop "⊥"));
      let law_first = simp_conversion (addsimps basic_ss [general; particular; law]) goal in
      check "an earlier erasing law retains its original priority"
        (alpha_equal (right_side (conclusion law_first)) (prop "⊥")));
  run "dictionary erasure metadata stays within its immutable simpset" (fun () ->
      let class_ = Class_registry.type_class (Environment.classes environment)
          (Ident.of_string "Foundations.DecidableEquality.eq") in
      check "the imported equality class has no superclass coercions" (List.is_empty class_.superclasses);
      let inspect ty name =
        let ignored = make_variable ("ignored", ty) and value = make_variable ("value", prop_type) in
        let definition = Environment.declare environment (fun signature ->
            new_basic_definition signature
              (make_equation (make_variable (name, make_function_type (ty, make_function_type (prop_type, prop_type))),
                       make_abstraction (ignored, make_abstraction (value, value))))) in
        let rule = Logic.generalise_list [ignored; value]
            (Conversion.beta_rule (Conversion.apply_to_theorem (Conversion.apply_to_theorem definition ignored) value)) in
        let ss = Simp.add_proc (Simp.addsimps Simp.basic_ss [rule]) "observe erased argument" None
            (fun _ term -> if alpha_equal term ignored then failwith "argument visited" else raise Simp.Not_applicable) in
        let term = make_applications (left_side (conclusion definition), [ignored; prop "⊤"]) in
        ss, term, rule in
      let plain, term, rule = inspect class_.ty "keep_dictionary_argument" in
      let registered = Simp.add_dictionary_type plain class_.ty in
      fails_with "a registered leaf dictionary does not bypass argument traversal" "argument visited"
        (fun () -> Simp.simp_conversion registered term);
      fails_with "import merging retains a later leaf dictionary declaration" "argument visited"
        (fun () -> Simp.simp_conversion (Simp.merge [plain; registered]) term);
      fails_with "a restricted simpset retains its declared dictionary types" "argument visited"
        (fun () -> Simp.simp_conversion (Simp.addsimps (Simp.clear_simps registered) [rule]) term);
      check "registering a class does not mutate a pre-existing private simpset"
        (alpha_equal (right_side (conclusion (Simp.simp_conversion plain term))) (prop "⊤"));
      let ordinary, term, _ = inspect (type_ "Data.List.Basic.list" [alpha_type]) "keep_list_argument" in
      check "an ordinary unary value type is still eligible for erasure"
        (alpha_equal (right_side (conclusion (Simp.simp_conversion (Simp.add_dictionary_type ordinary class_.ty) term))) (prop "⊤")));
  run "erasing dictionaries does not discard contextual value normalization" (fun () ->
      let source = {|theory ErasedDictionary where
open Function.Update
open Foundations.DecidableEquality
lemma positive:
  fixes α : {eq} and v : α → prop
  assumes v a
  shows v(a := ⊤) = v
using assms update_self[where f = v and x = a]
by auto
lemma negative:
  fixes α : {eq} and v : α → prop
  assumes ¬v a
  shows v(a := ⊥) = v
using assms update_self[where f = v and x = a]
by auto
|} in
      check_ok "both truth-value branches keep the specialized update equation"
        (check_document Fixture.theory source));
  run "natural quantifiers need no arithmetic class dictionary" (fun () ->
      (* Use the bare simpset, with no element provider, scope or imported
         natural arithmetic instances: Zero belongs to the foundation. *)
      List.iter (fun (statement, expected) ->
          let input = prop statement in
          let result = simp_conversion basic_ss input in
          check statement (alpha_equal (right_side (conclusion result)) (prop expected));
          check ("the intrinsic witness introduces no assumptions in " ^ statement)
            (is_constructive result && List.is_empty (hypotheses result)
             && List.for_all (fun variable -> term_member variable (free_variables input)) (context result)))
        ["∃n:nat. ⊤", "⊤";
         "∀n:nat. (a:α) = b ∧ (P:nat→prop) n", "(a:α) = b ∧ (∀n:nat. P n)";
         "∀n:nat. (P:nat→prop) n ∧ (a:α) = b", "(∀n:nat. P n) ∧ (a:α) = b"];
      let possibly_empty = prop "∀x:α. A ∧ (P:α→prop) x" in
      check "a potentially empty type still needs its own witness"
        (alpha_equal (right_side (conclusion (simp_conversion basic_ss possibly_empty))) possibly_empty));
  run "rewrite rules cannot discard a required inhabitant" (fun () ->
      let theorem = prove ~bound:World.intuitionistic (prop "∀x:α. ∃y:α. ⊤")
          (gen_tac >> exists_tac (make_variable ("x", alpha_type)) >> accept_tac Logic.truth) in
      refused_with "a vacuous parameter is not a rewrite witness" "simp registration: x is not determined by its left side" (fun () ->
          addsimps ~strict:true basic_ss [theorem]);
      (* Why a rule is ignored is written only if something reads it. *)
      let printed = ref 0 in
      let ss = match Proof_trace.record ~level:Proof_trace.Spans Proof_trace.Method "ignored" (fun () ->
          Proof_trace.use_printer (fun term -> incr printed; Trace_printing.plain term);
          addsimps basic_ss [theorem]) with
        | Ok ss, _ -> ss
        | Error (exn, _), _ -> raise exn in
      check_eq "an ignored rule's reason prints nothing" ~show:string_of_int 0 !printed;
      let result = simp_conversion ss (prop "∃y:α. ⊤") in
      check "a potentially empty type stays potentially empty"
        (alpha_equal (right_side (conclusion result)) (prop "∃y:α. ⊤") && List.is_empty (context result)));
  run "rewrite patterns specialize predicates under binders" (fun () ->
      let equation = prop "∀(a:α) P. (∀x:α. x = a ⇒ P x) ⇔ P a" in
      let theorem = prove ~bound:World.intuitionistic equation (Reasoner.force []) in
      let ss = addsimps basic_ss [theorem] in
      let result = simp_conversion ss (prop "∀x:α. x = a ⇒ q") in
      check "a predicate may ignore the quantified variable"
        (alpha_equal (right_side (conclusion result)) (prop "q"));
      check "higher-order matching reconstructs a constructive equation"
        (is_constructive result && List.is_empty (hypotheses result));
      let ordinary = simp_conversion ss (prop "∀x:α. P x") in
      check "the rewrite does not assume the carrier is inhabited"
        (alpha_equal (right_side (conclusion ordinary)) (prop "∀x:α. P x")));
  run "a hypothesis may condition on types its left side lacks" (fun () ->
      (* [γ] belongs to the hypothesis's own variables, so matching cannot
         instantiate it, and the condition is a usable one. *)
      let rule = Conversion.assumption (prop "∀x:β. (f:β→γ) x = (c:γ) ⇒ (g:β→α) x = (d:α)") in
      let fact = Conversion.assumption (prop "(f:β→γ) (z:β) = (c:γ)") in
      let ss = addsimps basic_ss [rule; fact] in
      check "the quantified hypothesis rewrites under its condition" (normal ss "(g:β→α) (z:β) = (d:α)" = "⊤");
      refused_with "a theorem's own type variables are still not invented" "simp registration: its right side has a type variable its left side lacks"
        (fun () -> addsimps ~strict:true basic_ss [prove ~bound:World.intuitionistic (prop "∀x:α. (x = x) = ((λy:β. y) = (λy:β. y))")
           (gen_tac >> asm_full_simp_tac_ss basic_ss)]));

  run "a restricted simpset still closes a reflexive equation" (fun () ->
      let h = Conversion.assumption (prop "(a:nat) = b") in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "Suc a = Suc b")) with asl = ["h", h] } in
      check "simp only: h leaves nothing of Suc b = Suc b"
        (List.is_empty (fst (simp_tactic empty_ss [h] goal)));
      check "and with the assumptions in use as well"
        (List.is_empty (fst (assumptions_full_simp_tactic empty_ss [h] { goal with w = prop "Suc b = Suc (a:nat)" })));
      refused_with "an assumption named as a rewrite is not rewritten by itself" "simp: nothing to simplify" (fun () ->
          assumptions_full_simp_tactic empty_ss [h] { goal with w = prop "q" }));
  run "a rule from an assumption keeps its type variables" (fun () ->
      (* The assumption rests on itself, at α. Rewriting the same statement
         at β with it would instantiate the hypothesis too, leaving a proof
         that rests on something nobody assumed. *)
      let at ty = Printf.sprintf "Data.List.Distinct.distinct (Data.List.Basic.Nil : Data.List.Basic.list %s)" ty in
      let ss = addsimps empty_ss [Conversion.assumption (prop (at "α"))] in
      check "the assumption rewrites its own statement" (normal ss (at "α") = "⊤");
      check "but not the statement at another type" (alpha_equal (right_side (conclusion (simp_conversion ss (prop (at "β"))))) (prop (at "β"))));
  run "a rule whose right side holds an instance of its left is refused" (fun () ->
      (* Contextual rewriting reads the biconditional as [P x = (∃y. R x y ∧
         P y)], which would unfold [P y] under its binder without end. *)
      let rounded = Conversion.assumption (prop "(∀x:α. P x ⇔ (∃y. R x y ∧ P y)) ∧ q") in
      refused_with "it is not registered" "simp registration: it is looping: an instance of its left side occurs in its right side"
        (fun () -> addsimps ~strict:true empty_ss [Conversion.assumption (prop "∀x:α. P x ⇔ (∃y. R x y ∧ P y)")]);
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "q")) with asl = ["h", rounded] } in
      let small ss = configure ss {Search_control.default with max_steps = 2_000} in
      check "and simplifying beside it stays within a small budget"
        (List.is_empty (fst (asm_full_simp_tac_ss (small empty_ss) goal)));
      let commutative = addsimps ~strict:true empty_ss [Conversion.assumption (prop "∀x y:α. (f:α → α → α) x y = f y x")] in
      check "commutativity is still ordered rather than refused" (List.length (simp_rules commutative) = 1));
  run "an equation that would loop is read from right to left" (fun () ->
      (* [a = f a b], as an obtained witness gives it, rewrites [f a b] to
         [a]; read as written it would rewrite [a] inside its own right side. *)
      let h = Conversion.assumption (prop "(a:α) = (f:α → β → α) a b") in
      let small ss = configure ss {Search_control.default with max_steps = 2_000} in
      let ss = small (addsimps empty_ss [h]) in
      check "the rule is the reversed equation"
        (List.map conclusion (simp_rules ss) |> List.exists (alpha_equal (prop "(f:α → β → α) a b = a")));
      check "and closes the reversed statement" (normal ss "(f:α → β → α) a b = a" = "⊤");
      check "and rewrites under a context" (normal ss "(g:α → γ) ((f:α → β → α) a b) = g a" = "⊤");
      refused_with "strict registration takes the rule as written" "simp registration: it is looping: its left side occurs in its right side"
        (fun () -> addsimps ~strict:true empty_ss [h]);
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(g:α → γ) ((f:α → β → α) a b) = g a")) with asl = ["h", h] } in
      check "the assumption is used, not simplified away by its own reverse"
        (List.is_empty (fst (asm_full_simp_tac_ss (small empty_ss) goal))));
  run "a binder named as a fixed variable holds no occurrence of it" (fun () ->
      (* [⨆S ∈ A. F S] binds a variable named after its template's slot
         [y]; beside [y = ⨆S ∈ A. F S] that bound [y] is another variable,
         and the equation rewrites the fixed [y] as written. *)
      let h = Conversion.assumption (prop "(y:α) = (f:(α → prop) → α) (λy:α. (P:α → prop) y)") in
      let ss = addsimps ~strict:true empty_ss [h] in
      check "the rule is the equation as written"
        (List.map conclusion (simp_rules ss) |> List.exists (alpha_equal (prop "(y:α) = (f:(α → prop) → α) (λy:α. (P:α → prop) y)")));
      check "and rewrites the fixed variable"
        (alpha_equal (right_side (conclusion (simp_conversion ss (prop "(Q:α → prop) (y:α)"))))
           (prop "(Q:α → prop) ((f:(α → prop) → α) (λy:α. (P:α → prop) y))"));
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(Q:α → prop) (y:α)")) with asl = ["h", h] } in
      check "simp only: h rewrites it in a goal"
        (match simp_tactic empty_ss [h] goal with
         | [ left ], _ -> alpha_equal left.w (prop "(Q:α → prop) ((f:(α → prop) → α) (λy:α. (P:α → prop) y))")
         | _ -> false);
      refused_with "a schematic variable on the left is still refused" "simp registration: its left side is a variable"
        (fun () -> addsimps ~strict:true empty_ss [Conversion.assumption (prop "∀y:α. y = (f:(α → prop) → α) (λy:α. (P:α → prop) y)")]));
  run "a constant is not rewritten to a term on local variables" (fun () ->
      (* [Zero = b] says that [b] is [Zero]: rewriting [Zero] to [b] would
         put the variable where every other fact meant the constant. *)
      let h = Conversion.assumption (prop "Zero = (b:nat)") in
      let ss = addsimps empty_ss [h] in
      check "the variable is rewritten to the constant" (normal ss "(Q:nat → prop) b" = "Q Zero");
      check "and the constant is left alone" (normal ss "(Q:nat → prop) Zero" = "Q Zero");
      let q = Conversion.assumption (prop "(Q:nat → prop) Zero") in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "(Q:nat → prop) b")) with asl = ["h", h; "q", q] } in
      check "so the assumption about the constant closes the goal about the variable"
        (List.is_empty (fst (asm_full_simp_tac_ss empty_ss goal)));
      (* Nor to a term built on variables: [Zero = f u v] says that [f u v]
         is [Zero], and rewriting [Zero] to [f u v] would put [u] and [v]
         wherever the constant occurs. *)
      let h = Conversion.assumption (prop "Zero = (f:nat → nat → nat) u v") in
      let ss = addsimps empty_ss [h] in
      check "the term on variables is rewritten to the constant"
        (normal ss "(Q:nat → prop) ((f:nat → nat → nat) u v)" = "Q Zero");
      check "and the constant is left alone as well" (normal ss "(Q:nat → prop) Zero" = "Q Zero"));
  run "rules that would rewrite each other for ever are not both used" (fun () ->
      let small ss = configure ss {Search_control.default with max_steps = 2_000} in
      (* [c] to [p] to [f c] to [f p] ...: each substitution is admissible
         alone, and the second is not added beside the first. *)
      let substitutions = small (addsimps empty_ss
          [Conversion.assumption (prop "(p:α) = (f:α → α) c"); Conversion.assumption (prop "(c:α) = p")]) in
      check "substitutions that lead back to their variable stop"
        (normal substitutions "(c:α) = (f:α → α) c" = "c = f c");
      let reverses = small (addsimps empty_ss
          [Conversion.assumption (prop "(x:α) = (f:α → α) y"); Conversion.assumption (prop "(f:α → α) y = x")]) in
      check "an equation beside its reverse is used one way" (normal reverses "(g:α → β) x = g ((f:α → α) (y:α))" = "⊤"));
  run "a restricted simpset tidies the logical constants" (fun () ->
      check "with no rules at all" (normal empty_ss "⊤ ∧ ¬⊥" = "⊤");
      check "under a binder" (normal empty_ss "∀x:α. P x ⇒ ⊤" = "⊤");
      let rule = Conversion.assumption (prop "(a:α) = b") in
      check "and what a rule leaves" (normal (addsimps empty_ss [rule]) "(a:α) = b ∧ (p ∨ ⊥)" = "p");
      check "a repeated disjunct" (normal empty_ss "p ∨ p" = "p");
      check "a repeated conjunct" (normal empty_ss "p ∧ p" = "p");
      let rule = Conversion.assumption (prop "(a:α) = b") in
      check "and the repetition a rule leaves" (normal (addsimps empty_ss [rule]) "(P:α → prop) a ∨ P b" = "P b"));
  run "an assumption no rule can use still closes its own statement" (fun () ->
      (* [y] is not determined by [P x], so the conjunct gives no rule for
         [P x]; the statement as a whole still rewrites to ⊤. *)
      let fact = Conversion.assumption (prop "(∀x y:α. R x y ⇒ P y ⇒ P x) ∧ q") in
      let goal = { (mk_goal ~bound:World.intuitionistic (prop "q ∧ (∀x y:α. R x y ⇒ P y ⇒ P x)")) with asl = ["h", fact] } in
      check "the goal is closed" (List.is_empty (fst (assumptions_simp_tactic empty_ss [] goal))));
  run "an implication of ⊥ is a negation" (fun () ->
      check "it is written as one" (normal basic_ss "(p ⇒ ⊥) ∧ q" = "¬p ∧ q");
      let premise = Conversion.assumption (prop "∀x:α. P x ⇒ Q x ⇒ ⊥") in
      let ss = addsimps basic_ss [premise] in
      check "and a premise concluding ⊥ rewrites what it refutes"
        (normal ss "∀x:α. P x ⇒ ¬Q x" = "⊤"));
  run "one-point rewriting in any conjunct" (fun () ->
      List.iter (fun statement ->
          check ("the witness equation is found regardless of position in " ^ statement)
            (alpha_equal (right_side (conclusion (simp_conversion basic_ss (prop statement)))) (prop "P (a:α)")))
        ["∃x:α. P x ∧ x = a"; "∃x:α. P x ∧ a = x";
         "∃x:α. ⊤ ∧ (P x ∧ x = a)"];
      let closed = simp_conversion basic_ss (prop "∀P:α→prop. ∀a:α. (∃x:α. P x ∧ x = a) ⇔ P a") in
      check "no closed inhabitant of the domain is required"
        (alpha_equal (right_side (conclusion closed)) truth_term && List.is_empty (hypotheses closed) && List.is_empty (context closed));
      refused_with "a cyclic witness equation cannot eliminate its binder" "one-point rule: no conjunct equates the witness with a term free of it" (fun () ->
          Quantifier_conversion.exists_equation_conversion (prop "∃x:α. x = f x")));
  run "one-point rewriting of a universal" (fun () ->
      let rewrites statement expected =
        let th = Quantifier_conversion.forall_equation_conversion (prop statement) in
        check ("the universal " ^ statement ^ " is rewritten")
          (alpha_equal (right_side (conclusion th)) (prop expected));
        check "nothing is assumed" (is_constructive th && List.is_empty (hypotheses th))
      in
      rewrites "∀i:α. i = a ⇒ P i" "P (a:α)";
      rewrites "∀i:α. (∃x:β. P x ∧ i = f x) ⇒ Q i" "∀x:β. P x ⇒ Q ((f:β→α) x)";
      rewrites "∀i:α. R i ⇒ ∀y:β. (∃x:β. P x ∧ f x = i) ⇒ Q i y"
        "∀(y:β) (x:β). R ((f:β→α) x) ⇒ P x ⇒ Q (f x) y";
      rewrites "∀i:α. (i = a ∨ P i) ⇒ Q i" "(∀i:α. i = a ⇒ Q i) ∧ (∀i:α. P i ⇒ Q i)";
      rewrites "∀i:α. (∃x:β. x = x ∧ (P x ∨ i = f x)) ⇒ Q i"
        "(∀i:α. (∃x:β. x = x ∧ P x) ⇒ Q i) ∧ (∀i:α. (∃x:β. x = x ∧ i = f x) ⇒ Q i)";
      rewrites "∀i:α. P i ⇒ (∀y:β. i = a ⇒ R y) ∧ Q i"
        "(∀i:α. P i ⇒ ∀y:β. i = a ⇒ R y) ∧ (∀i:α. P i ⇒ Q i)";
      refused_with "a binder shadowing the variable hides its equations"
        "forall_equation_conversion: no premise fixes the bound variable"
        (fun () -> ignore (Quantifier_conversion.forall_equation_conversion (prop "∀i:α. ∀i:α. i = a ⇒ P i")));
      refused_with "and so does a cyclic equation"
        "forall_equation_conversion: no premise fixes the bound variable"
        (fun () -> ignore (Quantifier_conversion.forall_equation_conversion (prop "∀i:α. i = f i ⇒ P i")));
      check "a free variable named as a binder is not captured"
        (let th = simp_conversion basic_ss (prop "∀i:α. (∃x:α. P x ∧ i = g x) ⇒ Q i (x:α)") in
         alpha_equal (right_side (conclusion th)) (prop "∀y:α. P y ⇒ Q ((g:α→α) y) (x:α)")));
  run "one-point rewriting of an existential with a disjunct" (fun () ->
      let th = Quantifier_conversion.exists_disjunction_conversion (prop "∃x:α. Q x ∧ (P x ∨ x = a)") in
      check "the existential is split on the disjunction"
        (alpha_equal (right_side (conclusion th)) (prop "(∃x:α. Q x ∧ P x) ∨ (∃x:α. Q x ∧ x = a)"));
      check "nothing is assumed" (is_constructive th && List.is_empty (hypotheses th));
      check "and simplification then finds the witness" (normal basic_ss "∃x:α. x = a ∨ P x" = "⊤"));
  run "a congruence must give each premise its own result" (fun () ->
      (* Simplifying the first premise fixes [p'] throughout, so the second
         would no longer end in a variable when its turn came. *)
      let shared = Conversion.assumption (prop "∀p p' q. (p = p') ⇒ (q = p') ⇒ ((p ∧ q) = (p' ∧ p'))") in
      refused_with "a shared result variable is refused as the rule is added"
        "congruence rule: two premises share a result variable"
        (fun () -> addcongs basic_ss [ shared ]);
      let bound = Conversion.assumption (prop "∀p q. (p = q) ⇒ ((p ∧ q) = (q ∧ q))") in
      refused_with "and so is one the left side already mentions"
        "congruence rule: each premise needs a fresh result variable"
        (fun () -> addcongs basic_ss [ bound ]));
  run "the term order on terms alike to a great depth" (fun () ->
      (* Terms that agree everywhere their shallow structure is hashed, once
         a hash table decided their sizes; the order must still be exact. *)
      let f = make_variable ("f", make_function_type (nat_type, nat_type)) in
      let rec tower k tm = if k = 0 then tm else tower (k - 1) (make_application (f, tm)) in
      let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
      let tall = tower 20_000 x and taller = tower 20_001 x and other = tower 20_000 y in
      check "a larger term is greater" (term_ord taller tall > 0 && term_ord tall taller < 0);
      check_eq "and terms of one size fall to the alpha-order" ~show:string_of_int
        (compare (alpha_compare tall other) 0) (compare (term_ord tall other) 0);
      check "a term is equal to itself" (term_ord tall (tower 20_000 x) = 0));
  run "the term order on shared terms costs their distinct nodes" (fun () ->
      (* Each level applies [g] to the level below twice, one shared node:
         as trees these terms have about 2⁶⁰ nodes. *)
      let g = make_variable ("g", make_function_type (nat_type, make_function_type (nat_type, nat_type))) in
      let rec doubled k tm = if k = 0 then tm else let below = doubled (k - 1) tm in make_applications (g, [ below; below ]) in
      let x = make_variable ("x", nat_type) and y = make_variable ("y", nat_type) in
      let order left right = Work_budget.measured (fun () -> term_ord left right) in
      let same, same_work = order (doubled 60 x) (doubled 60 x) in
      check (Printf.sprintf "terms alike are equal in %d steps of work" same_work) (same = 0 && same_work < 10_000);
      let differ, differ_work = order (doubled 60 x) (doubled 60 y) in
      check (Printf.sprintf "terms differing at their leaves are ordered in %d steps of work" differ_work)
        (compare differ 0 = compare (alpha_compare x y) 0 && differ_work < 10_000));
  run "congruence rules" (fun () ->
      let classical_ss = addcongs basic_ss [ classical_disj_cong ] in
      check "constructively a disjunct says nothing about the other" (normal basic_ss "p ∨ ¬p" = "p ∨ ¬p");
      let th = simp_conversion classical_ss (prop "p ∨ ¬p") in
      check "with the classical congruence it does" (alpha_equal (right_side (conclusion th)) truth_term);
      check "and the grade records the excluded middle" (at World.classical th);
      refused_with "so under I it is passed over, and the failure says why" "simp: grade C exceeds the goal's grade I" (fun () ->
          prove ~bound:World.intuitionistic (prop "p ∨ ¬p") (simp_tac_ss classical_ss));
      check "and accepted at C"
        (at World.classical (prove ~bound:(World.classical) (prop "p ∨ ¬p") (simp_tac_ss classical_ss))));
  run "a double negation goes only where the goal's bound admits the excluded middle" (fun () ->
      let goal = prop "¬¬p ⇒ p" in
      check "at C the standard simpset removes it, and the grade records the excluded middle"
        (at World.classical (prove ~bound:World.classical goal (simp_tac_ss basic_ss)));
      refused_with "at I the procedure does not apply, so nothing is passed over for grade" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic (prop "¬¬p") (simp_tac_ss basic_ss));
      check "nor does it under no bound, as packages simplify, which stays at I"
        (normal basic_ss "¬¬p" = "¬¬p");
      refused_with "simp only leaves it out, as it leaves out the standard rules" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.classical (prop "¬¬p") (simp_tac_ss (clear_simps basic_ss))));
  run "a double negation goes only where it is assumed" (fun () ->
      (* Where [¬¬p] is to be proved, the intuitionistic search refutes [¬p];
         [p] would need the excluded middle, which it does not assume. *)
      let standing polarity s =
        let ss = with_polarity (with_bound basic_ss World.classical) polarity in
        Printer.string_of_term (Printer.options (Environment.syntax environment))
          (right_side (conclusion (simp_conversion ss (prop s)))) in
      check "an assumption loses it" (standing Negative "¬¬p" = "p");
      check "a conclusion keeps it" (standing Positive "¬¬p" = normal basic_ss "¬¬p");
      check "a conclusion's premise is assumed" (standing Positive "¬¬p ⇒ q" = "p ⇒ q");
      check "an assumption's premise is to be proved" (standing Negative "¬¬p ⇒ q" = normal basic_ss "¬¬p ⇒ q");
      check "an equation's sides are read both ways" (standing Negative "(¬¬p) = q" = normal basic_ss "(¬¬p) = q");
      (* Only the double negation reads where its term stands: a term met
         assumed and again to be proved, which no such rewrite reads, is
         simplified once, as it is under a constructive bound.  Simplified
         afresh at each place, a conditional rule whose condition meets the
         rule again under a premise was rewritten anew at every level, and
         exhausted the budget at C where at I it is cut off at once. *)
      let visits = ref 0 in
      let target = prop "(f : α → prop) a" in
      let counted = add_proc basic_ss "count" None (fun _ tm ->
          if alpha_equal tm target then incr visits;
          raise Not_applicable) in
      ignore (simp_conversion (with_polarity (with_bound counted World.classical) Positive) (prop "((f : α → prop) a ⇒ q) ∨ f a"));
      check_eq "a term no rewrite reads the place of is simplified once wherever it stands" ~show:string_of_int 1 !visits;
      check "as is a function's argument" (standing Negative "(f : prop → prop) (¬¬p)" = normal basic_ss "(f : prop → prop) (¬¬p)");
      refused_with "the tactic leaves a conclusion's" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.classical (prop "¬¬p") (simp_tac_ss basic_ss));
      List.iter (fun (name, lemma) ->
          check_ok name (check_document Fixture.theory ("theory DoubleNegation where\nopen Sets.Set.Basic\n" ^ lemma)))
        ["auto refutes the negation of a witness's property", {|lemma (at grade C) witness:
    fixes P Q : α → prop
  assumes ∃p. Q p
      and ¬(∃p. ¬P p ∧ Q p)
    shows ∃p. Q p ∧ ¬¬P p
using assms
by auto
|};
         "and of a member's", {|lemma (at grade C) member:
    fixes S T : set α
      and R : α → β → prop
      and x : β
  assumes x ∈ {y | ∃p ∈ S. R p y} ∖ {y | ∃p ∈ S. p ∉ T ∧ R p y}
    shows ∃p. R p x ∧ ¬(p ∉ T)
using assms
by auto
|};
         "and obtains it", {|lemma (at grade C) obtained:
    fixes S T : set α
      and R : α → β → prop
      and x : β
  assumes x ∈ {y | ∃p ∈ S. R p y} ∖ {y | ∃p ∈ S. p ∉ T ∧ R p y}
    shows ¬(∀p. R p x ⇒ p ∉ T)
proof -
  obtain p where hull: R p x
             and missing: ¬(p ∉ T)
    using assms
    by auto
  then show ?thesis
    by auto
qed
|}]);
  run "a conditional rule met again under its own condition costs as much at C as at I" (fun () ->
      (* The local rule [x ∈ {…} ⇒ x ∈ E] has a condition whose centraliser
         unfolds to a quantifier over [E], whose premise meets the rule
         again, a level deeper each time.  At I the levels are memoised and
         cut off at once; at C each was simplified afresh at every place it
         stood, and the budget ran out. *)
      let foundation = Foundation.create (Bootstrap.create ()) in
      let theories = Library_fixture.load_all foundation
          ["Algebra.Group.Basic"; "Algebra.Group.Subgroup.Centraliser.Basic"; "Algebra.Monoid"; "Sets.Set.Basic"] in
      let theory = Theory.import ~name:(Theory_name.of_string "CentraliserFixture") foundation theories in
      let source = Source.make ~uri:"memory:///CentraliserBound.grd" ~version:0 {|theory CentraliserBound where
open Algebra.Group.Basic
open Algebra.Group.Subgroup.Centraliser.Basic
open Algebra.Monoid
open Sets.Set.Basic
lemma (at grade C) bound:
    fixes α : {group}
      and A S E : set α
      and p : ℕ
  assumes sub: ∀x ∈ {x ∈ S ∩ centraliser_set E | x ^ p = 1}. x ∈ E
      and centralising: A ⊆ centraliser_set E
    shows A ⊆ centraliser_set {x ∈ S ∩ centraliser_set E | x ^ p = 1}
proof -
  have ∀x ∈ {x ∈ S ∩ centraliser_set E | x ^ p = 1}. x ∈ E
    using sub
    by auto
  then show ?thesis
    using centralising
    by (auto simp: subset.def)
qed
|} in
      let document = success (parse_theory source) in
      check_ok "the centraliser bound at C" (Theory_document.check (Theory.import ~name:document.name theory []) document));
  run "ordered rewriting" (fun () ->
      let both_ways =
        repeat gen_tac >> eq_tac >> disch_then strip_assume_tac >> repeat conj_tac >> first_assum accept_tac
      in
      let comm = prove ~bound:World.intuitionistic (prop "∀p q. (p ∧ q) = (q ∧ p)") both_ways in
      let assoc = prove ~bound:World.intuitionistic (prop "∀p q r. ((p ∧ q) ∧ r) = (p ∧ (q ∧ r))") both_ways in
      let left_comm = prove ~bound:World.intuitionistic (prop "∀p q r. (p ∧ (q ∧ r)) = (q ∧ (p ∧ r))") both_ways in
      let ac = addsimps empty_ss [ comm; assoc; left_comm ] in
      check "a permutative rule terminates" (normal ac "q ∧ p" = "p ∧ q");
      check "and normalises modulo associativity and commutativity"
        (normal ac "(r ∧ q) ∧ p" = "p ∧ q ∧ r" && normal ac "q ∧ (p ∧ r)" = "p ∧ q ∧ r");
      let nested = prop "f p ∧ (f p ∧ f (f p))" in
      let result = simp_conversion ac nested in
      check "compound operands cannot cycle between association and permutation"
        (alpha_equal (right_side (conclusion result)) nested && is_constructive result
         && List.for_all (fun v -> List.exists (alpha_equal v) (free_variables nested)) (context result)
         && List.is_empty (hypotheses result));
      let mixed = prop "(f p ∧ f (f p)) ∧ f p" in
      check "different associations reach the same compound normal form"
        (alpha_equal (right_side (conclusion (simp_conversion ac mixed))) nested);
      check "right association decreases the permutation order"
        (term_ord (prop "(f p ∧ f (f p)) ∧ f p")
           (prop "f p ∧ (f (f p) ∧ f p)") > 0);
      check "subtree ordering is alpha-invariant under abstractions"
        (term_ord (prop "∀x:prop. f x ∧ x") (prop "∀y:prop. f y ∧ y") = 0));
  run "conditional rewriting" (fun () ->
      let conditional = prop "(∀x:α. p x ⇒ f x = g x) ⇒ p a ⇒ f a = g a" in
      check "a condition is discharged by simplification"
        (is_constructive (prove ~bound:World.intuitionistic conditional (repeat disch_tac >> simp (Environment.snapshot environment).simplifier [])));
      refused_with "and not at all beyond the depth limit" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic conditional (repeat disch_tac >> asm_full_simp_tac_ss (set_limit (Environment.snapshot environment).simplifier 0)));
      let chain = prop "p ⇒ (p ⇒ q) ⇒ (q ⇒ (x:α) = y) ⇒ x = y" in
      check "conditions are solved recursively"
        (is_constructive (prove ~bound:World.intuitionistic chain (repeat disch_tac >> assumptions_simp_tactic (Environment.snapshot environment).simplifier [])));
      refused_with "to the depth allowed" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic chain (repeat disch_tac >> asm_simp_tac_ss (set_limit (Environment.snapshot environment).simplifier 1))));
  run "memoized conversions respect conditional scopes" (fun () ->
      let premise = prop "p ⇒ (x:α) = y" in
      let ss = addsimps basic_ss [Conversion.assumption premise] in
      let result = simp_conversion ss (prop "(p ⇒ (x:α) = y) ∧ (x = y)") in
      check "a rewrite justified under p is not reused outside p"
        (alpha_equal (right_side (conclusion result)) (prop "(x:α) = y")
         && List.equal term_equal (hypotheses result) [premise] && is_constructive result));
  run "a rewrite result is memoized only in the context that made it" (fun () ->
      (* Under q the conjunction q ∧ r is r; outside it, it stays.  Its
         normal form in one place must not answer it in the other, in
         either order of visiting. *)
      check "the assumption's scope is visited first"
        (normal basic_ss "((q:prop) ⇒ (g:prop → prop) (q ∧ (r:prop))) ∧ g (q ∧ r)"
         = "(q ⇒ g r) ∧ g (q ∧ r)");
      check "or last"
        (normal basic_ss "(g:prop → prop) ((q:prop) ∧ (r:prop)) ∧ (q ⇒ g (q ∧ r))"
         = "g (q ∧ r) ∧ (q ⇒ g r)"));
  (* Four hundred rules for f at arguments of another shape. *)
  let crowd = List.init 400 (fun i ->
      Conversion.assumption (prop (Printf.sprintf "∀x:nat. (f:nat → nat) ((c%d:nat → nat) x) = Suc x" i))) in
  run "a rule whose head matching instantiates still fires among many" (fun () ->
      let flexible = Conversion.assumption (prop "∀g:nat → nat. g (k:nat) = Zero") in
      check "it rewrites an application of any head"
        (normal (addsimps basic_ss [flexible]) "Suc (k:nat) = Zero" = "⊤");
      check "also in a simpset whose other rules the index leaves out"
        (normal (addsimps basic_ss (flexible :: crowd)) "Suc (k:nat) = Zero" = "⊤"));
  run "rules of another shape cost no rule attempts" (fun () ->
      let relevant = Conversion.assumption (prop "∀x:nat. (f:nat → nat) ((a:nat → nat) x) = Suc x") in
      let attempts ss =
        let result, report = Proof_trace.record Proof_trace.Conversion "simp" (fun () ->
            simp_conversion ss (prop "(f:nat → nat) ((a:nat → nat) (x:nat)) = Suc x")) in
        (match result with
         | Ok th -> check "the relevant rule closes the equation" (alpha_equal (right_side (conclusion th)) truth_term)
         | Error (error, _) -> raise error);
        List.fold_left (fun total (rule : Proof_trace.rule) -> total + rule.attempts) 0 report.rules in
      let alone = attempts (addsimps basic_ss [ relevant ]) in
      let crowded = attempts (addsimps basic_ss (relevant :: crowd)) in
      check (Printf.sprintf "four hundred irrelevant rules add no attempts (%d with them, %d without)" crowded alone)
        (crowded <= alone + (alone / 10)));
  run "cyclic conditions stop without consuming the work budget" (fun () ->
      (* The list length induction hypothesis gives both directions of an
         equivalence. Neither condition should recursively justify itself. *)
      let p = prop "p" and q = prop "q" in
      let forward = Conversion.assumption (make_implication (p, q)) in
      let backward = Conversion.assumption (make_implication (q, p)) in
      let cyclic = addsimps basic_ss [forward; backward] in
      let cyclic = configure cyclic {Search_control.default with max_steps = 500} in
      let result = simp_conversion cyclic p in
      check "an unsupported cycle leaves the proposition unchanged"
        (alpha_equal (right_side (conclusion result)) p);
      let grounded = simp_conversion (addsimps cyclic [Conversion.assumption q]) p in
      check "an independent premise still discharges the condition"
        (alpha_equal (right_side (conclusion grounded)) truth_term);
      check "the successful conversion retains its assumptions"
        (not (List.is_empty (hypotheses grounded)) && is_constructive grounded));
  run "induction hypotheses remain logical rules" (fun () ->
      let step = Conversion.assumption (prop "∀x:α. (∀y:α. R y x ⇒ P y) ⇒ P x") in
      let ss = addsimps basic_ss [step] |> fun ss ->
        configure ss {Search_control.default with max_steps = 500} in
      let target = prop "P (a:α)" in
      let result = simp_conversion ss target in
      check "fresh predecessor binders cannot restart conditional rewriting"
        (alpha_equal (right_side (conclusion result)) target && is_constructive result);
      let grounded = simp_conversion (addsimps ss [Conversion.assumption target]) target in
      check "an independently known instance still simplifies"
        (alpha_equal (right_side (conclusion grounded)) truth_term));
  run "procedures" (fun () ->
      let rec value tm =
        match tm with
        | Application (Constant ({ name = "Suc"; _ }, _), n, _) -> 1 + value n
        | Constant ({ name = "Zero"; _ }, _) -> 0
        | _ -> raise Not_applicable
      in
      let decide _ tm =
        if not (is_equation tm) then raise Not_applicable;
        let l, r = destruct_equation tm in
        let j = value l and k = value r in
        if j = k then Logic.to_equals_truth (Conversion.reflexive l) else Logic.to_equals_falsity (Nat_representation.numeral_ne j k)
      in
      let ss = add_proc basic_ss "numerals" (Some "=") (fun _ -> decide ()) in
      check "a procedure decides numeral equations" (normal ss "Suc (Suc Zero) = Suc Zero" = "⊥");
      check "and is not asked about other terms" (normal ss "f (Suc Zero) = g Zero" = "f (Suc Zero) = g Zero");
      let asked = ref [] in
      let numbers = fst (destruct_type nat_type) and propositions = fst (destruct_type prop_type) in
      let typed = add_proc ~operand:propositions basic_ss "propositions" (Some "=") (fun _ _ ->
          asked := "propositions" :: !asked; raise Not_applicable) in
      let typed = add_proc ~operand:numbers typed "numerals" (Some "=") (fun _ tm ->
          asked := "numerals" :: !asked; decide () tm) in
      check "a procedure for the equations of a type decides them" (normal typed "Suc (Suc Zero) = Suc Zero" = "⊥");
      check "and one for another type is not asked" (not (List.mem "propositions" !asked));
      asked := [];
      ignore (normal typed "(p ∧ q) = q");
      check "an equation of propositions is asked of its own procedure alone"
        (!asked <> [] && List.for_all (String.equal "propositions") !asked));
  run "split rules" (fun () ->
      let bits = List.hd (Package.define_types environment (Parser.parse_datatype (Environment.syntax environment) "data bits = Bnil | Bcons bits")) in
      let define text = ignore ((Definition.define environment) (Parser.parse_definition (Environment.syntax environment) text)) in
      define "fun depth : bits → nat where depth Bnil = Zero | depth (Bcons b) = Suc (depth b)";
      define "fun bcase : α → (bits → α) → bits → α where bcase n c Bnil = n | bcase n c (Bcons b) = c b";
      let rule = mk_split bits.Datatype.cases in
      check "a cases theorem yields a split rule at the same grade" (is_constructive rule);
      let ss = addsplits (Environment.snapshot environment).simplifier [ rule ] in
      check "which the simpset holds and can give back" (List.length (splits ss) = 1);
      check "and the default simpset holds none" (List.is_empty (splits (Environment.snapshot environment).simplifier));
      let goal = prop "∀b. bcase Zero (λc. Suc (depth c)) b = Zero ∨ (∃m. bcase Zero (λc. Suc (depth c)) b = Suc m)" in
      check "the scrutinee of a case combinator splits, and each case closes"
        (is_constructive (prove ~bound:World.intuitionistic goal (gen_tac >> asm_full_simp_tac_ss ss)));
      refused_with "where without the rule there is nothing the simplifier can do" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic goal (gen_tac >> asm_full_simp_tac_ss (Environment.snapshot environment).simplifier));
      refused_with "and a limit of zero turns splitting off" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic goal (gen_tac >> asm_full_simp_tac_ss (set_split_limit ss 0)));
      (* As in Isabelle, a recursive function waiting for a constructor is
         no case combinator: splitting its argument would only unfold it
         once more, on a new tail. *)
      refused_with "a recursive function does not split its argument" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic (prop "∀b. depth b = Zero ∨ (∃m. depth b = Suc m)")
            (gen_tac >> asm_full_simp_tac_ss ss));
      check "a case analysis does not set itself off again"
        (normal ss "bcase Zero (λc. Suc (depth c)) (b:bits) = Zero ∨ (∃m. bcase Zero (λc. Suc (depth c)) b = Suc m)" = "⊤");
      (* As Isabelle's split_asm, a case expression in an assumption splits
         into the disjunction of the cases it may be in. *)
      let known = prop "∀b. bcase Zero (λc. Suc Zero) b = Suc Zero ⇒ ∃c. b = Bcons c" in
      check "a case expression in an assumption splits into its cases"
        (is_constructive (prove ~bound:World.intuitionistic known (gen_tac >> disch_tac >> asm_full_simp_tac_ss ss)));
      refused_with "which without the rule stays as it is" "simp: nothing to simplify" (fun () ->
          prove ~bound:World.intuitionistic known (gen_tac >> disch_tac >> asm_full_simp_tac_ss (clear_splits ss)));
      check "a theorem that is not a split rule is ignored" (List.equal (fun a b -> compare_thm a b = 0) (splits (addsplits ss [ Logic.truth ])) (splits ss));
      (* The scrutinee is abstracted by a variable named away from every
         variable of the goal, bound ones too: here [z] is bound around an
         occurrence of the scrutinee, which it would otherwise capture. *)
      let beneath = prop "∀z:bits. bcase Zero (λc. Zero) (b:bits) = depth z" in
      let scrutinee = List.find (fun v -> fst (Syntax.destruct_variable v) = "b") (free_variables beneath) in
      check "a split beneath a binder named like its variable still applies"
        (match apply_split (split_of_thm rule) scrutinee beneath with
         | th -> alpha_equal (left_side (conclusion th)) beneath
         | exception Refusal.Refused {reason = message; _} -> prerr_endline message; false));
  run "the goal a simplification leaves has each variable once" (fun () ->
      let w = prop "(x:nat) ∈ a ∪ b ⇒ x ∈ b ∩ a" in
      let goal = mk_goal ~bound:World.intuitionistic w in
      match fst (assumptions_full_simp_tactic (Environment.snapshot environment).simplifier (List.map fact ["Sets.Set.Basic.empty.def"; "Sets.Set.Basic.univ.def"; "Sets.Set.Basic.union.def"; "Sets.Set.Basic.inter.def"; "Sets.Set.Basic.diff.def"; "Sets.Set.Basic.compl.def"; "Sets.Set.Basic.insert.def"; "Sets.Set.Basic.delete.def"; "Sets.Set.Basic.image.def"; "Sets.Set.Basic.subset.def"; "Sets.Set.Basic.in_collect"]) goal) with
      | [ left ] ->
          let names = List.map (fun v -> fst (destruct_variable v)) left.ctx in
          check_eq "no variable of the context is repeated" ~show:(String.concat ", ")
            (List.sort_uniq compare names) names
      | _ -> check "the simplification leaves one goal" false);
  run "a rule settles by class inference a dictionary its left side leaves open" (fun () ->
      (* [ignore x point] mentions no dictionary of [x]'s type, which
         [toward] on the right takes; matching [x] fixes that type, and the
         dictionary is the one class inference finds there. *)
      let checked body = check_document (Foundation.create (Bootstrap.create ())) ({|theory SettledDictionaries where
class pointed α where
  point : α
instance pointed nat where
  def point : nat where point = Zero
by truth
def ignore : α → β → β where
  ignore x y = y
def toward : (pointed α, pointed β) ⇒ α → β where
  toward x = ignore (x = point) point
lemma ignore_point:
  fixes x : α
    and α β : {pointed}
  shows ignore x (point : β) = toward x
by (simp only: toward.def ignore.def)
|} ^ body) in
      check_ok "at an instance" (checked {|lemma at_nat:
  fixes x : nat
  shows ignore x (point : nat) = toward x
by (simp only: ignore_point)
|});
      check_ok "at a type variable, by the goal's own dictionary" (checked {|lemma at_variable:
  fixes x : γ
    and γ : {pointed}
  shows ignore x (point : nat) = toward x
by (simp only: ignore_point)
|});
      rejected "never where the type has no instance" ~code:"proof.failed" ~message:"simp: nothing to simplify"
        (checked {|lemma at_prop:
  fixes x : prop
  shows ignore x (point : nat) = point
by (simp only: ignore_point)
|}));
  run "a rule's instance beyond the bound through its dictionaries is passed over" (fun () ->
      (* [below_less] holds at I in every [total] type, but the [total]
         instance at [prop] is classical, so its instance there is at C.
         Under an intuitionistic bound it is passed over when [below p p]
         is simplified, and the intuitionistic [irreflexive] then proves
         the goal it stands in, which the rewrite to [less p p] would have
         hidden. *)
      let checked body = check_document (Foundation.create (Bootstrap.create ())) ({|theory GradedInstances where
class strict α where
  below : α → α → prop
class strict α ⇒ total α where
  less : α → α → prop
satisfying
  below_iff_less: below x y ⇔ less x y,
  decided: less x y ∨ ¬less x y
instance strict prop where
  def below : prop → prop → prop where
    below p q = (¬p ∧ q)
by truth
instance (at grade C) total prop where
  def less : prop → prop → prop where
    less p q = (¬p ∧ q)
by (simp add: strict_prop.unfoldings less.def; blast)
lemma irreflexive [simp]:
  fixes p : prop
  shows ¬below p p
by (simp add: strict_prop.unfoldings)
lemma below_less [simp]:
  fixes α : {total}
    and x y : α
  shows below x y ⇔ less x y
by (rule total.below_iff_less)
|} ^ body) in
      check_ok "the intuitionistic rule proves the goal at I" (checked {|lemma irreflexive_again:
  fixes p : prop
  shows ¬below p p
by simp
|});
      rejected "without it the failure names the grade" ~code:"proof.failed" ~message:"simp: grade C exceeds the goal's grade I"
        (checked {|lemma irreflexive_again:
  fixes p : prop
  shows ¬below p p
by (simp del: irreflexive)
|}));
  (* A theory's successive simpsets are joined with the hidden theories'
     from the join before: each way the next simpset may differ gives the
     join made afresh. *)
  run "a simpset joined again from an earlier join is the join made afresh" (fun () ->
      let rule s = simp_conversion basic_ss (prop s) in
      let first = rule "(p:prop) ∨ ⊥" and second = rule "(p:prop) ∧ ⊤" and third = rule "⊤ ∧ (p:prop)" in
      let before = addsimps basic_ss [first] and other = addsimps basic_ss [second] in
      let joined = merge [before; other] in
      let proc _ _ = raise Not_applicable in
      List.iter (fun (what, simpset) ->
          check ("the join again agrees with a fresh join: " ^ what)
            (disagreement (rejoin ~before ~joined simpset other) (merge [simpset; other]) = None))
        ["nothing changed", before;
         "a rule added", addsimps before [third];
         "a rule added that the other has", addsimps before [second];
         "a rule deleted", delsimps before [first];
         "a procedure added", add_proc before "never applies" None proc;
         "a dictionary type added", add_dictionary_type before (type_ "Data.List.Basic.list" [alpha_type])]);
  finish ()
