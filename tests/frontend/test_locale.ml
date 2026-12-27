(** Interpretations transport proofs, never merely parameter substitutions. *)
open Graded
open Check

let signature = Kernel.Signature.initial
let p = Kernel.make_variable ("p", Kernel.prop_type)
let q = Kernel.make_variable ("q", Kernel.prop_type)

(* A fresh foundation, so that no block sees another's declarations. *)
let fresh () = Foundation.create (Bootstrap.create ())

(* The theory [name] importing [imports] over [base], checked from [body]. *)
let checked ~base ?(imports = []) name body =
  check_theory (Theory.import ~name:(Theory_name.of_string name) base imports) name body

let build ~base ?imports name body = (success (checked ~base ?imports name body)).theory

let fact_theorem theory name = List.hd (Theory.fact theory (Ident.of_string name)).theorems

(* The kernel declarations of a signature, compared by name and type. *)
let same_declarations a b =
  List.equal (fun (n, t) (m, u) -> String.equal n m && Kernel.type_equal t u) (Kernel.constants a) (Kernel.constants b)

(* The facts of the locale [Source] in {!locale_tower}. *)
let tower_facts = 40

(* A theory whose locale [Source] has {!tower_facts} facts, which reach the
   locale [Outer] through two sublocale edges, so that each of them is
   derived at three levels, followed by [context] inside [Outer]. *)
let locale_tower ~context =
  let source = String.concat "" (List.init tower_facts (fun index ->
      Printf.sprintf "  lemma fact%d: shows p ∧ p by (split; exact premise)\n" index)) in
  Printf.sprintf {|
locale Source = fixes p : prop assumes premise: p where
%send
locale Middle = First: Source p + fixes p : prop
locale Outer = Second: Middle p + fixes p : prop
context Outer where
%s
end
|} source context

(* The deferred computations of checking the theory [body], which derive
   the transported facts and their localisations. *)
let derivations ?(observe = false) body =
  let total = ref 0 in
  let checked = Theory.profile_local_values ~now:(fun () -> 0.) ~phase:(fun _ _ -> ())
      ~count:(fun name count -> if name = "local-deferred-computations" then total := !total + count)
      (fun () ->
        let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
        let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where " ^ body) in
        Theory_document.check ~options:{Theory_document.default_check_options with observe}
          initial (success (parse_theory source))) in
  ignore (success checked);
  !total

let () =
  run "locale transport discharges precisely the proved assumptions" (fun () ->
      let locale = Locale.make signature ~parameters:[p; q] ~assumptions:["premise", p; "step", Syntax.make_implication (p, q)] in
      let local = Logic.modus_ponens (Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) (Syntax.make_implication (p, q))) (Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) p) in
      let template = Locale.export locale local in
      let instance = Locale.instantiate locale [Syntax.truth_term; Syntax.truth_term] in
      let proof = Logic.list_conj [Logic.truth; Logic.discharge Syntax.truth_term Logic.truth] in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic (Locale.obligation instance) in
      let morphism = Locale.certify signature goal instance proof in
      let result = Locale.transport morphism template in
      check "closed constructive conclusion" (closed_constructive result && Kernel.alpha_equal (Kernel.conclusion result) Syntax.truth_term);
      refused_with "unproved assumptions rejected" "proof: the proof has the wrong conclusion" (fun () -> Locale.certify signature goal instance Logic.truth);
      refused_with "unrelated template rejected" "the theorem does not assume the locale's assumptions in order" (fun () -> Locale.transport morphism (Logic.generalise_list [p; q] Logic.truth)));
  run "locale instantiation shares types without changing target variables" (fun () ->
      let x = Kernel.make_variable ("x", Kernel.alpha_type) and y = Kernel.make_variable ("y", Kernel.alpha_type) in
      let locale = Locale.make signature ~parameters:[x; y] ~assumptions:[] in
      refused_with "inconsistent shared parameter types rejected" "the argument ⊤ : prop for parameter y of the locale instantiates the parameter types inconsistently with the earlier arguments" (fun () -> Locale.instantiate locale [x; Syntax.truth_term]);
      let instance = Locale.instantiate locale [x; y] in
      refused_with "unused empty-type arguments still need a context" "interpretation argument escapes its parameter context" (fun () ->
          Locale.certify signature (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) instance Logic.truth);
      let goal = Tactics.mk_goal ~bound:World.choice ~ctx:[x; y] Syntax.truth_term in
      let morphism = Locale.certify signature goal instance Logic.truth in
      let template = Locale.export locale (Conversion.weaken [x; y] Logic.truth) in
      let th = Locale.transport morphism template in
      check "transport retains empty-type dependencies"
        (List.exists (Kernel.term_equal x) (Kernel.context th) && List.exists (Kernel.term_equal y) (Kernel.context th)));
  run "local value profiles distinguish deferred work from reuse" (fun () ->
      let theory = build ~base:(fresh ()) "Profiled"
          "locale Local = fixes p : prop assumes held: p" in
      let theory = Theory.enter_locale theory (Ident.of_string "Local") in
      let _, locale = Theory.locale theory (Ident.of_string "Profiled.Local") in
      let _, given = List.hd (Locale.assumptions locale) in
      let template = Locale.export locale (Kernel.assume given) in
      let name = Namespace.qualify (Theory.scope theory) (Ident.of_string "retained_fact") in
      let theory = Theory.publish theory name [template] in
      let _, read = Theory.prepare_local_facts theory in
      let measure () =
        let clock = ref 0 and counts = ref [] and phases = ref [] in
        let now () = incr clock; float_of_int !clock in
        let phase name seconds = phases := (name, seconds) :: !phases in
        let count name items = counts := (name, items) :: !counts in
        let facts = Theory.profile_local_values ~now ~phase ~count read in
        List.hd (List.assoc "retained_fact" facts), !counts, !phases in
      let cold, initial, phases = measure () in
      let warm, reused, no_phases = measure () in
      check "a cold template computes and publishes once"
        (List.assoc "local-deferred-computations" initial = 1
         && List.assoc "local-deferred-publications" initial = 1
         && List.assoc "local-deferred-races-lost" initial = 0);
      check "the cold profile distinguishes localisation and sharing"
        (List.assoc "local-template-localisation" phases = 1.
         && List.assoc "local-theorem-sharing" phases = 1.);
      check "reuse returns the same theorem and performs no transport work"
        (warm == cold && List.assoc "local-deferred-computations" reused = 0 && no_phases = []));
  run "plain locale transport need not derive the source's unused closed export" (fun () ->
      let inherited body =
        let theory = build ~base:(fresh ()) "Profiled" ({|
locale Source = fixes p : prop assumes premise: p where
|} ^ body ^ {|
end
locale Middle = First: Source p + fixes p : prop
locale Outer = Second: Middle p + fixes p : prop
|}) in
        Theory.enter_locale theory (Ident.of_string "Outer") in
      let localised body =
        let theory = inherited body in
        let _, read = Theory.prepare_local_facts theory in
        let clock = ref 0 and names = ref [] in
        let now () = incr clock; float_of_int !clock in
        ignore (Theory.profile_local_values ~now ~phase:(fun label _ -> names := label :: !names)
                  ~count:(fun _ _ -> ()) read);
        let fact = List.hd (List.assoc "Second.First.result" (Theory.local_values theory)) in
        let _, locale = Option.get (Theory.target theory) in
        check "the localised theorem has the exact exported and replayed sequent"
          (same_theorem fact.Fact_value.theorem (Locale.localise locale (Locale.export locale fact.theorem)));
        fact, !names in
      let ordinary, ordinary_phases = localised "  lemma result: shows p by exact premise\n" in
      check "the checked bridge still computes the local proof"
        (List.mem "local-bridge" ordinary_phases && Fact_value.case_names ordinary = None);
      check "the plain proof never computes its source export for presentation"
        (not (List.mem "local-source-exported" ordinary_phases));
      let annotated, annotated_phases = localised {|
  lemma result: obtains (available) where p
  proof show ?thesis by (rule available; exact premise) qed
|} in
      check "the annotated path still reads the source value and retains its case name"
        (List.mem "local-source-exported" annotated_phases
         && Fact_value.case_names annotated = Some ["available"]));
  run "a proof in a locale localises only the facts its text can cite" (fun () ->
      let derived lemma = derivations (locale_tower ~context:lemma) in
      let nothing = derived "" in
      let plain = derived "  lemma plain: shows ⊤ by truth" in
      let named = derived "  lemma named: shows p ∧ p by (exact Second.First.fact7)" in
      let sublocale = derived "  sublocale Extra: Source p by assumption" in
      let stated = derived "  lemma stated: shows p ∧ p by (exact ‹p ∧ p›)" in
      measure "derivations: %d with no lemma, %d with a plain one, %d citing a fact, %d with a sublocale, %d citing a statement"
        nothing plain named sublocale stated;
      check "a proof that cites no fact of the locale derives none of them" (plain - nothing < tower_facts);
      check "a proof that cites one fact by name derives it and what it rests on, not the others" (named - nothing < tower_facts);
      check "a sublocale whose proof cites no fact derives none of them" (sublocale - nothing < tower_facts);
      check "a proof that cites a statement may read any fact, and derives them" (stated - nothing >= tower_facts));
  run "a case split derives only the facts its decision reads" (fun () ->
      (* No rule decides the proposition, so the split is by excluded
         middle once the support of the loaded ancestry is consulted; the
         facts the tower transported into the theory are never read. *)
      let split = {|lemma (at grade C) split:
    fixes q : prop
    shows q ∨ ¬q
proof (cases q)
  case True
  then show ?thesis by blast
next
  case False
  then show ?thesis by blast
qed
|} in
      let added observe = derivations ~observe (locale_tower ~context:"" ^ split)
                          - derivations ~observe (locale_tower ~context:"") in
      let observed = added true and unobserved = added false in
      measure "derivations a split adds: %d observed, %d unobserved" observed unobserved;
      check "an observed split derives no transported fact" (observed < tower_facts);
      check "an unobserved split derives no transported fact" (unobserved < tower_facts));
  run "locale assumptions cannot introduce unfixed parameters" (fun () ->
      refused_with "unfixed assumption rejected" "a locale assumption uses an unfixed variable" (fun () -> Locale.make signature ~parameters:[p] ~assumptions:["h", q]));
  run "failed interpretations and cycles publish nothing" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      List.iter (fun (body, namespace, code, message) ->
          let at_failure = ref None in
          let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where " ^ body ^ " ") in
          let outcome = Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> at_failure := Some prefix.theory)}
              initial (success (parse_theory source)) in
          rejected ("invalid interpretation rejected: " ^ body) ~code ~message outcome;
          (* The theory as the failure left it holds no fact of the failed command. *)
          let published = match !at_failure with
            | None -> []
            | Some theory -> List.filter (fun (fact : Theory.fact) ->
                String.starts_with ~prefix:namespace (Ident.to_string fact.name)) (Theory.facts theory) in
          check ("nothing is published under " ^ namespace) (Option.is_some !at_failure && List.is_empty published)) [
        "locale Bad = fixes p : prop assumes h : p interpretation Wrong: Bad (⊥) by truth", "Example.Wrong", "proof.failed", "truth: the goal is not ⊤";
        "locale Loop = fixes p : prop where sublocale Recursive: Loop p by truth end", "Example.Loop.Recursive", "declaration.failed", "sublocale interpretation would create a propagation cycle";
        "sublocale Outside: Missing (⊤) by truth", "Example.Outside", "declaration.failed", "sublocale requires an open locale context"]);
  run "locale composition inherits assumptions and propagates named rules transitively" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let checked = success (check_theory initial "Example" {|
locale Base = fixes p : prop assumes h: p where
  lemma original: shows p by exact h
  lemma alternative: obtains (present) where p
  proof show ?thesis by (rule present; exact h) qed
end
locale Pair = Left: Base p + Right: Base q + fixes p q : prop where
  lemma both: shows p ∧ q by (split; (exact Left.h | exact Right.h))
  lemma reused: shows p by exact Left.original
  lemma named: shows p
  using Left.alternative proof cases case present show ?case by assumption qed
end
locale Extended = Pair p q + fixes p q : prop assumes extra: p = q
interpretation Instance: Extended (⊤) (⊤) by (repeat (intro | split); (truth | refl))
context Base where
  lemma later: shows p ∧ p by (split; exact h)
end
lemma propagated: shows ⊤ ∧ ⊤ by exact Instance.Pair.Left.later
context Extended where
  lemma reopened: shows q by exact Pair.Right.h
end
locale Concrete = Base (⊤)
interpretation Ground: Concrete by truth
lemma closed: shows ⊤ by exact Ground.Base.original|}) in
      let _, pair = Theory.locale checked.theory (Ident.of_string "Pair") in
      check "parent assumptions have stable prefixed names"
        (List.map fst (Locale.assumptions pair) = ["Left.h"; "Right.h"]);
      check "composition adds no kernel declarations"
        (same_declarations (Theory.signature checked.theory) (Theory.signature initial));
      check "composed interpretations discharge their inherited assumptions"
        (closed_constructive (fact_theorem checked.theory "Instance.Pair.Left.later"));
      let value = List.hd (Theory.fact checked.theory (Ident.of_string "Instance.Pair.Left.alternative")).values in
      check "case metadata survives composed morphisms" (Fact_value.case_names value = Some ["present"]));
  run "composition inherits assumptions about classically specified constants" (fun () ->
      (* Two levels: the lower composition must prove the middle locale's
         assumption about a grade C constant, whose support is its grade. *)
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let checked = success (check_theory initial "Example" {|
lemma (at grade C) excluded: shows p ∨ ¬p by blast
specification classical : prop where classical = (∀q : prop. q ∨ ¬q) grade C
  by (unique; (witness (⊤) | intro); simp add: excluded)
locale Base = fixes p : prop assumes h: p
locale Middle = Base p + fixes p : prop assumes decided: classical
locale Lower = Middle p + fixes p : prop assumes l: p
context Lower where
  lemma (at grade C) inherited: shows classical by exact Middle.decided
end|}) in
      let _, lower = Theory.locale checked.theory (Ident.of_string "Lower") in
      check "the inherited assumptions keep their prefixed names"
        (List.map fst (Locale.assumptions lower) = ["Middle.Base.h"; "Middle.decided"; "l"]);
      check "a fact about the classical constant keeps grade C"
        (World.equal (Kernel.grade (fact_theorem checked.theory "Lower.inherited")) World.classical));
  run "composition admits a classical argument its parent assumes nothing about" (fun () ->
      (* The parent's obligation never mentions its argument, whose support
         is allowed all the same: the facts carried across mention it. *)
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let checked = success (check_theory initial "Example" {|
lemma (at grade C) excluded: shows p ∨ ¬p by blast
specification classical : prop where classical = (∀q : prop. q ∨ ¬q) grade C
  by (unique; (witness (⊤) | intro); simp add: excluded)
locale Holding = fixes p : prop where
  lemma same: shows p ⇒ p by iprover
end
locale Composed = Holding classical + fixes q : prop assumes h: q|}) in
      check "the carried fact keeps the argument's grade"
        (World.equal (Kernel.grade (fact_theorem checked.theory "Composed.Holding.same")) World.classical));
  run "invalid compositions cannot assert inherited obligations or introduce parameters" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let prefix = "locale Base = fixes p : prop assumes h: p\n" in
      List.iter (fun (body, code, message) ->
          let at_failure = ref None in
          let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where\n" ^ prefix ^ body ^ "\n") in
          let outcome = match parse_theory source with
            | Error diagnostic -> Error diagnostic
            | Ok document -> Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> at_failure := Some prefix.theory)} initial document in
          rejected ("invalid composition rejected: " ^ body) ~code ~message outcome;
          (* A failed composition registers no locale and no fact. *)
          Option.iter (fun theory ->
              check ("no locale Bad after: " ^ body)
                (contains body "interpretation" || not (List.exists (fun name -> Ident.to_string name = "Example.Bad") (Theory.locale_names theory)));
              check ("no forged fact after: " ^ body)
                (not (List.exists (fun (fact : Theory.fact) ->
                     String.starts_with ~prefix:"Example.Forged" (Ident.to_string fact.name)) (Theory.facts theory))))
            !at_failure) [
        "locale Bad = Base (⊥) interpretation Forged: Bad by truth", "proof.failed", "truth: the goal is not ⊤";
        "locale Bad = Base p", "declaration.failed", "the argument p of parent locale Example.Base uses the unfixed variable p; declare it with fixes";
        "locale Bad = Base Zero", "declaration.failed", "the argument Zero has type nat, but parameter p of locale Example.Base has type prop";
        "locale Bad = Base", "declaration.failed", "locale Example.Base takes 1 argument, but 0 were given";
        "locale Bad = Same: Base (⊤) + Same: Base (⊤)", "declaration.failed", "locale assumptions must have distinct names";
        "locale Bad = Base (⊤) +", "theory.syntax", "expected a parent locale, “fixes” or “assumes” after “+”";
        "locale Bad = Base p fixes p : prop", "theory.syntax", "expected “+”, found “fixes”";
        "locale Bad = Missing (⊤)", "declaration.failed", "unknown locale Missing" ]);
  run "composed locales preserve empty-type dependencies across imports" (fun () ->
      let base = fresh () in
      let parent = build ~base "Parent" "locale Inhabited = fixes x : α" in
      let child = build ~base ~imports:[parent] "Child" "locale View = Parent.Inhabited x + fixes x : α" in
      let instance = build ~base ~imports:[child] "Instance" "interpretation Concrete: Child.View Zero by truth" in
      let extension = build ~base ~imports:[parent] "Extension" {|
context Parent.Inhabited where
  lemma witness: shows ∃y:α. ⊤ by (witness x; truth)
end
|} in
      (* The joins import Child as well, whose sublocale edge carries the late
         fact to View: Instance imports Child privately. *)
      let joined = Theory.import ~name:(Theory_name.of_string "Joined") base [instance; extension; child] in
      let reversed = Theory.import ~name:(Theory_name.of_string "Reversed") base [child; extension; instance] in
      let fact theory = (Theory.fact theory (Ident.of_string "Instance.Concrete.Inhabited.witness")).theorems in
      check "late parent facts reach imported compositions independently of join order"
        (List.equal same_theorem (fact joined) (fact reversed));
      let template = fact_theorem joined "Child.View.Inhabited.witness" in
      let fixed, body = Syntax.strip_forall (Kernel.conclusion template) in
      check "the generic existence fact retains its inhabiting universal parameter"
        (List.length fixed = 1 && (try ignore (Syntax.destruct_exists body); true with Failure _ -> false));
      check "a concrete inherited witness is closed and constructive" (closed_constructive (List.hd (fact joined)));
      rejected "a generic locale parameter cannot invent an inhabitant outside its context" ~code:"proof.incomplete" ~message:"proof: unsolved goals"
        (checked ~base ~imports:[instance; extension; child] "Bad"
           "lemma impossible: shows ∃y:α. ⊤ by (rule Child.View.Inhabited.witness)"));
  run "late definitions propagate through imported views in either join order" (fun () ->
      let base = fresh () in
      let parent = build ~base "Parent" "locale Pointed = fixes x : α" in
      let child = build ~base ~imports:[parent] "Child" "locale View = Parent.Pointed x + fixes x : α" in
      let instance = build ~base ~imports:[child] "Instance" "interpretation Concrete: Child.View Zero by truth" in
      let extension = build ~base ~imports:[parent] "Extension" {|
context Parent.Pointed where
  def chosen : α where chosen = x
  lemma chosen_exists: shows ∃y:α. y = chosen by (witness x; simp only: chosen.def; refl)
end
|} in
      let joined = Theory.import ~name:(Theory_name.of_string "Joined") base [instance; extension; child] in
      let reversed = Theory.import ~name:(Theory_name.of_string "Reversed") base [child; extension; instance] in
      let read theory = Theory.parse_term theory "Instance.Concrete.Pointed.chosen" in
      check "definition transport agrees independently of join order" (Kernel.alpha_equal (read joined) (read reversed));
      check "the concrete view is closed" (List.is_empty (Kernel.free_variables (read joined)));
      ignore (build ~base ~imports:[instance; extension; child] "User" {|
lemma concrete: shows Instance.Concrete.Pointed.chosen = Zero by exact Instance.Concrete.Pointed.chosen.def
lemma generic: fixes x : α shows Parent.Pointed.chosen x = x by (rule Parent.Pointed.chosen.def)
|});
      refused_by_kernel "new definitions do not change the original imported signature"
        "constant_type: constant Parent.Pointed.chosen is not declared"
        (fun () -> Kernel.constant_type (Theory.signature parent) "Parent.Pointed.chosen"));
  run "definitions cannot manufacture inhabitants or capture undeclared variables" (fun () ->
      let base = fresh () in
      List.iter (fun (label, body, code, message) ->
          rejected label ~code ~message (checked ~base "Bad" body)) [
        "an undeclared variable", "locale Empty = fixes x : α where def hidden : α where hidden = y end", "declaration.failed", "define: the right side of equation 1 mentions y, which is neither bound by its patterns nor a constant in scope";
        (* Outside the locale its definition takes the parameter, so it names
           no element of the possibly empty type. *)
        "an inhabitant of a possibly empty type",
        "locale Empty = fixes x : α where def hidden : α where hidden = x end\n         lemma impossible: shows ∃y:α. ⊤ by (witness Empty.hidden; truth)", "elaboration.failed", "cannot unify ?1 → ?1 with α";
        "a circular definition", "locale Empty = fixes x : α where def loop : α where loop = loop end", "declaration.failed", "define: a recursive definition needs a constructor pattern";
        "a definition capturing a parameter's name",
        "locale Empty = fixes x : α where def duplicate : α → α where duplicate x = x end", "declaration.failed", "define: equation 1 binds x more than once in its patterns";
        "an interpretation into an existing namespace",
        "locale Empty = fixes n : nat where def token : nat where token = n end\n         namespace Existing where data tag = token nat end interpretation Existing: Empty Zero by truth", "declaration.failed", "definition view Bad.Existing.token conflicts with a declared constant";
        "a namespace over an interpretation",
        "locale Empty = fixes n : nat where def token : nat where token = n end\n         interpretation Existing: Empty Zero by truth namespace Existing where data tag = token nat end", "declaration.failed", "definition view Bad.Existing.token conflicts with a declared constant" ]);
  run "locale automation persists through reopening, composition and concrete interpretations" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let checked = success (check_theory initial "Example" {|
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  lemma computation [simp]: shows successor = Suc n by exact successor.def
  lemma active: shows successor = Suc n by (simp (no_asm); refl)
end
context Offset where
  lemma reopened: shows successor = Suc n by (simp (no_asm); refl)
end
locale Wrapped = View: Offset n + fixes n : nat where
  lemma inherited: shows View.successor = Suc n by (simp (no_asm); refl)
end
interpretation One: Wrapped Zero by truth
lemma concrete: shows One.View.successor = Suc Zero by (simp (no_asm); refl)
locale Stable = fixes f : α → α and a : α assumes stable: f a = a where
  declare stable [simp]
end
context Stable where
  lemma nested: shows f (f a) = a by (simp (no_asm); refl)
end
def unwrap : nat → nat where unwrap x = x
interpretation Unwrapped: Stable (λx:nat. unwrap x) Zero by (simp only: unwrap.def; refl)
lemma removes: shows unwrap Zero = Zero by (simp (no_asm); refl)
locale LambdaStable = Stable (λx:nat. unwrap x) n + fixes n : nat
context LambdaStable where
  lemma normalised: shows unwrap n = n by (simp (no_asm); refl)
end
locale Claims = fixes p : prop assumes holds: p where
  lemma together [intro]: shows p ∧ p by (split; exact holds)
end
interpretation ClaimsTrue: Claims (⊤) by truth
locale Equal = fixes x y : nat assumes equal: x = y where
  declare equal [simp]
end
interpretation Reflexive: Equal Zero Zero by refl|}) in
      let reopened = Theory.enter_locale checked.theory (Ident.of_string "Claims") in
      let rules = Rules.intro_rules (Theory.environment reopened).reasoner in
      check "reopened introduction rules retain hypothetical dependencies"
        (List.exists (fun theorem -> List.equal Kernel.term_equal (Kernel.hypotheses theorem) [p]
          && Kernel.alpha_equal (Kernel.conclusion theorem) (Syntax.make_conjunction (p, p))) rules);
      let transported = fact_theorem checked.theory "ClaimsTrue.together" in
      check "introduction declarations reach concrete interpretations"
        (List.exists (same_theorem transported) (Rules.intro_rules (Theory.environment checked.theory).reasoner));
      List.iter (fun name ->
          check ("automation preserves the closed constructive proof of " ^ name) (closed_constructive (fact_theorem checked.theory name)))
        ["Offset.active"; "Offset.reopened"; "Wrapped.inherited"; "concrete"; "Stable.nested"; "removes"; "LambdaStable.normalised"]);
  run "late locale declarations survive context exit and independent import joins" (fun () ->
      let base = fresh () in
      let origin = build ~base "Origin" {|
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
end
|} in
      let one = build ~base ~imports:[origin] "One" "interpretation Instance: Origin.Offset Zero by truth" in
      let two = build ~base ~imports:[origin] "Two" "context Origin.Offset where declare successor.def [simp] end" in
      let late = build ~base ~imports:[origin; one] "Late" {|
context Origin.Offset where declare successor.def [simp] end
lemma after_exit: shows One.Instance.successor = Suc Zero by (simp (no_asm); refl)
|} in
      let joined imports = build ~base ~imports "Joined" {|
lemma concrete: shows One.Instance.successor = Suc Zero by (simp (no_asm); refl)
context Origin.Offset where
  lemma reopened: shows successor = Suc n by (simp (no_asm); refl)
end
|} in
      let left = joined [origin; one; two] and right = joined [two; one; origin; two] in
      let theorem theory name = (Theory.fact theory (Ident.of_string name)).theorems in
      check "late declarations reach existing global interpretations" (List.length (theorem late "after_exit") = 1);
      check "declaration joins are order independent and idempotent"
        (List.equal same_theorem (theorem left "concrete") (theorem right "concrete")
         && List.equal same_theorem (theorem left "Origin.Offset.reopened") (theorem right "Origin.Offset.reopened")
         && same_theorems (Simp.simp_rules (Theory.environment left).simplifier)
              (Simp.simp_rules (Theory.environment right).simplifier)));
  run "a locale fact keeps the syntax its theory had" (fun () ->
      (* Each fact a locale states replaces the theory's locales with new
         templates, which leave its syntax as it was: every elaboration
         after it reuses that syntax rather than adding every definition
         view to the abbreviations again. *)
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let specification = Locale.make (Theory.signature initial) ~parameters:[p; q]
          ~assumptions:["same", Syntax.make_equation (p, q)] in
      let name = Ident.of_string "Paired" in
      let opened = Theory.enter_locale (Theory.define_locale initial name specification) name in
      let defined, _ = Theory.execute opened "def both : prop where both = (p ∧ q)" in
      let assumed = Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) (Syntax.make_equation (p, q)) in
      let stated = Theory.publish defined (Ident.of_string "Example.Paired.noted") [Locale.export specification assumed] in
      check "the fact is the locale's" (Option.is_some (Theory.find_fact stated (Ident.of_string "Example.Paired.noted")));
      check "the syntax is the one computed before the fact" (Theory.syntax stated == Theory.syntax defined));
  run "reopening preserves locale rule precedence" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      let r = Kernel.make_variable ("r", Kernel.prop_type) in
      let specification = Locale.make (Theory.signature initial) ~parameters:[p; q; r]
          ~assumptions:["first", Syntax.make_equation (p, q); "second", Syntax.make_equation (p, r)] in
      let name = Ident.of_string "Ordered" in
      let opened = Theory.enter_locale (Theory.define_locale initial name specification) name in
      let second, _ = Theory.execute opened "declare second [simp]" in
      let first, _ = Theory.execute second "declare first [simp]" in
      let closed, _ = Theory.apply first Command.End in
      let reopened = Theory.enter_locale closed name in
      check "registration order survives closing and reopening"
        (List.equal same_theorem (Simp.simp_rules (Theory.environment first).simplifier)
           (Simp.simp_rules (Theory.environment reopened).simplifier)));
  run "locale automation does not leak assumptions, proof-local declarations or grades" (fun () ->
      let initial = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      List.iter (fun (expected, code, message, body) ->
          let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where " ^ body ^ " ") in
          let failed = ref None in
          let outcome = Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> failed := Some prefix.failed_command)}
              initial (success (parse_theory source)) in
          rejected ("unsafe automation rejected: " ^ expected) ~code ~message outcome;
          check ("rejected at the intended lemma " ^ expected) (Option.fold ~none:false ~some:(fun range ->
              List.mem expected (String.split_on_char ' ' (Source.slice range))) !failed)) ["forged:", "proof.incomplete", "proof: unsolved goals", {|
locale False = assumes impossible: ⊥ where
  lemma contradiction [intro]: shows ⊥ by exact impossible
end
lemma forged: shows ⊥ by auto
|}; "leaked:", "proof.failed", "simp: nothing to simplify", {|
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
  lemma private: shows successor = Suc n
  proof declare successor.def [simp] show ?thesis by (simp (no_asm); refl) qed
end
context Offset where
  lemma leaked: shows successor = Suc n by (simp (no_asm); refl)
end
|}; "forged:", "proof.failed", "simp: grade C exceeds the goal's grade I", {|
locale Classical = fixes p : prop where
  lemma (at grade C) excluded [simp]: shows p ∨ ¬p by blast
end
context Classical where
  lemma (at grade I) forged: shows p ∨ ¬p by simp (no_asm)
end
|}; "reflexive", "declaration.failed", "simp registration: it is looping: its left side occurs in its right side", {|
locale Invalid = fixes n : nat where
  lemma reflexive [simp]: shows n = n by refl
end
|}]);
  ()

(* The later blocks share one foundation; each names its own theories. *)
let shared = lazy (fresh ())
let accepted ?imports name body = build ~base:(Lazy.force shared) ?imports name body
let rejection ?imports name body = match checked ~base:(Lazy.force shared) ?imports name body with
  | Ok _ -> failwith "accepted"
  | Error diagnostic -> diagnostic
let statement theory name =
  Printer.string_of_term (Printer.options (Theory.syntax theory))
    (Kernel.conclusion (List.hd (Theory.fact theory (Ident.of_string name)).theorems))

let () =
  run "a sublocale cycle closed by an import is rejected" (fun () ->
      let origin = accepted "Base" {|
locale L = fixes p : prop assumes h : p where lemma lx: shows p by exact h end
locale M = fixes q : prop assumes k : q where lemma my: shows q by exact k end|} in
      let a = accepted ~imports:[origin] "A" "context Base.L where sublocale AM: Base.M p by exact h end" in
      let b = accepted ~imports:[origin] "B" "context Base.M where sublocale BL: Base.L q by exact k end" in
      refused_with "the cycle is named"
        "imported sublocale interpretations form a cycle: Base.M.BL interprets Base.L in Base.M, Base.L.AM interprets Base.M in Base.L"
        (fun () -> Theory.import ~name:(Theory_name.of_string "C") (Lazy.force shared) [a; b]));
  run "facts reached along two routes agree up to binder names" (fun () ->
      let theory = accepted "Example" {|
locale L = fixes p : prop assumes h : p where
  lemma t: shows ∀a:prop. a ⇒ p by (intro; exact h)
end
locale A = fixes a : prop assumes ha : a where
  sublocale PL: L a by exact ha
end
locale C = fixes c : prop assumes hc : c where
  sublocale PA: A c by exact hc
  sublocale PA.PL: L c by exact hc
end
locale D = fixes c : prop assumes hc : c where
  sublocale PA: A c by exact hc
end
interpretation Inst: D (⊤) by truth
lemma instantiated: shows ⊤ ⇒ ⊤ by exact Inst.PA.PL.t[where a = ⊤]|} in
      check_eq "a capture still renames the binder" ~show:Fun.id "∀a. a ⇒ (∀a'. a' ⇒ a)" (statement theory "Example.A.PL.t");
      check_eq "a later transport restores it" ~show:Fun.id "∀c. c ⇒ (∀a. a ⇒ c)" (statement theory "Example.C.PA.PL.t");
      check_eq "through the intermediate locale alone too" ~show:Fun.id "∀c. c ⇒ (∀a. a ⇒ c)" (statement theory "Example.D.PA.PL.t"));
  run "prefixes are namespace paths relative to the current namespace" (fun () ->
      let prefix = rejection "Example" "locale L = fixes p : prop assumes h : p\ninterpretation i: L (⊤) by truth" in
      check_eq "a lowercase prefix is named with the rule" ~show:Fun.id
        "interpretation prefix i must be a namespace path, but its component i does not start with an uppercase letter"
        prefix.message;
      let theory = accepted "Example" {|
locale L = fixes p : prop assumes h : p where lemma t: shows p by exact h end
interpretation Q.R: L (⊤) by truth|} in
      check "a dotted prefix outside a locale stays in the theory namespace"
        (Option.is_some (Theory.find_fact theory (Ident.of_string "Example.Q.R.t"))
         && Option.is_none (Theory.find_fact theory (Ident.of_string "Q.R.t"))));
  run "an interpretation reserves its prefix namespace" (fun () ->
      let reserved = rejection "Q" {|
locale Base = fixes p : prop assumes h : p
locale Pair = L: Base p + fixes p : prop where
  lemma L.later: shows p ∧ p by (split; exact L.h)
end|} in
      check_eq "a lemma inside the prefix is rejected where it is declared" ~show:Fun.id
        "fact Q.Pair.L.later lies in the namespace of interpretation Q.Pair.L, which is reserved for the facts it transports"
        reserved.message);
  run "interpretation diagnostics name what is at fault" (fun () ->
      let failed = rejection "Example" {|
locale L = fixes p q : prop assumes a: p and b: q and c: p ∧ q
interpretation I: L (⊤) (⊥) by (repeat split; truth)|} in
      check "the obligations are listed by label" (List.mem
        (Diagnostic.Explanation "The interpretation must prove each assumption of the locale:\n  a: ⊤\n  b: ⊥\n  c: ⊤ ∧ ⊥")
        failed.details);
      (* The obligations print as the goals do: the method under its
         notation, its dictionary, a fixed variable, hidden. *)
      let classed = rejection "Classed" {|
class preorder α where
  le : α → α → prop
  satisfying
    refl: le x x
notation below : infix "⊑" at 6 = le
locale L = fixes α : {preorder} and r : α assumes a: r ⊑ r
locale M = fixes α : {preorder} and s : α where
  sublocale V: L s by truth
end|} in
      check "the obligations print with notation and without dictionaries" (List.mem
        (Diagnostic.Explanation "The interpretation must prove each assumption of the locale:\n  a: s ⊑ s")
        classed.details);
      let located body expected_range expected =
        let diagnostic = rejection "Example" ("locale Base = fixes p : prop assumes h : p\n" ^ body) in
        check_eq ("located: " ^ expected) ~show:Fun.id expected_range (Source.slice diagnostic.primary);
        check_eq ("message: " ^ expected) ~show:Fun.id expected diagnostic.message in
      located "locale Bad = Base (⊤) + Missing (⊤)" "Missing (⊤)" "unknown locale Missing";
      located "locale Bad = Base (⊤) (⊤)" "Base (⊤) (⊤)" "locale Example.Base takes 1 argument, but 2 were given";
      located "locale Bad = Base Zero" "Base Zero" "the argument Zero has type nat, but parameter p of locale Example.Base has type prop";
      located "locale Bad = Base (⊤) + Base q + fixes p : prop" "Base q"
        "the argument q of parent locale Example.Base uses the unfixed variable q; declare it with fixes");
  run "inclusion inside a namespace is lexical" (fun () ->
      let body outside = {|
def unwrap : nat → nat where unwrap x = x
bundle Unwrapping where declare unwrap.def [simp] end
namespace Scoped where
  include Unwrapping
  lemma inside: shows unwrap Zero = Zero by (simp (no_asm); refl)
end
|} ^ outside in
      ignore (accepted "Example" (body ""));
      let leaked = rejection "Example" (body "lemma outside: shows unwrap Zero = Zero by (simp (no_asm); refl)") in
      let text = Source.text leaked.primary.source in
      let outside = Option.get (Text.find text "lemma outside") in
      check_eq "the bundle is inactive after end" ~show:Fun.id "proof.failed after the namespace"
        ((Diagnostic.code_name leaked.code) ^ (if leaked.primary.start > outside then " after the namespace" else " inside it")));
  run "every proof in a locale leaves out local facts above its grade" (fun () ->
      (* A classical local fact must neither reach nor break a constructive
         notepad, sublocale or interpretation proof inside the locale. *)
      ignore (accepted "Example" {|
locale Base = fixes q : prop assumes h : q
locale Classical = fixes p : prop where
  lemma (at grade C) excluded: shows p ∨ ¬p by blast
  notepad proof have p ⇒ p by (intro; assumption) qed
  sublocale View: Base (⊤) by truth
  interpretation Again: Base (⊤) by truth
end|});
      let refused = rejection "Example" {|
locale Classical = fixes p : prop where
  lemma (at grade C) excluded: shows p ∨ ¬p by blast
  lemma (at grade I) forged: shows p ∨ ¬p using excluded by simp
end|} in
      check_eq "a classical fact supplied by using is refused where it is named" ~show:Fun.id
        "proof.structured: using: grade C exceeds the goal's grade I" ((Diagnostic.code_name refused.code) ^ ": " ^ refused.message);
      check_eq "the refusal is located at the supplied facts" ~show:Fun.id "excluded" (Source.slice refused.primary));
  run "interpretation grade bounds retain actual proof grades without changing authority" (fun () ->
      let source = {|
lemma (at grade C) excluded: shows p ∨ ¬p by blast
locale Decided = fixes p : prop assumes law : p ∨ ¬p where
  lemma available: shows p ∨ ¬p by exact law
end
|} in
      List.iter (fun bound ->
          let theory = accepted "Example" (source
            ^ "interpretation (at grade " ^ bound ^ ") View: Decided (p : prop) by (rule excluded)") in
          check ("the transported fact retains grade C under bound " ^ bound)
            (World.equal (Kernel.grade (fact_theorem theory "View.available"))
               (World.classical)))
        ["C"; "C+Cc"];
      List.iter (fun bound ->
          let diagnostic = rejection "Example" (source
            ^ "interpretation " ^ bound ^ "View: Decided (p : prop) by (rule excluded)") in
          check ("a classical instance is rejected under " ^ bound)
            (Text.contains diagnostic.message "grade C exceeds the goal's grade I"))
        [""; "(at grade I) "];
      let diagnostic = rejection "Example" (source
        ^ "interpretation (at grade C) View: Decided (p : prop) by (rule excluded)\n"
        ^ "lemma forged: shows p ∨ ¬p using View.available by assumption") in
      check_eq "an interpretation cannot promote a later constructive goal" ~show:Fun.id
        "using: grade C exceeds the goal's grade I" diagnostic.message);
  run "sublocale and local interpretation bounds admit precisely the allowed local facts" (fun () ->
      let source command = {|
locale Decided = fixes p : prop assumes law : p ∨ ¬p where
  lemma available: shows p ∨ ¬p by exact law
end
locale Source = fixes p : prop where
  lemma (at grade C) excluded: shows p ∨ ¬p by blast
|} ^ command ^ "\nend" in
      List.iter (fun keyword ->
          let theory = accepted "Example" (source
            (keyword ^ " (at grade C+Cc) View: Decided p using excluded by assumption")) in
          check ("local " ^ keyword ^ " admits a classical fact under its explicit bound")
            (World.equal (Kernel.grade (fact_theorem theory "Source.View.available"))
               (World.classical));
          List.iter (fun bound ->
              let diagnostic = rejection "Example" (source
                (keyword ^ " " ^ bound ^ "View: Decided (p : prop) by (rule excluded)")) in
              check ("local " ^ keyword ^ " rejects a classical premise under " ^ bound)
                (Text.contains diagnostic.message "grade C exceeds the goal's grade I"))
            [""; "(at grade I) "])
        ["interpretation"; "sublocale"]);
  run "locale bodies see the lexical scope of their opening site" (fun () ->
      let base = fresh () in
      let origin = build ~base "Origin" {|
def point : nat where point = Zero
lemma point_eq: shows point = Zero by exact point.def
namespace Words where
  notation point_word : "point_word" at 1001 = point
end
|} in
      (* An alias and an open at the opening site reach the body; a locale's
         own declaration shadows the opened name of the same spelling; a
         reopening sees the scope around it, not that of the first opening. *)
      let user = build ~base ~imports:[origin] "User" {|
import Origin as O
open Origin
locale Offset = fixes n : nat where
  lemma aliased: shows O.point = Zero by exact O.point_eq
  lemma opened: shows point = Zero by exact point_eq
  def point : nat where point = Suc n
  lemma shadowed: shows point = Suc n by exact point.def
end
namespace Elsewhere where
  open O.Words
  context Offset where
    lemma notated: shows point_word = Zero by exact O.point_eq
  end
  lemma restored: shows point_word = Zero by exact O.point_eq
end
|} in
      List.iter (fun name ->
          check ("fact " ^ name ^ " is published in the namespace it was declared in")
            (Option.is_some (Theory.find_fact user (Ident.of_string name))))
        ["User.Offset.aliased"; "User.Offset.opened"; "User.Offset.shadowed"; "User.Offset.notated"; "User.Elsewhere.restored"];
      check "a reopening publishes nothing in its surrounding namespace"
        (Option.is_none (Theory.find_fact user (Ident.of_string "User.Elsewhere.notated"))));
  run "a context reopened in another theory sees that theory's declarations" (fun () ->
      let base = fresh () in
      let origin = build ~base "Origin" {|
def point : nat where point = Zero
locale Offset = fixes n : nat where
  def successor : nat where successor = Suc n
end
|} in
      (* The current theory's constants, facts and notation reach the body,
         and shadow those of the locale's theory; the locale's own
         declarations shadow them in turn. *)
      let user = build ~base ~imports:[origin] "User" {|
open Origin
def marker : prop where marker = ⊤
lemma marker_holds: shows marker by (simp add: marker.def)
def point : nat where point = Suc Zero
def successor : nat where successor = Zero
notation marker_word : "marker_word" at 1001 = marker
context Offset where
  lemma uses_constant: shows marker by (simp add: marker.def)
  lemma uses_fact: shows marker by exact marker_holds
  lemma uses_notation: shows marker_word by exact marker_holds
  lemma prefers_current: shows point = Suc Zero by exact point.def
  lemma prefers_locale: shows successor = Suc n by exact successor.def
end
|} in
      List.iter (fun name ->
          check ("fact " ^ name ^ " is proved in the reopened context")
            (Option.is_some (Theory.find_fact user (Ident.of_string ("Origin.Offset." ^ name)))))
        ["uses_constant"; "uses_fact"; "uses_notation"; "prefers_current"; "prefers_locale"]);
  run "opening a theory shortens the names of its locales and namespaces" (fun () ->
      let base = fresh () in
      let origin = build ~base "Origin" {|
locale Holds = fixes p : prop assumes premise: p where
  lemma again: shows p by exact premise
end
namespace Words where
  lemma truth_holds: shows ⊤ by truth
  locale Pointed = fixes p : prop assumes h: p where
    def twice : prop where twice = (p ∧ p)
    lemma pointed: shows p by exact h
  end
end
|} in
      (* After an open, a qualified name is sought relative to the opened
         theory as a simple name is: for facts, constants and locales alike. *)
      let user = build ~base ~imports:[origin] "User" {|
open Origin
lemma via_locale: fixes q : prop assumes h: q shows q by (rule Holds.again; rule h)
lemma via_namespace: shows ⊤ by exact Words.truth_holds
lemma via_definition: shows Words.Pointed.twice (⊤) = (⊤ ∧ ⊤) by (simp add: Words.Pointed.twice.def)
interpretation Inst: Words.Pointed (⊤) by truth
|} in
      List.iter (fun name ->
          check ("fact " ^ name ^ " is proved through a shortened name")
            (Option.is_some (Theory.find_fact user (Ident.of_string ("User." ^ name)))))
        ["via_locale"; "via_namespace"; "via_definition"; "Inst.pointed"];
      match checked ~base ~imports:[origin] "Closed" "lemma unopened: shows ⊤ by exact Words.truth_holds" with
      | Ok _ -> failwith "a name reached only through an import resolved without an open"
      | Error diagnostic ->
          check_eq "without an open the short name stays unknown" ~show:Fun.id "unknown fact Words.truth_holds" diagnostic.message);
  run "class dictionaries of locale parameters are implicit" (fun () ->
      let base = fresh () in
      let classes = build ~base "Classes" {|
class preorder α where
  le : α → α → prop
  satisfying
    refl: le x x
class preorder α ⇒ order α where
  satisfying
    antisym: le x y ⇒ le y x ⇒ x = y
def le_nat : nat → nat → prop where
  le_nat m n = (m = n)
instance preorder nat where
  def le : nat → nat → prop where le = le_nat
by (simp add: le.def le_nat.def)
locale Pointed =
    fixes α : {preorder}
      and point : α
      and step : α → α
  assumes reflexive: le point point
where
  lemma again: shows le point point by exact reflexive
end
|} in
      (* At a concrete type the instance supplies the dictionary; within a
         locale that fixes the class, or a subclass, its own dictionary does.
         Only the term parameters are written.  An argument read with a type
         of its own, as [λx. x] is, takes the type the other arguments give
         the parameter, whatever its own was named. *)
      let user = build ~base ~imports:[classes] "User" {|
open Classes
interpretation Nat: Pointed Zero Suc by (rule preorder.refl)
interpretation Still: Pointed Zero (λx. x) by (rule preorder.refl)
locale Wider = Pointed point step + fixes α : {order} and point : α and step : α → α
locale Viewed =
    fixes α : {preorder}
      and base : α
  assumes based: le base base
where
  sublocale View: Pointed base (λx. x) by exact based
end
|} in
      List.iter (fun name ->
          check ("dictionaries resolve for " ^ name) (closed_constructive (fact_theorem user name)))
        ["User.Nat.again"; "User.Still.again"; "Classes.Pointed.again"];
      check "the parent's facts reach the composition"
        (Option.is_some (Theory.find_fact user (Ident.of_string "User.Wider.Pointed.again")));
      check "the sublocale's facts reach its target"
        (Option.is_some (Theory.find_fact user (Ident.of_string "User.Viewed.View.again")));
      let refused body = match checked ~base ~imports:[classes] "Refused" body with
        | Ok _ -> failwith "accepted"
        | Error diagnostic -> diagnostic.message in
      check_eq "the arity counts only term parameters" ~show:Fun.id
        "locale Classes.Pointed takes 2 arguments, but 3 were given"
        (refused "open Classes\ninterpretation Bad: Pointed preorder_nat Zero Suc by (rule preorder.refl)");
      check_eq "a type without an instance is refused" ~show:Fun.id
        "the instantiation of locale Classes.Pointed needs an implicit dictionary: there is no instance preorder prop"
        (refused "open Classes\ninterpretation Bad: Pointed (⊤) (λp : prop. p) by (rule preorder.refl)");
      check_eq "a classed type the arguments leave open is refused" ~show:Fun.id
        "the arguments of locale Refused.Lawful do not determine its type α, whose preorder α dictionary is implicit"
        (refused "open Classes\nlocale Lawful = fixes α : {preorder} and flag : prop assumes h: flag ∧ (∀x : α. le x x)\ninterpretation Bad: Lawful (⊤) by truth"));
  run "explicit locale type arguments determine otherwise hidden classed types" (fun () ->
      let base = fresh () in
      let classes = build ~base "ExplicitClasses" {|
class reflexive α where
  relation : α → α → prop
  satisfying reflexivity: relation x x
instance reflexive nat where
  def relation : nat → nat → prop where relation x y = (x = y)
by (simp add: relation.def)
type empty = {p : prop | ⊥} via representation
instance reflexive empty where
  def relation : empty → empty → prop where relation x y = (x = y)
by (simp add: relation.def)
locale Detached =
    fixes α : {reflexive}
      and flag : prop
  assumes active: flag
where
  lemma self: fixes x : α shows relation x x by (rule reflexive.reflexivity)
  bundle Notation where
    notation related : infix "≈" at 6 = relation
  end
end
instance reflexive (nat → nat) where
  def relation : (nat → nat) → (nat → nat) → prop where relation f g = (f = g)
by (simp add: relation.def)
locale Transform = fixes f : α → α
locale Two = fixes α : {reflexive} and β : {reflexive} and flag : prop assumes active: flag
locale Pointed = fixes α : {reflexive} and point : α where
  lemma self: shows relation point point by (rule reflexive.reflexivity)
end
|} in
      let user = build ~base ~imports:[classes] "ExplicitUser" {|
open ExplicitClasses
interpretation Natural: Detached [types α = nat] (⊤) by truth
interpretation Vacant: Detached [types α = empty] (⊤) by truth
interpretation Multiple: Two [types α = nat, β = nat → nat] (⊤) by truth
interpretation Higher: Transform [types α = α → α] (λx. x) by truth
context includes Natural.Notation where
  lemma explicit_self: shows Zero ≈ Zero by (rule Natural.self)
end
locale Extended = D: Detached [types α = β] (⊤) + fixes β : {reflexive} where
  lemma inherited: fixes x : β shows relation x x by (rule D.self)
end
locale Caller = fixes γ : {reflexive} where
  sublocale D: Detached [types α = γ] (⊤) by truth
  lemma transported: fixes x : γ shows relation x x by (rule D.self)
end
|} in
      List.iter (fun name ->
          check ("explicit type transport remains constructive: " ^ name)
            (closed_constructive (fact_theorem user name)))
        ["ExplicitUser.Natural.self"; "ExplicitUser.Vacant.self";
         "ExplicitUser.explicit_self"; "ExplicitUser.Extended.inherited";
         "ExplicitUser.Caller.transported"];
      let empty = fact_theorem user "ExplicitUser.Vacant.self" in
      let binder, _ = Syntax.destruct_forall (Kernel.conclusion empty) in
      check "empty-type instantiation never supplies an inhabitant"
        (Kernel.type_equal (Kernel.type_of binder)
          (Parser.parse_type (Theory.syntax user) "ExplicitClasses.empty"));
      let refused body = checked ~base ~imports:[classes] "ExplicitRefused" ("open ExplicitClasses\n" ^ body) in
      rejected "unknown locale type parameter" ~code:"declaration.failed"
        ~message:"unknown type parameter β of locale ExplicitClasses.Detached"
        (refused "interpretation Bad: Detached [types β = nat] (⊤) by truth");
      rejected "duplicate locale type parameter" ~code:"theory.syntax"
        ~message:"duplicate locale type argument α"
        (refused "interpretation Bad: Detached [types α = nat, α = empty] (⊤) by truth");
      rejected "explicit types still require the named class instance" ~code:"declaration.failed"
        ~message:"the instantiation of locale ExplicitClasses.Detached needs an implicit dictionary: there is no instance reflexive prop"
        (refused "interpretation Bad: Detached [types α = prop] (⊤) by truth");
      (match refused "locale Rigid = fixes β : {reflexive} and γ : {reflexive} and point : γ where interpretation Bad: Pointed [types α = β] point by truth end" with
       | Ok _ -> failwith "a caller type variable was silently specialised"
       | Error diagnostic ->
           check "explicit caller types remain rigid even with matching class constraints"
             (String.ends_with ~suffix:"instantiates the parameter types inconsistently with the explicit type arguments or earlier arguments" diagnostic.message));
      (match refused "interpretation Bad: Pointed [types α = prop] Zero by truth" with
       | Ok _ -> failwith "explicit type argument conflicted with a term argument"
       | Error diagnostic ->
           check "explicit and term types share the same constraint system"
             (String.ends_with ~suffix:"instantiates the parameter types inconsistently with the explicit type arguments or earlier arguments" diagnostic.message)));
  run "an interpretation instantiates only its locale's own type variables" (fun () ->
      (* [Carrier.local] has a type variable [β] of its own, not one of the
         locale's.  Interpreted inside [Outer], whose parameter is at [β],
         it must keep a type variable of its own rather than be identified
         with [Outer]'s [β]; and [Outer] interpreted at [β = nat] must then
         leave it polymorphic, not make it a fact about [nat]. *)
      let theory = build ~base:(fresh ()) "Capture" {|
locale Carrier = fixes f : α → α where
  lemma local: fixes y : β shows y = y by simp
end
locale Outer = fixes g : β → β where
  interpretation Inner: Carrier g by truth
end
interpretation Instance: Outer [types β = nat] (λx. x) by truth
|} in
      let local_type name =
        let _, body = Syntax.strip_forall (Kernel.conclusion (fact_theorem theory name)) in
        Kernel.type_of (fst (Syntax.destruct_equation body)) in
      let inner = local_type "Capture.Outer.Inner.local" and instance = local_type "Capture.Instance.Inner.local" in
      check "inside the locale, the fact's own type variable is apart from the locale's"
        (Kernel.is_type_variable inner && Syntax.destruct_type_variable inner <> "β");
      check "interpreted at nat, the fact stays polymorphic in its own type variable"
        (Kernel.is_type_variable instance));
  run "an inherited fact keeps types apart from unused target parameters" (fun () ->
      let theory = build ~base:(fresh ()) "UnusedCapture" {|
locale Source =
  fixes x : α
where
  lemma generic_reflexivity:
    fixes f : δ → α
    shows f y = f y
    by refl
end
locale Target =
  fixes x : α
    and z : δ
where
  sublocale View: Source x
    by truth

  lemma generic_client:
    fixes f : ι → α
    shows f y = f y
    by (rule View.generic_reflexivity)
end
interpretation Concrete: Target [types α = prop, δ = nat] (⊤) Zero
  by truth
lemma concrete_client:
  fixes f : prop → prop
  shows f (⊤) = f (⊤)
  by (rule Concrete.View.generic_reflexivity)
|} in
      List.iter (fun name ->
          check ("transport preserves constructive evidence: " ^ name)
            (closed_constructive (fact_theorem theory name)))
        ["UnusedCapture.Target.generic_client"; "UnusedCapture.concrete_client"]);
  run "a class-polymorphic interpretation's bundle serves every instance type" (fun () ->
      let base = fresh () in
      let classes = build ~base "GenericClasses" {|
class reflexive α where
  relation : α → α → prop
  satisfying reflexivity: relation x x
instance reflexive nat where
  def relation : nat → nat → prop where relation x y = (x = y)
by (simp add: relation.def)
instance reflexive (nat → nat) where
  def relation : (nat → nat) → (nat → nat) → prop where relation f g = (f = g)
by (simp add: relation.def)
locale Detached =
    fixes α : {reflexive}
      and flag : prop
  assumes active: flag
where
  lemma self: fixes x : α shows relation x x by (rule reflexive.reflexivity)
  bundle Notation where
    notation related : x:7 "≈" y:7 at 6 = relation x y
  end
end
|} in
      let user = build ~base ~imports:[classes] "GenericUser" {|
open GenericClasses
interpretation Generic: Detached [types α = α] (⊤) for α : {reflexive} by truth
context includes Generic.Notation where
  lemma at_nat: shows Zero ≈ Zero by (rule Generic.self)
  lemma at_function: fixes f : nat → nat shows f ≈ f by (rule Generic.self)
end
|} in
      List.iter (fun name -> check ("a generic interpretation's fact transports constructively: " ^ name)
                    (closed_constructive (fact_theorem user name)))
        ["GenericUser.Generic.self"; "GenericUser.at_nat"; "GenericUser.at_function"];
      let syntax = Theory.syntax user and scope = Theory.scope user in
      let statement name = Kernel.conclusion (fact_theorem user name) in
      check "at the naturals the notation names the instance's own dictionary"
        (Kernel.alpha_equal (statement "GenericUser.at_nat") (Parser.parse_prop syntax ~scope "relation Zero Zero"));
      check "at functions it names theirs"
        (Kernel.alpha_equal (statement "GenericUser.at_function") (Parser.parse_prop syntax ~scope "∀f : nat → nat. relation f f"));
      let included = Theory.include_bundles user [Ident.of_string "GenericUser.Generic.Notation"] in
      let print term = Printer.string_of_term_in (Printer.options (Theory.syntax included)) (Theory.scope included) term in
      check_eq "the notation prints at the naturals" ~show:Fun.id "Zero ≈ Zero" (print (statement "GenericUser.at_nat"));
      check_eq "and at functions" ~show:Fun.id "∀(f : nat → nat). f ≈ f" (print (statement "GenericUser.at_function"));
      let refused body = checked ~base ~imports:[classes] "GenericRefused" ("open GenericClasses\n" ^ body) in
      rejected "an unused class constraint" ~code:"declaration.failed"
        ~message:"the interpretation's arguments never use the class constraint reflexive β"
        (refused "interpretation Bad: Detached [types α = nat] (⊤) for β : {reflexive} by truth");
      rejected "a sublocale's classes belong to its locale" ~code:"theory.syntax"
        ~message:"a sublocale takes its classes from its locale; constrain them there"
        (refused "locale Host = fixes γ : {reflexive} where sublocale D: Detached [types α = γ] (⊤) for γ : {reflexive} by truth end"));
  run "a locale includes the bundle of any locale it extends" (fun () ->
      let chain = {|
locale Seminorm = fixes N : α → α where
  bundle Notation where
    notation size : "‖" x:0 "‖" at 1001 = N x
  end
end
locale Absolute = Seminorm N + fixes N : α → α assumes fixed: ∀x. N x = x
locale Domain = Absolute N + fixes N : α → α where
  include Seminorm.Notation
  lemma size: shows ‖x‖ = x using Absolute.fixed by auto
end
|} in
      ignore (accepted "Example" chain);
      check_eq "an unrelated locale is still refused" ~show:Fun.id
        "bundle Example.Seminorm.Notation requires locale Example.Seminorm; open that context or include a bundle from a checked interpretation"
        (rejection "Example" (chain ^ "locale Other = fixes M : α → α where include Seminorm.Notation end")).message;
      check_eq "a bundle reached along two interpretations is ambiguous" ~show:Fun.id
        "bundle Example.Seminorm.Notation reaches locale Example.Pair along several interpretations; include the copy of one of them by its prefix"
        (rejection "Example" (chain ^ {|locale Pair = Left: Absolute N + Right: Absolute M + fixes N M : α → α where
  include Seminorm.Notation
end|})).message);
  run "an unlabelled parent's members are the locale's own" (fun () ->
      (* As in Isabelle, a parent named without a label lends the locale its
         definitions, facts and assumptions under their own names, which a
         proof's own labels shadow; a labelled one keeps them under its
         label, and a bare name that only its label reaches is reported, not
         silently read as a variable. *)
      let base = {|
locale Base = fixes join : α → α → prop assumes symmetric: ∀x y. join x y ⇒ join y x where
  def related : α → prop where related x = (∃y. join x y)
  lemma related_intro: assumes join x y shows related x using assms by (auto simp: related.def)
end
|} in
      let theory = accepted "Example" (base ^ {|locale Extended = Base join + fixes join : α → α → prop and p : α assumes self: join p p where
  lemma by_fact: shows related p using self by (rule related_intro)
  lemma by_assumption: shows join p p using symmetric self by blast
  lemma by_definition: shows related p = (∃y. join p y) by (simp only: related.def)
  lemma shadowed: shows join p p
  proof -
    have symmetric: join p p using self by assumption
    show ?thesis using symmetric by assumption
  qed
end|}) in
      check_eq "the parent's definition is read unqualified" ~show:Fun.id
        "∀join p.\n  (∀x y. join x y ⇒ join y x) ⇒\n    join p p ⇒ (Example.Base.related join p ⇔ (∃y. join p y))"
        (statement theory "Example.Extended.by_definition");
      match checked ~base:(Lazy.force shared) "Example" (base ^ {|locale Labelled = Left: Base join + fixes join : α → α → prop and p : α where
  lemma bare: assumes related p shows related p using assms by assumption
end|}) with
      | Error diagnostic -> check ("the labelled locale should check: " ^ diagnostic.message) false
      | Ok checked ->
          let messages = List.concat_map (fun (result : Theory_document.result) ->
              List.map (fun (warning : Diagnostic.t) -> warning.message) result.warnings) checked.results in
          check ("a bare name its label reaches is reported: " ^ String.concat " | " messages)
            (List.mem "“related” is bound as a variable here; “Left.related” names a definition in scope: write the qualified name to use it" messages));
  run "a proof's own labels shadow the open locale's facts" (fun () ->
      (* As in Isabelle, a lemma's premises and the facts its proof labels
         are local: each shadows a fact or assumption of the open locale
         by the same name wherever a proof cites it, rather than being
         gathered with it. The locale's [l] proves [p], never [q]. *)
      let locale = {|
locale Shadowed = fixes p q r : prop assumes hp: p where
  lemma l: shows p by (rule hp)
end
|} in
      let within body = locale ^ "context Shadowed where\n" ^ body ^ "\nend" in
      List.iteri (fun index (citation, body) ->
          match checked ~base:(Lazy.force shared) (Printf.sprintf "Shadowing%d" index) (within body) with
          | Ok _ -> ()
          | Error diagnostic -> check (citation ^ ": " ^ Diagnostic.to_string diagnostic) false)
        ["a premise in [OF] of a method's rule",
         "lemma of_method: assumes l: q and step: q ⇒ r shows r by (rule step[OF l])";
         "a premise in [OF] of a chained fact",
         "lemma of_chained: assumes l: q and step: q ⇒ r shows r using step[OF l] by assumption";
         "a premise chained with using",
         "lemma chained: assumes l: q and step: q ⇒ r shows r using l by (rule step)";
         "a premise chained with from",
         "lemma from_premise: assumes l: q and step: q ⇒ r shows r\nproof -\n  from l show r by (rule step)\nqed";
         "a premise named as a method's rule",
         "lemma named_rule: assumes l: q shows q by (rule l)";
         "a premise named as a locale assumption",
         "lemma assumption_named: assumes hp: q shows q by (rule hp)";
         "a fact claimed with have",
         "lemma claimed: assumes hq: q shows q\nproof -\n  have l: q by (rule hq)\n  have hp: q by (rule l)\n  show q by (rule hp)\nqed";
         "a fact assumed",
         "lemma assumed: shows q ⇒ q\nproof\n  assume l: q\n  show q by (rule l)\nqed";
         "a fact obtained",
         "lemma obtained: shows ∃x : nat. x = Zero\nproof -\n  obtain y : nat where l: y = Zero by auto\n  show ?thesis by (witness y; rule l)\nqed";
         "the shadowed fact cited by its statement",
         "lemma by_statement: assumes l: q shows p by (rule ‹p›)";
         "the locale's fact where nothing shadows it",
         "lemma unshadowed: shows p by (rule l)"];
      let duplicate = rejection "ShadowingDuplicate"
          (within "lemma repeated: assumes l: q shows q\nproof -\n  have l: q by (rule l)\n  show q by (rule l)\nqed") in
      check ("a proof still may not repeat its premise's label: " ^ duplicate.message)
        (contains duplicate.message "local fact l already exists"));
  run "an open inside a locale shortens the names of its local facts" (fun () ->
      (* After [open P], for an interpretation prefix P of the open locale,
         a fact under P is cited by its name relative to P, as a term under
         P is read: as the local instance, at the locale's own parameters,
         never as the exported theorem quantified over them, whose
         assumption [exact] could not discharge. So is an assumption of a
         labelled parent P. The scope reads the short name as it reads any
         other: an enclosing namespace's fact takes precedence, and two
         opens make it ambiguous. A name qualified by the locale still
         cites the exported theorem. *)
      let locales = {|
locale Inner = fixes x : nat assumes positive: x = x where
  def double : nat where double = Suc x
  lemma double_eq: shows double = Suc x by (exact double.def)
end
locale Middle = fixes z : nat assumes reflexive: z = z where
  interpretation Deep: Inner z by (rule reflexive)
end
locale Top = fixes w : nat assumes reflexive: w = w
context Top where
  interpretation Logic: Middle w by (rule reflexive)
end
locale Outer = fixes v : nat assumes reflexive: v = v where
  interpretation In: Inner v by (rule reflexive)
end
|} in
      ignore (accepted "Opened" (locales ^ {|
context Top where
  lemma qualified: shows Logic.Deep.double = Suc w by (exact Logic.Deep.double_eq)
  open Logic
  lemma partly: shows Deep.double = Suc w by (exact Deep.double_eq)
  open Logic.Deep
  lemma nested: shows double = Suc w by (exact double_eq)
  lemma chained: shows double = Suc w using double_eq by assumption
  lemma ruled: shows double = Suc w by (rule double_eq)
  lemma exported: shows Inner.double Zero = Suc Zero by (rule Top.Logic.Deep.double_eq; refl)
  lemma shadowed: shows double = Suc w
  proof -
    have double_eq: Zero = Zero by refl
    show ?thesis by (rule Logic.Deep.double_eq)
  qed
end
context Outer where
  open In
  lemma single: shows double = Suc v by (exact double_eq)
end
locale Pair = Left: Inner x + fixes x : nat
context Pair where
  open Left
  lemma assumed: shows x = x by (rule positive)
end|}));
      ignore (accepted "OpenedBeneath" (locales ^ {|
lemma double_eq: shows Zero = Zero by refl
context Top where
  open Logic.Deep
  lemma enclosing: shows Zero = Zero by (exact double_eq)
end|}));
      let ambiguous = rejection "OpenedTwice" (locales ^ {|
context Outer where
  interpretation Again: Inner (Suc v) by refl
  open In
  open Again
  lemma either: shows In.double = Suc v by (exact double_eq)
end|}) in
      check ("a short name two opens provide is ambiguous: " ^ ambiguous.message)
        (contains ambiguous.message "ambiguous identifier double_eq"));
  run "a locale operation may quantify a class-constrained type of its own" (fun () ->
      (* [related] is generic in a carrier the header does not fix, and takes
         the dictionary its context asks for, as any constrained definition
         does, which a use supplies from the type it is used at. *)
      let base = fresh () in
      let classes = build ~base "OwnClasses" {|
class reflexive α where
  relation : α → α → prop
  satisfying reflexivity: relation x x
instance reflexive nat where
  def relation : nat → nat → prop where relation x y = (x = y)
by (simp add: relation.def)
locale Tagged = fixes flag : prop where
  def related : reflexive α ⇒ α → prop where
    related x = (flag ∧ relation x x)
  def related_twice : reflexive β ⇒ β → prop where
    related_twice y = (related y ∧ related y)
  lemma related_flag:
      fixes x : α
        and α : {reflexive}
    assumes flagged: flag
      shows related x
    by (simp only: related.def; split; (exact flagged | rule reflexive.reflexivity))
  lemma related_at_nat: shows related_twice Zero = (related Zero ∧ related Zero)
    by (simp only: related_twice.def)
  fun repeated : reflexive α ⇒ nat → α → prop where
    repeated Zero x = flag
  | repeated (Suc n) x = (related x ∧ repeated n x)
  lemma repeated_once: shows repeated (Suc Zero) Zero = (related Zero ∧ flag)
    by (simp only: repeated.simps)
end
|} in
      let user = build ~base ~imports:[classes] "OwnUser" {|
open OwnClasses
interpretation On: Tagged (⊤) by truth
lemma client: shows On.related Zero by (rule On.related_flag; truth)
lemma unfolded: shows On.related_twice Zero = (Tagged.related (⊤) Zero ∧ Tagged.related (⊤) Zero)
  by (simp only: On.related_twice.def)
|} in
      List.iter (fun name -> check ("a locale operation's own class transports constructively: " ^ name)
                    (closed_constructive (fact_theorem user name)))
        ["OwnUser.On.related_flag"; "OwnUser.On.related_at_nat"; "OwnUser.On.repeated_once"; "OwnUser.client"; "OwnUser.unfolded"];
      let syntax = Theory.syntax user and scope = Theory.scope user in
      let print term = Printer.string_of_term_in (Printer.options syntax) scope term in
      check_eq "the client's statement prints by the view, without the dictionary" ~show:Fun.id "On.related Zero"
        (print (Kernel.conclusion (fact_theorem user "OwnUser.client")));
      let refused body = checked ~base ~imports:[classes] "OwnRefused" ("open OwnClasses\n" ^ body) in
      rejected "a use at a type without an instance" ~code:"elaboration.dictionary"
        ~message:"there is no instance reflexive prop"
        (refused "interpretation On: Tagged (⊤) by truth\nlemma bad: shows On.related (⊤) by truth");
      rejected "a constraint on a type the locale fixes" ~code:"declaration.failed"
        ~message:"α is a type of the locale: constrain it to OwnClasses.reflexive in the locale header"
        (refused "locale Carried = fixes point : α where\n  def at_point : reflexive α ⇒ prop where at_point = relation point point\nend");
      match refused "context Tagged where\n  lemma open_goal: fixes x : α and α : {reflexive} shows related x by truth\nend" with
      | Ok _ -> failwith "an unproved goal was accepted"
      | Error diagnostic ->
          check "within the locale a goal prints the operation by its view"
            (List.exists (function
                 | Diagnostic.Proof_state goals -> List.exists (fun (goal : Diagnostic.goal) -> goal.conclusion = "related x") goals
                 | _ -> false) diagnostic.details));
  run "locale executable presentations survive their scope and imports" (fun () ->
      let base = fresh () in
      let owner = build ~base "ExecutableLocale" {|
locale Seed = fixes initial : nat where
  def saved : nat where saved = initial
  fun choose : nat → nat where choose Zero = initial | choose (Suc n) = n
end
context Seed where
  def later : nat → nat where later n = choose n
end
interpretation AtZero: Seed Zero by truth
|} in
      let check_entry theory name =
        let signature = Theory.signature theory in
        let symbol = Kernel.constant_symbol signature name in
        match Code_registry.find (Theory.environment theory).code symbol with
        | None -> failwith ("missing locale presentation: " ^ name)
        | Some entry ->
            Code_registry.validate signature entry;
            check ("closed locale equations: " ^ name)
              (Kernel.hypotheses entry.equations = [] && Kernel.context entry.equations = []) in
      let names = ["ExecutableLocale.Seed.saved"; "ExecutableLocale.Seed.choose";
                   "ExecutableLocale.Seed.later"] in
      List.iter (check_entry owner) names;
      let imported = Theory.import ~name:(Theory_name.of_string "ExecutableClient") base [owner] in
      List.iter (check_entry imported) names)

(* A locale extends a locale which extends a third, and so on: a chain of
   unlabelled parents. [Ring] is the grandparent of [Deep] and the great
   grandparent of [Deepest]. *)
let ancestry = {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  def twice : α → α where twice x = plus x x
  bundle Notation where
    notation addition : x:7 "⊕" y:7 at 7 = plus x y
  end
  lemma left_unit: shows plus z x = x using unit by auto
  lemma shared: shows plus z z = z using unit by auto
end
locale Local = Ring plus z + fixes plus : α → α → α and z s : α assumes selected: plus s s = s where
  def doubled : α → α where doubled x = plus x x
  bundle Selection where
    notation selection : "◆" at 1001 = s
  end
  lemma local_fact: shows plus s s = s using selected by auto
  lemma shared: shows plus s s = s using selected by auto
end
locale Deep = Local plus z s + fixes plus : α → α → α and z s : α
locale Deepest = Deep plus z s + fixes plus : α → α → α and z s : α
|}

let () =
  run "a locale's members include those of its parents' parents" (fun () ->
      (* Every spelling is a lemma of the locale at the given depth of
         inheritance whose proof can only use the fact the spelling names. *)
      let lemma statement proof = "  lemma t: shows " ^ statement ^ " " ^ proof in
      let unit_fact = "plus z x = x" and selected_fact = "plus s s = s" in
      let spellings = [
        "a parent's fact", lemma selected_fact "by (rule local_fact)";
        "a parent's fact by its parent's name", lemma selected_fact "by (rule Local.local_fact)";
        "a grandparent's fact", lemma unit_fact "by (rule left_unit)";
        "a grandparent's fact through its parent", lemma unit_fact "by (rule Local.left_unit)";
        "a grandparent's fact by its full name", lemma unit_fact "by (rule Local.Ring.left_unit)";
        "a grandparent's assumption", lemma unit_fact "using unit by auto";
        "a grandparent's assumption through its parent", lemma unit_fact "using Local.unit by auto";
        "a grandparent's assumption by its full name", lemma unit_fact "using Local.Ring.unit by auto";
        "a grandparent's definition", lemma "twice s = plus s s" "by (simp only: twice.def)";
        "a grandparent's definition through its parent", lemma "Local.twice s = plus s s" "by (simp only: Local.twice.def)";
        "a parent's definition", lemma "doubled s = plus s s" "by (simp only: doubled.def)";
        "a grandparent's bundle", "  include Notation\n  lemma t: shows z ⊕ s = plus z s by refl";
        "a grandparent's bundle through its parent", "  include Local.Notation\n  lemma t: shows z ⊕ s = plus z s by refl";
        "a grandparent's bundle by its full name", "  include Local.Ring.Notation\n  lemma t: shows z ⊕ s = plus z s by refl";
        "a parent's bundle", "  include Selection\n  lemma t: shows ◆ = s by refl";
        "the nearest parent's fact of a shared name", lemma selected_fact "using shared by assumption" ] in
      List.iter (fun (what, body) ->
          check_ok (what ^ " in a grandchild")
            (checked ~base:(Lazy.force shared) "Ancestry" (ancestry ^ "context Deep where\n" ^ body ^ "\nend"))) spellings;
      let great = [
        "a great grandparent's fact", lemma unit_fact "by (rule left_unit)";
        "a great grandparent's fact through its grandchild's ancestors", lemma unit_fact "by (rule Deep.Local.Ring.left_unit)";
        "a great grandparent's fact omitting one of the prefixes", lemma unit_fact "by (rule Local.left_unit)";
        "a great grandparent's assumption", lemma unit_fact "using unit by auto";
        "a great grandparent's definition", lemma "twice s = plus s s" "by (simp only: twice.def)";
        "a great grandparent's bundle", "  include Notation\n  lemma t: shows z ⊕ s = plus z s by refl";
        "a great grandparent's bundle through its parent", "  include Deep.Notation\n  lemma t: shows z ⊕ s = plus z s by refl";
        "a grandparent's bundle", "  include Selection\n  lemma t: shows ◆ = s by refl" ] in
      List.iter (fun (what, body) ->
          check_ok (what ^ " at depth three")
            (checked ~base:(Lazy.force shared) "Ancestry" (ancestry ^ "context Deepest where\n" ^ body ^ "\nend"))) great)

let () =
  run "an interpretation's prefix reaches the facts its locale inherits" (fun () ->
      let instance = "interpretation Inst: Deepest (λa b:nat. b) Zero Zero by (repeat (intro | split); (truth | refl | simp))" in
      let theory = accepted "Interpreted" (ancestry ^ instance ^ {|
context includes Inst.Notation where
  lemma notated: shows Zero ⊕ Zero = Zero by simp
end
lemma grandparent: shows (λa b:nat. b) Zero x = x by (rule Inst.left_unit)
lemma through_parent: shows (λa b:nat. b) Zero x = x by (rule Inst.Local.left_unit)
lemma through_child: shows (λa b:nat. b) Zero x = x by (rule Inst.Deep.left_unit)
lemma parent: shows (λa b:nat. b) Zero Zero = Zero by (rule Inst.local_fact)
lemma definition: shows Inst.twice Zero = Zero by (simp only: Inst.twice.def)
|}) in
      let canonical spelling = match Theory.resolve_fact theory (Ident.of_string spelling) with
        | Some fact -> Ident.to_string fact.name
        | None -> "unknown" in
      check_eq "a great grandparent's fact is the interpretation's own" ~show:Fun.id
        "Interpreted.Inst.Deep.Local.Ring.left_unit" (canonical "Interpreted.Inst.left_unit");
      check_eq "and may omit only some of the prefixes" ~show:Fun.id
        "Interpreted.Inst.Deep.Local.Ring.left_unit" (canonical "Interpreted.Inst.Local.left_unit");
      check_eq "a fact of the locale itself is unchanged" ~show:Fun.id
        "Interpreted.Inst.Deep.Local.local_fact" (canonical "Interpreted.Inst.local_fact"))

let () =
  run "a locale's ancestors lend their short names where no import makes their edges visible" (fun () ->
      (* Each locale of the chain is declared in its own theory, and the
         client imports only the last: the edge from [Local] to [Ring] is
         one it cannot see, though [Deep]'s entry holds its facts. *)
      let base = fresh () in
      let ring = build ~base "Rings" {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  lemma left_unit: shows plus z x = x using unit by auto
end
|} in
      let local = build ~base ~imports:[ring] "Locals" "locale Local = Rings.Ring plus z + fixes plus : α → α → α and z s : α" in
      let deep = build ~base ~imports:[local] "Deeps" "locale Deep = Locals.Local plus z s + fixes plus : α → α → α and z s : α" in
      List.iter (fun (what, proof) ->
          check_ok what (checked ~base ~imports:[deep] "Client" ("context Deeps.Deep where\n  lemma t: shows plus z x = x " ^ proof ^ "\nend")))
        ["a great grandparent's fact", "by (rule left_unit)";
         "a great grandparent's fact omitting one of the prefixes", "by (rule Local.left_unit)";
         "a great grandparent's fact omitting the other", "by (rule Ring.left_unit)";
         "a great grandparent's fact by its full name", "by (rule Local.Ring.left_unit)"])

let () =
  run "a short name lent along an edge no import makes visible does not hide an imported fact" (fun () ->
      (* [Join] reaches [Ring] through [Left] and [Right], declared in a
         theory the client does not import. A client that imports and
         opens a theory with its own [left_unit], a law of conjunction, is
         not lent the ring's [left_unit]: as in a locale over a carrier
         ring beside an imported [mul_comm] of the naturals, the short
         name fills no gap there. Its prefixed names are lent as ever. *)
      let base = fresh () in
      let ring = build ~base "Rings" {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  lemma left_unit: shows plus z x = x using unit by auto
end
|} in
      let sides = build ~base ~imports:[ring] "Sides" {|
locale Left = Rings.Ring plus z + fixes plus : α → α → α and z : α
locale Right = Rings.Ring plus z + fixes plus : α → α → α and z : α
|} in
      let join = build ~base ~imports:[sides] "Joins" "locale Join = Sides.Left plus z + Sides.Right plus z + fixes plus : α → α → α and z : α" in
      let laws = build ~base "Laws" "lemma left_unit:\n  fixes p : prop\n  shows (⊤ ∧ p) = p\nby auto" in
      let lent imports opening =
        let client = build ~base ~imports "Client" opening in
        List.map fst (Theory.label_aliases (Theory.enter_locale client (Ident.of_string "Joins.Join"))) in
      let shadowing = lent [ join; laws ] "open Laws" and alone = lent [ join ] "" in
      check "beside the imported fact the short name is not lent" (not (List.mem "left_unit" shadowing));
      check "but the prefixed names are" (List.mem "Left.left_unit" shadowing && List.mem "Right.left_unit" shadowing);
      check "without the import the short name is lent" (List.mem "left_unit" alone))

let () =
  run "a fact declared under the spelling a locale was lent is cited as declared" (fun () ->
      (* [Laws] declares a fact of [Ring] that [Deeps] does not see, and the
         client imports both: its [Deepest] holds an instance of the fact along
         edges no import makes visible. Citing the fact by the spelling the
         opened [Rings] declares it under reaches the declaration, as the
         short name fills no gap beside it, and the instance has its own
         name. *)
      let base = fresh () in
      let ring = build ~base "Rings" {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x
|} in
      let local = build ~base ~imports:[ring] "Locals" "locale Local = Rings.Ring plus z + fixes plus : α → α → α and z s : α" in
      let deep = build ~base ~imports:[local] "Deeps" "locale Deep = Locals.Local plus z s + fixes plus : α → α → α and z s : α" in
      let laws = build ~base ~imports:[ring] "Laws" {|
context Rings.Ring where
  lemma later: shows plus z (plus z x) = x using unit by auto
end|} in
      let deepest = build ~base ~imports:[deep] "Deepests" "locale Deepest = Deeps.Deep plus z s + fixes plus : α → α → α and z s : α" in
      let client = build ~base ~imports:[deepest; laws] "Client" "open Rings" in
      let entered = Theory.enter_locale client (Ident.of_string "Deepests.Deepest") in
      let canonical spelling = match Theory.resolve_fact entered (Ident.of_string spelling) with
        | Some fact -> Ident.to_string fact.name
        | None -> "unknown" in
      check_eq "the declared fact by its opened spelling" ~show:Fun.id "Rings.Ring.later" (canonical "Ring.later");
      check_eq "and by its fully qualified name" ~show:Fun.id "Rings.Ring.later" (canonical "Rings.Ring.later");
      check_eq "the instance by the chain of its locale" ~show:Fun.id
        "Deepests.Deepest.Deep.Local.Ring.later" (canonical "Deep.Local.Ring.later"))

let () =
  run "a fact cited by the spelling it is declared under is not read as its instance along a hidden sublocale" (fun () ->
      (* [Struct] extends [Core], which extends [Base] and declares the
         sublocale [Primact] of [Prim], another extension of [Base]. The
         client imports [Struct], which hides the edge from [Core] to [Base],
         and [Laws], where a fact of [Base] is declared. [Struct] has an
         instance of that fact along the edge, which it reaches by dropping
         only the visible prefix [Core] from its label: that spelling keeps
         the hidden edge's prefix, [Base.later], the very name the fact is
         declared under, and reads the declaration, as the library cites
         it with the premises of [Base] to supply. The instance remains
         cited by the chain of its locale's parents. *)
      let base = fresh () in
      let ring = build ~base "Rings" "locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x" in
      let exceptional = build ~base ~imports:[ring] "Exceptionals"
        "locale Base = Rings.Ring plus z + fixes plus : α → α → α and z : α" in
      let laws = build ~base ~imports:[exceptional] "Laws" {|
context Exceptionals.Base where
  lemma later: shows plus z (plus z x) = x using Ring.unit by auto
end|} in
      let primact = build ~base ~imports:[exceptional] "Primacts"
        "locale Prim = Exceptionals.Base plus z + fixes plus : α → α → α and z : α" in
      let core = build ~base ~imports:[exceptional; primact] "Cores" {|
locale Core = Exceptionals.Base plus z + fixes plus : α → α → α and z : α
context Core where
  sublocale Primact: Primacts.Prim plus z using Base.Ring.unit by blast
end|} in
      let structure = build ~base ~imports:[core] "Structs"
        "locale Struct = Cores.Core plus z + fixes plus : α → α → α and z : α assumes extra: plus z z = z" in
      let client = build ~base ~imports:[structure; laws] "Client" "open Exceptionals" in
      let entered = Theory.enter_locale client (Ident.of_string "Structs.Struct") in
      let described spelling = match Theory.resolve_fact entered (Ident.of_string spelling) with
        | Some fact -> Ident.to_string fact.name
        | None -> "unknown" in
      check_eq "the declaration by the spelling it is declared under" ~show:Fun.id
        "Exceptionals.Base.later" (described "Base.later");
      check_eq "the instance by the chain of its locale" ~show:Fun.id
        "Structs.Struct.Core.Base.later" (described "Core.Base.later"))

let () =
  run "an instance spelt by its chain of hidden parents is read as the locale's own, though a declaration is read as declared" (fun () ->
      (* The ring's own fact, declared before [Base] extends the ring, has an
         instance in [Base] that is a fact of the theory too. [Struct] reaches
         [Base] through [Core], which no import makes visible. Its spelling
         [Base.Ring.left_unit] names the instance by the chain of [Base]'s
         parents, and reads the instance of [Struct], as it always did, with
         no premises of the chain; [Base.later], where a later theory declares
         the fact in [Base] itself, reads the declaration. *)
      let base = fresh () in
      let ring = build ~base "Rings" {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  lemma left_unit: shows plus z x = x using unit by auto
end
|} in
      let exceptional = build ~base ~imports:[ring] "Exceptionals"
        "locale Base = Rings.Ring plus z + fixes plus : α → α → α and z : α" in
      let laws = build ~base ~imports:[exceptional] "Laws" {|
context Exceptionals.Base where
  lemma later: shows plus z (plus z x) = x using Ring.unit by auto
end|} in
      let core = build ~base ~imports:[exceptional] "Cores"
        "locale Core = Exceptionals.Base plus z + fixes plus : α → α → α and z : α" in
      let structure = build ~base ~imports:[core] "Structs"
        "locale Struct = Cores.Core plus z + fixes plus : α → α → α and z : α assumes extra: plus z z = z" in
      let client = build ~base ~imports:[structure; laws; exceptional] "Client" "open Exceptionals" in
      let entered = Theory.enter_locale client (Ident.of_string "Structs.Struct") in
      let canonical spelling = match Theory.resolve_fact entered (Ident.of_string spelling) with
        | Some fact -> Ident.to_string fact.name
        | None -> "unknown" in
      check_eq "an instance spelt by the chain of hidden parents" ~show:Fun.id
        "Structs.Struct.Core.Base.Ring.left_unit" (canonical "Base.Ring.left_unit");
      check_eq "a fact declared in the locale named by the spelling" ~show:Fun.id
        "Exceptionals.Base.later" (canonical "Base.later"))

let () =
  run "a fact cited by the chain of a labelled sublocale an import does not make visible is read as the open locale's instance" (fun () ->
      (* [Spaces.Normed] reaches [Modules.Module] through [Vectors.Space]'s
         labelled sublocale [Differences], which no import of the client makes
         visible; [Normed] extends [Space], [Dual] extends [Normed] and
         [Complete] extends [Dual]. The spelling [Normed.Space.Differences.left_unit]
         names the instance of the fact in the locale [Complete], though the
         theory [Spaces] has a fact of that name: it is the generalised
         instance, whose locale assumptions a proof would have to discharge, and
         the open locale's instance is the one it reads. *)
      let base = fresh () in
      let modules = build ~base "Modules" {|
locale Module = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  lemma left_unit: shows plus z x = x using unit by auto
end
|} in
      let vectors = build ~base ~imports:[modules] "Vectors" {|
locale Space = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  sublocale Differences: Modules.Module plus z by (exact unit)
end
|} in
      let spaces = build ~base ~imports:[vectors] "Spaces"
        "locale Normed = Vectors.Space plus z + fixes plus : α → α → α and z : α" in
      let duals = build ~base ~imports:[spaces] "Duals"
        "locale Dual = Spaces.Normed plus z + fixes plus : α → α → α and z : α" in
      let completes = build ~base ~imports:[duals] "Completes"
        "locale Complete = Duals.Dual plus z + fixes plus : α → α → α and z : α" in
      let client = build ~base ~imports:[completes; duals; spaces] "Client" "open Spaces" in
      let entered = Theory.enter_locale client (Ident.of_string "Completes.Complete") in
      let canonical spelling = match Theory.resolve_fact entered (Ident.of_string spelling) with
        | Some fact -> Ident.to_string fact.name
        | None -> "unknown" in
      check_eq "the instance in the open locale" ~show:Fun.id
        "Completes.Complete.Dual.Normed.Space.Differences.left_unit" (canonical "Normed.Space.Differences.left_unit"))

let () =
  run "a failing method that cites a generic locale fact names the open locale's copy" (fun () ->
      (* [Struct] reaches [Base] through [Core], an edge no import of the
         client makes visible, so the spellings [Base.doubled.def] and
         [Base.later] read the facts [Laws] declares in [Base], which keep
         [Base]'s assumptions as premises. The open locale's own copies,
         whose assumptions its context discharges, are [doubled.def] and
         [later]: a method that fails with the generic fact names them, with
         an edit to the citation, and a rule premise the context discharges
         is named as the open locale's assumption. *)
      let base = fresh () in
      let ring = build ~base "Rings" "locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x" in
      let exceptional = build ~base ~imports:[ring] "Exceptionals"
        "locale Base = Rings.Ring plus z + fixes plus : α → α → α and z : α" in
      let laws = build ~base ~imports:[exceptional] "Laws" {|
context Exceptionals.Base where
  def doubled : α → α where doubled x = plus x x
  lemma later: assumes plus z z = z shows plus z (plus z x) = x using Ring.unit by auto
end
locale Pointed = fixes w : α assumes held: w = w where
  lemma same: shows w = w by (exact held)
end|} in
      let core = build ~base ~imports:[exceptional] "Cores"
        "locale Core = Exceptionals.Base plus z + fixes plus : α → α → α and z : α" in
      let structure = build ~base ~imports:[core] "Structs"
        "locale Struct = Cores.Core plus z + fixes plus : α → α → α and z : α assumes extra: plus z z = z" in
      let client = Theory.import ~name:(Theory_name.of_string "Client") base [structure; laws] in
      let attempt body = check_theory client "Client" ("open Exceptionals\ncontext Structs.Struct where\n  " ^ body ^ "\nend") in
      let unfolded citation = Printf.sprintf
          "lemma unfolded: assumes Base.doubled x = y shows plus x x = y using assms by (simp add: %s)" citation in
      let used citation = Printf.sprintf "lemma used: shows plus z (plus z z) = z using extra by (rule %s)" citation in
      let copy written generic spelling = Printf.sprintf
          "%s names the generic fact %s of the locale Exceptionals.Base, whose assumptions stay premises for the citation \
           to discharge; the open locale's own copy, whose assumptions its context discharges, is cited as %s"
          written generic spelling in
      let simplified = attempt (unfolded "Base.doubled.def") in
      rejected "simp with the generic definition names the copy" ~code:"proof.failed"
        ~message:("simp: nothing to simplify; " ^ copy "Base.doubled.def" "Exceptionals.Base.doubled.def" "doubled.def") simplified;
      let mended = function
        | Error (diagnostic : Diagnostic.t) -> List.concat_map (fun (suggestion : Diagnostic.suggestion) ->
            List.map (fun (edit : Diagnostic.edit) -> Source.slice edit.range, edit.replacement) suggestion.edits)
            diagnostic.suggestions
        | Ok _ -> [] in
      check_eq "and suggests citing it" ~show:(fun edits -> String.concat ", " (List.map (fun (a, b) -> a ^ " -> " ^ b) edits))
        ["Base.doubled.def", "doubled.def"] (mended simplified);
      check_ok "the copy's definition simplifies" (attempt (unfolded "doubled.def"));
      rejected "rule with the generic fact names the assumption and the copy" ~code:"proof.failed"
        ~message:("rule: the 1st chained fact plus z z = z does not match the rule's premise ∀x. plus z x = x, \
                   which is the open locale's assumption Core.Base.Ring.unit, already discharged by its context: \
                   the rule keeps it as a premise, as a fact of another locale does; "
                  ^ copy "Base.later" "Exceptionals.Base.later" "later")
        (attempt (used "Base.later"));
      check_ok "the copy is the rule" (attempt (used "later"));
      (* A locale the open one does not extend has no copy there to name. *)
      match attempt "lemma plain: shows plus z z = z by (rule Laws.Pointed.same)" with
      | Error (diagnostic : Diagnostic.t) ->
          check ("a fact of a locale the open one does not extend names no copy: " ^ diagnostic.message)
            (diagnostic.message = "rule: the theorem's conclusion does not match the goal")
      | Ok _ -> check "a fact of a locale the open one does not extend is no rule here" false)

let () =
  run "a locale's short names, all of them, follow what its scope and its own facts come to say" (fun () ->
      (* Each locale is declared in its own theory, so the client sees only
         the edge from [Deepest] to [Deep], and is lent what drops more than
         that prefix. The client's opened [Laws] has a [left_unit] of its
         own, and a [Ring.twice] in a namespace, so it is lent neither
         spelling; a fact the locale then proves under a name it was lent
         takes that name, and one under a new name takes none. *)
      let base = fresh () in
      let ring = build ~base "Rings" {|
locale Ring = fixes plus : α → α → α and z : α assumes unit: ∀x. plus z x = x where
  lemma left_unit: shows plus z x = x using unit by auto
  lemma twice: shows plus z (plus z x) = x using unit by auto
end
|} in
      let extending name import parent = build ~base ~imports:[import] (name ^ "s")
          ("locale " ^ name ^ " = " ^ parent ^ " plus z + fixes plus : α → α → α and z : α") in
      let local = extending "Local" ring "Rings.Ring" in
      let deep = extending "Deep" local "Locals.Local" in
      let deepest = extending "Deepest" deep "Deeps.Deep" in
      let laws = build ~base "Laws" {|
lemma left_unit: fixes p : prop shows (⊤ ∧ p) = p by auto
namespace Ring where
  lemma twice: fixes p : prop shows (⊤ ∧ ⊤ ∧ p) = p by auto
end|} in
      let lent what expected ~imports opening =
        let client = build ~base ~imports "Client" opening in
        let show aliases = List.sort compare aliases |> List.map (fun (alias, label) -> alias ^ " = " ^ label) |> String.concat ", " in
        check_eq what ~show:Fun.id (show expected)
          (show (Theory.label_aliases (Theory.enter_locale client (Ident.of_string "Deepests.Deepest")))) in
      (* Every way to drop some of the three prefixes. *)
      let all = List.concat_map (fun fact -> List.map (fun kept -> kept ^ fact, "Deep.Local.Ring." ^ fact)
          [""; "Ring."; "Local."; "Local.Ring."; "Deep."; "Deep.Ring."; "Deep.Local."]) ["left_unit"; "twice"; "unit"] in
      let without names = List.filter (fun (alias, _) -> not (List.mem alias names)) all in
      let lemma name = "context Deepests.Deepest where\n  lemma " ^ name ^ ": shows plus z x = x by (rule Deep.Local.Ring.left_unit)\nend" in
      lent "alone, every shortening" all ~imports:[deepest] "";
      lent "an imported theory not opened takes none" all ~imports:[deepest; laws] "";
      lent "an opened one takes the names it has" (without ["left_unit"; "Ring.twice"]) ~imports:[deepest; laws] "open Laws";
      lent "a fact of the locale's own takes its name" (without ["twice"]) ~imports:[deepest] (lemma "twice");
      lent "a fact under another name takes none" all ~imports:[deepest] (lemma "other"))

let () =
  run "parents' facts that differ only in the routes of their dictionaries are one fact" (fun () ->
      (* Two parents state one assumption at the two routes of a class
         diamond, as a vector space and an inner product space state the
         semimodule structure of the reals: the short name stands for both. *)
      let classes = {|
class marked α where
  mark : α → prop
satisfying
  marked_law: mark x ⇒ mark x
class marked α ⇒ left_marked α where satisfying
  left_law: mark x ⇒ mark x
class marked α ⇒ right_marked α where satisfying
  right_law: mark x ⇒ mark x
class (left_marked α, right_marked α) ⇒ both_marked α where satisfying
  both_law: mark x ⇒ mark x
locale Lefty = fixes d : both_marked α and x : α
  assumes structure: @mark (@left_marked.super_marked (@both_marked.super_left_marked d)) x
locale Righty = fixes d : both_marked α and x : α
  assumes structure: @mark (@right_marked.super_marked (@both_marked.super_right_marked d)) x
|} in
      ignore (accepted "Routes" (classes ^ {|
locale Joined = Lefty x + Righty x + fixes d : both_marked α and x : α
context Joined where
  lemma along_left: shows @mark (@left_marked.super_marked (@both_marked.super_left_marked d)) x by (rule structure)
  lemma along_right: shows @mark (@right_marked.super_marked (@both_marked.super_right_marked d)) x by (rule structure)
end|}));
      (* Parents that state different things by one name leave it to be
         cited by either's own name, which the refusal gives. *)
      let refusal = (rejection "Different" (classes ^ {|
locale Opposite = fixes d : both_marked α and x : α
  assumes structure: ¬@mark (@right_marked.super_marked (@both_marked.super_right_marked d)) x
locale Clash = Lefty x + Opposite x + fixes d : both_marked α and x : α
context Clash where
  lemma t: shows @mark (@left_marked.super_marked (@both_marked.super_left_marked d)) x by (rule structure)
end|})).message in
      check ("different facts by one name are named: " ^ refusal)
        (String.starts_with ~prefix:"unknown fact structure; the locale's parents provide different facts by that name, Lefty.structure and Opposite.structure" refusal))

let () =
  run "ancestors are reached through a labelled parent and along several routes" (fun () ->
      let unit_fact = "plus z x = x" in
      let labelled = ancestry ^ "locale Labelled = L: Local plus z s + fixes plus : α → α → α and z s : α\ncontext Labelled where\n" in
      ignore (accepted "Lent" (labelled ^ {|
  lemma through_label: shows plus z x = x by (rule L.left_unit)
  lemma by_full_name: shows plus z x = x by (rule L.Ring.left_unit)
  lemma assumption: shows plus z x = x using L.unit by auto
  include L.Notation
  lemma notated: shows z ⊕ s = plus z s by refl
end|}));
      let refusal body = match checked ~base:(Lazy.force shared) "Lent" (labelled ^ body ^ "\nend") with
        | Ok _ -> "accepted"
        | Error diagnostic -> diagnostic.message in
      check "a labelled parent's ancestors keep the label"
        (String.starts_with ~prefix:"unknown fact left_unit" (refusal ("  lemma t: shows " ^ unit_fact ^ " by (rule left_unit)")));
      check "and lend no bare bundle"
        (String.starts_with ~prefix:"unknown declaration bundle Notation" (refusal "  include Notation"));
      let diamond = ancestry ^ {|
locale Left = Ring plus z + fixes plus : α → α → α and z : α
locale Right = Ring plus z + fixes plus : α → α → α and z : α
locale Join = Left plus z + Right plus z + fixes plus : α → α → α and z : α
|} in
      ignore (accepted "Diamond" (diamond ^ {|
context Join where
  lemma fact: shows plus z x = x by (rule left_unit)
  lemma assumption: shows plus z x = x using unit by auto
  lemma through_route: shows plus z x = x by (rule Left.left_unit)
  lemma along_other: shows plus z x = x by (rule Right.left_unit)
  include Left.Notation
  lemma notated: shows z ⊕ z = plus z z by refl
end
context Join where
  include Notation
  lemma bare_notation: shows z ⊕ z = plus z z by refl
  lemma bare_definition: shows twice z = plus z z by (simp only: twice.def)
end
interpretation Inst: Join (λa b:nat. b) Zero by (repeat (intro | split); (truth | refl | simp))
lemma through_prefix: shows (λa b:nat. b) Zero x = x by (rule Inst.left_unit)
context includes Inst.Notation where
  lemma prefixed_notation: shows Zero ⊕ Zero = Zero by simp
end|}));
      (* Different arguments are different declarations: the bare name cannot choose. *)
      let apart = ancestry ^ {|
locale Left = Ring plus z + fixes plus : α → α → α and z : α
locale Right = Ring plus z + fixes plus : α → α → α and z : α
locale Apart = Left plus z + Right minus w + fixes plus minus : α → α → α and z w : α
context Apart where
  include Notation
end|} in
      check_eq "a bundle two different copies provide is ambiguous" ~show:Fun.id
        "ambiguous identifier Notation: Distinct.Apart.Left.Ring.Notation, Distinct.Apart.Right.Ring.Notation"
        (rejection "Distinct" apart).message)

let () =
  run "a template transported by the bridge of its interpretation is what transport, export and localisation give" (fun () ->
      let implies = Syntax.make_implication in
      let r = Kernel.make_variable ("r", Kernel.prop_type) in
      let source = Locale.make signature ~parameters:[p; q] ~assumptions:["first", p; "step", implies (p, q)] in
      let target = Locale.make signature ~parameters:[r] ~assumptions:["held", r; "idle", implies (r, r); "also", implies (r, implies (r, r))] in
      (* The template: q from the source's assumptions, and one that uses neither. *)
      let template = Locale.export source (Logic.modus_ponens (Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) (implies (p, q))) (Kernel.assume ~context:(Kernel.Context.of_terms [p; q]) p)) in
      let trivial = Locale.export source (Logic.truth) in
      let instance = Locale.instantiate source [r; r] in
      let assumed assumption = Kernel.assume ~context:(Kernel.Context.of_terms [r]) assumption in
      let goal = Tactics.{ctx = [r]; asl = List.map (fun (label, assumption) -> label, assumed assumption) (Locale.assumptions target);
                          ambient = []; w = Locale.obligation instance; bound = World.intuitionistic} in
      let proof = Logic.conj (assumed r) (Logic.discharge r (assumed r)) in
      let morphism = Locale.certify signature goal instance proof in
      List.iter (fun (label, template) ->
          let transported = Locale.transport morphism template in
          let reference = Locale.export target transported in
          let opened = Locale.opened source template in
          let exported = Locale.transport_exported ~generalised:[] ~target:(Some target) morphism opened in
          check (label ^ ": bridged") (Locale.bridged ~generalised:[] ~target:(Some target) morphism);
          check (label ^ ": exported") (same_theorem exported reference);
          check (label ^ ": localised")
            (same_theorem (Locale.transport_localised ~generalised:[] ~target:(Some target) morphism opened) (Locale.localise target reference));
          check (label ^ ": opened")
            (same_theorem (Locale.transport_opened ~generalised:[] ~target:(Some target) morphism opened) (Locale.opened target reference));
          check (label ^ ": closed constructive") (closed_constructive exported);
          let prepared = Locale.prepare_transport ~generalised:[] ~target:(Some target) morphism opened in
          List.iter (fun (stage, direct) ->
              let shared = Locale.transport_prepared stage prepared in
              check (label ^ ": shared prefix agrees with direct transport")
                (same_theorem shared direct && Kernel.term_equal (Kernel.conclusion shared) (Kernel.conclusion direct)))
            [Locale.Exported, exported;
             Locale.Opened, Locale.transport_opened ~generalised:[] ~target:(Some target) morphism opened;
             Locale.Localised, Locale.transport_localised ~generalised:[] ~target:(Some target) morphism opened])
        ["a template that uses its assumptions", template; "a template that uses none", trivial];
      (* Outside a locale, the arguments' free variables are generalised. *)
      let free = Kernel.make_variable ("free", Kernel.prop_type) in
      let single = Locale.make signature ~parameters:[p] ~assumptions:["identity", implies (p, p)] in
      let template = Locale.export single (Kernel.assume ~context:(Kernel.Context.of_terms [p]) (implies (p, p))) in
      let instance = Locale.instantiate single [free] in
      let goal = Tactics.{ctx = [free]; asl = []; ambient = []; w = Locale.obligation instance; bound = World.intuitionistic} in
      let morphism = Locale.certify signature goal instance (Logic.discharge free (Kernel.assume ~context:(Kernel.Context.of_terms [free]) free)) in
      let reference = Logic.generalise_list [free] (Locale.transport morphism template) in
      let ours = Locale.transport_exported ~generalised:[free] ~target:None morphism (Locale.opened single template) in
      check "outside a locale: exported" (same_theorem ours reference);
      check "outside a locale: closed constructive" (closed_constructive ours);
      check "a target that fixes none of the arguments' variables has no bridge"
        (not (Locale.bridged ~generalised:[free] ~target:(Some single) morphism));
      invalid_with "and none is attempted" "Locale.derive: the interpretation has no bridge for this target" (fun () ->
          Locale.transport_exported ~generalised:[free] ~target:(Some single) morphism (Locale.opened single template)));
  run "a locale's name applied in a statement is said to be no term" (fun () ->
      (* A locale is no predicate: its name applied in a statement is read as
         a variable, which the statement quantifies. Applied at two carrier
         types it failed to unify them, with nothing said of the locale, and
         at one the statement silently assumed nothing of the locale. A
         locale composed of the two instances states what was meant. *)
      let locale = {|locale Pointed =
    fixes P : β → prop
      and z : β
  assumes member: P z
where
  lemma holds: shows P z by exact member
end
|} in
      let probe fixes = locale ^ {|
lemma probe:
|} ^ fixes ^ {|
  assumes source: Pointed P a
      and target: Pointed Q b
    shows ⊤
by truth|} in
      let initial () = Theory.import ~name:(Theory_name.of_string "Example") (fresh ()) [] in
      (match check_theory (initial ()) "Example" (probe "    fixes P : β → prop\n      and Q : γ → prop") with
       | Ok _ -> check "the statement at two carriers is refused" false
       | Error diagnostic ->
           check ("the refusal names the locale: " ^ diagnostic.message)
             (Diagnostic.code_name diagnostic.code = "elaboration.application"
              && contains diagnostic.message "“Pointed” names the locale Example.Pointed, which is not a term"));
      (match check_theory (initial ()) "Example" (probe "    fixes P Q : β → prop") with
       | Error diagnostic -> check ("the statement at one carrier checks: " ^ diagnostic.message) false
       | Ok checked ->
           let warned = List.concat_map (fun (result : Theory_document.result) ->
               List.filter_map (fun (warning : Diagnostic.t) ->
                   if Diagnostic.code_name warning.code = "term.locale_name" then Some (Source.slice warning.primary) else None)
                 result.warnings) checked.results in
           check_eq "the variable is reported once, where it is first read" ~show:(String.concat ", ") ["Pointed"] warned);
      check_ok "a locale composed of instances at two carriers checks"
        (check_theory (initial ()) "Example" (locale ^ {|
locale Both = Source: Pointed P a + Target: Pointed Q b +
    fixes P : β → prop
      and a : β
      and Q : γ → prop
      and b : γ
where
  lemma both: shows P a ∧ Q b by (split; (exact Source.holds | exact Target.holds))
end|})));
  run "a locale header reads its parents' names as its body does" (fun () ->
      let theory = accepted "Header" {|
locale Pointed = fixes x : nat where
  def shifted : nat where shifted = Suc x
end
locale Above = Pointed x + fixes x y : nat assumes above: y = shifted where
  lemma unfolded: shows y = Suc x by (simp only: above Pointed.shifted.def)
end
locale Labelled = Low: Pointed x + fixes x y : nat assumes above: y = Low.shifted
locale Shadowing = Pointed x + fixes x : nat and shifted : nat assumes own: shifted = x
locale Wrapper = fixes x : nat where
  sublocale Inner: Pointed x by truth
end
locale Nested = Wrapper x + fixes x y : nat assumes above: y = Inner.shifted
interpretation Concrete: Above Zero (Suc Zero) by (simp only: Pointed.shifted.def; refl)
lemma concrete: shows Suc Zero = Suc Zero by (rule Concrete.unfolded)|} in
      let shown name =
        let _, specification = Theory.locale theory (Ident.of_string name) in
        String.concat "; " (List.map (fun v -> fst (Syntax.destruct_variable v)) (Locale.parameters specification))
        ^ " | " ^ String.concat "; " (List.map (fun (label, proposition) -> label ^ ": "
            ^ Printer.string_of_term (Printer.options (Theory.syntax theory)) proposition) (Locale.assumptions specification)) in
      check_eq "an unlabelled parent's definition is the constant at the child's parameters" ~show:Fun.id
        "x; y | above: y = Header.Pointed.shifted x" (shown "Above");
      check_eq "a labelled parent's definition is read through its prefix" ~show:Fun.id
        "x; y | above: y = Header.Pointed.shifted x" (shown "Labelled");
      check_eq "a parent's own interpretation is read through its prefix" ~show:Fun.id
        "x; y | above: y = Header.Pointed.shifted x" (shown "Nested");
      check_eq "a fixed parameter shadows a parent's definition, as in the body" ~show:Fun.id
        "x; shifted | own: (shifted:nat) = (x:nat)" (shown "Shadowing"));
  run "a locale header refuses a name that is neither fixed nor in scope" (fun () ->
      let refused body =
        let diagnostic = rejection "Header" body in
        Diagnostic.code_name diagnostic.code ^ " at “" ^ Source.slice diagnostic.primary ^ "”: " ^ diagnostic.message in
      let unfixed name label = Printf.sprintf
          "elaboration.unknown at “%s”: the locale assumption %s uses %s, which is neither a fixed parameter nor a constant in scope; \
           declare it with fixes" name label name in
      check_eq "an unknown name in an assumption" ~show:Fun.id (unfixed "z" "h")
        (refused "locale Bad = fixes y : nat assumes h: y = z");
      check_eq "a locale without fixes" ~show:Fun.id (unfixed "p" "assms")
        (refused "locale Bad = assumes p");
      check_eq "an unknown name beside a parent" ~show:Fun.id (unfixed "shifted" "above")
        (refused {|
locale Pointed = fixes x : nat
locale Bad = Pointed x + fixes x y : nat assumes above: y = shifted|});
      check_eq "an interpretation in the body does not reach the header that precedes it" ~show:Fun.id
        "elaboration.unknown at “Low.shifted”: unknown qualified name Low.shifted"
        (refused {|
locale Pointed = fixes x : nat where
  def shifted : nat where shifted = Suc x
end
locale Bad = fixes x y : nat assumes above: y = Low.shifted where
  sublocale Low: Pointed x by truth
end|}));
  finish ()
