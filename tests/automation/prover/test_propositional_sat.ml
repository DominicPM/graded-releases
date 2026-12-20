(** Ordinary goals and adversarial native certificates cross the same checked
    boundary; no library-specific SAT encoding is part of the method syntax. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module Problem = Engine.Logic.Propositional.SAT.Problem
module Answer = Engine.Logic.Propositional.SAT.Certify
module Step = Engine.Logic.Propositional.CNF.Proof.LRAT

let bootstrap = Bootstrap.create ()
let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
    ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "SatGoals")
let signature = Theory.signature theory
(* The goals' theory with the synthetic prelude, whose natural numerals
   number an enumeration's constructors. *)
let numbered = lazy (Numeral_prelude.over theory)
let parse text = Parser.parse_prop (Theory.syntax theory) text
let goal ?(bound = World.intuitionistic) text = Tactics.mk_goal ~bound (parse text)
let control ?(steps = 100_000) () = Search_control.start {Search_control.default with max_steps = steps}
let clause text = Clause.of_thm [] [] (Conversion.assumption (parse text))
let numeral = Graded_rational.natural_of_small
let method_ ?(bound = World.intuitionistic) text source =
  Proof_method.prove theory (goal ~bound text) (script source)

let native_trace events (event : Search_control.event) =
  if event.engine = "sat" then begin
    events := event.message :: !events;
    if Sys.getenv_opt "GRADED_TEST_SAT_TRACE" = Some "1" then Printf.printf "%s\n%!" event.message
  end

let () =
  run "external callers replay the native solver's actual certificate type" (fun () ->
      let control = control () in
      let prepared = Propositional_sat.prepare ~control [clause "p"; clause "¬p"] in
      let candidate = Solver_control.with_charge ~charge:(Search_control.charge control) (fun () ->
          Engine.solve (numeral 100) (Propositional_sat.problem prepared)) in
      let steps = match candidate with Answer.Unsat steps -> steps
        | _ -> failwith "contradictory clauses have no native refutation" in
      let theorem = Propositional_sat.reconstruct ~control prepared (Clausal_refutation.Trimmed steps) in
      check "native payload representation supplies no proof authority"
        (Kernel.grade theorem = World.intuitionistic && Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term
         && Kernel.Signature.admits signature theorem);
      refused_with "the native payload type still cannot authorize a theory lemma"
        "sat: the propositional certificate contains a theory lemma" (fun () ->
          Propositional_sat.reconstruct ~control prepared
            (Clausal_refutation.Untrimmed [Step.Lemma (numeral 2, [], Engine.Unit)])));
  run "sat proves ordinary constructive and classical goals at their actual grades" (fun () ->
      let theorem = success (method_ "(p ∧ q) ⇒ (q ∧ p)" "sat") in
      check "deterministic constructive reasoning keeps grade I" (Kernel.grade theorem = World.intuitionistic);
      let events = ref [] in
      let control = Search_control.start {Search_control.default with max_steps = 100_000;
          trace = Some (native_trace events)} in
      let theorem = Tactics.prove ~bound:World.classical (parse "p ⇒ p")
          (Propositional_sat.tactic ~control ~signature []) in
      check "generated SAT is attempted before the direct constructive fallback"
        (Kernel.Signature.admits signature theorem &&
         List.exists ((=) "kernel replay accepted the native refutation") !events);
      let theorem = success (method_ ~bound:World.classical "p ∨ ¬p" "sat") in
      check "excluded middle records classical reasoning" (Kernel.grade theorem = World.classical);
      check "the actual signature admits the reconstructed proof" (Kernel.Signature.admits signature theorem);
      check "the denial and Tseitin assumptions are discharged" (Kernel.hypotheses theorem = []);
      rejected "excluded middle is refused at I" ~code:"proof.failed" ~message:"sat: grade C exceeds the goal's grade I; no constructive decision for p ∨ ¬p"
        (method_ "p ∨ ¬p" "sat");
      rejected "a satisfiable abstraction cannot prove an arbitrary goal" ~code:"proof.failed" ~message:"sat: the propositional abstraction has a candidate model: ¬p"
        (method_ ~bound:World.classical "p" "sat"));

  run "goal parameters and arbitrary higher-order atoms remain in scope" (fun () ->
      check_ok "ordinary quantified introduction" (method_ "∀x. P x ⇒ P x" "sat");
      check_ok "a quantified proposition is an opaque SAT atom"
        (method_ ~bound:World.classical "(∀x. P x) ∨ ¬(∀x. P x)" "sat");
      check "SAT does not invent an inhabitant of an arbitrary type"
        (match method_ ~bound:World.classical "∃x : α. ⊤" "sat" with Error _ -> true | Ok _ -> false);
      check_ok "the ordinary method accepts an explicit conflict limit"
        (method_ ~bound:World.classical "p ∨ ¬p" "sat (conflicts 100)");
      check_ok "a word work option leaves the default conflict limit"
        (method_ ~bound:World.classical "p ∨ ¬p" "sat (work 1000000)");
      check_ok "conflicts and work options are accepted in either order"
        (method_ ~bound:World.classical "p ∨ ¬p" "sat (work 1000000) (conflicts 100)");
      check_ok "the reverse option order is equivalent"
        (method_ ~bound:World.classical "p ∨ ¬p" "sat (conflicts 100) (work 1000000)");
      check_ok "no conflicts still permit checked initial unit propagation"
        (method_ ~bound:World.classical "p ∨ ¬p" "sat (conflicts 0)"));

  run "checked finite observations decide ordinary Boolean goals at I" (fun () ->
      let events = ref [] in
      let control = Search_control.start {Search_control.default with max_steps = 500_000;
          trace = Some (fun event -> events := event.Search_control.message :: !events)} in
      let checked = success (check_document ~control (Lazy.force numbered) {|theory ConstructiveSat where
data switch = Off | On
fun holds : switch → prop where
  holds Off = ⊥ |
  holds On = ⊤
lemma observation_decision:
  shows holds b ∨ ¬holds b
by sat
lemma equality_decision:
  shows (x : switch) = y ∨ ¬(x = y)
by sat
lemma compound_decision:
  shows ((holds b ⇒ holds c) ∧ ¬holds d) ∨ ¬((holds b ⇒ holds c) ∧ ¬holds d)
by sat
lemma quantified_decision:
  shows ∀b : switch. holds b ∨ ¬holds b
by sat
lemma compound_operand:
  shows holds ((λx : switch. x) b) ∨ ¬holds ((λx : switch. x) b)
by sat
lemma named_decision:
  shows ((holds a1 ∧ holds b1) ∨ (holds a2 ∧ holds b2) ∨ (holds a3 ∧ holds b3) ∨
          (holds a4 ∧ holds b4) ∨ (holds a5 ∧ holds b5) ∨ (holds a6 ∧ holds b6)) ∨
        ¬((holds a1 ∧ holds b1) ∨ (holds a2 ∧ holds b2) ∨ (holds a3 ∧ holds b3) ∨
          (holds a4 ∧ holds b4) ∨ (holds a5 ∧ holds b5) ∨ (holds a6 ∧ holds b6))
by sat
|}) in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory
              (Ident.of_string ("ConstructiveSat." ^ name))).theorems in
          check (name ^ " is closed at I with checked provenance")
            (closed_constructive theorem && Kernel.Signature.admits (Theory.signature checked.theory) theorem))
        ["observation_decision"; "equality_decision"; "compound_decision";
         "quantified_decision"; "compound_operand"; "named_decision"];
      check "fresh Tseitin predicates inherit checked constructive decisions"
        (List.exists (fun line -> contains line "naming") !events);
      let opaque = Proof_method.prove checked.theory
          (Tactics.mk_goal ~bound:World.intuitionistic (Parser.parse_prop (Theory.syntax checked.theory)
               "P (b : ConstructiveSat.switch) ∨ ¬P b")) (script "sat") in
      check "an arbitrary predicate on finite data is still undecidable" (match opaque with Error _ -> true | Ok _ -> false));

  run "explicit checked finite cases need no retained theory lookup" (fun () ->
      let checked = success (check_document (Lazy.force numbered) {|theory ExplicitCases where
data switch = Off | On
fun holds : switch → prop where
  holds Off = ⊥ |
  holds On = ⊤
|}) in
      let theory = checked.theory in
      let syntax = Theory.syntax theory and signature = Theory.signature theory in
      let atom = Parser.parse_prop syntax "ExplicitCases.holds x" in
      let excluded = Syntax.make_disjunction (atom, Syntax.make_negation atom) in
      let goal = Tactics.mk_goal ~bound:World.intuitionistic excluded in
      let datatype = Datatype.datatype (Environment.create (Theory.environment theory))
          (Ident.of_string "ExplicitCases.switch") in
      let environment control =
        let algebra = Theory.algebra theory ~control ~show:(fun _ -> "") in
        Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
      let decide cases = Propositional_decision.with_cases ~cases (environment (control ())) goal in
      let cover = datatype.Datatype.cases in
      let calls = ref 0 in
      let decision = decide (fun _ -> incr calls; Some cover) in
      let theorem = Option.get (decision atom) in
      check "actual nominal cases derive the original constructive decision"
        (Kernel.Signature.admits signature theorem && Kernel.hypotheses theorem = []
         && Kernel.grade theorem = World.intuitionistic && Kernel.alpha_equal (Kernel.conclusion theorem) excluded);
      ignore (decision atom);
      check "cases and decisions are invocation-local memoised evidence" (!calls = 1);
      check "missing explicit cases refuse" ((decide (fun _ -> None)) atom = None);
      invalid_with "a same-signature theorem with another shape is rejected"
        "sat: finite-case evidence must be a closed intuitionistic cover of its actual type" (fun () ->
          (decide (fun _ -> Some Logic.truth)) atom);
      invalid_with "an assumed cover does not become unconditional evidence"
        "sat: finite-case evidence must be a closed intuitionistic cover of its actual type" (fun () ->
          (decide (fun _ -> Some (Conversion.assumption (Kernel.conclusion cover)))) atom);
      let foreign = success (check_document (Lazy.force numbered) {|theory ForeignCases where
data alternative = No | Yes
|}) in
      let other = Datatype.datatype (Environment.create (Theory.environment foreign.theory))
          (Ident.of_string "ForeignCases.alternative") in
      invalid_with "foreign nominal case evidence is rejected"
        "sat: finite-case evidence must be a closed intuitionistic cover of its actual type" (fun () ->
          (decide (fun _ -> Some other.cases)) atom);
      let stronger = Logic.generalise_all (success (method_ ~bound:World.classical "p ∨ ¬p" "sat")) in
      let stronger_cover = Logic.left_conjunct (Logic.conj cover stronger) in
      invalid_with "a classical cover cannot enable an intuitionistic decision"
        "sat: finite-case evidence must be a closed intuitionistic cover of its actual type" (fun () ->
          (decide (fun _ -> Some stronger_cover)) atom);
      let opaque = Parser.parse_prop syntax "P (x : ExplicitCases.switch)" in
      check "finite inputs do not decide an arbitrary predicate"
        ((decide (fun _ -> Some cover)) opaque = None);
      let fault = Failure "owned finite-case callback fault" in
      check "caller callback faults retain identity"
        (match (decide (fun _ -> raise fault)) atom with _ -> false | exception error -> error == fault);
      let compute_fault = Failure "compute: a caller callback failure is not a refusal" in
      let caller = environment (control ()) in
      let guarded = Propositional_decision.with_cases ~cases:(fun _ -> Some cover)
          {caller with definitions = (fun _ -> raise compute_fault)} goal in
      check "spoofed computation-refusal callback exceptions retain identity"
        (match guarded atom with _ -> false | exception error -> error == compute_fault);
      let exhausted = Propositional_decision.with_cases ~cases:(fun _ -> Some cover)
          (environment (control ~steps:1 ())) goal in
      check "explicit finite-case decisions preserve request exhaustion"
        (match exhausted atom with _ -> false | exception Search_control.Resource_limit _ -> true));

  run "ordinary equality uses the registered test and actual dictionary" (fun () ->
      let checked = success (check_document (Lazy.force numbered) {|theory DecidableSat where
data switch = Off | On
fun holds : switch → prop where
  holds Off = ⊥ |
  holds On = ⊤
fun both : switch → switch → switch where
  both Off y = Off |
  both On y = y
lemma holds_both:
  shows holds (both x y) = (holds x ∧ holds y)
by (cases x; cases y; simp)
class decides α where
  test : α → α → switch
  satisfying
    reflects: holds (test x y) = (x = y)
derivation decides by structural_equality where
  truth = On,
  falsity = Off,
  conjunction = both,
  reflection = holds
using holds.simps holds_both
lemma generic_equality:
  fixes α : {decides}
    and x y : α
  shows x = y ∨ x ≠ y
by sat
lemma generic_composite:
  fixes α : {decides}
    and x y z : α
  shows ((x = y) ⇒ (y = z)) ∨ ¬((x = y) ⇒ (y = z))
by sat
data secret = Secret
lemma (at grade C) excluded:
  shows ∀p : prop. p ∨ ¬p
by blast
specification hidden : secret → switch where hidden s = On ∧ (∀p : prop. p ∨ ¬p) grade C
  using excluded by (unique; auto; witness (λs : secret. On); auto)
instance (at grade C) decides secret where
  def test : secret → secret → switch where
    test x y = hidden x
by (cases x; cases y; simp add: test.def hidden.spec)
|}) in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory
              (Ident.of_string ("DecidableSat." ^ name))).theorems in
          check (name ^ " preserves the explicit dictionary parameter and grade")
            (closed_constructive theorem && Kernel.Signature.admits (Theory.signature checked.theory) theorem))
        ["generic_equality"; "generic_composite"];
      let unsupported = Proof_method.prove checked.theory
          (Tactics.mk_goal ~bound:World.intuitionistic (Parser.parse_prop (Theory.syntax checked.theory)
               "(x : α) = y ∨ x ≠ y")) (script "sat") in
      check "a registered class supplies no dictionary for an unconstrained carrier"
        (match unsupported with Error _ -> true | Ok _ -> false);
      let stronger = Parser.parse_prop (Theory.syntax checked.theory)
          "(x : DecidableSat.secret) = y ∨ x ≠ y" in
      check "a classical equality dictionary is refused under I"
        (match Proof_method.prove checked.theory
            (Tactics.mk_goal ~bound:World.intuitionistic stronger) (script "sat") with
         | Error _ -> true | Ok _ -> false);
      let theorem = success (Proof_method.prove checked.theory
          (Tactics.mk_goal ~bound:World.classical stronger) (script "sat")) in
      check "classical fallback records its actual stronger grade" (Kernel.grade theorem = World.classical));

  run "raw encoded public tactic forms are retired" (fun () ->
      rejected "raw SAT procedure arguments are not an alias" ~code:"proof.argument"
        ~message:"expected sat, sat (conflicts n), sat (work n), or both options"
        (method_ "p ⇒ p" "sat source_soundness (problem) (conflicts 10)");
      rejected "duplicate conflict options are refused" ~code:"proof.argument"
        ~message:"sat has more than one conflicts option"
        (method_ "p ⇒ p" "sat (conflicts 10) (conflicts 20)");
      rejected "the retired fuel option is refused" ~code:"proof.argument"
        ~message:"expected sat, sat (conflicts n), sat (work n), or both options"
        (method_ "p ⇒ p" "sat (fuel 10)");
      rejected "a negative conflict limit is refused" ~code:"proof.argument"
        ~message:"-1 is not a bound"
        (method_ "p ⇒ p" "sat (conflicts -1)");
      rejected "smt reads the same work option" ~code:"proof.argument"
        ~message:"smt has more than one work option"
        (method_ "p ⇒ p" "smt (work 10) (work 20)");
      rejected "smt takes no conflict limit" ~code:"proof.argument"
        ~message:"expected smt or smt (work n)"
        (method_ "p ⇒ p" "smt (conflicts 10)");
      rejected "duplicate work options are refused" ~code:"proof.argument"
        ~message:"sat has more than one work option"
        (method_ "p ⇒ p" "sat (work 10) (work 20)");
      rejected "unknown SAT options are refused" ~code:"proof.argument"
        ~message:"expected sat, sat (conflicts n), sat (work n), or both options"
        (method_ "p ⇒ p" "sat (depth 10)");
      rejected "raw reflect is no longer a public method" ~code:"proof.unknown_method" ~message:"unknown proof method reflect"
        (method_ "p ⇒ p" "reflect source_soundness (problem) (certificate) reification"));

  run "native learning reconstructs an intuitionistic refutation of checked clauses" (fun () ->
      let clauses = List.map clause ["p ∨ q"; "p ∨ ¬q"; "¬p ∨ q"; "¬p ∨ ¬q"] in
      check "a conflict limit of zero cannot meet the conflicts the refutation needs, \
             and its refusal names the limit"
        (match Propositional_sat.refute ~conflicts:0 ~control:(control ()) clauses with
         | _ -> false
         | exception Refusal.Refused message ->
             message = "sat: native search found no answer within its limit of 0 conflicts; \
                        raise it with sat (conflicts n)");
      let theorem = Propositional_sat.refute ~control:(control ()) clauses in
      check "the result is actually falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "unit-resolution replay adds no classical principle" (Kernel.grade theorem = World.intuitionistic);
      check "only the supplied clause assumptions remain"
        (List.for_all (fun h -> List.exists (fun clause ->
            List.exists (Kernel.alpha_equal h) (Kernel.hypotheses (Clause.theorem clause))) clauses)
           (Kernel.hypotheses theorem));
      let prepared = Propositional_sat.prepare ~control:(control ()) clauses in
      let inputs = (Propositional_sat.problem prepared).Problem.clause_list in
      let shared = List.find (function
          | Engine.Positive p -> List.exists (function
              | Engine.Positive q ->
                  Graded_rational.natural_index p = Graded_rational.natural_index q
              | Engine.Negative _ -> false) (List.nth inputs 2)
          | Engine.Negative _ -> false) (List.hd inputs) in
      let theorem = Propositional_sat.reconstruct ~control:(control ()) prepared
          (Clausal_refutation.Untrimmed
             [Step.Add (numeral 4, [shared], [numeral 0; numeral 2]);
              Step.Add (numeral 5, [], [numeral 4; numeral 1; numeral 3])]) in
      check "assignments from one RUP step do not leak into the next"
        (List.for_all (fun h -> List.exists (fun clause ->
            List.exists (Kernel.alpha_equal h) (Kernel.hypotheses (Clause.theorem clause))) clauses)
           (Kernel.hypotheses theorem)));

  run "certificate replay rejects forged structure and handles deletions" (fun () ->
      let clauses = List.map clause ["p"; "¬p"] in
      let prepared = Propositional_sat.prepare ~control:(control ()) clauses in
      let replay steps =
        Propositional_sat.reconstruct ~control:(control ()) prepared (Clausal_refutation.Untrimmed steps) in
      let add id hints = Step.Add (numeral id, [], List.map numeral hints) in
      let theorem = replay [add 2 [0; 1]] in
      check "a genuine RUP trace derives falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      refused_with "an unsupported addition identifier is rejected before replay"
        "sat: an addition has a nonconsecutive identifier"
        (fun () -> replay [add 3 [0; 1]]);
      refused_with "a forward hint is refused"
        "sat: a hint names a forward or absent clause"
        (fun () -> replay [add 2 [0; 2]]);
      refused_with "an incomplete propagation cannot certify the empty clause"
        "sat: RUP hints do not reach a contradiction"
        (fun () -> replay [add 2 [0]]);
      refused_with "deleted input clauses cannot be reused" "sat: a hint names a deleted clause" (fun () ->
          replay [Step.Delete [numeral 0]; add 2 [0; 1]]);
      refused_with "a forward deletion is refused" "sat: a deletion names a forward clause" (fun () ->
          replay [Step.Delete [numeral 2]; add 2 [0; 1]]);
      refused_with "unrecognised theory lemmas have no proof authority"
        "sat: the propositional certificate contains a theory lemma"
        (fun () -> replay [Step.Lemma (numeral 2, [], ())]);
      refused_with "out-of-range literals cannot alter the atom map"
        "sat: a certificate literal is outside the problem"
        (fun () -> replay [Step.Add (numeral 2, [Engine.Positive (numeral 1)], [numeral 0])]);
      refused_with "an empty certificate does not certify a contradiction"
        "sat: the certificate contains no empty-clause derivation"
        (fun () -> replay []);
      let forged = Propositional_sat.prepare ~control:(control ())
          [Clause.make [] [] [] (Lazy.from_val Logic.truth)] in
      refused_with "advertising an empty clause cannot turn truth into falsity"
        "sat: certificate replay did not derive falsity" (fun () ->
          Propositional_sat.reconstruct ~control:(control ()) forged (Clausal_refutation.Untrimmed [add 1 [0]])));

  (* A connective is decided from its children's decisions by its own
     rules, and an atom's normal form is computed once, so the
     normalisations of an inverter chain do not grow with its length. *)
  run "deciding a formula normalises each atom shape once" (fun () ->
      let module Boolean = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end) in
      let normalisations length =
        let events = ref [] in
        let control = Search_control.start {Search_control.default with max_steps = 5_000_000;
            trace = Some (native_trace events)} in
        let lift index = Printf.sprintf "Data.Boolean.Basic.lift b%d" index in
        let links = List.init length (fun index -> Printf.sprintf "(%s ⇔ ¬%s)" (lift index) (lift (index + 1))) in
        let last = if length mod 2 = 0 then lift length else "¬" ^ lift length in
        let formula = Parser.parse_prop (Theory.syntax Boolean.theory)
            (Printf.sprintf "∀%s : Data.Boolean.Basic.bool. (%s) ⇒ (%s ⇔ %s)"
               (String.concat " " (List.init (length + 1) (Printf.sprintf "b%d")))
               (String.concat " ∧ " links) (lift 0) last) in
        let theorem = success (Proof_method.prove ~control Boolean.theory
            (Tactics.mk_goal ~bound:World.intuitionistic formula) (script "sat")) in
        check (Printf.sprintf "the chain of %d inverters closes constructively" length) (closed_constructive theorem);
        List.length (List.filter (String.starts_with ~prefix:"decision: normalising") !events) in
      let short = normalisations 4 and long = normalisations 32 in
      check (Printf.sprintf "a chain normalises only the atoms' two Boolean instances (%d)" short) (short <= 2);
      check (Printf.sprintf "eight times the connectives add no normalisation (%d, %d)" short long) (long = short));

  (* The symbolic circuits of Logic.Propositional.SAT.Examples.Basic
     check their grades in the library; here a branching refutation shows
     that native search learns and replays, and a faulty circuit is refused. *)
  run "symbolic circuits exercise native learning, and a faulty arbiter is refused" (fun () ->
      let module Boolean = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end) in
      let events = ref [] in
      let control = Search_control.start {Search_control.default with max_steps = 500_000;
          trace = Some (native_trace events)} in
      let formula = Parser.parse_prop (Theory.syntax Boolean.theory)
          "∀a b c : Data.Boolean.Basic.bool. ((Data.Boolean.Basic.lift a ⇔ ¬Data.Boolean.Basic.lift b) ∧ (Data.Boolean.Basic.lift b ⇔ ¬Data.Boolean.Basic.lift c) ∧ (Data.Boolean.Basic.lift c ⇔ ¬Data.Boolean.Basic.lift a)) ⇒ ⊥" in
      let theorem = success (Proof_method.prove ~control Boolean.theory
          (Tactics.mk_goal ~bound:World.intuitionistic formula) (script "sat")) in
      check "the inverter loop closes constructively" (closed_constructive theorem);
      check "the inverter loop has no input unit propagation shortcut"
        (List.exists ((=) "native SAT input: 6 clauses, 0 units") !events);
      check "the native refutation learned a nonempty clause after branching"
        (List.exists (fun line -> match Scanf.sscanf_opt line
             "native SAT candidate: %d additions, %d nonempty learned clauses, %d deletion steps; %d monitored steps"
             (fun _ learned _ _ -> learned > 0) with Some true -> true | _ -> false) !events);
      (* The sixteenth grant of a two-stage interrupt arbiter depends on all
         thirty-two pending/enable inputs: its hierarchical circuit with the
         third bank's priority mask omitted differs from the flat one. *)
      let disjoin terms = "(" ^ String.concat " ∨ " terms ^ ")" in
      let eligible index = Printf.sprintf
          "(Data.Boolean.Basic.lift p%d ∧ Data.Boolean.Basic.lift e%d)" index index in
      let bank group = List.init 4 (fun offset -> eligible (4 * group + offset)) in
      let ready group = disjoin (bank group) in
      let selected preceding = "(" ^ ready 3 ^ " ∧ ¬" ^ disjoin (List.map ready preceding) ^ ")" in
      let local = "(" ^ eligible 15 ^ " ∧ ¬" ^ disjoin (List.init 3 (fun offset -> eligible (12 + offset))) ^ ")" in
      let flat = "(" ^ eligible 15 ^ " ∧ ¬" ^ disjoin (List.init 15 eligible) ^ ")" in
      let variables = List.init 16 (Printf.sprintf "p%d") @ List.init 16 (Printf.sprintf "e%d") in
      let arbiter preceding = Parser.parse_prop (Theory.syntax Boolean.theory)
          ("∀" ^ String.concat " " variables ^ " : Data.Boolean.Basic.bool. ("
           ^ selected preceding ^ " ∧ " ^ local ^ ") ⇔ " ^ flat) in
      let control = Search_control.start {Search_control.default with max_steps = 2_000_000} in
      check "omitting the third bank's priority mask is rejected by native search"
        (match Proof_method.prove ~control Boolean.theory
             (Tactics.mk_goal ~bound:World.intuitionistic (arbiter [0; 1])) (script "sat") with
         | Error diagnostic ->
             if Sys.getenv_opt "GRADED_TEST_SAT_TRACE" = Some "1" then
               Printf.printf "arbiter mutation refused: %s\n%!" diagnostic.Diagnostic.message;
             String.starts_with ~prefix:"sat: the propositional abstraction has a candidate model" diagnostic.Diagnostic.message
         | Ok _ -> false));

  run "replay handles repeated learned deletion and duplicate literals" (fun () ->
      let clauses = List.map clause ["p"; "¬p"] in
      let prepared = Propositional_sat.prepare ~control:(control ()) clauses in
      let p = Engine.Positive (numeral 0) in
      let cycles = 4096 in
      let steps = List.concat_map (fun offset ->
          let id = numeral (offset + 2) in
          [Step.Add (id, [p; p], [numeral 0]); Step.Delete [id; id]]) (List.init cycles Fun.id)
          @ [Step.Add (numeral (cycles + 2), [], [numeral 0; numeral 1])] in
      let theorem = Propositional_sat.reconstruct ~control:(control ~steps:2_000_000 ()) prepared
          (Clausal_refutation.Untrimmed steps) in
      let expected = Propositional_sat.reconstruct ~control:(control ()) prepared
          (Clausal_refutation.Untrimmed [Step.Add (numeral 2, [], [numeral 0; numeral 1])]) in
      check "historical identifiers survive deletion without changing proof dependencies"
        (same_theorem theorem expected));

  run "large malformed certificates refuse before expensive proof construction" (fun () ->
      let forced = ref 0 in
      let literals = List.init 512 (fun i ->
          {Clause.sign = true; atom = Kernel.make_variable ("wide" ^ string_of_int i, Kernel.prop_type)}) in
      let wide = Clause.make [] [] literals (lazy (incr forced; failwith "a refused hint forced its proof")) in
      let prepared = Propositional_sat.prepare ~control:(control ()) [wide] in
      refused_with "two open literals reject even a very wide hint without forcing its proof"
        "sat: a propagation hint has more than one open literal" (fun () ->
          Propositional_sat.reconstruct ~control:(control ()) prepared
            (Clausal_refutation.Untrimmed [Step.Add (numeral 1, [], [numeral 0])]));
      check "the unresolved source proof was not forced" (!forced = 0);
      let stopped = control ~steps:20 () in
      refused_with "a wrong addition identifier precedes dimension checks and long hint work"
        "sat: an addition has a nonconsecutive identifier" (fun () ->
          Propositional_sat.reconstruct ~control:stopped prepared
            (Clausal_refutation.Untrimmed
               [Step.Add (numeral 9, List.init 10_000 (fun _ -> Engine.Positive (numeral 99_999)),
                   List.init 50_000 (fun _ -> numeral 99_999))]));
      check "the malformed identifier consumed only the checked prefix" (Search_control.used stopped < 10);
      check "the malformed addition did not force the source proof" (!forced = 0));

  run "saved source reconstruction belongs to the current replay request" (fun () ->
      let old_cancelled = ref false in
      let old = Search_control.start {Search_control.default with cancelled = (fun () -> !old_cancelled)} in
      let source = clause "p" in
      let delayed = Clause.make [] [] (Clause.literals source) (lazy (
          Search_control.step old;
          Clause.theorem source)) in
      let prepared = Propositional_sat.prepare ~control:(control ()) [delayed; clause "¬p"] in
      old_cancelled := true;
      let current = control () in
      let theorem = Propositional_sat.reconstruct ~control:current prepared
          (Clausal_refutation.Untrimmed [Step.Add (numeral 2, [], [numeral 0; numeral 1])]) in
      check "an expired captured request cannot cancel a new reconstruction"
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "saved work was not charged to its old request" (Search_control.used old = 0);
      check "saved work is charged to the current request" (Search_control.used current > 0));

  run "large deletion streams share replay work and cancellation" (fun () ->
      let prepared = Propositional_sat.prepare ~control:(control ()) (List.map clause ["p"; "¬p"]) in
      let steps = Clausal_refutation.Untrimmed [Step.Delete (List.init 50_000 (fun _ -> numeral 0))] in
      check "deletion work cannot escape the shared allowance"
        (match Propositional_sat.reconstruct ~control:(control ~steps:100 ()) prepared steps with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let polls = ref 0 in
      let cancelled = Search_control.start {Search_control.default with
          cancelled = (fun () -> incr polls; !polls > 100)} in
      check "cancellation interrupts the deletion stream"
        (match Propositional_sat.reconstruct ~control:cancelled prepared steps with
         | _ -> false | exception Search_control.Cancelled -> true);
      check "the cancellation happened during replay rather than at entry" (Search_control.used cancelled > 50));

  run "native work shares request budgets and cancellation" (fun () ->
      let clauses = List.map clause ["p ∨ q"; "p ∨ ¬q"; "¬p ∨ q"; "¬p ∨ ¬q"] in
      check "native search cannot escape the shared work allowance"
        (match Propositional_sat.refute ~control:(control ~steps:50 ()) clauses with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      cancelled := true;
      check "cancellation propagates before clause preparation"
        (match Propositional_sat.refute ~control clauses with
         | _ -> false | exception Search_control.Cancelled -> true);
      let alternative = ref false in
      let limited = Propositional_sat.tactic ~control:(Search_control.start
          {Search_control.default with max_steps = 1}) ~signature [] in
      check "exhaustion cannot select a method alternative"
        (match Tactics.orelse limited (fun g -> alternative := true; Tactics.all_tac g)
            (goal ~bound:World.classical "p ∨ ¬p") with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      check "the alternative did not run" (not !alternative));
  run "actual premise and grade checks reject smuggled evidence" (fun () ->
      let unprovided = Conversion.assumption Syntax.falsity_term in
      refused_with "a supplied theorem cannot introduce an unprovided false assumption"
        "sat: the proof rests on an assumption the goal does not make" (fun () ->
          Propositional_sat.tactic ~control:(control ()) ~signature [unprovided]
            (goal ~bound:World.classical "p"));
      refused_with "a decision callback cannot introduce an undeclared decision premise"
        "sat: the proof rests on an assumption the goal does not make" (fun () ->
          Propositional_sat.tactic ~control:(control ()) ~signature
            ~decision:(fun term -> Some (Conversion.assumption
                (Syntax.make_disjunction (term, Syntax.make_negation term)))) [] (goal "p ∨ ¬p"));
      refused_with "a decision callback cannot smuggle a classical decision into I"
        "sat: grade C exceeds the goal's grade I" (fun () ->
          Propositional_sat.tactic ~control:(control ()) ~signature
            ~decision:(fun term -> Some (Schemas.lem term)) [] (goal "p ∨ ¬p"));
      invalid_with "a decision callback cannot supply a different proposition"
        "resolution: a decision theorem has another conclusion" (fun () ->
          Propositional_sat.tactic ~control:(control ()) ~signature
            ~decision:(fun _ -> Some Logic.truth) [] (goal "p ∨ ¬p"));
      let classical = Schemas.lem (parse "p") in
      refused_with "a classical fact cannot turn the preliminary I proof into excluded middle"
        "sat: grade C exceeds the goal's grade I; no constructive decision for p ∨ ¬p" (fun () ->
          Propositional_sat.tactic ~control:(control ()) ~signature [classical] (goal "p ∨ ¬p")));
  run "clausification shares identical premise offers without losing provenance" (fun () ->
      let p = Conversion.assumption (parse "p") in
      let target = {(goal ~bound:World.classical "⊥") with Tactics.asl = ["premise", p]; ctx = Kernel.context p} in
      let count = ref None in
      let refute clauses = count := Some (List.length clauses); failwith "observed checked clauses" in
      fails_with "repeated chaining is observed through one checked premise clause"
        "observed checked clauses" (fun () ->
          Resolution.propositional ~control:(control ~steps:100_000 ())
            ~refute (List.init 10_000 (fun _ -> p)) target);
      check "identical local facts are clausified once" (!count = Some 1);
      let grades = ref [] in
      let refute clauses =
        grades := List.map (fun clause -> Kernel.grade (Clause.theorem clause)) clauses;
        failwith "observed distinct evidence" in
      fails_with "different evidence for the same statement remains available"
        "observed distinct evidence" (fun () ->
          Resolution.propositional ~control:(control ()) ~refute [p; Kernel.lift World.classical p]
            {target with bound = World.classical});
      check "same-statement proofs with different actual grades were not collapsed"
        (List.length !grades = 2 && List.mem World.intuitionistic !grades && List.mem World.classical !grades));

  finish ()
