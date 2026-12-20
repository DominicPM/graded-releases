(** Native answers cannot cross the reflective boundary without a checked
    certificate, reification and soundness theorem in the current signature. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = ["Data.Boolean.Basic"] end)

let source = {|theory ReflectionFixture where
open import Data.Boolean.Basic

def denotes : bool -> prop where
  denotes p = lift p

def accepts : bool -> bool -> prop where
  accepts p certificate = lift (p && certificate)

lemma accepts_sound:
  shows ∀p certificate. accepts p certificate ⇒ denotes p
by (intro; cases p; cases certificate; auto simp: accepts.def denotes.def)

lemma reifies:
  shows denotes True = denotes True
by refl

def contextual_accepts : bool -> bool -> bool -> prop where
  contextual_accepts flag p certificate = lift (flag && p && certificate)

def contextual_denotes : bool -> bool -> prop where
  contextual_denotes flag p = lift (flag && p)

lemma contextual_sound:
  shows ∀flag p certificate. contextual_accepts flag p certificate ⇒ contextual_denotes flag p
by (intro; cases flag; cases p; cases certificate; auto simp: contextual_accepts.def contextual_denotes.def)

lemma fixed_sound:
  shows ∀p certificate. contextual_accepts True p certificate ⇒ contextual_denotes True p
by (exact contextual_sound[of True])

lemma fixed_reifies:
  shows contextual_denotes True True = contextual_denotes True True
by refl
|}

let theory = (success (check_document Fixture.theory source)).theory
let signature = Theory.signature theory
let syntax = Theory.syntax theory
let parse = Parser.parse_term syntax ~scope:(Theory.scope theory)
let fact name = List.hd (Theory.fact theory (Ident.of_string ("ReflectionFixture." ^ name))).theorems
let checker = parse "ReflectionFixture.accepts"
let interpretation = parse "ReflectionFixture.denotes"
let soundness = fact "accepts_sound"
let procedure ?(soundness = soundness) () = Reflective.create ~signature ~checker ~interpretation ~soundness ()

let environment ?(cancelled = fun () -> false) () =
  let control = Search_control.start {Search_control.default with cancelled} in
  let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax)) in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra

let goal ?(bound = World.intuitionistic) () = Tactics.mk_goal ~bound (parse "ReflectionFixture.denotes True")
let candidate () : Reflective.candidate =
  {problem = parse "True"; certificate = parse "True"; reification = Conversion.reflexive (goal ()).w}

let () =
  run "a native certificate is reconstructed through its checked predicate" (fun () ->
      let target = goal () in
      let theorem = Reflective.reconstruct (environment ()) (procedure ()) (candidate ()) target in
      check "the reconstruction proves the exact goal" (Kernel.alpha_equal (Kernel.conclusion theorem) target.w);
      check "the theorem has no invented hypotheses or context"
        (Kernel.hypotheses theorem = [] && Kernel.context theorem = []);
      check "the proof remains intuitionistic" (Kernel.grade theorem = World.intuitionistic);
      check "its declarations are admitted" (Kernel.Signature.admits signature theorem));

  run "closed procedure parameters survive soundness inference" (fun () ->
      let procedure = Reflective.of_soundness ~signature (fact "fixed_sound") in
      let target = Tactics.mk_goal ~bound:World.intuitionistic (parse "contextual_denotes True True") in
      let candidate = {(candidate ()) with reification = fact "fixed_reifies"} in
      let theorem = Reflective.reconstruct (environment ()) procedure candidate target in
      check "the parameterized proof is closed and constructive" (closed_constructive theorem);
      check "the parameterized target is exact" (Kernel.alpha_equal (Kernel.conclusion theorem) target.w);
      let parameter = Kernel.make_variable ("unprovided_flag", Kernel.type_of (parse "True")) in
      refused_with "a prefix cannot capture an unprovided parameter"
        "reflect: the checker and interpretation must be closed" (fun () ->
          Reflective.of_soundness ~signature (Logic.specialise parameter (fact "contextual_sound")));
      refused_with "an extra quantified procedure parameter must first be instantiated"
        "reflect: expected forall p c. checker p c ==> interpretation p" (fun () ->
          Reflective.of_soundness ~signature (fact "contextual_sound")));

  run "an untrusted answer is rejected when its certificate fails" (fun () ->
      let forged = {(candidate ()) with certificate = parse "False"} in
      refused_with "a false certificate cannot prove the true semantic target"
        "compute: the goal computes to false"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) forged (goal ()));
      let wrong_type = {(candidate ()) with certificate = Syntax.truth_term} in
      refused_with "a malformed certificate type is rejected before evaluation"
        "reflect: the candidate has the wrong problem or certificate type"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) wrong_type (goal ())));

  run "reification must prove the actual goal without extra assumptions" (fun () ->
      let target = Tactics.mk_goal ~bound:World.choice Syntax.falsity_term in
      let wrong = candidate () in
      refused_with "a proof of another target cannot be supplied as reification"
        "reflect reification: the theorem does not prove the goal"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) wrong target);
      let assumed = {wrong with reification = Conversion.assumption
          (Syntax.make_equation (target.w, (goal ()).w))} in
      refused_with "an assumed reification cannot smuggle in a false equation"
        "reflect reification: unexpected hypotheses"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) assumed target);
      let free = Kernel.make_variable ("unprovided_certificate", Kernel.type_of wrong.certificate) in
      refused_with "a certificate cannot introduce an unprovided inhabitant"
        "reflect: the candidate uses variables outside the goal's context"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) {wrong with certificate = free} (goal ())));

  run "procedure declarations are validated against the current signature" (fun () ->
      refused_with "an unrelated theorem is no soundness certificate"
        "reflect: the soundness theorem must state forall p c. checker p c ==> interpretation p"
        (fun () -> procedure ~soundness:Logic.truth ());
      refused_with "soundness inference validates the exact quantified shape"
        "reflect: expected forall p c. checker p c ==> interpretation p"
        (fun () -> Reflective.of_soundness ~signature Logic.truth);
      refused_with "a checker must accept both a problem and a certificate"
        "reflect: the checker must have type problem -> certificate -> prop"
        (fun () -> Reflective.create ~signature ~checker:interpretation ~interpretation ~soundness ());
      let other = (success (check_document Fixture.theory source)).theory in
      let other_soundness = List.hd (Theory.fact other (Ident.of_string "ReflectionFixture.accepts_sound")).theorems in
      refused_with "same-named declarations from another check have different identities"
        "reflect: the soundness theorem depends on declarations outside the computation signature"
        (fun () -> Reflective.create ~signature ~checker ~interpretation ~soundness:other_soundness ()));

  run "soundness and reification keep their actual foundational grades" (fun () ->
      let classical = procedure ~soundness:(Kernel.lift World.classical soundness) () in
      refused_with "classical soundness is unavailable to an intuitionistic goal"
        "reflect: grade C exceeds the goal's grade I"
        (fun () -> Reflective.reconstruct (environment ()) classical (candidate ()) (goal ()));
      let theorem = Reflective.reconstruct (environment ()) classical (candidate ()) (goal ~bound:World.classical ()) in
      check "the accepted proof records classical soundness" (Kernel.grade theorem = World.classical);
      let original = candidate () in
      let candidate = {original with reification = Kernel.lift World.classical original.reification} in
      refused_with "a classical reification is unavailable to an intuitionistic goal"
        "reflect reification: grade C exceeds the goal's grade I"
        (fun () -> Reflective.reconstruct (environment ()) (procedure ()) candidate (goal ()));
      let theorem = Reflective.reconstruct (environment ()) (procedure ()) candidate (goal ~bound:World.classical ()) in
      check "the accepted proof records classical reification" (Kernel.grade theorem = World.classical));

  run "explicit computation equations preserve support and finite admission" (fun () ->
      let equation = fact "accepts.def" in
      let env = environment () in
      let hidden = {env with Computation.visible_definitions = (fun name ->
          if String.starts_with ~prefix:"ReflectionFixture.accepts" name then [] else env.visible_definitions name)} in
      refused_reporting "missing explicit evidence cannot evaluate a hidden checker"
        "compute: nothing here computes; the equations of ReflectionFixture.accepts are declared where the imports do not make"
        (fun () -> Reflective.reconstruct hidden (procedure ()) (candidate ()) (goal ()));
      let bundled equations = Reflective.create ~equations ~signature ~checker ~interpretation ~soundness () in
      let theorem = Reflective.reconstruct hidden (bundled [equation]) (candidate ()) (goal ()) in
      check "explicit evidence reconstructs the exact checked target" (Kernel.alpha_equal (Kernel.conclusion theorem) (goal ()).w);
      let classical = bundled [Kernel.lift World.classical equation] in
      refused_reporting "a used classical equation cannot raise an intuitionistic goal"
        "is of a stronger grade than the goal's"
        (fun () -> Reflective.reconstruct hidden classical (candidate ()) (goal ()));
      let theorem = Reflective.reconstruct hidden classical (candidate ()) (goal ~bound:World.classical ()) in
      check "a permitted equation retains its actual stronger grade" (Kernel.grade theorem = World.classical);
      refused_with "an assumed equation is not closed computation evidence"
        "reflect: computation equations must be closed without hypotheses"
        (fun () -> bundled [Kernel.assume (Kernel.conclusion equation)]);
      refused_with "a closed proposition is not an equation packet"
        "reflect: computation evidence must contain only unconditional equations"
        (fun () -> bundled [Logic.truth]);
      refused_with "too many equations fail even without a request budget"
        "reflect: more than 128 computation equations"
        (fun () -> bundled (List.init 129 (fun _ -> equation)));
      let shared = ref Syntax.truth_term in
      for _ = 1 to 30 do shared := Syntax.make_conjunction (!shared, !shared) done;
      check "expanded DAG syntax is bounded in the direct SDK"
        (match bundled [Kernel.reflexivity !shared] with _ -> false | exception Search_control.Resource_limit _ -> true));

  run "already checked predicates cannot bypass the reflection boundary" (fun () ->
      let env = environment () and base = procedure () in
      let accepted environment procedure candidate target =
        let checker = Syntax.make_applications (checker, [candidate.Reflective.problem; candidate.certificate]) in
        let conversion = Computation.compute_conversion environment {target with Tactics.w = checker}
            (Reflective.equations procedure) checker in
        Logic.from_equals_truth conversion in
      let apply ?(target = goal ()) ?(proposal = candidate ()) checked =
        Reflective.reconstruct_checked ~control:env.algebra.control ~signature base proposal ~checked target in
      let checked = accepted env base (candidate ()) (goal ()) in
      let proof = apply checked in
      check "closed kernel evidence proves the exact original target" (closed_constructive proof);
      refused_with "an unrelated true proposition is not checker evidence"
        "reflect: checker evidence does not prove this problem and certificate"
        (fun () -> apply Logic.truth);
      refused_with "evidence for another certificate cannot be reused"
        "reflect: checker evidence does not prove this problem and certificate"
        (fun () -> apply ~proposal:{(candidate ()) with certificate = parse "False"} checked);
      refused_with "an assumed predicate cannot cross the closed checker interface"
        "reflect: checker evidence must be closed without hypotheses"
        (fun () -> apply (Kernel.assume (Kernel.conclusion checked)));
      refused_with "stronger checker evidence cannot silently raise the goal"
        "reflect checker evidence: grade C exceeds the goal's grade I"
        (fun () -> apply (Kernel.lift World.classical checked));
      let proof = apply ~target:(goal ~bound:World.classical ()) (Kernel.lift World.classical checked) in
      check "permitted stronger checker evidence retains its actual grade" (Kernel.grade proof = World.classical);
      let other = (success (check_document Fixture.theory source)).theory in
      let control = Search_control.start Search_control.default in
      let algebra = Theory.algebra other ~control ~show:(fun _ -> "") in
      let other_env = Theory.computation other ~simplifier:(Theory.simplifier other ~control) algebra in
      let other_checker = Parser.parse_term (Theory.syntax other) ~scope:(Theory.scope other) "ReflectionFixture.accepts" in
      let foreign_target = Syntax.make_applications (other_checker, [parse "True"; parse "True"]) in
      let foreign = Computation.compute_conversion other_env (Tactics.mk_goal ~bound:World.choice foreign_target) [] foreign_target
          |> Logic.from_equals_truth in
      refused_with "same-named foreign checker evidence remains foreign"
        "reflect: checker evidence belongs to another signature"
        (fun () -> apply foreign);
      let variable = Kernel.make_variable ("open_checker_input", Kernel.type_of (parse "True")) in
      let unused = Kernel.make_variable ("unused_checker_input", Kernel.type_of variable) in
      let problem = Kernel.make_application (Kernel.make_abstraction (unused, parse "True"), variable) in
      let target = Tactics.{ctx = [variable]; asl = []; ambient = [];
          w = Kernel.make_application (interpretation, problem); bound = World.intuitionistic} in
      let proposal = {(candidate ()) with problem; reification = Conversion.reflexive target.w} in
      let contextual = accepted env base proposal target in
      refused_with "the checked-predicate entry point requires a closed context"
        "reflect: checker evidence must be closed without hypotheses"
        (fun () -> apply ~target ~proposal contextual);
      let ordinary = Reflective.reconstruct env base proposal target in
      check "the existing computing entry point still permits its original contextual candidates"
        (Kernel.alpha_equal (Kernel.conclusion ordinary) target.w);
      let fault = Failure "checked predicate cancellation callback" and fail = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> if !fail then raise fault else false)} in
      fail := true;
      check "caller control faults keep their exact identity"
        (match Reflective.reconstruct_checked ~control ~signature base (candidate ()) ~checked (goal ()) with
         | _ -> false | exception error -> error == fault));

  run "immutable equation extensions reuse admitted static syntax" (fun () ->
      let shared = ref Syntax.truth_term in
      for _ = 1 to 11 do shared := Syntax.make_conjunction (!shared, !shared) done;
      let large = Kernel.reflexivity !shared in
      let base = Reflective.create ~signature ~checker ~interpretation ~soundness ~equations:[large] () in
      let equation = fact "accepts.def" and work = ref 0 in
      let extended = Work_budget.with_limit ~steps:2_000 ~poll:(fun () -> incr work) (fun () ->
          Reflective.add_equations ~signature base [equation]) in
      check "new evidence is preferred without modifying its immutable parent"
        (List.hd (Reflective.equations extended) == equation && List.length (Reflective.equations base) = 1);
      check "a small extension does not rewalk the large static syntax" (!work < 2_000);
      check "an empty extension preserves the checked identity" (Reflective.add_equations ~signature base [] == base);
      let twice = Reflective.add_equations ~signature base [large] in
      check "repeated extensions cannot reset the aggregate syntax allowance"
        (match Reflective.add_equations ~signature twice [large] with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let full = Reflective.add_equations ~signature (procedure ()) (List.init 128 (fun _ -> equation)) in
      refused_with "repeated extensions cannot reset the theorem allowance"
        "reflect: more than 128 computation equations"
        (fun () -> Reflective.add_equations ~signature full [equation]);
      let deep = ref Syntax.truth_term in
      for _ = 1 to 140 do deep := Syntax.make_negation !deep done;
      check "each extension keeps the original depth bound"
        (match Reflective.add_equations ~signature (procedure ()) [Kernel.reflexivity !deep] with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let variable = Kernel.make_variable (String.make (2 * 1024 * 1024) 'x', Kernel.type_of (parse "True")) in
      let identity = Kernel.make_abstraction (variable, variable) in
      let labelled = Kernel.reflexivity identity in
      let base = Reflective.add_equations ~signature (procedure ()) [labelled] in
      check "repeated extensions cannot reset the label-byte allowance"
        (match Reflective.add_equations ~signature base [labelled] with
         | _ -> false | exception Search_control.Resource_limit _ -> true));

  run "equation extensions preserve nominal admission and actual proof authority" (fun () ->
      let equation = fact "accepts.def" in
      let base = procedure () in
      let env = environment () in
      let hidden = {env with Computation.visible_definitions = (fun name ->
          if String.starts_with ~prefix:"ReflectionFixture.accepts" name then [] else env.visible_definitions name)} in
      let extended = Reflective.add_equations ~signature base [equation] in
      let proof = Reflective.reconstruct hidden extended (candidate ()) (goal ()) in
      check "an added checked conversion suffices for the original semantic target" (closed_constructive proof);
      refused_reporting "the original procedure has not acquired its child's evidence"
        "compute: nothing here computes; the equations of ReflectionFixture.accepts are declared where the imports do not make"
        (fun () -> Reflective.reconstruct hidden base (candidate ()) (goal ()));
      refused_with "an extension cannot admit an assumed equation"
        "reflect: computation equations must be closed without hypotheses"
        (fun () -> Reflective.add_equations ~signature base [Kernel.assume (Kernel.conclusion equation)]);
      refused_with "an extension cannot admit a non-equational proposition"
        "reflect: computation evidence must contain only unconditional equations"
        (fun () -> Reflective.add_equations ~signature base [Logic.truth]);
      let other = (success (check_document Fixture.theory source)).theory in
      let foreign = List.hd (Theory.fact other (Ident.of_string "ReflectionFixture.accepts.def")).theorems in
      refused_with "new same-named evidence from another signature is refused"
        "reflect: a computation equation belongs to another signature"
        (fun () -> Reflective.add_equations ~signature base [foreign]);
      refused_with "an empty extension cannot move the original procedure into a foreign signature"
        "reflect: the procedure uses declarations outside the computation signature"
        (fun () -> Reflective.add_equations ~signature:(Theory.signature other) base []);
      let classical = Reflective.add_equations ~signature base [Kernel.lift World.classical equation] in
      refused_reporting "an added classical equation cannot silently raise an intuitionistic goal"
        "is of a stronger grade than the goal's"
        (fun () -> Reflective.reconstruct hidden classical (candidate ()) (goal ()));
      let proof = Reflective.reconstruct hidden classical (candidate ()) (goal ~bound:World.classical ()) in
      check "permitted stronger evidence keeps its actual grade" (Kernel.grade proof = World.classical);
      let fault = Failure "equation extension poll fault" in
      check "caller poll faults retain their identity during extension"
        (match Work_budget.with_limit ~steps:10 ~poll:(fun () -> raise fault) (fun () ->
             Reflective.add_equations ~signature base [equation]) with
         | _ -> false | exception error -> error == fault);
      check "caller work exhaustion is not an unsupported extension"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
             Reflective.add_equations ~signature base [equation]) with
         | _ -> false | exception Work_budget.Exhausted -> true));

  run "cancellation and checker work limits are never ordinary refusals" (fun () ->
      let cancelled = ref false in
      let env = environment ~cancelled:(fun () -> !cancelled) () in
      cancelled := true;
      check "cancellation escapes the reflective boundary"
        (match Reflective.reconstruct env (procedure ()) (candidate ()) (goal ()) with
         | _ -> false | exception Search_control.Cancelled -> true);
      let alternative = ref false in
      let limited = Tactics.orelse (Reflective.tactic ~limit:1 (environment ()) (procedure ()) (candidate ()))
          (fun goal -> alternative := true; Tactics.all_tac goal) in
      check "checker exhaustion escapes the reflective boundary"
        (match limited (goal ()) with _ -> false | exception Search_control.Resource_limit _ -> true);
      check "exhaustion cannot select an alternative" (not !alternative));
  finish ()
