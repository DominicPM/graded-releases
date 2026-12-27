(** Proof methods run scripts through to the kernel finaliser: goals stay
    apart, failures keep their source, resource failures and faults select
    no alternative, a fault is reported at the call that met it, extension
    results are not trusted, and method bounds are checked and enforced. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "ScriptTest")

let goal text = Tactics.mk_goal ~bound:World.choice (Statement.conclusion (Theory.parse_statement theory text))

(* A spent search budget, with what a source can do about it. *)
let spent = "search step budget exhausted; in a source theory, a method's work option, (work n), (limit n), \
             (steps n) or (nodes n), raises its call's and the theory's step allowances by n; before raising it, repeat \
             the step in graded_experiment with trace: true to see where the steps go, and prefer \
             splitting the goal or citing fewer facts"

let () =
  run "auto processes all pending goals without mixing their contexts" (fun () ->
      let original = goal "(p ⇒ p) ∧ (q ⇒ q)" in
      let start = Proof_state.start (Theory.signature theory) original in
      let split = Proof_state.apply (Tactics.then_ (Tactics.repeat Tactics.gen_tac) Tactics.conj_tac) start in
      let solved = Proof_method.execute theory split (script "auto") |> success in
      let theorem = Proof_state.theorem solved in
      check "both obligations reconstruct the original conjunction"
        (Kernel.alpha_equal (Kernel.conclusion theorem) original.w && List.is_empty (Kernel.hypotheses theorem));
      check "the state before keeps both goals" (List.length (Proof_state.goals split) = 2);
      let mixed = Proof_state.start (Theory.signature theory) (goal "(p:prop) ∧ (q ⇒ q)")
        |> Proof_state.apply (Tactics.then_ (Tactics.repeat Tactics.gen_tac) Tactics.conj_tac) in
      let residual = Proof_method.execute theory mixed (script "auto") |> success in
      check "an unsolved first goal does not prevent solving the second"
        (match Proof_state.goals residual with [g] -> Kernel.is_variable g.w | _ -> false);
      let separate = Proof_state.start (Theory.signature theory) (goal "(p ⇒ p) ∧ (q ⇒ p)")
        |> Proof_state.apply (Tactics.then_ (Tactics.repeat Tactics.gen_tac) Tactics.conj_tac) in
      let residual = Proof_method.execute theory separate (script "auto") |> success in
      check "the first branch's premise cannot prove the second branch"
        (List.length (Proof_state.goals residual) = 1);
      refused_with "an incomplete all-goal proof is rejected" "proof: unsolved goals" (fun () -> Proof_state.theorem residual));
  run "source-aware failures and unfinished proofs" (fun () ->
      check "unknown method is not hidden by try" (match Proof_method.prove theory (goal "⊤") (script "try typo") with
          | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "proof.unknown_method" && diagnostic.primary.start = 4
          | Ok _ -> false);
      rejected "unproved goal rejected" ~code:"proof.incomplete" ~message:"proof: unsolved goals" (Proof_method.prove theory (goal "⊥") (script "try assumption"));
      rejected "resource failure not swallowed by alternative" ~code:"proof.resource" ~message:"proof method step limit exceeded" (Proof_method.prove ~max_steps:1 theory
          (goal "p ⇒ p") (script "(intro; assumption) | iprover")));
  run "one method call spends an allowance of its own, not the whole request's" (fun () ->
      (* Each extension charges the request's steps directly, in batches, as
         a search that cannot finish would. *)
      let burning name steps control = Ident.of_string ("ScriptTest." ^ name), fun _ goal ->
        let rec burn left = if left > 0 then (Search_control.charge control (min left 100_000); burn (left - 100_000)) in
        burn steps; Tactics.all_tac goal in
      let outcome text =
        let control = Search_control.start {Search_control.default with max_steps = 10_000_000} in
        let extensions = [burning "warm" 600_000 control; burning "blaze" 3_000_000 control] in
        let state = Proof_state.start (Theory.signature theory) (goal "\u{22A4}") in
        Proof_method.execute ~extensions ~control theory state (script text), Search_control.used control in
      let allowed = Search_control.default.max_steps in
      (match outcome "blaze" with
       | Error diagnostic, used ->
           check_eq "a call past its allowance is a resource failure" ~show:Fun.id "proof.resource" (Diagnostic.code_name diagnostic.code);
           check ("it names the call's allowance: " ^ diagnostic.message)
             (Text.contains diagnostic.message (Printf.sprintf "blaze spent the %d steps one call of it may take" allowed)
              && diagnostic.exhausted);
           check (Printf.sprintf "it stops at its allowance, not the request's: %d steps" used) (used <= allowed + 100_000)
       | Ok _, _ -> check "a call past its allowance fails" false);
      check "each call has its own allowance" (Result.is_ok (fst (outcome "warm; warm")));
      check "a call's exhaustion selects no alternative" (Result.is_error (fst (outcome "blaze | truth"))));
  run "existential assumption matching charges failed candidates" (fun () ->
      let parse = Parser.parse_prop (Theory.syntax theory) in
      let conclusion = parse "∃x y z : prop. P x ∧ P y ∧ P z ∧ Q x y z" in
      let facts = List.map (fun name -> Conversion.assumption (parse ("(P : prop → prop) " ^ name)))
          ["a"; "b"; "c"; "d"] in
      let variables = Kernel.free_variables_of_list (conclusion :: List.map Kernel.conclusion facts) in
      let goal = { (Tactics.mk_goal ~bound:World.choice ~ctx:variables conclusion) with asl = List.map (fun th -> "", th) facts } in
      let state = Proof_state.start (Theory.signature theory) goal in
      let premises = List.map Kernel.conclusion facts in
      let control = Search_control.start {Search_control.default with max_steps = 10} in
      rejected "failed combinations exhaust the request rather than running unchecked"
        ~code:"proof.resource" ~message:spent
        (Proof_method.execute ~premises ~control theory state (script "assumption"));
      let polls = ref 0 in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> incr polls; !polls > 2)} in
      check "cancellation during candidate matching propagates"
        (match Proof_method.execute ~premises ~control theory state (script "assumption") with
         | _ -> false | exception Search_control.Cancelled -> !polls > 2));
  run "controlled substitution does not revisit its own expansion" (fun () ->
      let expansion = Conversion.sym (Logic.to_equals_truth (Logic.conj Logic.truth Logic.truth)) in
      let theory = Theory.publish theory (Ident.of_string "expand") [expansion] in
      let theorem = Proof_method.prove ~max_steps:30 theory (goal "⊤")
          (script "subst add: expand; split; truth") |> success in
      check "substitution reconstructs the original proposition"
        (equal_term (Kernel.conclusion theorem) Syntax.truth_term && List.is_empty (Kernel.hypotheses theorem)));
  run "rewrite resource failures cannot select a tactic alternative" (fun () ->
      let expansion = Conversion.sym (Logic.to_equals_truth (Logic.conj Logic.truth Logic.truth)) in
      let theory = Theory.publish theory (Ident.of_string "expand") [expansion] in
      rejected "cyclic rewrite is a resource diagnostic" ~code:"proof.resource" ~message:spent (Proof_method.prove ~max_steps:30 theory
          (goal "⊤") (script "(rewrite add: expand) | truth")));
  run "extension justifications remain untrusted" (fun () ->
      let extension = Ident.of_string "ScriptTest.bad", fun _ _ -> [], fun _ -> Logic.truth in
      rejected "a forged closure is the extension's fault" ~code:"extension.execution"
        ~message:"method bad did not justify its refinement: proof: the proof has the wrong conclusion" (Proof_method.prove ~extensions:[extension] theory (goal "⊥") (script "bad")));
  run "a fault in a method is not a proof failure, and control propagates" (fun () ->
      let raising raise_ = Ident.of_string "ScriptTest.raising", fun _ _ -> raise_ () in
      let outcome raise_ text = Proof_method.prove ~extensions:[raising raise_] theory (goal "⊤") (script text) in
      (* Reported as internal, at the call that met it. *)
      let at_call (diagnostic : Diagnostic.t) =
        diagnostic.code = Diagnostic.Internal_exception && Source.slice diagnostic.primary = "raising"
        && contains diagnostic.message "internal invariant violated: an injected fault" in
      check "a broken invariant ends the proof as a fault of the call that met it"
        (match outcome (fun () -> Internal_error.violated "an injected fault") "raising" with
         | _ -> false | exception Diagnostic.Rejected diagnostic -> at_call diagnostic);
      check "no alternative mistakes a broken invariant for a failed method"
        (match outcome (fun () -> Internal_error.violated "an injected fault") "raising | truth" with
         | _ -> false | exception Diagnostic.Rejected diagnostic -> at_call diagnostic);
      check "cancellation propagates past the method boundary"
        (match outcome (fun () -> raise Control_exception.Cancelled) "raising" with
         | _ -> false | exception Control_exception.Cancelled -> true);
      rejected "a refusal is the method's failure" ~code:"proof.failed" ~message:"an injected refusal"
        (outcome (fun () -> Refusal.refuse "an injected refusal") "raising");
      check "an alternative recovers from a refusal"
        (match outcome (fun () -> Refusal.refuse "an injected refusal") "raising | truth" with
         | _ -> true | exception _ -> false);
      check "a stray Failure is a defect: no method failure, no alternative and no try recovers from it"
        (List.for_all (fun text ->
             match outcome (fun () -> failwith "a stray failure") text with
             | _ -> false | exception Failure message -> message = "a stray failure" | exception _ -> false)
            ["raising"; "raising | truth"; "try raising"; "repeat raising"]);
      (* Two subgoals justified as if they were one: the defect surfaces when
         the proof is reconstructed, as a broken invariant. *)
      let duplicate = Ident.of_string "ScriptTest.duplicate", fun _ (g : Tactics.goal) -> [g; g], Tactics.one_just in
      check "a justification given the wrong number of theorems is a broken invariant"
        (match Proof_method.prove ~extensions:[duplicate] theory (goal "⊤") (script "duplicate; truth") with
         | _ -> false | exception Internal_error.Violated _ -> true));
  run "a fault in a structured proof is its command's internal error" (fun () ->
      let raising raise_ = Ident.of_string "raising", fun _ _ -> raise_ () in
      let checked raise_ body = check_theory ~extensions:[raising raise_] theory "ScriptTest" body in
      (match checked (fun () -> Internal_error.violated "an injected fault")
               "lemma faulty: shows ⊤ proof have ⊤ by raising show ⊤ by truth qed" with
       | Error diagnostic ->
           check_eq "the fault is reported as internal, not as the author's" ~show:Fun.id "internal.exception"
             (Diagnostic.code_name diagnostic.code);
           check "the report describes the broken invariant"
             (contains diagnostic.message "internal invariant violated: an injected fault");
           check_eq "at the method that met it, not the whole declaration" ~show:Fun.id "raising"
             (Source.slice diagnostic.primary)
       | Ok _ -> check "the fault is reported" false);
      check "cancellation propagates past the command"
        (match checked (fun () -> raise Control_exception.Cancelled) "lemma faulty: shows ⊤ by raising" with
         | _ -> false | exception Control_exception.Cancelled -> true));
  run "fact arguments resolve separately in each current subgoal" (fun () ->
      let introduce = Ident.of_string "ScriptTest.introduce", fun _ ->
        Tactics.disch_then (Tactics.label_tac "premise") in
      let theory = Theory.publish theory (Ident.of_string "premise") [Logic.truth] in
      List.iter (fun method_ ->
          let original = goal "((p ∧ q) ⇒ p ∧ q) ∧ ((r ∨ s) ⇒ r ∨ s)" in
          let theorem = Proof_method.prove ~extensions:[introduce] theory original
              (script ("intro; split; introduce; " ^ method_)) |> success in
          check (method_ ^ ": the new local fact shadows the theory fact on each branch")
            (Kernel.alpha_equal (Kernel.conclusion theorem) original.w && List.is_empty (Kernel.hypotheses theorem)
             && List.is_empty (Kernel.context theorem) && World.equal (Kernel.grade theorem) World.intuitionistic))
        ["exact premise"; "rule premise"; "iprover only: premise"]);
  run "effective method facts follow section restriction and deletion" (fun () ->
      let a = Logic.truth and b = Conversion.reflexive Syntax.truth_term in
      let resolve = function
        | Proof_script.Fact {name = id; _} when Ident.to_string id = "a" -> [a]
        | Proof_script.Fact {name = id; _} when Ident.to_string id = "b" -> [b]
        | _ -> failwith "unexpected test fact" in
      let interpret text = match (script text).node with
        | Call (_, args) -> Method_rules.of_arguments ~resolve ~default:[Attribute.Intro; Elim]
            ~simplifier:Simp.basic_ss ~reasoner:Rules.empty_rs ~syntax:(Theory.syntax theory) ~separation:Sep_rules.empty ~wp:Wp_rules.empty ~specs:Wp_rules.empty args
        | _ -> failwith "expected a method call" in
      let removed = interpret "iprover add: a del: a" in
      check "deletion removes the formula as well as its rule"
        (List.is_empty (Method_rules.formulae (goal "⊤") removed));
      let narrowed = interpret "iprover add: a only: b" in
      let formulae = Method_rules.formulae (goal "⊤") narrowed in
      check "restriction keeps its replacement" (List.exists (fun th -> th == b) formulae);
      check "restriction removes an earlier offer" (not (List.exists (fun th -> th == a) formulae)));
  run "method sections keep distinct facts in offer order" (fun () ->
      let a = Logic.truth and b = Conversion.reflexive Syntax.truth_term
      and equal_b = Conversion.reflexive Syntax.truth_term in
      let resolve _ = [a; b; a; equal_b; b] in
      let state = match (script "iprover add: a").node with
        | Call (_, args) -> Method_rules.of_arguments ~resolve ~default:[Attribute.Intro; Elim]
            ~simplifier:Simp.basic_ss ~reasoner:Rules.empty_rs ~syntax:(Theory.syntax theory) ~separation:Sep_rules.empty ~wp:Wp_rules.empty ~specs:Wp_rules.empty args
        | _ -> failwith "expected a method call" in
      check "duplicate objects are removed but distinct equal theorems remain"
        (List.equal (==) state.facts [a; b; equal_b] && List.equal (==) state.cited [a; b; equal_b]);
      let bench n =
        let facts = List.init n (fun i -> Conversion.assumption (Kernel.make_variable ("v" ^ string_of_int i, Kernel.prop_type))) in
        let args = match (script "iprover add: a").node with Call (_, args) -> args | _ -> failwith "call" in
        Gc.full_major ();
        let before = Gc.allocated_bytes () in
        let state = Method_rules.of_arguments ~resolve:(fun _ -> facts) ~default:[Attribute.Intro]
            ~simplifier:Simp.basic_ss ~reasoner:Rules.empty_rs ~syntax:(Theory.syntax theory) ~separation:Sep_rules.empty ~wp:Wp_rules.empty ~specs:Wp_rules.empty args in
        check "all facts preserved" (List.length state.facts = n);
        Gc.allocated_bytes () -. before in
      let small = bench 300 and large = bench 600 in
      check (Printf.sprintf "doubling distinct offered facts stays near linear (%.0f / %.0f bytes)" small large)
        (large < 3. *. small));
  run "existential witnesses and unique existence keep empty types honest" (fun () ->
      let theorem = Proof_method.prove theory (goal "∃!p : prop. p = ⊤")
          (script "unique; (witness (⊤) | intro); simp") |> success in
      check "unique existence reconstructed constructively" (World.equal (Kernel.grade theorem) World.intuitionistic);
      rejected "an unbound variable cannot witness an empty type" ~code:"proof.failed" ~message:"witness: the witness uses variables outside the goal's context" (Proof_method.prove theory
          (goal "∃x : α. ⊤") (script "witness x; truth")));
  run "a witness that is an abstraction leaves no redex for the methods after it" (fun () ->
      let relation = "∀D N : α → α → prop. ∃E. ∀p q. E p q ⇔ D p q ∨ N p q" in
      let start = Proof_state.start (Theory.signature theory) (goal relation) in
      let witnessed = Proof_method.execute theory start (script "intro; witness (λp q. D p q ∨ N p q)") |> success in
      let rec redex = function
        | Kernel.Application (Kernel.Abstraction _, _, _) -> true
        | Kernel.Application (f, x, _) -> redex f || redex x
        | Kernel.Abstraction (_, body, _) -> redex body
        | Kernel.Variable _ | Kernel.Constant _ -> false in
      check "the instance is beta-reduced"
        (match Proof_state.goals witnessed with [g] -> not (redex g.w) | _ -> false);
      (* The shape of an ear's arcs: with the redexes left, blast searched
         through them past its budget; reduced, it is a small search. *)
      ignore (Proof_method.prove theory
                (goal "∀D N : α → α → prop. ∀W : α → prop. (∀p q. D p q ⇒ W p ∧ W q) ⇒ (∀p q. N p q ⇒ W p) ⇒ \
                       (∃E. (∀p q. E p q ⇒ W p) ∧ (∀p. (∃q. E p q) ⇒ W p) ∧ (∀p q. D p q ⇒ E p q))")
                (script "intro; witness (λp q. D p q ∨ N p q); blast (depth 6)") |> success));
  run "method bounds are supported, distinct and actually enforced" (fun () ->
      List.iter (fun (text, message) ->
          rejected ("reject unsupported or duplicate options: " ^ text) ~code:"proof.argument" ~message
            (Proof_method.prove theory (goal "⊤") (script ("try (" ^ text ^ ")"))))
        ["iprover (nodes 1)", "iprover accepts (depth n); this option is not supported"; "blast (steps 1)", "blast accepts (depth n); this option is not supported"; "backchain (nodes 1)", "backchain accepts (depth n); this option is not supported"; "safe (depth 2)", "safe accepts (steps n); this option is not supported";
         "clarify (nodes 2)", "clarify accepts (steps n); this option is not supported"; "clarsimp (depth 2)", "clarsimp accepts (steps n); this option is not supported"; "best (steps 2)", "best accepts (depth n), (nodes n); this option is not supported";
         "auto (nodes 2)", "auto accepts (depth n), (steps n); this option is not supported"; "fast (nodes 2)", "fast accepts (depth n), (steps n); this option is not supported"; "fastforce (nodes 2)", "fastforce accepts (depth n), (steps n); this option is not supported";
         "rewrite (depth 1)", "rewrite takes no parenthesised options"; "subst (steps 1)", "subst takes no parenthesised options";
         "fast (depth 1) (depth 2)", "duplicate depth bound"; "safe (steps 0)", "steps must be positive";
         "simp (no_asm) (no_asm_use)", "simp takes at most one assumption mode"];
      List.iter (fun text -> ignore (Proof_method.prove theory (goal "⊤") (script text) |> success))
        ["iprover (depth 0)"; "blast (depth 1)"; "safe (steps 2)";
         "fast (depth 1) (steps 2)"; "best (depth 1) (nodes 2)"];
      List.iter (fun (text, message) ->
          rejected ("a method gives up at its own bound: " ^ text) ~code:"proof.failed" ~message
            (Proof_method.prove theory (goal "⊤ ∧ ⊤") (script text));
          ignore (Proof_method.prove theory (goal "⊤ ∧ ⊤") (script ("(" ^ text ^ ") | (split; truth)")) |> success))
        ["safe (steps 1)", "safe: too many safe steps in a row"; "best (nodes 1)", "best: node limit of 1 reached"];
      (* Pelletier's problem 25 needs more than one safe step in a row, and
         more than one best-first node: the intuitionistic search the two
         methods fall back on proves it, but cannot count either bound. *)
      let pelletier = "(∃x. P x) ∧ (∀x. U x ⇒ ¬G x ∧ R x) ∧ (∀x. P x ⇒ G x ∧ U x) ∧ \
                       ((∀x. P x ⇒ Q x) ∨ (∃x. Q x ∧ P x)) ⇒ (∃x. Q x ∧ P x)" in
      List.iter (fun text ->
          check ("a stated bound holds of every search: " ^ text)
            (Result.is_error (Proof_method.prove theory (goal pelletier) (script text)));
          ignore (Proof_method.prove theory (goal pelletier) (script (List.hd (String.split_on_char ' ' text))) |> success))
        ["auto (steps 1)"; "force (nodes 1)"; "force (steps 1)"]);
  finish ()
