(** Passive numeric candidates must reconstruct the actual arithmetic facts. *)
open Graded
open Check
module C = Linear_certificate
module F = Linear_form
module I = Big_integer

module Fixture = Fixture.Make (struct let theories =
    ["Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Numeral"; "Algebra.OrderedSemiring";
     "Algebra.Ring.Basic"; "Algebra.Ring.Ordered"; "Algebra.Semiring";
     "Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"; "Order.Linear"] end)

let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) Fixture.theory
    ["Arithmetic.Rational.Basic"; "Arithmetic.Rational.Order"]
let syntax = Theory.syntax theory
let parse = Parser.parse_term syntax ~scope:(Theory.scope theory)
let facts () = List.map (fun text -> Conversion.assumption (parse text)) ["(0 : ℚ) < x"; "(x : ℚ) ≤ 0"]
let goal facts =
  let terms = List.map Kernel.conclusion facts in
  { (Tactics.mk_goal ~bound:World.intuitionistic ~ctx:(Kernel.free_variables_of_list terms) Syntax.falsity_term)
    with asl = List.mapi (fun index fact -> string_of_int index, fact) facts }
let environment ?control () =
  let control = match control with Some value -> value | None -> Search_control.start Search_control.default in
  Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options syntax))
let invoke ?env ?target proposal facts =
  let env = match env with Some value -> value | None -> environment () in
  let target = match target with Some value -> value | None -> goal facts in
  match Linear_arithmetic.arithmetic_proposal_tactic proposal env facts target with
  | [], justify -> Tactics.finalise target (justify [])
  | _ -> failwith "a passive arithmetic candidate left subgoals"
let limits : Linear_weights.limits = {max_inputs = 64; max_variables = 64; max_terms = 1024;
  max_weights = 64; max_bits = 128; max_intermediate_bits = 257}
let weighted control ~variables ~inputs =
  let weights = List.init (Array.length inputs) (fun index -> index, Graded_rational.one) in
  match Linear_weights.of_weights ~control ~limits ~variables ~inputs weights with
  | C.Absurd certificate -> Some certificate
  | C.Cases _ -> failwith "weight conversion introduced cases"
let false_fact : F.constraint_ = {form = F.zero; strict = true}

let () =
  run "passive rational weights reconstruct exact current facts and preserve the default" (fun () ->
      let facts = facts () and env = environment () in
      let called = ref 0 in
      let theorem = invoke ~env (fun ~variables ~inputs ->
          incr called;
          check "the exact carrier's unknown map is supplied" (variables = 1);
          check "only numeric original inputs are supplied" (Array.length inputs = 2);
          weighted env.control ~variables ~inputs) facts in
      check "a passive candidate was actually replayed" (!called = 1);
      check "the target is exactly falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "every actual input assumption remains explicit"
        (List.length (Kernel.hypotheses theorem) = 2 &&
         List.for_all (fun fact -> List.exists (Kernel.alpha_equal (Kernel.conclusion fact))
             (Kernel.hypotheses theorem)) facts);
      check "the result stays in the current constructive nominal world"
        (Kernel.grade theorem = World.intuitionistic && Kernel.Signature.admits env.signature theorem);
      let fallback = invoke (fun ~variables:_ ~inputs:_ -> None) facts in
      check "an absent candidate uses the existing Fourier search" (same_theorem theorem fallback);
      let target = goal facts in
      let default = match Linear_arithmetic.arithmetic_tactic (environment ()) facts target with
        | [], justify -> justify [] | _ -> failwith "default arithmetic left goals" in
      check "the ordinary tactic still has the same proof content" (same_theorem theorem default);
      let target = Tactics.mk_goal ~bound:World.intuitionistic
          (parse "∀x : ℚ. 0 < x ⇒ x ≤ 0 ⇒ ⊥") in
      let closed = invoke ~env ~target (weighted env.control) [] in
      check "an ordinary quantified implication closes without hidden premises"
        (Kernel.hypotheses closed = [] && Kernel.context closed = [] &&
         Kernel.grade closed = World.intuitionistic && Kernel.alpha_equal target.w (Kernel.conclusion closed)));
  run "forged IDs forms multipliers and mutated snapshots cannot replace owner facts" (fun () ->
      let facts = facts () in
      refused_with "an unknown hypothesis is rejected by the replayer"
        "arith: internal: a refutation uses an unknown hypothesis" (fun () ->
          invoke (fun ~variables:_ ~inputs ->
              Some (C.hypothesis (C.builder ()) (Array.length inputs) false_fact)) facts);
      let target = goal facts in
      let proposition = Kernel.make_variable ("p", Kernel.prop_type) in
      let target = {target with ctx = proposition :: target.ctx;
          w = Syntax.make_disjunction (proposition, Syntax.truth_term)} in
      refused_with "a malformed supplied candidate cannot select a true alternative disjunct"
        "arith: internal: a refutation uses an unknown hypothesis" (fun () ->
          invoke ~target (fun ~variables:_ ~inputs ->
              Some (C.hypothesis (C.builder ()) (Array.length inputs) false_fact)) facts);
      refused_with "an unknown variable is rejected by the replayer"
        "arith: internal: a refutation uses an unknown variable" (fun () ->
          invoke (fun ~variables ~inputs:_ ->
              Some (C.hypothesis (C.builder ()) 0 {form = F.make [F.Variable.of_int variables, I.one] I.zero;
                  strict = true})) facts);
      refused_with "a forged leaf form is checked against the original input"
        "arith: internal: a step of the refutation is not the fact it derives" (fun () ->
          invoke (fun ~variables:_ ~inputs:_ -> Some (C.hypothesis (C.builder ()) 0 false_fact)) facts);
      refused_with "a claimed contradictory sum cannot hide its wrong multipliers"
        "arith: internal: a step of the refutation is not the fact it derives" (fun () ->
          invoke (fun ~variables:_ ~inputs ->
              let builder = C.builder () in
              let first = C.hypothesis builder 0 inputs.(0) in
              Some (C.node builder false_fact (C.Combination ([I.of_int 2, first], I.zero)))) facts);
      refused_with "writing the numeric copy cannot alter the captured kernel fact"
        "arith: internal: a step of the refutation is not the fact it derives" (fun () ->
          invoke (fun ~variables:_ ~inputs -> inputs.(0) <- false_fact;
              Some (C.hypothesis (C.builder ()) 0 inputs.(0))) facts);
      let unchanged = invoke (fun ~variables:_ ~inputs -> inputs.(0) <- false_fact; None) facts in
      check "a mutated declined snapshot does not contaminate the Fourier fallback"
        (List.length (Kernel.hypotheses unchanged) = 2);
      let env = environment () in
      check "refusal cannot poison the next invocation"
        (Kernel.grade (invoke ~env (weighted env.control) facts) = World.intuitionistic));
  run "signature grade and hidden hypothesis authority remains with the owner" (fun () ->
      let facts = facts () and reached = ref false in
      let candidate ~variables:_ ~inputs:_ = reached := true; None in
      let foreign = Foundation.create (Bootstrap.create ()) in
      let env = environment () in
      refused_with "a foreign owner signature refuses before the callback"
        "proof: goal refers to declarations outside its signature" (fun () ->
          invoke ~env:{env with signature = Theory.signature foreign} candidate facts);
      check "foreign signature did not reach the producer" (not !reached);
      let zero = parse "(0 : ℚ)" in
      let declare () = Kernel.new_basic_definition env.signature
          (Syntax.make_equation (Kernel.make_variable ("Proposal.value", Kernel.type_of zero), zero)) in
      let first, first_definition = declare () and _, second_definition = declare () in
      let first_value = Syntax.left_side (Kernel.conclusion first_definition)
      and second_value = Syntax.left_side (Kernel.conclusion second_definition) in
      check "same-spelled declarations really have distinct nominal identities"
        (not (Kernel.term_equal first_value second_value));
      let target = Tactics.mk_goal ~bound:World.intuitionistic (Syntax.make_equation (second_value, second_value)) in
      refused_with "a same-spelled foreign declaration cannot use another owner's signature"
        "proof: goal refers to declarations outside its signature" (fun () ->
          invoke ~env:{env with signature = first} ~target candidate []);
      check "nominal identity rejection preceded the producer" (not !reached);
      let _, declaration = Kernel.new_basic_definition env.signature
          (Syntax.make_equation (Kernel.make_variable ("Proposal.foreign", Kernel.prop_type), Syntax.truth_term)) in
      let erased = Logic.left_conjunct (Logic.conj (List.hd facts) declaration) in
      refused_with "an erased foreign declaration in a chained fact is rejected"
        "arith: a chained fact refers to declarations outside the receiving signature" (fun () ->
          invoke ~target:(goal facts) candidate (erased :: List.tl facts));
      check "erased foreign evidence did not reach the producer" (not !reached);
      let classical = List.map (Kernel.lift World.classical) facts in
      refused_with "classical facts cannot support an intuitionistic goal"
        "arith: grade C exceeds the goal's grade I" (fun () ->
          invoke ~target:(goal facts) candidate classical);
      check "grade rejection preceded the producer" (not !reached);
      let target = { (goal facts) with bound = World.classical } in
      let theorem = invoke ~env ~target (weighted env.control) classical in
      check "permitted classical inputs keep their actual grade" (Kernel.grade theorem = World.classical);
      let extra = Kernel.make_variable ("extra", Kernel.prop_type) in
      let hidden = Logic.left_conjunct (Logic.conj (List.hd facts) (Conversion.assumption extra)) in
      refused_with "a chained proof cannot smuggle an additional hypothesis"
        "arith: unexpected hypotheses" (fun () ->
          invoke ~env ~target:(goal facts) (weighted env.control) (hidden :: List.tl facts)));
  run "producer faults cancellation and request exhaustion keep their identity" (fun () ->
      let facts = facts () in
      List.iter (fun marker ->
          check "the exact original producer exception escapes arithmetic handlers"
            (match invoke (fun ~variables:_ ~inputs:_ -> raise marker) facts with
             | _ -> false | exception error -> error == marker))
        [Failure "passive producer fault"; Invalid_argument "passive producer fault";
         Out_of_memory; Stack_overflow; Search_control.Cancelled;
         Search_control.Resource_limit "passive producer allowance"];
      let cancelled = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let env = environment ~control () in
      check "a cancelled candidate cannot select the Fourier fallback"
        (match invoke ~env (fun ~variables:_ ~inputs:_ -> cancelled := true; Search_control.poll control; None) facts with
         | _ -> false | exception Search_control.Cancelled -> true);
      let env = environment () in
      check "fault cleanup leaves the next invocation usable"
        (Kernel.Signature.admits env.signature (invoke ~env (weighted env.control) facts)));
  run "caller failures cannot impersonate owned refusals or select another engine" (fun () ->
      List.iter (fun message ->
          List.iter (fun method_ ->
              let armed = ref false in
              let marker = Failure message in
              let control = Search_control.start {Search_control.default with cancelled = (fun () ->
                  if !armed then raise marker else false)} in
              let env = environment ~control () and facts = facts () in
              armed := true;
              check "the exact caller failure escapes rather than becoming an ordinary refusal"
                (match method_ env facts (goal facts) with
                 | () -> false | exception error -> error == marker))
            [(fun env facts target -> ignore (Linear_arithmetic.arithmetic_tactic env facts target));
             (fun env facts target -> ignore (Linear_arithmetic.arithmetic_method_tactic env facts target));
             (fun env facts target -> ignore (Linear_arithmetic.omega_prove env facts target));
             (fun env facts target -> ignore (Linear_arithmetic.omega_tactic env facts target))])
        ["arith: internal: invalid refutation step"; "arith: ring: internal inference failed: malformed normal form";
         "arith: no contradiction was found"; "arith: ring: no numeral interface"; "foreign callback failure"]);
  run "a nested arithmetic guard cannot expose a parent callback to outer fallback" (fun () ->
      let armed = ref false in
      let marker = Failure "arith: no contradiction was found" in
      let control = Search_control.start {Search_control.default with cancelled = (fun () ->
          if !armed then raise marker else false)} in
      let env = environment ~control () and facts = facts () in
      let fallback = ref false in
      armed := true;
      check "only the originating guard unwraps the parent callback fault"
        (match Algebra_laws.protect_callbacks env (fun guarded ->
             try ignore (Linear_arithmetic.arithmetic_method_tactic guarded facts (goal facts))
             with Failure _ -> fallback := true) with
         | () -> false | exception error -> error == marker);
      check "the outer ordinary handler did not see a foreign Failure" (not !fallback));
  run "completed reconstruction retains no producer request or input array" (fun () ->
      let request = Weak.create 1 and numeric = Weak.create 1 in
      let make () =
        let payload = Bytes.make 65536 'p' in
        Weak.set request 0 (Some payload);
        let env = environment () in
        invoke ~env (fun ~variables ~inputs ->
            ignore (Sys.opaque_identity payload);
            Weak.set numeric 0 (Some inputs);
            weighted env.control ~variables ~inputs) (facts ()) in
      let theorem = make () in
      Gc.full_major ();
      check "producer callback payload was released without cache clearing" (Weak.get request 0 = None);
      check "numeric snapshot was released after replay" (Weak.get numeric 0 = None);
      check "actual proof authority survives" (Kernel.Signature.admits (Theory.signature theory) theorem));
  finish ()
