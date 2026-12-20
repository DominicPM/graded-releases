(** The arithmetic law cache accepts only proofs of the law it was asked for. *)
open Graded
open Check

let theory = Foundation.create (Bootstrap.create ())
let snapshot = Theory.environment theory
let syntax = Theory.syntax theory

let environment () =
  { Algebra_laws.signature = Theory.signature theory;
    resolve = (fun ~scope:_ _ -> None);
    is_class = (fun _ -> false);
    is_constructor = (fun _ -> false);
    facts = (fun _ -> []);
    laws = [];
    simplifier = snapshot.simplifier;
    dictionaries = Dictionary_matching.no_dictionaries;
    show = Printer.string_of_term (Printer.options syntax);
    show_type = Printer.string_of_type (Printer.options syntax);
    control = Search_control.start Search_control.default;
    established = Algebra_laws.cache ();
    ancestry = None;
    hidden = (fun () -> []);
    explain = (fun ~scope:_ _ -> None) }

let [@inline never] private_law env ~same_statement watched_terms watched_proofs slot =
  let open Kernel in
  let signature, _ = new_basic_definition env.Algebra_laws.signature
      (Syntax.make_equation (make_variable ("CachedPrivate.value", prop_type), Syntax.truth_term)) in
  let private_term = make_constant signature ("CachedPrivate.value", []) in
  let theorem = if same_statement then
      Logic.left_conjunct (Logic.conj Logic.truth (reflexivity private_term))
    else reflexivity private_term in
  let private_env = {env with Algebra_laws.signature} in
  Weak.set watched_terms slot (Some private_term);
  Weak.set watched_proofs slot (Some theorem);
  ignore (Algebra_laws.recall private_env ~bound:World.intuitionistic (conclusion theorem)
      (fun () -> Some theorem))

let [@inline never] concurrent_laws env variable =
  let count = 6 and ready = Atomic.make 0 and release = Atomic.make false in
  let deadline = patient_deadline () in
  let watched = Weak.create count in
  let statement = Syntax.make_equation (variable, variable) in
  let workers = List.init count (fun index -> Domain.spawn (fun () ->
      let theorem = Kernel.reflexivity variable in
      Weak.set watched index (Some theorem);
      let recalled = Algebra_laws.recall env ~bound:World.intuitionistic statement (fun () ->
          Atomic.incr ready;
          while not (Atomic.get release) && not (Deadline.expired deadline) do Domain.cpu_relax () done;
          Some theorem) |> Option.get in
      recalled == theorem)) in
  while Atomic.get ready < count && not (Deadline.expired deadline) do Domain.cpu_relax () done;
  Atomic.set release true;
  let originals = List.map Domain.join workers in
  check "all concurrent callers reached the same initially missing statement" (Atomic.get ready = count);
  check "each concurrent miss returns its own original theorem" (List.for_all Fun.id originals);
  watched

let () =
  run "law-cache eviction releases private nominal statements and historical variants" (fun () ->
      List.iter (fun same_statement ->
          let env = environment () in
          let watched_terms = Weak.create 257 and watched_proofs = Weak.create 257 in
          for index = 0 to 255 do
            private_law env ~same_statement watched_terms watched_proofs index
          done;
          Gc.full_major ();
          check "the bounded cache actually holds private proofs before eviction"
            (Weak.check watched_proofs 0 && Weak.check watched_proofs 255);
          if not same_statement then
            check "private statement keys retain their nominal terms before eviction" (Weak.check watched_terms 0);
          private_law env ~same_statement watched_terms watched_proofs 256;
          Gc.full_major (); Gc.full_major ();
          check "capacity bounds both distinct statements and variants of one statement"
            (not (Weak.check watched_proofs 0) && not (Weak.check watched_proofs 255)
             && Weak.check watched_proofs 256);
          check "evicted statement keys release their private nominal term graphs"
            (not (Weak.check watched_terms 0));
          let calls = ref 0 in
          let prove () = incr calls; Some Logic.truth in
          ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term prove);
          ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term prove);
          check "the surviving ancestor cache still admits and reuses its own law" (!calls = 1))
        [false; true]);
  run "concurrent cache misses retain one proof and preserve each caller's result" (fun () ->
      let env = environment () in
      let variable = Kernel.make_variable ("concurrent_law", Kernel.prop_type) in
      let watched = concurrent_laws env variable in
      Gc.full_major (); Gc.full_major ();
      let retained = List.init (Weak.length watched) (Weak.check watched) |> List.filter Fun.id in
      check "insertion rechecks avoid retaining duplicate concurrent proofs" (List.length retained = 1);
      check "the winning proof is reused without running a later callback"
        (Option.is_some (Algebra_laws.recall env ~bound:World.intuitionistic
             (Syntax.make_equation (variable, variable)) (fun () -> failwith "unexpected cache miss"))));
  run "an attempt that established nothing is recalled, and only the same attempt" (fun () ->
      let env = environment () in
      let statement = Syntax.make_equation (Syntax.falsity_term, Syntax.truth_term) in
      let attempt_from fixed () = {Algebra_laws.simplifier = Simp.basic_ss; fixed; candidates = []} in
      let attempt = attempt_from [] in
      let calls = ref 0 in
      let refuse () = incr calls; None in
      (* A proof that spends its count, as one looping in its search does. *)
      let spend () = incr calls; while true do Search_control.step env.control done; None in
      let recall ?(bound = World.intuitionistic) attempt prove =
        Algebra_laws.recall env ~bound ~attempt statement prove in
      check "a refused attempt refuses" (recall attempt refuse = None && !calls = 1);
      check "and is refused again without being made" (recall attempt refuse = None && !calls = 1);
      ignore (recall (attempt_from [Logic.truth]) refuse);
      check "an attempt from other facts is made" (!calls = 2);
      ignore (recall ~bound:World.classical attempt refuse);
      check "as is one within another grade" (!calls = 3);
      let other = Syntax.make_equation (Syntax.truth_term, Syntax.falsity_term) in
      let spent () = Algebra_laws.recall env ~bound:World.intuitionistic ~attempt other spend in
      check "an attempt that spends its count refuses" (spent () = None && !calls = 4);
      check "and is refused again at once" (spent () = None && !calls = 4);
      check "without an attempt, a refusal is not recalled"
        (Algebra_laws.recall env ~bound:World.intuitionistic statement refuse = None && !calls = 5));
  run "a reduced goal matches one exact law before cyclic candidates are combined" (fun () ->
      let open Kernel in
      let signature, a_definition = new_basic_definition (Theory.signature theory)
          (Syntax.make_equation (make_variable ("ProofAliases.a", prop_type), Syntax.truth_term)) in
      let signature, b_definition = new_basic_definition signature
          (Syntax.make_equation (make_variable ("ProofAliases.b", prop_type), Syntax.truth_term)) in
      let variable = make_variable ("p", prop_type) in
      let signature, f_definition = new_basic_definition signature
          (Syntax.make_equation (make_variable ("ProofAliases.f", Syntax.make_function_type (prop_type, prop_type)),
             make_abstraction (variable, variable))) in
      let a = make_constant signature ("ProofAliases.a", [])
      and b = make_constant signature ("ProofAliases.b", [])
      and f = make_constant signature ("ProofAliases.f", []) in
      let alias = transitivity a_definition (Conversion.sym b_definition) in
      let applied = Conversion.apply_to_theorem f_definition a |> Conversion.beta_rule in
      let statement = Syntax.make_equation (make_application (f, a), b) in
      let fresh () = {(environment ()) with signature} in
      List.iter (fun (fixed, candidates) ->
          let env = fresh () in
          let proved = Algebra_laws.establish env Simp.basic_ss ~bound:World.intuitionistic
              (fun () -> fixed, candidates) statement |> Option.get in
          check "minimal conversions transport back to the exact requested statement"
            (Kernel.alpha_equal (conclusion proved) statement && closed_constructive proved
             && Signature.admits signature proved))
        [[applied], [alias; Conversion.sym alias]; [], [applied; alias; Conversion.sym alias]];
      let expanded = List.fold_left (fun value _ -> make_application (f, value)) a (List.init 20 Fun.id) in
      let laws () = [applied], [alias; Conversion.sym alias] in
      let control = Search_control.start {Search_control.default with max_steps = 2} in
      let env = {(fresh ()) with control} in
      let simplify = Simp.with_control Simp.basic_ss control in
      let establish () =
        Algebra_laws.establish env simplify ~bound:World.intuitionistic laws (Syntax.make_equation (expanded, b)) in
      check "a law costs its method no steps, whether proved or recalled"
        (Option.is_some (establish ()) && Option.is_some (establish ()) && Search_control.used control = 0);
      let looping = Simp.with_work_limit Simp.basic_ss 2 in
      check "a simplifier's own work limit still propagates unchanged"
        (try ignore (Algebra_laws.establish (fresh ()) looping ~bound:World.intuitionistic laws
             (Syntax.make_equation (expanded, b))); false
         with Search_control.Resource_limit _ -> true));
  run "a law cache checks the theorem returned by its callback" (fun () ->
      let env = environment () in
      let statement = Syntax.make_equation (Syntax.truth_term, Syntax.truth_term) in
      let rejects name ~bound statement theorem =
        check name (match Algebra_laws.recall env ~bound statement (fun () -> Some theorem) with
          | _ -> false | exception Internal_error.Violated _ -> true) in
      rejects "a different conclusion is an internal fault" ~bound:World.intuitionistic statement Logic.truth;
      check "a rejected theorem does not enter the cache"
        (Algebra_laws.recall env ~bound:World.intuitionistic statement (fun () -> None) = None);
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      let classical = Schemas.lem p in
      rejects "a theorem beyond the bound is an internal fault" ~bound:World.intuitionistic
        (Kernel.conclusion classical) classical;
      let foreign_theory, _ = Theory.run theory (fun environment ->
          Environment.declare environment (fun signature ->
              let signature, _ = Kernel.new_basic_definition signature
                  (Syntax.make_equation (Kernel.make_variable ("Foreign.c", Kernel.prop_type), Syntax.truth_term)) in
              signature, Logic.truth)) in
      let foreign = Kernel.make_constant (Theory.signature foreign_theory) ("Foreign.c", []) in
      let foreign_law = Conversion.reflexive foreign in
      rejects "a foreign declaration is an internal fault" ~bound:(Tactics.support foreign_law)
        (Kernel.conclusion foreign_law) foreign_law);
  run "a cached law cannot add an unrelated inhabitance dependency" (fun () ->
      let env = environment () in
      let x = Kernel.make_variable ("x", Kernel.alpha_type) in
      let calls = ref 0 in
      let prove () = incr calls; Some (Conversion.weaken [x] Logic.truth) in
      ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term prove);
      ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term prove);
      check "a theorem with an extra context variable is not reused" (!calls = 2);
      let closed () = incr calls; Some Logic.truth in
      ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term closed);
      ignore (Algebra_laws.recall env ~bound:World.intuitionistic Syntax.truth_term closed);
      check "a closed theorem is reused" (!calls = 3));
  run "instance carrier preflight declines a failed carrier before resolving it" (fun () ->
      let open Kernel in
      let alpha = make_type_variable "instance_carrier" in
      let witness = make_variable ("witness", alpha) in
      let signature, _ = new_basic_type_definition (Theory.signature theory)
          ~type_name:"InstanceDictionary" ~rep_name:"InstanceDictionary.rep" ~parameters:[alpha]
          (make_abstraction (witness, Syntax.truth_term)) in
      let dictionary_type = make_type signature ("InstanceDictionary", [alpha]) in
      let dictionary = make_variable ("dictionary", dictionary_type) in
      let natural = make_type signature ("nat", []) in
      let x = make_variable ("instance_x", natural) in
      let law = Logic.generalise_list [dictionary; x] (reflexivity x) in
      let is_class ty = type_equal ty dictionary_type in
      let calls = ref 0 in
      let resolve ~scope:_ ty = incr calls; if is_class ty then Some dictionary else None in
      let instance ty = Algebra_laws.at_instance ~resolve ~is_class
          ~dictionaries:Dictionary_matching.no_dictionaries ~scope:["dictionary", dictionary_type] ty law in
      let actual = instance prop_type in
      check "a failed carrier candidate declines before resolving any dictionary"
        (Option.is_none actual && !calls = 0);
      let expected = Conversion.conversion_rule (Rewrite.ground_dictionaries_conversion Dictionary_matching.no_dictionaries)
          (Logic.specialise dictionary (instantiate_type_variables [] law)) in
      let actual = instance natural |> Option.get in
      check "successful instance construction preserves its entire exact kernel judgement"
        (Judgement.equal expected actual && grade expected = grade actual
         && axiom_dependencies expected = axiom_dependencies actual
         && Signature.admits signature actual && !calls = 1);
      let fault = Failure "carrier preflight poll" in
      check "preflight polling preserves an ancestor callback fault exactly"
        (try ignore (Work_budget.with_limit ~steps:100 ~poll:(fun () -> raise fault) (fun () -> instance prop_type)); false
         with actual -> actual == fault));
  run "operation discovery traverses shared terms once" (fun () ->
      let open Kernel in
      let binary = make_variable ("f", Syntax.make_function_type (prop_type, Syntax.make_function_type (prop_type, prop_type))) in
      let signature, _ = new_basic_definition Signature.initial
          (Syntax.make_equation (make_variable ("Prelude.Operations.add", prop_type), Syntax.truth_term)) in
      let p = make_constant signature ("Prelude.Operations.add", []) in
      let shared = List.fold_left (fun term _ -> Syntax.make_applications (binary, [term; term])) p (List.init 20 Fun.id) in
      let operations, used = work (fun () -> Algebra_laws.operations_in shared) in
      check "a shared operation is found once in bounded kernel work"
        (operations = ["Prelude.Operations.add"] && used < 500);
      let polls = ref 0 in
      check "an active work-budget cancellation interrupts the scan"
        (try ignore (Work_budget.with_limit ~steps:1000
                       ~poll:(fun () -> incr polls; if !polls = 8 then raise Search_control.Cancelled)
                       (fun () -> Algebra_laws.operations_in shared)); false
         with Search_control.Cancelled -> !polls = 8));
  finish ()
