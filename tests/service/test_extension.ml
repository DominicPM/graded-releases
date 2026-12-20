(** A returned worker handle is not a completed proof. *)
open Graded
open Graded_host
open Check

let bootstrap = Bootstrap.create ()

let initial = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "ExtensionTest")

(* Every reference allocated by [action] is withdrawn: publish a marker before
   and after, and require each slot between them to be unknown. *)
let rolled_back service action =
  let marker () = match Kernel_service.publish_term service Syntax.truth_term with
    | Ok reference -> reference | Error error -> failwith error.message in
  let before = marker () in
  action ();
  let after = marker () in
  check "the action allocated references" (after.slot > before.slot + 1);
  for slot = before.slot + 1 to after.slot - 1 do
    check (Printf.sprintf "allocated reference %d withdrawn" slot)
      (match Kernel_service.kind service {after with slot} with
       | Error {code = "reference.unknown"; _} -> true | _ -> false)
  done

let with_worker action =
  let service = Kernel_service.create initial in
  let deadline = patient_deadline () in
  let worker = Extension_worker.start ~deadline ~service
      ~program:(built "workers/extension_probe.exe") ~arguments:[] () in
  Fun.protect ~finally:(fun () -> Extension_worker.close worker)
    (fun () -> action service worker deadline)

let () =
  run "malformed lifecycle replies are contained at every worker stage" (fun () ->
      List.iter (fun stage -> List.iter (fun payload ->
          let service = Kernel_service.create initial in
          let deadline = patient_deadline () in
          rolled_back service (fun () ->
              let rejected =
                try
                  let worker = Extension_worker.start ~deadline ~service
                      ~program:(built "workers/extension_probe.exe") ~arguments:[stage; payload] () in
                  Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () ->
                      match stage with
                      | "advance" -> Extension_worker.advance ~deadline worker
                      | "prove" -> ignore (Extension_worker.prove ~arguments:[] ~deadline worker
                          (Ident.of_string "Test.bad") (Tactics.mk_goal ~bound:World.choice Syntax.truth_term))
                      | _ -> ());
                  false
                with Extension_worker.Error message ->
                  String.starts_with ~prefix:"invalid worker lifecycle message: " message in
              check (stage ^ ": malformed " ^ payload ^ " reported as an extension error") rejected))
        ["shape"; "tag"; "name"]) ["start"; "advance"; "prove"]);

  run "persistent named methods and goal assumptions" (fun () ->
      with_worker (fun _ worker deadline ->
          check_eq "method manifest" ~show:string_of_int 18 (List.length (Extension_worker.methods worker));
          let goal = Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) in
          let prove () = Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.reflexivity") goal in
          check "first invocation" (Kernel.alpha_equal (Kernel.conclusion (prove ())) goal.w);
          check "second invocation" (Kernel.alpha_equal (Kernel.conclusion (prove ())) goal.w);
          let variable = Kernel.make_variable ("P", Kernel.prop_type) in
          let assumption = Kernel.assume ~context:(Kernel.Context.of_terms [variable]) variable in
          let goal = Tactics.{ctx = [variable]; asl = ["premise", assumption]; ambient = []; w = variable; bound = World.intuitionistic} in
          let theorem = Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.assumption") goal in
          check "assumptions preserved" (Kernel.hypotheses theorem = [variable])));

  run "thousands of invocations do not exhaust the object table" (fun () ->
      let service = Kernel_service.create ~max_objects:64 initial in
      let deadline = patient_deadline () in
      let worker = Extension_worker.start ~deadline ~service ~program:(built "workers/extension_probe.exe") ~arguments:[] () in
      Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () ->
          let goal = Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) in
          let proved = ref 0 in
          for _ = 1 to 3000 do
            if Kernel.alpha_equal (Kernel.conclusion (Extension_worker.prove ~arguments:[] ~deadline worker
                (Ident.of_string "Test.reflexivity") goal)) goal.w then incr proved
          done;
          check_eq "every invocation proved" ~show:string_of_int 3000 !proved));

  run "closing an extension worker stops it gracefully" (fun () ->
      let service = Kernel_service.create initial in
      let worker = Extension_worker.start ~deadline:(patient_deadline ()) ~service
          ~program:(built "workers/extension_probe.exe") ~arguments:[] () in
      Extension_worker.close ~grace:patience worker;
      check "worker exited on stop" (Extension_worker.status worker = Some (Unix.WEXITED 0)));

  run "every primitive rule and accessor crosses the process boundary" (fun () ->
      let prop = Kernel.prop_type in
      let variable name = Kernel.make_variable (name, prop) in
      let a = variable "a" and b = variable "b" and x = variable "x" and p = variable "p" in
      let redex = Kernel.make_application (Kernel.make_abstraction (p, p), p) in
      let pair = [Kernel.reflexivity ~context:(Kernel.Context.of_terms []) Syntax.truth_term; Kernel.abstraction_congruence p (Kernel.beta ~context:(Kernel.Context.of_terms [p]) redex)] in
      let theory = Theory.publish initial (Ident.of_string "Probe.pair") pair in
      let service = Kernel_service.create theory in
      let deadline = patient_deadline () in
      (* A fresh worker per rule: a rejected result terminates its worker. *)
      let prove ~arguments name goal =
        let worker = Extension_worker.start ~deadline ~service ~program:(built "workers/extension_probe.exe") ~arguments:[] () in
        Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () ->
            Extension_worker.prove ~arguments ~deadline worker (Ident.of_string name) goal) in
      let assumed = List.map (fun term -> "h", Kernel.assume ~context:(Kernel.Context.of_terms [a; b]) term) in
      let alpha = Kernel.make_variable ("x", Kernel.alpha_type) in
      let conjunction = List.assoc "/\\" (Kernel.definitions (Theory.signature theory)) in
      let show theorem =
        let context, hypotheses, conclusion, grade = Kernel.destruct_theorem theorem in
        let terms terms = String.concat ", " (List.map (Printer.string_of_term (Printer.options (Theory.syntax theory))) terms) in
        Printf.sprintf "%s; %s |- %s at %s" (terms context) (terms hypotheses) (terms [conclusion])
          (if grade = World.intuitionistic then "constructive" else "another grade") in
      List.iter (fun (name, arguments, (goal : Tactics.goal), expected) ->
          match prove ~arguments name goal with
          | theorem ->
              (* Compare the sequent and grade, including nominal identities.
                 Reconstructing a term across the wire can give it different
                 internal caches. *)
              let equal a b = Syntax.compare_thm a b = 0 in
              check_eq (name ^ " result") ~equal ~show expected theorem
          | exception (Failure message | Extension_worker.Method_failed message | Extension_worker.Error message) ->
              check (name ^ " failed: " ^ message) false)
        [
          "Rule.trans", [], {ctx = [p]; asl = []; ambient = []; w = Syntax.make_equation (redex, p); bound = World.intuitionistic},
          Kernel.transitivity (Kernel.beta ~context:(Kernel.Context.of_terms [p]) redex) (Kernel.reflexivity ~context:(Kernel.Context.of_terms [p]) p);
          "Rule.combination", [], {ctx = [p]; asl = []; ambient = []; w = Syntax.make_equation (Syntax.make_negation redex, Syntax.make_negation p); bound = World.intuitionistic},
          Kernel.application_congruence (Kernel.reflexivity ~context:(Kernel.Context.of_terms [p]) (Syntax.operator (Syntax.make_negation p))) (Kernel.beta ~context:(Kernel.Context.of_terms [p]) redex);
          "Rule.abstraction", [], Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Kernel.make_abstraction (x, x), Kernel.make_abstraction (x, x))),
          Kernel.abstraction_congruence x (Kernel.reflexivity ~context:(Kernel.Context.of_terms [x]) x);
          "Rule.assume", [], {ctx = [a]; asl = ["h", Kernel.assume ~context:(Kernel.Context.of_terms [a]) a]; ambient = []; w = a; bound = World.intuitionistic},
          Kernel.assume ~context:(Kernel.Context.of_terms [a]) a;
          "Rule.eq_mp", [], {ctx = [a; b]; asl = assumed [Syntax.make_equation (a, b); a]; ambient = []; w = b; bound = World.intuitionistic},
          Kernel.equality_modus_ponens (Kernel.assume ~context:(Kernel.Context.of_terms [a; b]) (Syntax.make_equation (a, b))) (Kernel.assume ~context:(Kernel.Context.of_terms [a; b]) a);
          "Rule.deduct_antisym", [], {ctx = [a; b]; asl = assumed [a; b]; ambient = []; w = Syntax.make_equation (a, b); bound = World.intuitionistic},
          Kernel.deduction_antisymmetry (Kernel.assume ~context:(Kernel.Context.of_terms [a; b]) a) (Kernel.assume ~context:(Kernel.Context.of_terms [a; b]) b);
          "Rule.inst_type", [], {ctx = [x]; asl = []; ambient = []; w = Syntax.make_equation (x, x); bound = World.intuitionistic},
          Kernel.instantiate_type_variables [(prop, Kernel.to_type_variable Kernel.alpha_type)] (Kernel.reflexivity ~context:(Kernel.Context.of_terms [alpha]) alpha);
          "Rule.inst_rule", [], Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)),
          Kernel.instantiate_variables ~context:(Kernel.Context.of_terms []) [(Syntax.truth_term, Kernel.to_variable x)] (Kernel.reflexivity ~context:(Kernel.Context.of_terms [x]) x);
          "Rule.lift", [], Tactics.mk_goal ~bound:(World.choice) (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)),
          Kernel.lift (World.classical) (Kernel.reflexivity ~context:(Kernel.Context.of_terms []) Syntax.truth_term);
          "Rule.fact", [], Tactics.mk_goal ~bound:World.choice (Kernel.conclusion (List.nth pair 1)), List.nth pair 1;
          "Rule.definition", [], Tactics.mk_goal ~bound:World.choice (Kernel.conclusion conjunction), conjunction;
          "Rule.imports", [], {ctx = [alpha]; asl = []; ambient = []; w = Syntax.make_equation (alpha, alpha); bound = World.intuitionistic},
          Kernel.reflexivity ~context:(Kernel.Context.of_terms [alpha]) alpha;
        ]);

  run "wrong proposition is rejected in the host" (fun () ->
      with_worker (fun _ worker deadline ->
          refused_with "no theorem for false" "method Test.reflexivity: the theorem does not prove the goal" (fun () ->
              Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.reflexivity")
                (Tactics.mk_goal ~bound:World.choice Syntax.falsity_term))));

  run "argument theorems retain hypotheses and grade at finalisation" (fun () ->
      List.iter (fun (theorem, message) ->
          with_worker (fun _ worker deadline ->
              let goal = Tactics.mk_goal ~bound:World.intuitionistic (Kernel.conclusion theorem) in
              refused_with ("supplied theorem cannot evade the original goal: " ^ Printer.string_of_thm (Printer.options Logical_syntax.initial) theorem) message
                (fun () -> Extension_worker.prove ~arguments:[Proof_method.Facts [theorem]]
                    ~deadline worker (Ident.of_string "Test.argument") goal)))
        [Schemas.lem_ax, "method Test.argument: grade C exceeds the goal's grade I";
         Kernel.assume ~context:(Kernel.Context.of_terms []) Syntax.falsity_term, "method Test.argument: unexpected hypotheses"]);

  run "failed method cannot leak references" (fun () ->
      with_worker (fun service worker deadline ->
          rolled_back service (fun () ->
              check_eq "method fails" ~show:Fun.id "callback failed after a successful allocation"
                (match Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.fail_after_allocation")
                     (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) with
                 | _ -> "no failure"
                 | exception Extension_worker.Method_failed message -> message))));

  run "worker cannot declare an axiom" (fun () ->
      with_worker (fun service worker deadline ->
          let before = Theory.signature (Kernel_service.theory service) in
          check_eq "declaration request rejected by the protocol" ~show:Fun.id
            "protocol.invalid: request[1][1]: unknown variant tag declare"
            (match Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.axiom")
                 (Tactics.mk_goal ~bound:World.choice Syntax.falsity_term) with
             | _ -> "no failure"
             | exception Extension_worker.Method_failed message -> message);
          check "signature unchanged" (Kernel.Signature.same_declarations before
              (Theory.signature (Kernel_service.theory service)))));

  run "host work is bounded and cancellable inside a legal RPC" (fun () ->
      with_worker (fun service worker deadline ->
          rolled_back service (fun () ->
              let limited = match Extension_worker.prove ~arguments:[] ~deadline worker (Ident.of_string "Test.large")
                  (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) with
                | _ -> false
                | exception Extension_worker.Method_failed message ->
                    String.starts_with ~prefix:"request.resource_limit" message in
              check "shared-term expansion is rejected by the host" limited);
          let goal = Tactics.mk_goal ~bound:World.choice (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) in
          check "a later ordinary request still succeeds"
            (Kernel.alpha_equal (Kernel.conclusion (Extension_worker.prove ~arguments:[] ~deadline worker
                (Ident.of_string "Test.reflexivity") goal)) goal.w));
      with_worker (fun service worker deadline ->
          rolled_back service (fun () ->
              let polls = ref 0 in
              let cancelled () = incr polls; !polls >= 500 in
              let interrupted = match Extension_worker.prove ~cancelled ~arguments:[] ~deadline worker
                  (Ident.of_string "Test.large") (Tactics.mk_goal ~bound:World.choice Syntax.truth_term) with
                | _ -> false
                | exception Worker_process.Cancelled -> true in
              check "cancellation is polled within host computation" (interrupted && !polls = 500))));
  finish ()
