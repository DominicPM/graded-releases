(** The actual wire boundary accepts operations, never claimed proof objects. *)
open Graded
open Graded_wire
open Kernel_request
open Check

let id = Ident.of_string
let theory_name = Theory_name.of_string

let call service request =
  let payload = Json.encode request in
  let decoder = Framing.create () in
  match Framing.feed decoder (Framing.encode payload) with
  | [body] ->
      Framing.finish decoder;
      Kernel_rpc.handle service (Json.parse body) |> Json.encode |> Json.parse
  | _ -> failwith "expected one complete request"

let error_code response = Json.member "error" response |> Json.member "code" |> Json.as_string

let marker service = match Kernel_service.publish_term service Syntax.truth_term with
  | Ok reference -> reference | Error error -> failwith error.message

let rollback ~partial service before after =
  check "the original reference survives the failed request"
    (Kernel_service.kind service before = Ok Kernel_service.Term_kind);
  check "the failure occurred at the expected allocation boundary"
    (if partial then after.slot > before.slot + 1 else after.slot = before.slot + 1);
  for slot = before.slot + 1 to after.slot - 1 do
    check (Printf.sprintf "failed reference %d remains unpublished" slot)
      (match Kernel_service.kind service {after with slot} with
       | Error {code = "reference.unknown"; _} -> true | _ -> false)
  done

let () =
  let bootstrap = Bootstrap.create () in
  let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(theory_name "RpcTest") in
  let service = Kernel_service.create theory in
  run "wire request reconstructs a kernel theorem" (fun () ->
      let request = Json.parse {|{
        "version":1,"id":12,"request":["batch",[
          ["term",["constant",[["logical","truth"],[]]]],
          ["infer",["refl",[[],["result",[0,0]]]]]
        ]]}
      |} in
      let response = call service request in
      check "request ID preserved" (Json.member "id" response = Json.integer 12);
      let references = (Codec.list (Codec.list Kernel_rpc.reference)).decode (Json.member "result" response) in
      let reference = List.hd (List.nth references 1) in
      let theorem = match Kernel_service.theorem service reference with
        | Ok theorem -> theorem
        | Error error -> failwith error.message in
      check "kernel object, original conclusion" (Kernel.alpha_equal (Kernel.conclusion theorem)
          (Syntax.make_equation (Syntax.truth_term, Syntax.truth_term)) && Kernel.grade theorem = World.intuitionistic));

  run "malformed protocol never publishes declarations" (fun () ->
      check_eq "the protocol has no declaration operation" ~show:Fun.id "request[1][1]: unknown variant tag declare"
        (Json.member "error" (call service (Json.parse
            {|{"version":1,"id":1,"request":["batch",[["term",["constant",[["logical","falsity"],[]]]],["declare",["axiom",[["evil"],["result",[0,0]]]]]]]}|}))
         |> Json.member "message" |> Json.as_string);
      let before = Theory.signature (Kernel_service.theory service) in
      List.iter (fun malformed ->
          check ("structured rejection of " ^ malformed) (error_code (call service (Json.parse malformed)) = "protocol.invalid")) [
        {|{"version":2,"id":1,"request":["batch",[]]}|};
        {|{"version":1,"id":1,"request":["batch",[]],"theorem":"serialised bytes"}|};
        {|{"version":1,"id":1,"request":["batch",[["infer",["trusted", "fabricated proof"]]]]}|};
        {|{"version":1,"id":1,"request":["kinds",[{"theorem":"forged"}]]}|};
        {|{"version":1,"id":1,"request":["batch",[["declare",["type",[["bad.name"],0]]]]]}|};
      ];
      check "signature unchanged" (Kernel.Signature.same_declarations before
          (Theory.signature (Kernel_service.theory service))));

  run "service failures survive the wire unchanged" (fun () ->
      let request = Kernel_rpc.encode_request ~id:3 (Batch [
          Make_type (Type_variable "α");
          Infer (Transitivity (Result {step = 0; item = 0}, Result {step = 0; item = 0}));
        ]) in
      let response = call service request in
      check "wrong kind is not a proof" (error_code response = "reference.kind");
      check "failing operation retained" (Json.member "error" response |> Json.member "step" = Json.integer 1));

  run "operation schemas preserve structured presentations" (fun () ->
      let a = Existing {session = 8; slot = 19} in
      let b = Result {step = 1; item = 0} in
      let name = id "Demo.item" in
      let operations = [
        Make_type (Type_application (name, [a]));
        Make_term (Abstraction (a, b));
        Make_term (Substitute_types ([(a, b)], a));
        Infer (Instantiate_terms ([a], [(b, a)], b));
        Infer (Lift (World.dependent_choice, a));
        Comprehension_facts name;
        Definition_fact (Logical Universal);
      ] in
      List.iteri (fun index operation ->
          check (Printf.sprintf "typed schema round trip of operation %d" index) (Kernel_rpc.operation.decode
              (Json.parse (Json.encode (Kernel_rpc.operation.encode operation))) = operation)) operations);

  run "budget exhaustion is structured and atomic" (fun () ->
      let marker () = match Kernel_service.publish_term service Syntax.truth_term with
        | Ok reference -> reference | Error error -> failwith error.message in
      let before = marker () in
      let request = Kernel_rpc.encode_request ~id:50 (Batch [
          Make_type (Type_variable "α");
          Make_term (Constant_instance (Logical Truth, []));
          Infer (Reflexivity ([], Result {step = 1; item = 0}));
        ]) in
      let response = Kernel_rpc.handle ~max_steps:12 service request in
      check "work exhaustion has a stable error code" (error_code response = "request.resource_limit");
      check "work exhaustion retains the request ID" (Json.member "id" response = Json.integer 50);
      let after = marker () in
      check "a partial batch allocated before exhaustion" (after.slot > before.slot + 1);
      for slot = before.slot + 1 to after.slot - 1 do
        check (Printf.sprintf "reference %d does not escape a partial batch" slot)
          (match Kernel_service.kind service {after with slot} with Error {code = "reference.unknown"; _} -> true | _ -> false)
      done;
      check "budget scope is restored after failure" (not (Work_budget.active ()));
      check "the same operation can succeed in a fresh budget"
        (Json.member "result" (Kernel_rpc.handle service request) <> Json.Null));

  run "raw work-budget poll faults preserve their actual caller identity" (fun () ->
      List.iter (fun fault ->
          let polls = ref 0 in
          let poll () = incr polls; if !polls = 2 then raise fault in
          check "the second poll's fault is not reclassified as service internal" (match
              Work_budget.with_limit ~steps:100 ~poll (fun () ->
                  Kernel_service.batch service [Make_type (Type_variable "α")]) with
            | _ -> false | exception actual -> actual == fault);
          check "the raw budget scope is restored" (not (Work_budget.active ())))
        [Exit; Internal_error.Violated "an injected fault"]);

  run "RPC poll faults propagate at entry and after partial allocation" (fun () ->
      let operation = Make_type (Type_variable "α") in
      let one = Kernel_rpc.encode_request ~id:52 (Batch [operation]) in
      let baseline = ref 0 in
      ignore (Kernel_rpc.handle ~poll:(fun () -> incr baseline) service one);
      let request = Kernel_rpc.encode_request ~id:53 (Batch [operation; operation]) in
      List.iter (fun fault -> List.iter (fun partial ->
          let before = marker service in
          let polls = ref 0 and at = if partial then !baseline + 1 else 1 in
          let poll () = incr polls; if !polls = at then raise fault in
          check "the RPC boundary preserves the exact poll exception" (match
              Kernel_rpc.handle ~poll service request with
            | _ -> false | exception actual -> actual == fault);
          check "the intended poll was reached" (!polls = at);
          check "the RPC budget scope is restored" (not (Work_budget.active ()));
          rollback ~partial service before (marker service);
          check "a fresh request succeeds after the callback fault"
            (Json.member "result" (Kernel_rpc.handle service request) <> Json.Null)) [false; true])
        [Not_found; Exit; Internal_error.Violated "an injected fault";
         Failure "kernel.rejected: a caller fault"; Invalid_argument "a caller fault";
         Control_exception.Cancelled; Work_budget.Exhausted; Out_of_memory; Stack_overflow; Sys.Break]);

  run "genuine service-internal faults are classified with atomic rollback" (fun () ->
      let operations = [Make_type (Type_variable "α"); Make_type (Type_variable "β")] in
      List.iter (fun (fault, code, message) ->
          let before = marker service and calls = ref 0 in
          let before_operation step = incr calls; if step = 1 then raise fault in
          (match Kernel_service.For_test.batch ~before_operation service operations with
           | Ok _ -> check "the internal fault is reported" false
           | Error error ->
               check_eq "the service fault retains its classification" ~show:Fun.id code error.code;
               check_eq "the internal fault is described" ~show:Fun.id message error.message;
               check "the failing operation is identified" (error.step = Some 1));
          check "injection ran inside the second actual service operation" (!calls = 2);
          rollback ~partial:true service before (marker service))
        [Exit, "internal.exception", "Stdlib.Exit";
         Internal_error.Violated "an injected fault", "internal.exception", "internal invariant violated: an injected fault";
         Refusal.Refused {origin = Refusal.Not_applicable; reason = "an ordinary refusal"}, "request.refused", "an ordinary refusal";
         Refusal.Refused {origin = Refusal.Kernel_condition; reason = "a kernel refusal"}, "kernel.rejected", "a kernel refusal";
         Refusal.Refused {origin = Refusal.Fault; reason = "arith: forged"}, "internal.exception", "arith: forged";
         Failure "a stray failure", "internal.exception", "Failure(\"a stray failure\")";
         Invalid_argument "an invalid operation", "request.invalid", "an invalid operation"];
      List.iter (fun fault ->
          let before = marker service in
          let before_operation step = if step = 1 then raise fault in
          check "service-internal control is not an error response" (match
              Kernel_service.For_test.batch ~before_operation service operations with
            | _ -> false | exception actual -> actual == fault);
          rollback ~partial:true service before (marker service))
        [Control_exception.Cancelled; Control_exception.limit "a service limit";
         Out_of_memory; Stack_overflow; Sys.Break];
      check "the service remains usable after ordinary and control faults"
        (Json.member "result" (Kernel_rpc.handle service (Kernel_rpc.encode_request ~id:54 (Batch operations))) <> Json.Null));

  run "completed response allocation precedes atomic object publication" (fun () ->
      let operations = [Make_type (Type_variable "α"); Make_type (Type_variable "β")] in
      List.iter (fun (fault, internal) ->
          let before = marker service and completed = ref false in
          let before_commit () = completed := true; raise fault in
          (match Kernel_service.For_test.batch ~before_commit ~before_operation:ignore service operations with
           | Ok _ -> check "prepublication failure cannot return success" false
           | Error error ->
               check "ordinary prepublication faults remain structured internal errors"
                 (internal && error.code = "internal.exception" && error.step = Some 1)
           | exception actual -> check "prepublication control preserves its identity" (not internal && actual == fault));
          check "the response reached the complete-but-unpublished boundary" !completed;
          rollback ~partial:true service before (marker service))
        [Exit, true; Internal_error.Violated "commit preparation failed", true;
         Out_of_memory, false; Stack_overflow, false; Control_exception.Cancelled, false;
         Control_exception.limit "commit preparation limit", false; Sys.Break, false];
      check "the service can publish the same batch after failed response preparation"
        (Json.member "result" (Kernel_rpc.handle service (Kernel_rpc.encode_request ~id:55 (Batch operations))) <> Json.Null));

  run "transaction setup and body faults restore objects and depth before diagnostics" (fun () ->
      let faults = [Exit; Failure "scope action failed"; Internal_error.Violated "scope action failed";
                    Out_of_memory; Stack_overflow; Control_exception.Cancelled; Sys.Break] in
      List.iter (fun retain -> List.iter (fun fault ->
          let before = marker service and ran = ref false in
          check "post-entry setup faults preserve their exact identity" (match
              Kernel_service.For_test.scoped ~retain ~after_enter:(fun () -> raise fault) service
                (fun () -> ran := true; ignore (marker service)) with
            | _ -> false | exception actual -> actual == fault);
          check "the failing setup never entered the action" (not !ran);
          rollback ~partial:false service before (marker service);
          Kernel_service.rebase service theory;
          let before = marker service in
          check "body faults preserve their exact identity" (match
              Kernel_service.For_test.scoped ~retain service (fun () -> ignore (marker service); raise fault) with
            | _ -> false | exception actual -> actual == fault);
          rollback ~partial:true service before (marker service);
          Kernel_service.rebase service theory) faults) [false; true];
      List.iter (fun retain -> List.iter (fun diagnostic_fault ->
          let before = marker service and diagnosed = ref false in
          check "secondary diagnostic failure happens after ownership cleanup" (match
              Kernel_service.For_test.scoped ~retain
                ~before_diagnostics:(fun () -> diagnosed := true; raise diagnostic_fault)
                service (fun () -> ignore (marker service); raise Exit) with
            | _ -> false | exception actual -> actual == diagnostic_fault);
          check "the failure reached diagnostic preparation" !diagnosed;
          rollback ~partial:true service before (marker service);
          Kernel_service.rebase service theory) [Out_of_memory; Stack_overflow]) [false; true]);

  run "nested transactions preserve parent ownership and invocation withdrawal" (fun () ->
      let unavailable reference = match Kernel_service.kind service reference with
        | Error {code = "reference.unknown"; _} -> true | _ -> false in
      let cannot_rebase () = match Kernel_service.rebase service theory with
        | () -> false | exception error -> not (Control_exception.is_control error) in
      let outer = Kernel_service.transaction service (fun () ->
          let outer = marker service in
          let inner = Kernel_service.invocation service (fun () -> marker service) in
          check "successful invocation withdraws only its own references" (unavailable inner &&
              Kernel_service.kind service outer = Ok Kernel_service.Term_kind);
          check "the outer transaction remains owned after inner success" (cannot_rebase ());
          check "secondary inner diagnostic OOM propagates" (match
              Kernel_service.For_test.scoped ~retain:true ~before_diagnostics:(fun () -> raise Out_of_memory)
                service (fun () -> ignore (marker service); raise Exit) with
            | _ -> false | exception Out_of_memory -> true);
          check "inner failed cleanup restores the parent depth instead of clearing it" (cannot_rebase ());
          check "inner rollback preserves the outer published object"
            (Kernel_service.kind service outer = Ok Kernel_service.Term_kind);
          outer) in
      Kernel_service.rebase service theory;
      check "successful outer transaction retains its object" (Kernel_service.kind service outer = Ok Kernel_service.Term_kind);
      let before = marker service in
      check "an outer abort also withdraws committed inner transactions" (match
          Kernel_service.transaction service (fun () ->
              ignore (marker service);
              Kernel_service.transaction service (fun () -> ignore (marker service));
              raise Exit) with
        | _ -> false | exception Exit -> true);
      rollback ~partial:true service before (marker service);
      Kernel_service.rebase service theory;
      let withdrawn = Kernel_service.invocation service (fun () -> marker service) in
      check "normal invocation still withdraws its response references" (unavailable withdrawn));

  run "rendering an exponentially shared term is bounded" (fun () ->
      let conjunction = Kernel.make_constant (Theory.signature theory) ("/\\", []) in
      let term = List.fold_left (fun term _ -> Kernel.make_application (Kernel.make_application (conjunction, term), term))
          Syntax.truth_term (List.init 35 Fun.id) in
      let reference = match Kernel_service.publish_term service term with
        | Ok reference -> reference | Error error -> failwith error.message in
      let response = Kernel_rpc.handle service (Kernel_rpc.encode_request ~id:51 (Render reference)) in
      check "shared render expansion has a resource diagnostic" (error_code response = "request.resource_limit"));
  finish ()
