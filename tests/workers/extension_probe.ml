(** Deliberately adversarial proof methods remain outside the host process. *)
open Graded_worker

(* Exercise malformed lifecycle payloads after otherwise valid kernel RPCs.
   Closing normally also checks that buffered replies are handled before EOF. *)
let () =
  if Array.length Sys.argv > 1 then (
    let connection = Connection.stdio () in
    Fun.protect ~finally:(fun () -> Connection.close connection) (fun () ->
        let send message = Connection.send connection (Graded.Extension_protocol.message.encode message) in
        let names = [Graded.Ident.of_string "Test.bad"] in
        (match Sys.argv.(1) with
         | "start" -> ()
         | "advance" -> send (Checkpoint (0, names)); ignore (Connection.receive connection)
         | "prove" -> send (Ready names); ignore (Connection.receive connection)
         | _ -> failwith "unknown adversarial stage");
        ignore (Kernel.make_type_variable connection "malformed_leak");
        let open Graded_wire.Json in
        let invalid = match Sys.argv.(2) with
          | "shape" -> Bool true
          | "tag" -> Array [String "unknown"; Null]
          | "name" -> Array [String "ready"; Array [Array []]]
          | _ -> failwith "unknown adversarial payload" in
        Connection.send connection invalid);
    exit 0)

let () =
  let registry = Extension.create () in
  let register name = Extension.register registry (Graded.Ident.of_string name) in
  register "Test.reflexivity" (fun connection goal ->
      let truth = Kernel.make_constant connection (Graded.Kernel_request.Logical Truth) [] in
      Kernel.reflexivity connection goal.context truth);
  register "Test.assumption" (fun _ goal -> snd (List.hd goal.assumptions));
  register "Test.argument" (fun _ goal ->
      match goal.arguments with
      | [Extension.Facts [theorem]] -> theorem
      | _ -> failwith "expected one theorem argument");
  register "Test.fail_after_allocation" (fun connection _ ->
      ignore (Kernel.make_type_variable connection "leaked");
      failwith "callback failed after a successful allocation");
  register "Test.large" (fun connection _ ->
      let open Graded.Kernel_request in
      let at step = Result {step; item = 0} in
      let operations = [Make_term (Constant_instance (Logical Truth, []));
          Make_term (Constant_instance (Logical Conjunction, []))]
        @ List.concat (List.init 40 (fun level ->
            let previous = if level = 0 then 0 else 1 + level * 2 in
            [Make_term (Application (at 1, at previous));
             Make_term (Application (at (2 + level * 2), at previous))]))
        @ [Infer (Reflexivity ([], at 81))] in
      match List.rev (Kernel.batch connection operations) with
      | [Kernel.Theorem theorem] :: _ -> theorem
      | _ -> failwith "unexpected large result");
  (* The typed client cannot express a declaration; a hand-written request
     reaches the host and is rejected by the protocol decoder. *)
  register "Test.axiom" (fun connection _ ->
      Connection.send connection (Graded_wire.Json.parse {|{"version":1,"id":1000000,"request":["batch",[
          ["term",["constant",[["logical","falsity"],[]]]],
          ["declare",["axiom",[["evil"],["result",[0,0]]]]]]]}|});
      let reply = Connection.receive connection in
      let error = Graded_wire.Json.member "error" reply in
      failwith (Graded_wire.Json.(as_string (member "code" error) ^ ": " ^ as_string (member "message" error))));
  (* One method per primitive rule and accessor of the worker client. The host
     checks each result against a goal whose conclusion, hypotheses and grade
     would differ if a marshalling table swapped arguments or results. *)
  let open Graded.Kernel_request in
  let prop connection = Kernel.make_type connection (Graded.Ident.of_string "prop") [] in
  let variable connection name = Kernel.make_variable connection name (prop connection) in
  let constant connection name = Kernel.make_constant connection (Logical name) [] in
  (* The trivial redex (λp. p) p, over the context [p]. *)
  let redex connection =
    let p = variable connection "p" in
    p, Kernel.make_application connection (Kernel.make_abstraction connection p p) p in
  register "Rule.trans" (fun connection _ ->
      let p, redex = redex connection in
      Kernel.transitivity connection (Kernel.beta connection [p] redex) (Kernel.reflexivity connection [p] p));
  register "Rule.combination" (fun connection _ ->
      let p, redex = redex connection in
      Kernel.application_congruence connection (Kernel.reflexivity connection [p] (constant connection Negation))
        (Kernel.beta connection [p] redex));
  register "Rule.abstraction" (fun connection _ ->
      let x = variable connection "x" in
      Kernel.abstraction_congruence connection x (Kernel.reflexivity connection [x] x));
  register "Rule.assume" (fun connection _ ->
      let a = variable connection "a" in
      Kernel.assume connection [a] a);
  register "Rule.eq_mp" (fun connection _ ->
      let a = variable connection "a" and b = variable connection "b" in
      let equality = Kernel.make_constant connection (Logical Equality) [(prop connection, Kernel.make_type_variable connection "α")] in
      let equation = Kernel.make_application connection (Kernel.make_application connection equality a) b in
      Kernel.equality_modus_ponens connection (Kernel.assume connection [a; b] equation) (Kernel.assume connection [a; b] a));
  register "Rule.deduct_antisym" (fun connection _ ->
      let a = variable connection "a" and b = variable connection "b" in
      Kernel.deduction_antisymmetry connection (Kernel.assume connection [a; b] a) (Kernel.assume connection [a; b] b));
  register "Rule.inst_type" (fun connection _ ->
      let alpha = Kernel.make_type_variable connection "α" in
      let x = Kernel.make_variable connection "x" alpha in
      Kernel.instantiate_type_variables connection [(prop connection, alpha)] (Kernel.reflexivity connection [x] x));
  register "Rule.inst_rule" (fun connection _ ->
      let x = variable connection "x" in
      Kernel.instantiate_variables connection [] [(constant connection Truth, x)] (Kernel.reflexivity connection [x] x));
  register "Rule.lift" (fun connection _ ->
      Kernel.lift connection Graded.World.classical
        (Kernel.reflexivity connection [] (constant connection Truth)));
  register "Rule.fact" (fun connection _ -> List.nth (Kernel.fact connection (Graded.Ident.of_string "Probe.pair")) 1);
  register "Rule.definition" (fun connection _ -> Kernel.definition connection (Logical Conjunction));
  register "Rule.imports" (fun connection _ ->
      let ty = Kernel.import_type connection (Kernel.type_reference (Kernel.make_type_variable connection "α")) in
      let x = Kernel.import_term connection (Kernel.term_reference (Kernel.make_variable connection "x" ty)) in
      (match Kernel.import_term connection (Kernel.type_reference ty) with
       | _ -> failwith "a type reference was imported as a term"
       | exception Connection.Error _ -> ());
      Kernel.import_theorem connection (Kernel.theorem_reference (Kernel.reflexivity connection [x] x)));
  let connection = Connection.stdio () in
  Fun.protect ~finally:(fun () -> Connection.close connection)
    (fun () -> Extension.serve connection registry)
