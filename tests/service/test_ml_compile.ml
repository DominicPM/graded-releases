(** Embedded implementations are compiled and executed only in worker processes. *)
open Graded
open Graded_host
open Check

let bootstrap = Bootstrap.create ()

let initial = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "Example")

let config = Ml_compile.development ~directory:(Unix.realpath (built "../src")) ()

let module_ name interface implementation =
  let source = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:7
      ("theory Example where\nML Tools : {" ^ interface ^ "} = {" ^ implementation ^ "}\n") in
  let document = parse_theory source |> success in
  match document.commands with
  | [{node = Theory_syntax.ML block; _}] -> Ml_compile.{name = Ident.of_string name; interface = block.interface; implementation = block.implementation; visible = []; scope = Namespace.empty}
  | _ -> failwith "expected one ML block"

let binding (module_ : Ml_compile.module_) value : Ml_compile.binding =
  {name = Ident.of_string "Example.method"; module_name = module_.name; value; origin = module_.implementation}

let compile modules bindings =
  let _, commands = List.fold_left (fun (visible, commands) (module_ : Ml_compile.module_) ->
      module_.name :: visible, Ml_compile.Module {module_ with visible} :: commands) ([], []) modules in
  Ml_compile.compile ~deadline:(patient_deadline ()) config
    (List.rev commands
     @ List.map (fun binding -> Ml_compile.Method binding) bindings)

let advance_all worker =
  while Extension_worker.stage worker <> None do
    Extension_worker.advance ~deadline:(patient_deadline ()) worker
  done

let with_artifact modules bindings action =
  let artifact = compile modules bindings |> success in
  Fun.protect ~finally:(fun () -> Ml_compile.close artifact) (fun () -> action artifact)

let goal () =
  let proposition = Kernel.make_variable ("P", Kernel.prop_type) in
  let theorem = Kernel.assume ~context:(Kernel.Context.of_terms [proposition]) proposition in
  Tactics.{ctx = [proposition]; asl = ["premise", theorem]; ambient = []; w = proposition; bound = World.intuitionistic}

let with_worker artifact action =
  let service = Kernel_service.create initial in
  let worker = Extension_worker.start ~deadline:(patient_deadline ()) ~service
      ~program:(Ml_compile.program artifact) ~arguments:[] () in
  Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () -> advance_all worker; action worker)

let () =
  run "the worker SDK links the bounded native CDCL engine" (fun () ->
      let tools = module_ "Example.NativeSat" "val prove : Extension.method_" {|let prove _connection goal =
  let module Engine = Graded_solvers.Smt_engine in
  let module Problem = Engine.Logic.Propositional.SAT.Problem in
  let module Answer = Engine.Logic.Propositional.SAT.Certify in
  let n = Graded_rational.natural_of_small in
  let control = Graded.Search_control.start {Graded.Search_control.default with max_steps = 100_000} in
  let input = {Problem.variable_count = n 1;
               clause_list = [[Engine.Positive (n 0)]; [Engine.Negative (n 0)]]} in
  let answer = Solver_control.with_charge ~charge:(Graded.Search_control.charge control)
      (fun () -> Engine.solve (n 1000) input) in
  match answer with
  | Answer.Unsat (_ :: _) -> snd (List.hd goal.Extension.assumptions)
  | _ -> failwith "the native CDCL engine did not return a certificate"
|} in
      with_artifact [tools] [binding tools "prove"] (fun artifact ->
          with_worker artifact (fun worker ->
              let target = goal () in
              let theorem = Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker
                  (Ident.of_string "Example.method") target in
              check "native search cannot replace the host-checked returned proof"
                (Kernel.alpha_equal (Kernel.conclusion theorem) target.w
                 && Kernel.hypotheses theorem = [target.w]))));

  run "compiler warnings are located in the embedded text" (fun () ->
      let tools = module_ "Example.Tools" "val value : int" "let value = let unused = 1 in 2" in
      with_artifact [tools] [] (fun artifact ->
          match Ml_compile.warnings artifact with
          | [warning] ->
              check_eq "the warning names the unused variable" ~show:Fun.id "unused" (Source.slice warning.primary);
              check_eq "and is an extension warning" ~show:Fun.id "extension.warning" (Diagnostic.code_name warning.code);
              check ("its message names the OCaml warning: " ^ warning.message)
                (String.starts_with ~prefix:"unused variable unused (OCaml warning 26" warning.message)
          | warnings -> failwith (String.concat "; " (List.map (fun (w : Diagnostic.t) -> Source.slice w.primary ^ ": " ^ w.message) warnings))));
  run "typed module exports and hierarchical references" (fun () ->
      let first = module_ "Example.Tools" "val assumption : Extension.method_"
          "let () = print_endline \"module initialised\"\nlet assumption _connection goal = snd (List.hd goal.Extension.assumptions)" in
      let second = module_ "Example.More" "val assumption : Extension.method_"
          "let assumption = Example.Tools.assumption" in
      with_artifact [first; second] [binding second "assumption"] (fun artifact ->
          with_worker artifact (fun worker ->
              let goal = goal () in
              let theorem = Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker (Ident.of_string "Example.method") goal in
              check "host owns the actual theorem" (Kernel.alpha_equal (Kernel.conclusion theorem) goal.w && Kernel.hypotheses theorem = [goal.w]);
              check "initialisation output cannot corrupt the protocol"
                (String.length (Extension_worker.log worker) > 0))));

  run "worker restart reconstructs private OCaml state" (fun () ->
      let module_ = module_ "Example.Once" "val once : Extension.method_" {|
let count = ref 0

let once _connection goal =
  incr count;
  if !count <> 1 then failwith "private state was not replayed";
  snd (List.hd goal.Extension.assumptions)
|} in
      with_artifact [module_] [binding module_ "once"] (fun artifact ->
          let call worker = Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker (Ident.of_string "Example.method") (goal ()) in
          with_worker artifact (fun worker ->
              ignore (call worker);
              check_eq "private state persists in one worker" ~show:Fun.id "private state was not replayed"
                (match call worker with
                 | _ -> "no failure"
                 | exception Extension_worker.Method_failed message -> message));
          with_worker artifact (fun worker -> check "restarted module begins with fresh state" (Kernel.hypotheses (call worker) <> []))));

  run "compiler errors map back to theory fragments" (fun () ->
      let module_ = module_ "Example.Bad" "val answer : int" "let answer = \"not an integer\"" in
      match compile [module_] [] with
      | Ok artifact -> Ml_compile.close artifact; check "signature mismatch rejected" false
      | Error diagnostic ->
          check "compiler diagnostic" ((Diagnostic.code_name diagnostic.code) = "extension.compile");
          check "source version retained" (Source.version diagnostic.primary.source = 7);
          check "source URI retained" (Source.uri diagnostic.primary.source = "file:///Example.Bad.grd");
          check "error points to copied source rather than the whole fragment"
            (Source.slice diagnostic.primary <> Source.slice module_.implementation);
          check "compiler explanation retained" (String.length diagnostic.message > 30);
          check_eq "the mismatch's own location is primary" ~show:Fun.id
            "val answer : int} = {let answer = \"not an integer\"" (Source.slice diagnostic.primary);
          check_eq "footnotes are related with their explanations" ~show:(String.concat "; ")
            ["val answer : int: Expected declaration"; "answer: Actual declaration"]
            (List.map (fun (related : Diagnostic.related) -> Source.slice related.range ^ ": " ^ related.message)
               diagnostic.related);
          (* The compiler's own wording varies between OCaml releases, so only
             its gist is pinned; the footnote locations are this project's
             mapping back into the theory and are pinned exactly. *)
          List.iter (fun fragment ->
              check ("the compiler explanation keeps " ^ fragment ^ ": " ^ diagnostic.message)
                (contains diagnostic.message fragment))
            ["Signature mismatch"; "val answer : string"; "val answer : int";
             "file:///Example.Bad.grd:2:13-2:29:\n         Expected declaration";
             "file:///Example.Bad.grd:2:38-2:44:\n         Actual declaration"]);
  run "multi-line compiler errors keep their location" (fun () ->
      let module_ = module_ "Example.Lines" "val answer : int" "let answer : int =\n  (fun x ->\n    x)" in
      match compile [module_] [] with
      | Ok artifact -> Ml_compile.close artifact; check "type error rejected" false
      | Error diagnostic ->
          check_eq "the whole multi-line expression is primary" ~show:Fun.id "(fun x ->\n    x)"
            (Source.slice diagnostic.primary);
          check ("explanation retained: " ^ diagnostic.message)
            (contains diagnostic.message "should not be a function" && contains diagnostic.message "int"));

  run "driver bindings are unreachable from user modules" (fun () ->
      List.iter (fun (implementation, spelling) ->
          let module_ = module_ "Example.Reach" "val prove : Extension.method_" implementation in
          match compile [module_] [binding module_ "prove"] with
          | Ok artifact -> Ml_compile.close artifact; check ("driver internal reachable: " ^ spelling) false
          | Error diagnostic ->
              check_eq ("reserved identifier diagnostic for " ^ spelling) ~show:Fun.id
                "extension.reserved: identifiers beginning graded_generated_ or Graded_generated_ are reserved for the generated driver"
                ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
              check_eq ("reserved identifier " ^ spelling ^ " located") ~show:Fun.id spelling (Source.slice diagnostic.primary))
        ["let prove _ _ = Kernel.reflexivity graded_generated_connection [] (failwith \"x\")", "graded_generated_connection";
         "let () = Graded_generated_worker.Extension.register graded_generated_registry\nlet prove _ _ = failwith \"x\"",
         "Graded_generated_worker";
         "let prove = Graded_generated_0.prove", "Graded_generated_0"]);

  run "a declaration cannot be expressed in the worker protocol" (fun () ->
      let module_ = module_ "Example.Declare" "val prove : Extension.method_" {|
let prove connection _ =
  match Kernel.batch connection [Graded.Kernel_request.Declare (Graded.Kernel_request.User_axiom (Graded.Ident.of_string "evil", Graded.Kernel_request.Result {step = 0; item = 0}))] with
  | _ -> failwith "declared"
|} in
      match compile [module_] [binding module_ "prove"] with
      | Ok artifact -> Ml_compile.close artifact; check "declaration compiled" false
      | Error diagnostic ->
          check_eq "unbound declaration constructor" ~show:Fun.id "Graded.Kernel_request.Declare"
            (Source.slice diagnostic.primary));

  run "generation failures belong to their own command" (fun () ->
      let first = module_ "Example.First" "val value : int" "let value = 1" in
      let second = module_ "Example.Graded_generated_second" "val value : int" "let value = 2" in
      match compile [first; second] [] with
      | Ok artifact -> Ml_compile.close artifact; check "reserved module name rejected" false
      | Error diagnostic ->
          check_eq "reported in the offending command's document" ~show:Fun.id
            "file:///Example.Graded_generated_second.grd" (Source.uri diagnostic.primary.source);
          check_eq "reported at the offending module" ~show:Fun.id "val value : int} = {let value = 2"
            (Source.slice diagnostic.primary);
          check_eq "reason" ~show:Fun.id
            "OCaml module names beginning Graded_generated_ are reserved for generated bindings" diagnostic.message);

  run "a method bound to a value that is no name is refused at its command" (fun () ->
      let module_ = module_ "Example.Named" "val value : int" "let value = 1" in
      match compile [module_] [binding module_ "1value"] with
      | Ok artifact -> Ml_compile.close artifact; check "a value that is no name rejected" false
      | Error diagnostic ->
          check_eq "an extension compilation diagnostic" ~show:Fun.id "extension.compile"
            (Diagnostic.code_name diagnostic.code);
          check "the reason says it is no name" (contains diagnostic.message "is not a name"));

  run "interfaces restrict proof-method exports" (fun () ->
      let module_ = module_ "Example.Hidden" "val visible : int"
          "let visible = 1\nlet secret _connection goal = snd (List.hd goal.Extension.assumptions)" in
      let registration = Source.make ~uri:"file:///Example.Methods.grd" ~version:0 "method hidden = Example.Hidden.secret" in
      let binding = {(binding module_ "secret") with origin = Source.whole registration} in
      match compile [module_] [binding] with
      | Ok artifact -> Ml_compile.close artifact; check "private implementation value cannot become a method" false
      | Error diagnostic ->
          (* The generated driver refers to the method through the module's
             interface, so the compiler is what refuses it; the refusal is the
             registration's, in the author's terms. *)
          check_eq "private implementation value cannot become a method" ~show:Fun.id
            "extension.compile: method Example.method: the signature of ML block Example.Hidden does not export secret"
            ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
          check_eq "located at the registration" ~show:Fun.id "file:///Example.Methods.grd"
            (Source.uri diagnostic.primary.source));

  run "compilation control covers source scanning" (fun () ->
      let implementation = String.make 100_000 'a' in
      let text = "val value : int\n" ^ implementation in
      let source = Source.make ~uri:"memory:///controlled-ml" ~version:0 text in
      let interface = Source.range source 0 15 in
      let implementation = Source.range source 16 (String.length text) in
      let command = Ml_compile.Module {name = Ident.of_string "Controlled"; interface; implementation;
          visible = []; scope = Namespace.empty} in
      let config = Ml_compile.{compiler = "/this/compiler/does/not/exist"; includes = []; archives = []; dllpaths = []} in
      let calls = ref 0 in
      let cancelled () = incr calls; !calls >= 5 in
      check "cancellation interrupts preprocessing before the compiler runs"
        (try ignore (Ml_compile.compile ~cancelled ~deadline:(patient_deadline ()) config [command]); false
         with Process_run.Cancelled -> true);
      check "the cancellation callback was polled during scanning" (!calls >= 5);
      let calls = ref 0 in
      let broken () = incr calls; if !calls >= 5 then failwith "control callback failed" else false in
      check "callback exceptions propagate through preprocessing"
        (try ignore (Ml_compile.compile ~cancelled:broken ~deadline:(patient_deadline ()) config [command]); false
         with Failure message -> message = "control callback failed");
      check "an expired deadline is rejected before compiler startup"
        (match Ml_compile.compile ~deadline:(Deadline.after 0.) config [command] with
         | Error diagnostic -> diagnostic.message = "OCaml compilation timed out"
         | Ok artifact -> Ml_compile.close artifact; false));
  run "logical antiquotations import checked host references" (fun () ->
      let theory = Theory.publish initial (Ident.of_string "Example.truth") [Logic.truth] in
      let service = Kernel_service.create theory in
      let module_ = module_ "Example.Quoted" "val prove : Extension.method_" {|
let ty = @{type prop}

let term = @{term /* braces } stay inside the comment */ ⊤}

let theorem = @{thm Example.truth}

let bundle = @{thms Example . truth}

let prove connection _goal =
  if Kernel.render_type connection ty <> "prop" then failwith "wrong type";
  ignore (Kernel.render_term connection term);
  if List.length bundle <> 1 then failwith "wrong theorem bundle";
  theorem
|} in
      let artifact = compile [module_] [binding module_ "prove"] |> success in
      let references = Ml_compile.quotations artifact |> List.map (fun quote ->
          quote.Ml_compile.id,
          (Ml_antiquotation.resolve ~service ~theory quote.syntax |> success |> Ml_antiquotation.references)) in
      let quotations id = match List.assoc_opt id references with
        | Some references -> Ok references | None -> Error "unknown quotation" in
      Fun.protect ~finally:(fun () -> Ml_compile.close artifact) (fun () ->
          let start service = Extension_worker.start ~quotations ~deadline:(patient_deadline ()) ~service
              ~program:(Ml_compile.program artifact) ~arguments:[] () in
          let worker = start service in
          Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () ->
              advance_all worker;
              let theorem = Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker
                  (Ident.of_string "Example.method") (Tactics.mk_goal ~bound:World.intuitionistic Syntax.truth_term) in
              check "quoted theorem is checked in the host" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.truth_term));
          check_eq "compiled quotations cannot be used by another session" ~show:Fun.id
            "worker: OCaml initialiser raised reference.session: reference belongs to a different extension session"
            (match
               let worker = start (Kernel_service.create theory) in
               Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () -> advance_all worker)
             with
             | () -> "started"
             | exception Extension_worker.Error message -> "worker: " ^ message
             | exception Worker_process.Error message -> "process: " ^ message)));
  run "source stages interleave initialisation with proof calls" (fun () ->
      let counter = module_ "Example.Counter" "val calls : unit -> int val hit : Extension.method_" {|
let count = ref 0

let calls () = !count

let hit _connection goal =
  incr count;
  snd (List.hd goal.Extension.assumptions)
|} in
      let observer = module_ "Example.Observer" "val observe : Extension.method_" {|
let observed = Example.Counter.calls ()

let observe _connection goal =
  if observed <> 1 then failwith "initializer ran before the preceding proof";
  snd (List.hd goal.Extension.assumptions)
|} in
      let observer = { observer with visible = [counter.name] } in
      let hit = { (binding counter "hit") with name = Ident.of_string "Example.hit" } in
      let observe = { (binding observer "observe") with name = Ident.of_string "Example.observe" } in
      let artifact = Ml_compile.compile ~deadline:(patient_deadline ()) config
          [Module counter; Method hit; Module observer; Method observe] |> success in
      Fun.protect ~finally:(fun () -> Ml_compile.close artifact) (fun () ->
          let service = Kernel_service.create initial in
          let worker = Extension_worker.start ~deadline:(patient_deadline ()) ~service
              ~program:(Ml_compile.program artifact) ~arguments:[] () in
          Fun.protect ~finally:(fun () -> Extension_worker.close worker) (fun () ->
              let advance () = Extension_worker.advance ~deadline:(patient_deadline ()) worker in
              check "paused before first initializer" (Extension_worker.stage worker = Some 0);
              advance ();
              advance ();
              ignore (Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker hit.name (goal ()));
              check "observer has not initialised" (Extension_worker.stage worker = Some 2);
              advance ();
              advance ();
              let theorem = Extension_worker.prove ~arguments:[] ~deadline:(patient_deadline ()) worker observe.name (goal ()) in
              check "later initializer observed the preceding call" (Kernel.hypotheses theorem <> []);
              check "final method server" (Extension_worker.stage worker = None))));
  finish ()
