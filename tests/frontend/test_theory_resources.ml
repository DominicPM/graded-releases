(** Explicit proof requests configure source counters before checking starts. *)
open Graded
open Check

let source name text = Source.make ~uri:("memory:///" ^ name ^ ".grd") ~version:0 text
let document text = Theory_syntax.parse (source "Planning" ("theory Planning where\n" ^ text))
    |> Result.map_error Theory_syntax.summary |> success
let planned text = Theory_resources.source_steps ~control:(Search_control.start Search_control.default) (document text)
let default = Search_control.default.max_steps

let () =
  run "source allowances count parsed literal requests and saturate without overflow" (fun () ->
      check "ordinary proofs retain the existing default" (planned "lemma id: shows p ==> p by smt" = default);
      check "literal SAT work contributes while a conflict bound does not"
        (planned "lemma id: shows p ==> p by (sat (conflicts 7) (work 400))" = default + 400);
      check "SAT options contribute in either order"
        (planned "lemma id: shows p ==> p by (sat (work 500) (conflicts 8))" = default + 500);
      check "script combinators each retain their explicit lexical request"
        (planned "lemma id: shows p ==> p by (try (smt (work 100)); smt (work 200) | smt (work 300))"
         = default + 600);
      check "local claims and local method definitions participate in the same plan"
        (planned {|method bounded = (smt (work 300))
lemma id: shows p ==> p
proof -
  have h: p ==> p by (smt (work 100))
  show ?thesis by (smt (work 200))
qed
|} = default + 600);
      List.iter (fun option ->
          check "invalid options never grant additional work"
            (planned ("lemma id: shows p ==> p by (smt " ^ option ^ ")") = default))
        ["(work 0)"; "(work 2) (work 3)"; "(conflicts 5)"; "(work 99999999999999999999999999)"];
      List.iter (fun option ->
          check "invalid SAT options never grant additional work"
            (planned ("lemma id: shows p ==> p by (sat " ^ option ^ ")") = default))
        ["(work 0)"; "(work 2) (work 3)"; "(conflicts 5) (conflicts 6)"; "(fuel 5)";
         "(depth 5)"; "(work 99999999999999999999999999)"];
      check "a SAT conflict bound alone leaves the source allowance unchanged"
        (planned "lemma id: shows p ==> p by (sat (conflicts 999999))" = default);
      check "the largest representable literal cannot overflow the aggregate"
        (planned ("lemma id: shows p ==> p by (smt (work " ^ string_of_int max_int ^ "))")
         = Theory_resources.maximum_steps);
      check "separate requests saturate at the documented theory ceiling"
        (planned "lemma id: shows p ==> p by (smt (work 60000000); smt (work 60000000))"
         = Theory_resources.maximum_steps);
      check "mixed SMT and SAT word requests share the same saturation ceiling"
        (planned "lemma id: shows p ==> p by (smt (work 60000000); sat (work 60000000))"
         = Theory_resources.maximum_steps));
  run "each declaration that may search brings the default allowance" (fun () ->
      check "three lemmas bring three defaults"
        (planned "lemma a: shows p ==> p by smt\nlemma b: shows p ==> p by smt\nlemma c: shows p ==> p by smt"
         = 3 * default);
      check "a definition is checked, and may search, as a lemma is"
        (planned "def one : ℕ where one = Suc Zero\nlemma a: shows p ==> p by smt" = 2 * default);
      check "imports, headings and method definitions bring nothing"
        (planned "import Prelude.Num\nsection Laws\nmethod bounded = (smt (work 300))\nlemma a: shows p ==> p by bounded"
         = default + 300);
      check "a theory with nothing to search still has one default" (planned "section Empty" = default);
      check "requests add to the declarations' defaults"
        (planned "lemma a: shows p ==> p by smt\nlemma b: shows p ==> p by (smt (work 400))" = 2 * default + 400);
      check "many declarations saturate at the theory ceiling"
        (planned (String.concat "\n" (List.init 101 (fun index -> Printf.sprintf "lemma l%d: shows p ==> p by smt" index)))
         = Theory_resources.maximum_steps));
  run "every method's explicit work request counts, read as the method reads it" (fun () ->
      List.iter (fun (call, work) ->
          check ("a request counts: " ^ call) (planned ("lemma id: shows p ==> p by " ^ call) = default + work))
        ["(compute (limit 400))", 400; "(certify (limit 300) checker)", 300; "(certify (work 4) checker)", 4;
         "(certify (work 40) (limit 300) checker)", 340; "(simp (no_asm) (work 500))", 500;
         "(auto (steps 70) (depth 3))", 70; "(best (nodes 90))", 90; "(resolution (steps 20) (nodes 30))", 50];
      List.iter (fun call ->
          check ("an option the method refuses grants nothing: " ^ call)
            (planned ("lemma id: shows p ==> p by " ^ call) = default))
        ["(compute (limit 1) (limit 2))"; "(compute (fuel 3))"; "(compute (work 4))"; "(certify (work 0) checker)";
         "(certify (work 1) (work 2) checker)"; "(simp (work 0))";
         "(auto (nodes 5))"; "(auto (depth 9))"; "(best (nodes 0))"; "(blast (steps 6))"]);
  run "ordinary source loading honours declared work with normal accounting and publication" (fun () ->
      let base = Foundation.create (Bootstrap.create ()) in
      let body ?(statement = "p ==> p") name option =
        "theory " ^ name ^ " where\nlemma identity: shows " ^ statement ^ " by " ^ option ^ "\n" in
      let load ?statement ?(request = "(smt (work 2000000))") jobs declared =
        let root = if declared then "Client" else "Undeclared" in
        let read name = match Theory_name.to_string name with
          | "First" | "Second" as name when declared ->
              Ok (source name (body ?statement name request))
          | "Client" when declared ->
              Ok (source "Client" "theory Client where\nimport First\nimport Second\nlemma identity: shows p ==> p by smt\n")
          | "Undeclared" when not declared -> Ok (source "Undeclared" (body "Undeclared" "smt"))
          | _ -> Error "missing" in
        let backend = Theory_document.backend (fun control _ _ document ->
            if Theory_name.to_string document.Theory_syntax.name <> "Client" then
              for _ = 1 to default + 100_000 do Search_control.step control done;
            Ok None) in
        let accounted = ref 0 in
        let result = Theory_loader.load ~jobs ~backend ~on_steps:(fun steps -> accounted := !accounted + steps)
            (Theory_loader.create base) ~read (Theory_name.of_string root) in
        result, !accounted in
      check "no annotation silently increases the source default"
        (match load 1 false with
         | Error diagnostic, _ -> diagnostic.exhausted
         | Ok _, _ -> false
         | exception Search_control.Resource_limit _ -> true);
      List.iter (fun jobs ->
          let result, accounted = load jobs true in
          let _, entry = success result in
          let theorem = List.hd (Theory.fact entry.Theory_loader.theory (Ident.of_string "Client.identity")).theorems in
          check "the actual source result is a closed kernel theorem" (closed_constructive theorem);
          check "declared work remains visible to source step accounting" (accounted > 2 * default)) [1; 2];
      check "a computation's explicit limit is declared work too"
        (match load ~statement:"(λq. q) ⊤" ~request:"(compute (limit 2000000))" 1 true with
         | Ok _, accounted -> accounted > 2 * default
         | Error _, _ -> false));
  run "planning preserves cancellation and ancestor hard work budgets" (fun () ->
      let document = document "lemma id: shows p ==> p by (smt (work 10000000))" in
      let stopped = ref false in
      let control = Search_control.start {Search_control.default with cancelled = (fun () -> !stopped)} in
      stopped := true;
      check "the existing caller cancellation reaches the planner"
        (match Theory_resources.source_steps ~control document with
         | _ -> false | exception Search_control.Cancelled -> true);
      check "a declared soft allowance cannot replenish a hard work ancestor"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
             Theory_resources.source_steps ~control:(Search_control.start Search_control.default) document) with
         | _ -> false | exception Work_budget.Exhausted -> true));
  finish ()
