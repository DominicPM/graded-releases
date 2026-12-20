(** Quotation of symbolic source words and checked counterexample replay. *)
open Graded
open Check
open Kernel

let imports = ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra";
  "Arithmetic.Natural.Basic";
  "Arithmetic.Natural.Division";
  "Data.Word.Bitwise"; "Data.Word.Division"; "Data.Word.Ring"; "Data.Word.Shift"; "Data.Word.Type";
  "Logic.SMT.BitVector.Compilation.Counterexamples"; "Sets.Finite.Dimension"]
module Fixture = Fixture.Make (struct let theories = imports end)
let client_source = "theory WordProfileClient where\n" ^
  String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)
let exercise () =
  let theory = (success (check_document Fixture.theory client_source)).theory in
  let signature = Theory.signature theory in
  let parse text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text in
  let environment control =
    let algebra = Theory.algebra theory ~control ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory))) in
    Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra in
  let entry = match Reflection_registry.find (Theory.reflections theory)
      (Ident.of_string "Logic.SMT.BitVector.Compilation.Counterexamples.words") with
    | Some entry -> entry
    | None -> failwith "the actual canonical Counterexamples.words profile is missing" in
  let () = Printf.eprintf "profile equations: %d\n%!" (List.length entry.Reflection_registry.equations) in
  let target text =
    let w = parse text in
    Tactics.{ctx = free_variables w; asl = []; ambient = []; w; bound = World.intuitionistic} in
  let descriptor ?(entry = entry) control goal =
    let left, _ = Syntax.destruct_equation goal.Tactics.w in
    let theta = Syntax.type_match entry.carrier (type_of left) [] in
    Reflective_bitvectors.create ~instantiation:theta ~control ~signature entry in
  let clone ?origin ?(terms = entry.terms) ?(facts = entry.facts) ?(equations = entry.equations) () =
    Reflection_registry.entry ?origin ~equations signature ~name:entry.name
      ~handler:entry.handler ~carrier:entry.carrier ~checker:entry.checker
      ~interpretation:entry.interpretation ~soundness:entry.soundness ~terms ~facts () in
  run "descriptor admission drops source origins and retains only logical evidence" (fun () ->
    let weak = Weak.create 1 in
    let prepare () =
      let source = Source.make ~uri:"memory:///DiscardedProfile.grd" ~version:0 (String.make 2_000_000 'x') in
      Weak.set weak 0 (Some source);
      let entry = clone ~origin:(Source.whole source) () in
      let control = Search_control.start Search_control.default in
      descriptor ~entry control (target "(x : word 2) = x") in
    let retained = prepare () in
    Gc.full_major (); Gc.full_major ();
    check "a retained descriptor does not pin its source registration snapshot" (Weak.get weak 0 = None);
    ignore (Sys.opaque_identity retained));
  run "quotation shares inputs and proposes finite expanded compilation bounds" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "(((x : word 2) + y) AND 1) = ((x XOR y) AND 1)" in
    let descriptor = descriptor control goal in
    let environment = environment control in
    (match Reflective_bitvectors.quote environment descriptor goal with
     | Error message -> failwith message
     | Ok quotation ->
       check "source occurrences share two input blocks" (List.length quotation.leaves = 2);
       check "the actual source width is proved" (quotation.width = 2));
    check "expanded visits include repeated literal occurrences and input admission"
      (Result.is_error (Reflective_bitvectors.quote
        ~limits:{Reflective_bitvectors.default_limits with nodes = 12} environment descriptor goal));
    check "an actual width above the caller's bound refuses before search"
      (Result.is_error (Reflective_bitvectors.quote
        ~limits:{Reflective_bitvectors.default_limits with width = 1} environment descriptor goal)));
  run "quotation collects focused word equations into one system query" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal_equation = parse "(x : word 2) = z"
    and premise_one = parse "(x : word 2) = y"
    and premise_two = parse "(y : word 2) = z"
    and unrelated = parse "(n : ℕ) = n" in
    let context = free_variables (Syntax.make_conjunction (goal_equation,
        Syntax.make_conjunction (premise_one,
          Syntax.make_conjunction (premise_two, unrelated)))) in
    let goal = Tactics.{ctx = context;
        asl = ["first", Kernel.assume ~context:(Context.of_terms context) premise_one;
          "unrelated", Kernel.assume ~context:(Context.of_terms context) unrelated;
          "second", Kernel.assume ~context:(Context.of_terms context) premise_two];
        ambient = []; w = goal_equation; bound = World.intuitionistic} in
    let descriptor = descriptor control goal in
    let quotation = match Reflective_bitvectors.quote (environment control) descriptor goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "only the two same-carrier equations become system premises"
      (List.length quotation.premises = 2);
    check "the premise and conclusion terms share three source input blocks"
      (List.length quotation.leaves = 3);
    check "a nonempty premise set selects the generated equation-system compiler"
      (match quotation.native_query with
       | Reflective_bitvectors.System_query {premises; _} -> List.length premises = 2
       | Reflective_bitvectors.Equality_query _ | Reflective_bitvectors.Zero_query _ -> false);
    let proof = match Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
        Reflective_bitvectors.prove (environment control) descriptor goal) with
      | Ok proof -> proof | Error message -> failwith message in
    check "kernel replay transports the compiled system back to the exact word goal"
      (grade proof = World.intuitionistic && Kernel.alpha_equal (conclusion proof) goal.w));
  run "computed bindings follow inputs discovered on either side of the goal" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "(((x : word 2) + y) AND ((x + y) OR z)) = w" in
    let profile = descriptor control goal in
    let quotation = match Reflective_bitvectors.quote (environment control) profile goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    let operation, fields = Syntax.strip_applications quotation.left in
    check "a repeated scalar sum becomes one lexical binding"
      (Kernel.alpha_equal operation (Reflection_registry.term entry "binding") && List.length fields = 2);
    let first, body = match fields with [first; body] -> first, body | _ -> failwith "missing lexical fields" in
    let _, inputs = Syntax.strip_applications first in
    let left, right = match inputs with [left; right] -> left, right | _ -> failwith "missing scalar inputs" in
    let _, consumers = Syntax.strip_applications body in
    let bound, joined = match consumers with [bound; joined] -> bound, joined | _ -> failwith "missing bound consumers" in
    let _, joined = Syntax.strip_applications joined in
    let reused, remaining = match joined with [reused; remaining] -> reused, remaining | _ -> failwith "missing late input" in
    check "all four actual source words are indexed before internal bindings"
      (List.length quotation.leaves = 4 && Kernel.alpha_equal bound reused
       && List.for_all (fun input -> not (Kernel.alpha_equal bound input))
            [left; right; remaining; quotation.right]));
  run "nested sharing respects tight syntax depth without changing the default" (fun () ->
    let rec balanced = function
      | [value] -> value
      | [] -> assert false
      | values ->
          let half = List.length values / 2 in
          let left = List.filteri (fun index _ -> index < half) values
          and right = List.filteri (fun index _ -> index >= half) values in
          "(" ^ balanced left ^ " OR " ^ balanced right ^ ")" in
    let branches = List.init 32 (fun amount ->
        Printf.sprintf "((x << %d) AND (x << %d))" amount amount) in
    let goal = target (balanced branches ^ " = (x : word 2)") in
    let control = Search_control.start Search_control.default in
    let descriptor = descriptor control goal and environment = environment control in
    check "ordinary bounded sharing remains available"
      (Result.is_ok (Reflective_bitvectors.quote environment descriptor goal));
    let limits = Reflective_bitvectors.default_limits in
    let limits = {limits with syntax = {limits.syntax with depth = 32}} in
    check "nested bindings cannot hide their expanded depth behind a shared DAG"
      (match Reflective_bitvectors.quote ~limits environment descriptor goal with
       | Error message -> contains message "depth" | Ok _ -> false));
  run "quotation preserves request failures and cancellation" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "(x : word 2) = x" in
    let descriptor = descriptor control goal in
    let make_environment = environment in
    let environment = make_environment control in
    let fault = Failure "word dictionary callback fault" in
    let faulty = {environment with Computation.algebra =
        {environment.algebra with resolve = (fun ~scope:_ _ -> raise fault)}} in
    check "foreign callback failure identity is unchanged"
      (match Reflective_bitvectors.quote faulty descriptor goal with
       | _ -> false | exception error -> error == fault);
    let cancelled = ref false in
    let request = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
    let environment = make_environment request in
    cancelled := true;
    check "cancellation never becomes a fragment refusal"
      (match Reflective_bitvectors.quote environment descriptor goal with
       | _ -> false | exception Search_control.Cancelled -> true);
    let environment = make_environment control in
    check "an enclosing caller allowance is not a local unsupported result"
      (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () ->
           Reflective_bitvectors.quote environment descriptor goal) with
       | _ -> false | exception Work_budget.Exhausted -> true);
    let tiny = {Reflective_bitvectors.default_limits with work = 1} in
    let limited action = match action () with
      | _ -> false
      | exception Search_control.Resource_limit message -> contains message "invocation work allowance" in
    check "a private quotation allowance is a resource failure, not an unsupported fragment"
      (limited (fun () -> Reflective_bitvectors.quote ~limits:tiny environment descriptor goal));
    check "the proof entry cannot hide private exhaustion as an ordinary refusal"
      (limited (fun () -> Reflective_bitvectors.prove ~limits:tiny environment descriptor goal));
    check "both failed scopes restore their work counters" (not (Work_budget.active ()));
    check "a fresh invocation does not inherit the exhausted private counter"
      (Result.is_ok (Reflective_bitvectors.quote environment descriptor goal)));
  run "logical shifts retain their closed scalar amount and input sharing" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "(((x : word 8) >> 4) << 4) = (x AND 240)" in
    let profile = descriptor control goal in
    let quotation = match Reflective_bitvectors.quote (environment control) profile goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "two rewirings retain one original byte input" (List.length quotation.leaves = 1);
    let symbolic = target "((x : word 8) << k) = x" in
    check "symbolic scalar amounts do not become independent source-word leaves"
      (match Reflective_bitvectors.quote (environment control) profile symbolic with
       | Error message -> contains message "closed natural amount" | Ok _ -> false));
  run "symbolic shifts retain each operand's independent checked width" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "((x : word 64) << unsigned (amount : word 6)) = x" in
    let profile = descriptor control goal in
    let quotation = match Reflective_bitvectors.quote (environment control) profile goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "the data and amount leaves retain their heterogeneous dimensions"
      (quotation.leaf_widths = [64; 6]);
    check "barrel allocation charges one filler and one data-width stage per amount bit"
      (quotation.wire_bound = 519 && quotation.node_bound = 7);
    let masked = target "((x : word 32) << (unsigned (amount : word 8) mod 2 ^ 5)) = x" in
    let profile = descriptor control masked in
    let quotation = match Reflective_bitvectors.quote (environment control) profile masked with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "a masked shift charges only the selected low amount bits"
      (quotation.leaf_widths = [32; 8] && quotation.wire_bound = 233);
    let negated = target "((x : word 64) << unsigned (-(amount : word 6))) = x" in
    let profile = descriptor control negated in
    let quotation = match Reflective_bitvectors.quote (environment control) profile negated with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "generic checked reductions remain available inside a heterogeneous amount word"
      (quotation.leaf_widths = [64; 6] && quotation.wire_bound = 544);
    let oversized = target "((x : word 8) << unsigned (amount : word 300)) = x" in
    let profile = descriptor control oversized in
    check "the per-leaf width limit applies to an independently typed amount word"
      (match Reflective_bitvectors.quote (environment control) profile oversized with
       | Error message -> contains message "width exceeds" | Ok _ -> false));
  run "symbolic shift reconstruction uses its explicit work allowance" (fun () ->
    let control = Search_control.start {Search_control.default with max_steps = 2_000_000} in
    let premise = parse "(amount : word 6) = 13"
    and target_equation = parse "((1 : word 64) << unsigned (amount : word 6)) = 8192" in
    let context = free_variables (Syntax.make_conjunction (premise, target_equation)) in
    let goal = Tactics.{ctx = context; asl = ["amount", Kernel.assume ~context:(Context.of_terms context) premise];
        ambient = []; w = target_equation; bound = World.intuitionistic} in
    let profile = descriptor control goal in
    let limits = {Reflective_bitvectors.default_limits with work = 1_100_000} in
    check "the invocation allowance, not a stale local simplifier cap, stops reconstruction"
      (match Reflective_bitvectors.prove ~limits (environment control) profile goal with
       | _ -> false
       | exception Search_control.Resource_limit message ->
           (* The refusal may go on to name what the computation could not
              unfold. *)
           String.starts_with ~prefix:"bitvector reflection: checked reconstruction exceeds the invocation work allowance"
             message));
  run "multiplication quotation accounts for every checked shift-and-add stage" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "((x : word 4) ⋅ y) = (y ⋅ x)" in
    let descriptor = descriptor control goal in
    let quotation = match Reflective_bitvectors.quote (environment control) descriptor goal with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "both products share their two source inputs" (quotation.leaf_widths = [4; 4]);
    check "each product charges one filler and four mux-plus-ripple stages"
      (quotation.wire_bound = 118 && quotation.node_bound = 9));
  run "division quotation charges complete quotient and remainder circuits" (fun () ->
    let control = Search_control.start Search_control.default in
    let unsigned = target "((x : word 4) div y) = (x mod y)" in
    let unsigned_descriptor = descriptor control unsigned in
    let quotation = match Reflective_bitvectors.quote (environment control) unsigned_descriptor unsigned with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "unsigned quotient and remainder share their two source inputs"
      (quotation.leaf_widths = [4; 4]);
    check "each unsigned operation charges its complete full-width witness circuit"
      (quotation.wire_bound = 460 && quotation.node_bound = 9);
    let signed = target "signed_divide (x : word 4) y = signed_remainder x y" in
    let signed_descriptor = descriptor control signed in
    let quotation = match Reflective_bitvectors.quote (environment control) signed_descriptor signed with
      | Ok quotation -> quotation | Error message -> failwith message in
    check "signed quotient and remainder share their two source inputs"
      (quotation.leaf_widths = [4; 4]);
    check "each signed operation also charges four conditional-negation groups"
      (quotation.wire_bound = 594 && quotation.node_bound = 9));
  run "same-typed shift opcodes cannot change the quoted source operation" (fun () ->
    let terms = List.map (fun (name, value) -> name,
        if name = "shift_left" then Reflection_registry.term entry "shift_right" else value) entry.terms in
    let control = Search_control.start Search_control.default in
    check "the exact checked semantic case rejects a left/right substitution"
      (match descriptor ~entry:(clone ~terms ()) control (target "((x : word 8) << 1) = x") with
       | _ -> false | exception Reflective_bitvectors.Refused _ -> true));
  run "irrelevant over-arity semantic packets do not amplify binder storage" (fun () ->
    let role name = Reflection_registry.term entry name in
    let _, ast_type = Syntax.destruct_function_type (type_of (role "variable")) in
    let environment = make_variable ("case_environment", type_of (role "words_nil"))
    and left = make_variable ("case_left", ast_type) and right = make_variable ("case_right", ast_type) in
    let value = Syntax.make_applications (role "semantics", [environment;
        Syntax.make_applications (role "addition", [left; right])]) in
    let simple = reflexivity value in
    let repeated = ref simple in
    for _ = 1 to 8 do repeated := Logic.conj !repeated !repeated done;
    let variables = List.init 25 (fun index -> make_variable ("unused_case_" ^ string_of_int index, type_of (parse "True")))
        @ [environment; left; right] in
    let rec semantic value =
      let _, body = Syntax.strip_forall value in
      if Syntax.is_conjunction body then
        let left, right = Syntax.destruct_conjunction body in semantic left || semantic right
      else if Syntax.is_equation body then
        let left, _ = Syntax.destruct_equation body in
        Kernel.alpha_equal (fst (Syntax.strip_applications left)) (role "semantics")
      else false in
    let remaining = List.filter (fun proof -> not (semantic (conclusion proof))) entry.equations in
    let small = clone ~equations:(Logic.generalise_list variables simple :: remaining) ()
    and large = clone ~equations:(Logic.generalise_list variables !repeated :: remaining) () in
    let allocations profile =
      let control = Search_control.start Search_control.default in
      let before = Gc.allocated_bytes () in
      let refused = match descriptor ~entry:profile control (target "(x : word 2) = x") with
        | _ -> false | exception Reflective_bitvectors.Refused _ -> true in
      let allocated = Gc.allocated_bytes () -. before in
      check "over-arity cases do not supply a usable operation binding" refused;
      allocated in
    let small = allocations small and large = allocations large in
    check "an irrelevant conjunct tree does not copy its enclosing binder prefix"
      (large < small +. 131072.));
  run "source law grades cannot silently raise the requested world" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "(x : word 2) = x" in
    let facts = List.map (fun (name, theorem) ->
        name, if name = "embed_operations" then lift World.classical theorem else theorem) entry.facts in
    let descriptor = descriptor ~entry:(clone ~facts ()) control goal in
    check "a classical operation law cannot be admitted to an intuitionistic goal"
      (match Reflective_bitvectors.quote (environment control) descriptor goal with
       | _ -> false | exception Refusal.Refused message -> Tactics.is_grade_refusal message));
  run "foreign signatures and missing vocabulary fail before quotation" (fun () ->
    let other = Foundation.create (Bootstrap.create ()) |> Theory.signature in
    let control = Search_control.start Search_control.default in
    refused_with "a same-service profile cannot cross a foreign nominal signature"
      "reflection interface: the carrier is foreign to this signature"
      (fun () -> Reflective_bitvectors.create ~control ~signature:other entry);
    let incomplete = clone ~terms:(List.remove_assoc "variable" entry.terms) () in
    check "a typed checker cannot replace an absent quotation constructor"
      (match descriptor ~entry:incomplete control (target "(x : word 2) = x") with
       | _ -> false | exception Reflective_bitvectors.Refused _ -> true);
    List.iter (fun fault ->
      let fail = ref false in
      let request = Search_control.start {Search_control.default with cancelled = (fun () -> if !fail then raise fault else false)} in
      fail := true;
      check "descriptor admission preserves foreign control exception identity"
        (match Reflective_bitvectors.create ~control:request ~signature entry with
         | _ -> false | exception error -> error == fault))
      [Failure "word descriptor control fault"; Reflective_bitvectors.Refused "foreign descriptor callback";
       Quotation_bounds.Limit_exceeded "foreign descriptor quota callback"];
    let fault = Quotation_bounds.Limit_exceeded "foreign enclosing work callback" in
    check "admission cannot relabel an enclosing caller quota exception"
      (match Work_budget.with_limit ~steps:100 ~poll:(fun () -> raise fault)
          (fun () -> Reflective_bitvectors.create ~control ~signature entry) with
       | _ -> false | exception error -> error == fault));

  run "semantic contracts are checked before compiling a source query" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "((x : word 2) + y) = (x + y)" in
    let wrong_facts = List.map (fun (name, theorem) -> name,
        if name = "refutation_sound" then Reflection_registry.fact entry "embed_inverse" else theorem) entry.facts in
    check "a well-typed unrelated theorem cannot stand for compilation soundness"
      (match Work_budget.with_limit ~steps:100_000 ~poll:ignore (fun () ->
           descriptor ~entry:(clone ~facts:wrong_facts ()) control goal) with
       | _ -> false
       | exception Reflective_bitvectors.Refused message -> contains message "semantic contract");
    let atom = Reflection_registry.term entry "valuation_atom" in
    let valuation_type, _ = Syntax.destruct_function_type (Kernel.type_of atom) in
    let valuation = Kernel.make_variable ("malicious_valuation", valuation_type)
    and index = Kernel.make_variable ("malicious_index", Syntax.nat_type) in
    let wrong_atom = Kernel.make_abstraction (valuation, Kernel.make_abstraction (index,
        Syntax.make_negation (Matching.beta_norm (Syntax.make_applications (atom, [valuation; index]))))) in
    let terms = ("valuation_atom", wrong_atom) :: List.remove_assoc "valuation_atom" entry.terms in
    check "a same-typed reversed semantic atom cannot change CNF polarity"
      (match descriptor ~entry:(clone ~terms ()) control goal with
       | _ -> false | exception Refusal.Refused message -> contains message "semantic equation"));
  run "arithmetic reductions are admitted at their actual source operations" (fun () ->
    let control = Search_control.start Search_control.default in
    let wrong = List.hd (Theory.fact theory (Ident.of_string "Data.Word.Bitwise.subtract_complement")).theorems in
    let facts = ("source_reductions", wrong) :: List.remove_assoc "source_reductions" entry.facts in
    check "a subtraction theorem cannot stand for negation at the same carrier"
      (match descriptor ~entry:(clone ~facts ()) control (target "(x : word 2) = x") with
       | _ -> false | exception Reflective_bitvectors.Refused message -> contains message "negate operation"));
  run "direct subtraction keeps a smaller exact clause problem" (fun () ->
    let size statement =
      let control = Search_control.start Search_control.default in
      let goal = target statement in
      Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
        let descriptor = descriptor control goal in
        let quotation = match Reflective_bitvectors.quote (environment control) descriptor goal with
          | Ok quotation -> quotation | Error message -> failwith message in
        let prepared = Reflective_bitvectors.prepare (environment control) descriptor quotation goal in
        let problem = Reflective_bitvectors.problem prepared in
        List.length problem.Graded_solvers.Smt_engine.Logic.Propositional.SAT.Problem.clause_list,
        Option.get (Graded_rational.natural_index problem.variable_count)) in
    let direct_clauses, direct_atoms = size "((x : word 2) - y) = 0"
    and lowered_clauses, lowered_atoms = size "((x : word 2) + (NOT y + 1)) = 0" in
    Printf.eprintf "subtraction clauses: %d direct, %d lowered; atoms: %d direct, %d lowered\n%!"
      direct_clauses lowered_clauses direct_atoms lowered_atoms;
    check "one true-carry adder removes clauses and auxiliary atoms"
      (direct_clauses < lowered_clauses && direct_atoms < lowered_atoms));
  run "a same-typed sum opcode cannot replace subtraction" (fun () ->
    let control = Search_control.start Search_control.default in
    let terms = List.map (fun (name, value) -> name,
        if name = "subtraction" then Reflection_registry.term entry "addition" else value) entry.terms in
    check "the admitted difference law must match the exact subtraction semantic case"
      (match descriptor ~entry:(clone ~terms ()) control (target "((x : word 2) - y) = x + y") with
       | _ -> false | exception Reflective_bitvectors.Refused message -> contains message "checked backend-operation case"));
  run "lexical binding admission checks its actual evaluation equation" (fun () ->
    let control = Search_control.start Search_control.default in
    let terms = List.map (fun (name, value) -> name,
        if name = "binding" then Reflection_registry.term entry "addition" else value) entry.terms in
    check "another binary constructor cannot stand for a lexical binder"
      (match descriptor ~entry:(clone ~terms ()) control (target "(x : word 2) = x") with
       | _ -> false | exception Reflective_bitvectors.Refused message -> contains message "lexical semantic case");
    let binding = Matching.eta_norm (Reflection_registry.term entry "binding")
    and semantics = Matching.eta_norm (Reflection_registry.term entry "semantics") in
    let contains_operation operation theorem = is_free_in operation (conclusion theorem) in
    let equations = List.concat_map (fun theorem ->
        if contains_operation binding theorem && contains_operation semantics theorem then
          let variables, specialised = Logic.specialise_all_variables [] theorem in
          [Logic.conjuncts specialised
           |> List.filter (fun clause -> not (contains_operation binding clause))
           |> Logic.list_conj
           |> Logic.generalise_list variables]
        else [theorem]) entry.equations in
    check "the negative fixture retains its bounded equation packet"
      (List.length equations = List.length entry.equations);
    check "missing lexical computation evidence is refused before compilation"
      (match descriptor ~entry:(clone ~equations ()) control (target "(x : word 2) = x") with
       | _ -> false | exception Reflective_bitvectors.Refused message -> contains message "lexical semantic case"));
  run "symbolic modular addition and a low-bit mask use the checked compiler" (fun () ->
    let work = ref 0 in
    let control = Search_control.start Search_control.default in
    let goal = target "(((x : word 2) + y) AND 1) = ((x XOR y) AND 1)" in
    let environment = environment control in
    let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:128
        Proof_trace.Engine "ordinary symbolic word" (fun () ->
          Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> incr work; Proof_trace.work 1) (fun () ->
            let descriptor = descriptor control goal in
            Reflective_bitvectors.prove environment descriptor goal)) in
    Printf.eprintf "complete invocation work: %d\n%!" !work;
    let rec total_work span = span.Proof_trace.work + List.fold_left (fun total child -> total + total_work child) 0 span.children in
    let rec phase_work span =
      if String.starts_with ~prefix:"bitvector " span.Proof_trace.label then
        Printf.eprintf "%s work: %d\n%!" span.label (total_work span);
      List.iter phase_work span.children in
    phase_work report.root;
    let rec entered label span = span.Proof_trace.label = label || List.exists (entered label) span.children in
    match result with
    | Error (error, _) ->
        let remaining = ref 24 in
        let rec diagnostic depth span =
          if !remaining > 0 && depth < 12 then begin
            decr remaining;
            let detail = try span.Proof_trace.detail () with _ -> "<unavailable>" in
            Printf.eprintf "%s%s [%d]: %s\n%!" (String.make depth ' ') span.label (total_work span)
              (String.sub detail 0 (min 240 (String.length detail)));
            List.iter (diagnostic (depth + 1))
              (List.sort (fun left right -> Int.compare (total_work right) (total_work left)) span.children)
          end in
        diagnostic 0 report.root;
        failwith ("ordinary Word replay: " ^ Printexc.to_string error)
    | Ok (Error message) -> failwith message
    | Ok (Ok proof) ->
      check "kernel replay certifies exactly the ordinary word goal" (Kernel.alpha_equal (conclusion proof) goal.w);
      check "proof uses intuitionistic source evidence" (grade proof = World.intuitionistic);
      check "the dedicated native backend actually ran" (entered "bitvector native SAT" report.root);
      check "the native answer was independently reconstructed" (entered "bitvector kernel replay" report.root))
;
  run "a false ordinary equation is rejected by the native candidate model" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target "((x : word 2) + y) = (x XOR y)" in
    let environment = environment control in
    let result = Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
        let descriptor = descriptor control goal in
        Reflective_bitvectors.prove environment descriptor goal) in
    check "a symbolic carry counterexample cannot produce a theorem"
      (match result with Error message -> contains message "candidate model" | Ok _ -> false));
  List.iter (fun (name, statement) -> run name (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target statement in
    let work = ref 0 in
    let result, report = Proof_trace.record ~level:Proof_trace.Spans ~max_nodes:128
        Proof_trace.Engine name (fun () ->
          Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> incr work) (fun () ->
            Reflective_bitvectors.prove (environment control) (descriptor control goal) goal)) in
    Printf.eprintf "%s work: %d\n%!" name !work;
    let rec entered label span = span.Proof_trace.label = label || List.exists (entered label) span.children in
    let proof = match result with
      | Ok (Ok proof) -> proof
      | Ok (Error message) -> failwith message
      | Error (error, _) ->
          let rec work span = span.Proof_trace.work + List.fold_left (fun n child -> n + work child) 0 span.children in
          let remaining = ref 24 in
          let rec diagnostic span =
            if !remaining > 0 then begin
              decr remaining;
              Printf.eprintf "%s work: %d\n%!" span.Proof_trace.label (work span);
              List.iter diagnostic (List.sort (fun left right -> Int.compare (work right) (work left)) span.children)
            end in
          diagnostic report.root;
          raise error in
    check "the original arithmetic goal is reconstructed at I"
      (grade proof = World.intuitionistic && Kernel.alpha_equal (conclusion proof) goal.w);
    check "the compiled proposal reaches native search and kernel replay"
      (entered "bitvector native SAT" report.root && entered "bitvector kernel clausal refutation" report.root)))
    ["modular negation preserves the low bit", "((-(x : word 2)) AND 1) = (x AND 1)";
     "modular subtraction reconstructs low-bit parity", "(((x : word 2) - y) AND 1) = ((x XOR y) AND 1)";
     "a shared scalar sum feeds both Boolean consumers",
       "((((x : word 2) + y) OR ((x + y) << 1)) AND 1) = ((x XOR y) AND 1)";
     "logical shifts split and recombine a byte", "((x : word 8) AND 15) OR ((x >> 4) << 4) = x";
     "an oversized logical shift fills every bit with zero", "((x : word 8) >> 1000000000000000000000) = 0"];
  List.iter (fun statement -> run "false modular arithmetic retains a native counterexample" (fun () ->
    let control = Search_control.start Search_control.default in
    let goal = target statement in
    let result = Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
        Reflective_bitvectors.prove (environment control) (descriptor control goal) goal) in
    check "a carry or negation counterexample supplies no proof"
      (match result with Error message -> contains message "candidate model" | Ok _ -> false)))
    ["-(x : word 2) = x"; "((x : word 2) - y) = (x XOR y)";
     "((((x : word 2) + y) OR ((x + y) << 1)) AND 1) = ((x XOR y) AND 2)";
     "((x : word 8) AND 15) OR ((x >> 5) << 4) = x"];
  run "a well-typed wrong opcode cannot transfer a wire theorem to the source goal" (fun () ->
    let wrong_terms = List.map (fun (name, value) ->
        name, if name = "addition" then Reflection_registry.term entry "exclusive_disjunction" else value) entry.terms in
    let wrong = clone ~terms:wrong_terms () in
    let control = Search_control.start Search_control.default in
    let goal = target "((x : word 2) + y) = (x XOR y)" in
    check "checked semantic cases reject the wrong binding before native search"
      (match Work_budget.with_limit ~steps:100_000 ~poll:ignore (fun () ->
           descriptor ~entry:wrong control goal) with
       | _ -> false
       | exception Reflective_bitvectors.Refused message -> contains message "checked backend-operation case"));
  run "a checked wire certificate cannot be paired with another source goal" (fun () ->
    let module Engine = Graded_solvers.Smt_engine in
    let module Engine_answer = Engine.Logic.Propositional.SAT.Certify in
    let control = Search_control.start Search_control.default in
    let environment = environment control in
    let original = target "((x : word 1) AND y) = (y AND x)" in
    let descriptor = descriptor control original in
    let quotation = match Reflective_bitvectors.quote environment descriptor original with
      | Ok quotation -> quotation | Error message -> failwith message in
    let wrong = {original with Tactics.w = Syntax.make_equation
        (List.nth quotation.leaves 0, List.nth quotation.leaves 1)} in
    let prepared, certificate = Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
      let prepared = Reflective_bitvectors.prepare environment descriptor quotation original in
      (* The native producer must use the exact checked projection's numbering;
         its certificate still grants no source-level equality by itself. *)
      let certificate = Solver_control.with_charge
          ~charge:(fun steps -> Work_budget.charge steps; Search_control.charge control steps) (fun () ->
            match Engine.solve (Graded_rational.natural_of_small 1000) (Reflective_bitvectors.problem prepared) with
            | Engine_answer.Unsat certificate -> Clausal_refutation.Trimmed certificate
            | Engine_answer.Sat _ | Engine_answer.Unknown -> failwith "the untrusted producer supplied no test certificate") in
      check "valid kernel refutation evidence still needs the exact actual source interpretation"
        (match Reflective_bitvectors.reconstruct environment prepared ~certificate wrong with
         | _ -> false
         | exception Reflective_bitvectors.Refused message -> contains message "semantic guard");
      check "an explicit reconstruction rewrite limit reaches source transport"
        (match Reflective_bitvectors.reconstruct ~limit:1 environment prepared ~certificate original with
         | _ -> false
         | exception Search_control.Resource_limit message ->
             contains message "more than 1 certified rewrites");
      prepared, certificate) in
    let fault = Failure "compute: a caller diagnostic fault is not a semantic refusal" in
    let faulty = {environment with Computation.definitions = (fun _ -> raise fault)} in
    check "a similarly spelled callback failure survives the semantic-refusal boundary"
      (match Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
           Reflective_bitvectors.reconstruct faulty prepared ~certificate wrong) with
       | _ -> false | exception error -> error == fault);
    let proof = Work_budget.with_limit ~steps:1_000_000 ~poll:ignore (fun () ->
        Reflective_bitvectors.reconstruct environment prepared ~certificate original) in
    check "failed semantic transports cache no exception or false source equality"
      (grade proof = World.intuitionistic && Kernel.alpha_equal (conclusion proof) original.w))

let () = exercise (); finish ()
