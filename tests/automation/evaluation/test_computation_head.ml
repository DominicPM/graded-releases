(** Demand only a compiler's outer result and the fields its consumer uses. *)
open Graded
open Kernel
open Syntax
open Check

let bootstrap = Bootstrap.create ()
let base = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class ~tuple:bootstrap.tuple
    bootstrap.state ~name:(Theory_name.of_string "HeadFixture")
let theory = (success (check_document base {|theory HeadFixture where
/// A compiler-like closed graph with an independently computed port list.
data chain = End | Link prop chain
data expression = Input | Gate expression expression
structure translation = Translation
  ports : chain,
  clauses : chain
fun append : chain → chain → chain where
  append End right = right |
  append (Link value rest) right = Link value (append rest right)
fun trim : chain → chain where
  trim End = End |
  trim (Link value End) = Link value End |
  trim (Link value (Link other rest)) = Link value rest
fun collapse : chain → chain where
  collapse End = End |
  collapse (Link value rest) = trim (Link value (collapse rest))
fun translate : expression → translation where
  translate Input = Translation (Link ⊤ End) (Link ⊤ End) |
  translate (Gate left right) =
    Translation (append (ports (translate left)) (ports (translate right)))
      (Link ⊤ (append (clauses (translate left)) (clauses (translate right))))
def identity : α → α where identity value = value
|})).theory
let signature = Theory.signature theory
let parse = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory)
let frame = Tactics.mk_goal ~bound:World.intuitionistic truth_term
let environment control =
  let algebra = Theory.algebra theory ~control ~show:(fun _ -> "head computation") in
  Theory.computation theory ~simplifier:(Theory.simplifier theory ~control) algebra
let input () =
  let gate = parse "Gate" in
  let rec tree = function
    | 0 -> parse "Input"
    | depth -> let child = tree (depth - 1) in make_applications (gate, [child; child]) in
  make_application (parse "translate", tree 6)
let measure ?(nested = false) head =
  let control = Search_control.start Search_control.default and work = ref 0 in
  let env = environment control in
  let allocated = Gc.allocated_bytes () in
  let equation, projected = Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> incr work) (fun () ->
      Computation.protect_callbacks env @@ fun env ->
      let evaluator = Computation.evaluator env frame [] in
      let input = input () in
      let equation = if head then Computation.evaluate_head evaluator input else Computation.evaluate evaluator input in
      let result = right_side (conclusion equation) in
      let getter = parse (if nested then "λvalue. collapse (clauses value)" else "clauses") in
      let projection = make_application (getter, result) in
      let projected = Computation.evaluate ~allow_unchanged:true evaluator projection in
      let projected = Kernel.transitivity (Conversion.apply_to_term getter equation) projected in
      equation, projected) in
  let allocated = Gc.allocated_bytes () -. allocated in
  Printf.printf "Compiler allocation (%s, nested=%b): %.0f bytes\n%!"
    (if head then "head" else "full") nested allocated;
  List.iter (fun proof -> check "every partial and projected result is exact checked constructive evidence"
      (Signature.admits signature proof && closed_constructive proof)) [equation; projected];
  !work, equation, projected

let () =
  run "transient conversions release abandoned inputs without losing live sharing" (fun () ->
      let control = Search_control.start {Search_control.default with max_steps = max_int} in
      let evaluator = Computation.evaluator (environment control) frame [] in
      let identity = fst (strip_applications (parse "identity Input")) and gate = parse "Gate" and leaf = parse "Input" in
      let rec value n = if n = 0 then leaf else
          let child = value (n lsr 1) in
          make_applications (gate, if n land 1 = 0 then [leaf; child] else [child; leaf]) in
      let abandoned = Weak.create 1 in
      let add_first () =
        let input = make_application (identity, leaf) in
        Weak.set abandoned 0 (Some input);
        ignore (Computation.evaluate evaluator input) in
      add_first ();
      let pinned = make_application (identity, value 1023) in
      ignore (Computation.evaluate evaluator pinned);
      (* The evaluator keeps the latest reductions whatever their inputs'
         lifetimes, a bounded number of them, so later conversions displace
         the first. *)
      let rec displace n =
        if n mod 1024 = 0 then (Domain_cache.clear (); Gc.full_major (); Gc.full_major ());
        if n <= 1_000_000 && Weak.check abandoned 0 then begin
          ignore (Computation.evaluate evaluator (make_application (identity, value n)));
          displace (n + 1)
        end in
      displace 1;
      check "a completed conversion outside promotion eligibility does not pin its input for long"
        (not (Weak.check abandoned 0));
      let evaluate evaluator =
        let work = ref 0 in
        let proof = Work_budget.with_limit ~steps:10000 ~poll:(fun () -> incr work) (fun () ->
            Computation.evaluate evaluator pinned) in
        !work, proof in
      let warm, proof = evaluate evaluator in
      let cold, _ = evaluate (Computation.evaluator (environment (Search_control.start Search_control.default)) frame []) in
      check "a live shared input retains its checked conversion after collection"
        (Signature.admits signature proof && closed_constructive proof
         && alpha_equal (left_side (conclusion proof)) pinned
         && alpha_equal (right_side (conclusion proof)) (value 1023));
      check "collection does not force a live shared input back through its definition" (warm < cold));

  run "collection during a shared computation preserves its bounded work" (fun () ->
      let evaluate collect =
        let control = Search_control.start Search_control.default and work = ref 0 and collections = ref 0 in
        let evaluator = Computation.evaluator (environment control) frame [] in
        let input = input () in
        let proof = Work_budget.with_limit ~steps:1000000 ~poll:(fun () ->
            incr work;
            if collect && !work mod 2048 = 0 then (incr collections; Gc.full_major ())) (fun () ->
            Computation.evaluate evaluator input) in
        !work, !collections, proof in
      let ordinary, _, expected = evaluate false and collected, collections, actual = evaluate true in
      Printf.printf "Shared conversion primitive work: ordinary %d, collected %d (%d collections)\n%!" ordinary collected collections;
      check "the fixture collected while a shared conversion was active" (collections > 0);
      check "collection preserves the exact kernel-certified output" (same_theorem expected actual);
      check "collection does not change the work of a shared conversion" (collected = ordinary));

  run "an evaluator charges a rebuilt input alike whether or not its first copy was collected" (fun () ->
      (* The budget decides whether a proof succeeds, so an evaluator must
         charge a term built afresh the same whether or not the collector
         has reclaimed an equal term it evaluated before and nothing else
         holds. *)
      let charged collect =
        let control = Search_control.start Search_control.default in
        let evaluator = Computation.evaluator (environment control) frame [] in
        let[@inline never] first () = ignore (Computation.evaluate evaluator (input ())) in
        first ();
        (* Later inputs displace the first from the evaluator's record of
           its latest 128 conversions, so that nothing holds it. *)
        let identity = fst (strip_applications (parse "identity Input"))
        and gate = parse "Gate" and leaf = parse "Input" in
        ignore (List.fold_left (fun value _ ->
            ignore (Computation.evaluate evaluator (make_application (identity, value)));
            make_applications (gate, [leaf; value])) leaf (List.init 129 Fun.id));
        if collect then (Domain_cache.clear (); Gc.full_major (); Gc.full_major ());
        let work = ref 0 in
        let proof = Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> incr work) (fun () ->
            Computation.evaluate evaluator (input ())) in
        !work, proof in
      let kept, expected = charged false and collected, actual = charged true in
      Printf.printf "Rebuilt input primitive work: first copy kept %d, collected %d\n%!" kept collected;
      check "collection preserves the exact kernel-certified output" (same_theorem expected actual);
      check "collection does not change the work charged" (collected = kept));

  run "head-demand evaluation avoids constructing unused compiler fields" (fun () ->
      let full_work, full, full_projection = measure false in
      let head_work, head, head_projection = measure true in
      check "the outer constructor is exposed without fully normalising its fields"
        (not (alpha_equal (right_side (conclusion full)) (right_side (conclusion head))));
      check "the needed projected computation agrees with full evaluation" (same_theorem full_projection head_projection);
      check "head demand lowers actual primitive work" (head_work < full_work);
      Printf.printf "Compiler projection primitive work: full %d, head demand %d\n%!" full_work head_work);
  run "nested constructor patterns preserve the checked projection" (fun () ->
      let full_work, _, full_projection = measure ~nested:true false in
      let head_work, _, head_projection = measure ~nested:true true in
      check "nested constructor matching agrees on the same source projection"
        (same_theorem full_projection head_projection);
      check "the nested observer computes the actual expected constructor"
        (alpha_equal (right_side (conclusion head_projection)) (parse "Link ⊤ End"));
      Printf.printf "Nested compiler projection primitive work: full %d, head demand %d\n%!" full_work head_work);
  run "head results cannot acquire full-normal-form promotion eligibility" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let evaluator = Computation.evaluator env frame [] in
      let input = parse "translate (Gate Input Input)" in
      ignore (Computation.evaluate_head evaluator input);
      refused_with "a partial result cannot be remembered as a fully evaluated priority rule"
        "compute: memo promotion needs a recent successful conversion of this exact input"
        (fun () -> Computation.remember evaluator input);
      let full = Computation.evaluate evaluator input in
      Computation.remember evaluator input;
      check "a full evaluation after a head result is promoted, and evaluates as before"
        (same_theorem full (Computation.evaluate evaluator input)));
  run "head demand keeps unused fields opaque while preserving blocked-head diagnostics" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let guarded = {env with Computation.definitions = (fun name ->
          if name = "HeadFixture.append.simps" || name = "HeadFixture.append.def" then
            failwith "unused field was demanded";
          env.definitions name)} in
      let evaluator = Computation.evaluator guarded frame [] in
      let proof = Computation.evaluate_head evaluator (input ()) in
      check "the outer result is certified without its unused field equations"
        (closed_constructive proof && Signature.admits signature proof);
      let hidden = {env with Computation.definitions = (fun name ->
          if name = "HeadFixture.identity.def" || name = "HeadFixture.identity.simps" then [] else env.definitions name)} in
      check "an operation without equations needed at the head is left as it is"
        (match Computation.evaluate_head ~allow_unchanged:true (Computation.evaluator hidden frame []) (parse "identity Input") with
         | proof -> alpha_equal (conclusion proof) (make_equation (parse "identity Input", parse "identity Input"))
         | exception Refusal.Refused _ -> false));
  run "head results obey the original signature context and foundational bound" (fun () ->
      let control = Search_control.start Search_control.default in
      let env = environment control in
      let foreign = Check.empty_type signature ("ForeignHead", 0) in
      let variable = make_variable ("foreign", make_type foreign ("ForeignHead", [])) in
      refused_with "even unchanged foreign syntax is rejected by the receiving signature"
        "compute: the head computation input belongs to another signature"
        (fun () -> Computation.evaluate_head ~allow_unchanged:true
            (Computation.evaluator env {frame with ctx = [variable]} []) variable);
      refused_with "head reduction cannot introduce a variable outside the receiving frame"
        "compute head: variables outside the goal's context"
        (fun () -> Computation.evaluate_head (Computation.evaluator env frame []) (parse "identity (p:prop)"));
      let stronger = {env with Computation.definitions = (fun name ->
          if name = "HeadFixture.identity.def" then
            List.map (lift World.classical) (env.definitions name) else env.definitions name)} in
      check "a stronger equation cannot supply head reduction under I"
        (match Computation.evaluate_head ~allow_unchanged:true (Computation.evaluator stronger frame []) (parse "identity Input") with
         | _ -> false | exception Refusal.Refused message -> contains message "grade");
      refused_with "unchanged values return only explicitly requested reflexivity"
        "compute: nothing here computes"
        (fun () -> Computation.evaluate_head (Computation.evaluator env frame []) (parse "Input"));
      let reflexive = Computation.evaluate_head ~allow_unchanged:true (Computation.evaluator env frame []) (parse "Input") in
      check "an allowed unchanged result is exact closed evidence"
        (closed_constructive reflexive && alpha_equal (conclusion reflexive) (make_equation (parse "Input", parse "Input"))));
  run "head evaluation shares cumulative limits and propagates callback ownership" (fun () ->
      let cancelled = ref false in
      let request = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
      let evaluator = Computation.evaluator (environment request) frame [] in
      ignore (Computation.evaluate_head evaluator (parse "identity Input"));
      cancelled := true;
      check "even a cached head result still polls its original request"
        (match Computation.evaluate_head evaluator (parse "identity Input") with
         | _ -> false | exception Search_control.Cancelled -> true);
      let env = environment (Search_control.start Search_control.default) in
      let limited = Computation.evaluator ~limit:1 env frame [] in
      ignore (Computation.evaluate_head limited (parse "identity Input"));
      check "separate head calls cannot reset the evaluator rewrite limit"
        (match Computation.evaluate_head limited (parse "identity (identity Input)") with
         | _ -> false | exception Search_control.Resource_limit _ -> true);
      let evaluator = Computation.evaluator env frame [] in
      check "the private primitive budget remains authoritative"
        (match Work_budget.with_limit ~steps:1 ~poll:ignore (fun () -> Computation.evaluate_head evaluator (input ())) with
         | _ -> false | exception Work_budget.Exhausted -> true);
      check "failed primitive work clears its scope and permits a fresh request" (not (Work_budget.active ()));
      ignore (Computation.evaluate_head evaluator (input ()));
      let request = Search_control.start {Search_control.default with max_steps = 100} in
      let evaluator = Computation.evaluator (environment request) frame [] in
      check "unchanged cached heads cannot bypass the invocation work allowance"
        (match for _ = 1 to 101 do
             ignore (Computation.evaluate_head ~allow_unchanged:true evaluator (parse "Input"))
           done with _ -> false | exception Search_control.Resource_limit _ -> true);
      List.iter (fun fault ->
          let env = {env with Computation.definitions = (fun _ -> raise fault)} in
          check "guarded definition faults preserve exact identity" (match
              Computation.protect_callbacks env (fun env ->
                  Computation.evaluate_head (Computation.evaluator env frame []) (parse "identity Input")) with
            | _ -> false | exception actual -> actual == fault);
          let request = Search_control.start {Search_control.default with trace = Some (fun _ -> raise fault)} in
          let env = environment request in
          check "guarded head trace faults preserve exact identity" (match
              Computation.protect_callbacks env (fun env ->
                  Computation.evaluate_head (Computation.evaluator env frame []) (parse "identity Input")) with
            | _ -> false | exception actual -> actual == fault))
        [Failure "compute: a caller fault"; Invalid_argument "caller fault"; Out_of_memory; Stack_overflow]);
  finish ()
