(** Adversarial theory callbacks must cross the same goal certification boundary
    as ordinary tactics, while propositional cuts preserve checked dependencies. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module Problem = Engine.Logic.Propositional.SAT.Problem
module Answer = Engine.Logic.Propositional.SAT.Certify
module Step = Engine.Logic.Propositional.CNF.Proof.LRAT

let bootstrap = Bootstrap.create ()
let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
    ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "TheoryClauses")
let signature = Theory.signature theory
let parse text = Parser.parse_prop (Theory.syntax theory) text
let control () = Search_control.start {Search_control.default with max_steps = 100_000}
let number = Graded_rational.natural_of_small
let equality = parse "(x : α) = x"
let scope = Tactics.mk_goal ~bound:World.intuitionistic equality
let input = Clause.of_thm [] [] (Conversion.assumption (Syntax.make_negation equality))
let prepare () = Clausal_refutation.prepare ~operation:"smt" ~control:(control ()) [input]
let prove literals () =
  let literal = List.hd literals in
  let left, _ = Syntax.destruct_equation literal.Clause.atom in
  Logic.modus_ponens
    (Logic.not_elim (Kernel.assume ~context:(Kernel.Context.of_terms scope.ctx) (Clause.hypothesis literal)))
    (Kernel.reflexivity ~context:(Kernel.Context.of_terms scope.ctx) left)
let adapter prove = {Clausal_refutation.signature; context = scope.ctx;
                     bound = World.intuitionistic; prove}
let lemma id atom = Step.Lemma (number id, [Engine.Positive (number atom)], ())
let close = Step.Add (number 2, [], [number 1; number 0])
let replay prove steps =
  Clausal_refutation.reconstruct ~theory:(adapter prove) ~control:(control ()) (prepare ())
    (Clausal_refutation.Untrimmed steps)

let checked_clause atom theorem =
  {Clausal_refutation.literals = [{Clause.sign = true; atom}]; theorem}

let append_checked ?(receiving = signature) ?(context = scope.ctx)
    ?(bound = World.intuitionistic) prepared clauses =
  Clausal_refutation.append_checked ~signature:receiving ~context ~bound
    ~control:(control ()) prepared clauses

(* Two ordinary XOR networks with different association, plus unequal output.
   The native solver must discover the contradiction; no trace is fabricated. *)
let circuit () =
  let inputs = List.init 8 (fun index -> parse (Printf.sprintf "input%d" index)) in
  let clauses = ref [] and next = ref 0 in
  let xor left right =
    let output = parse (Printf.sprintf "wire%d" !next) in
    incr next;
    let not_ = Syntax.make_negation in
    List.iter (fun literals -> clauses := Syntax.make_disjunctions literals :: !clauses)
      [[left; right; not_ output]; [not_ left; not_ right; not_ output];
       [left; not_ right; output]; [not_ left; right; output]];
    output in
  let left = List.fold_left xor (List.hd inputs) (List.tl inputs) in
  let rec balanced = function
    | [value] -> value
    | values ->
        let half = List.length values / 2 in
        xor (balanced (List.filteri (fun index _ -> index < half) values))
          (balanced (List.filteri (fun index _ -> index >= half) values)) in
  let right = balanced inputs in
  clauses := Syntax.make_disjunction (left, right) ::
      Syntax.make_disjunction (Syntax.make_negation left, Syntax.make_negation right) :: !clauses;
  let clauses = List.rev_map (fun formula -> Clause.of_thm [] [] (Conversion.assumption formula)) !clauses in
  let request = Search_control.start Search_control.default in
  let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:request clauses in
  let trace = Solver_control.with_charge ~charge:(Search_control.charge request) (fun () ->
      Engine.solve (number 1000) (Clausal_refutation.problem prepared)) in
  let steps = match trace with Answer.Unsat steps -> steps
    | Answer.Sat _ | Answer.Unknown -> failwith "the equivalent parity networks were not refuted" in
  let work = ref 0 in
  let allocation = Gc.allocated_bytes () in
  let theorem = Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> incr work) (fun () ->
      Clausal_refutation.reconstruct ~control:request prepared (Clausal_refutation.Trimmed steps)) in
  let allocation = Gc.allocated_bytes () -. allocation in
  check "native circuit refutation reconstructs at I in the exact receiving signature"
    (Kernel.Signature.admits signature theorem && Kernel.grade theorem = World.intuitionistic &&
     Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
  let inputs = List.concat_map (fun clause -> Kernel.hypotheses (Clause.theorem clause)) clauses in
  check "circuit replay retains only actual original input assumptions"
    (List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) inputs) (Kernel.hypotheses theorem));
  check "circuit reconstruction reuses actual signed unit evidence" (!work < 180_000);
  Printf.printf "Eight-input parity circuit replay: %d certificate steps, %d primitive charges, %.0f allocated bytes\n%!"
    (List.length steps) !work allocation

(* A chain of [n] implications from [x1] to the refuted [xn]: each step
   derives the next unit from the last and one input clause, so a derived
   unit rests on every input clause before it. The kernel work of replay,
   counted by its charges, must not grow with the number of input clauses a
   step rests on: it is linear in the chain, not quadratic. With [shared],
   the input clauses are the conjuncts of one assumed conjunction, and the
   theorem rests on that alone. *)
let chain_work ?(shared = false) n =
  let atom i = parse (Printf.sprintf "x%d" i) in
  let negate = Syntax.make_negation in
  let formulas = atom 1 :: List.init (n - 1) (fun i -> Syntax.make_disjunction (negate (atom (i + 1)), atom (i + 2)))
                 @ [negate (atom n)] in
  let theorems =
    if shared then Logic.conj_parts (List.length formulas) (Conversion.assumption (Syntax.make_conjunctions formulas))
    else List.map Conversion.assumption formulas in
  let clauses = List.map (Clause.of_thm [] []) theorems in
  let hypotheses = if shared then [Syntax.make_conjunctions formulas] else formulas in
  let request = Search_control.start {Search_control.default with max_steps = max_int} in
  let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:request clauses in
  let position i =
    let rec find index =
      match Clausal_refutation.atom prepared index with
      | Some term when Kernel.alpha_equal term (atom i) -> index
      | Some _ -> find (index + 1)
      | None -> failwith "a chain atom is not numbered" in
    find 0 in
  (* Inputs are numbered 0 to n; the unit x(i + 1) is derived as n + i. *)
  let unit i = if i = 1 then 0 else n + i - 1 in
  let steps = List.init (n - 1) (fun k ->
      let i = k + 1 in
      Step.Add (number (n + i), [Engine.Positive (number (position (i + 1)))], [number (unit i); number i]))
    @ [Step.Add (number (2 * n), [], [number (unit n); number n])] in
  let work = ref 0 in
  let theorem = Work_budget.with_limit ~steps:max_int ~poll:(fun () -> incr work) (fun () ->
      Clausal_refutation.reconstruct ~control:request prepared (Clausal_refutation.Trimmed steps)) in
  check "the chain is refuted from exactly its input clauses' hypotheses"
    (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term
     && List.length (Kernel.hypotheses theorem) = List.length hypotheses
     && List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) hypotheses) (Kernel.hypotheses theorem));
  !work

let () =
  run "symbolic parity circuits reconstruct through the actual native certificate" circuit;
  run "theory clauses are replayed into actual checked kernel literals" (fun () ->
      let prepared = prepare () in
      check "actual atoms remain recoverable without copying their source graphs"
        (Clausal_refutation.atom_count prepared = 1 &&
         Option.fold ~none:false ~some:(Kernel.alpha_equal equality) (Clausal_refutation.atom prepared 0));
      check "invalid atom lookups refuse" (Clausal_refutation.atom prepared (-1) = None);
      let theorem = replay prove [lemma 1 0; close] in
      check "a checked theory unit and propositional input derive falsity at I"
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term && is_constructive theorem);
      check "only the actual input assumption remains"
        (List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis)
             (Kernel.hypotheses (Clause.theorem input))) (Kernel.hypotheses theorem));
      let trace = ref [lemma 1 0; close] and reads = ref 0 in
      let theorem = Clausal_refutation.reconstruct_next ~theory:(adapter prove) ~control:(control ())
          prepared (fun () -> incr reads; match !trace with
              | [] -> None | step :: rest -> trace := rest; Some step) in
      check "streaming replay stops at the empty clause and releases consumed trace cells"
        (!reads = 2 && !trace = [] && Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term));
  run "checked initial clauses extend only the existing numbered LRAT prefix" (fun () ->
      let reserved = parse "(y : α) = y" in
      let reserved_scope = Tactics.mk_goal ~bound:World.choice reserved in
      let prepared = Clausal_refutation.prepare ~atoms:[reserved]
          ~operation:"smt" ~control:(control ()) [input] in
      let original = Clausal_refutation.problem prepared in
      let equality_proof = prove [{Clause.sign = true; atom = equality}] () in
      let left, _ = Syntax.destruct_equation reserved in
      let reserved_proof = Logic.modus_ponens
          (Logic.not_elim
             (Kernel.assume ~context:(Kernel.Context.of_terms reserved_scope.ctx)
                (Syntax.make_negation reserved)))
          (Kernel.reflexivity ~context:(Kernel.Context.of_terms reserved_scope.ctx) left) in
      let extended = append_checked ~context:(reserved_scope.ctx @ scope.ctx)
          prepared [checked_clause reserved reserved_proof;
                    checked_clause equality equality_proof] in
      let problem = Clausal_refutation.problem extended in
      check "reserved atoms retain their numbers and become part of the input prefix"
        (Clausal_refutation.atom_count extended = 2 &&
         Clausal_refutation.input_atom_count extended = 2 &&
         Option.equal Kernel.term_equal (Clausal_refutation.atom extended 0) (Clausal_refutation.atom prepared 0) &&
         Option.fold ~none:false ~some:(Kernel.alpha_equal reserved)
           (Clausal_refutation.atom extended 1) &&
         List.hd problem.Problem.clause_list = List.hd original.Problem.clause_list &&
         List.nth problem.Problem.clause_list 1 = [Engine.Positive (number 1)] &&
         List.nth problem.Problem.clause_list 2 = [Engine.Positive (number 0)]);
      let theorem = Clausal_refutation.reconstruct ~control:(control ()) extended
          (Clausal_refutation.Untrimmed [Step.Add (number 3, [], [number 2; number 0])]) in
      check "the appended clause is an actual initial source for replay"
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term &&
         Kernel.grade theorem = World.intuitionistic));
  run "checked initial clauses reject malformed proof boundaries before search" (fun () ->
      let prepared = prepare () in
      let original = Clausal_refutation.problem prepared in
      let literal = {Clause.sign = true; atom = equality} in
      let proof = prove [literal] () in
      let reject_clause label expected theorem =
        refused_with label expected (fun () -> append_checked prepared [checked_clause equality theorem]) in
      reject_clause "wrong conclusions refuse" "smt: a checked initial clause does not prove falsity" Logic.truth;
      reject_clause "extra hypotheses refuse" "smt: a checked initial clause has an unexpected hypothesis"
        (Logic.add_assum (parse "extra") proof);
      reject_clause "wrong hypotheses refuse" "smt: a checked initial clause has an unexpected hypothesis"
        (Conversion.assumption Syntax.falsity_term);
      let outside = Kernel.make_variable
          ("outside", Kernel.type_of (List.hd scope.ctx)) in
      reject_clause "escaping contexts refuse" "smt checked initial clause: variables outside the goal's context"
        (Kernel.instantiate_variables ~context:(Kernel.Context.of_terms (outside :: scope.ctx)) [] proof);
      let law = Schemas.lem equality in
      let classical = Conversion.cut_hypothesis law
          (Logic.add_assum (Kernel.conclusion law) proof) in
      reject_clause "excessive grades refuse" "smt checked initial clause: grade C exceeds the goal's grade I" classical;
      let foreign_signature, definition = Kernel.new_basic_definition signature
          (Syntax.make_equation
             (Kernel.make_variable ("checked_initial_foreign", Kernel.prop_type),
              Syntax.truth_term)) in
      let dependency = Kernel.equality_modus_ponens
          (Kernel.transitivity (Conversion.sym definition) definition) Logic.truth in
      let foreign = Conversion.cut_hypothesis dependency
          (Logic.add_assum Syntax.truth_term proof) in
      check "the test proof really belongs to the extended signature"
        (Kernel.Signature.admits foreign_signature foreign &&
         not (Kernel.Signature.admits signature foreign));
      reject_clause "foreign signatures refuse" "proof: theorem requires declarations outside the original signature" foreign;
      let unknown = parse "(y : α) = y" in
      let unknown_scope = Tactics.mk_goal ~bound:World.choice unknown in
      let left, _ = Syntax.destruct_equation unknown in
      let unknown_proof = Logic.modus_ponens
          (Logic.not_elim
             (Kernel.assume ~context:(Kernel.Context.of_terms unknown_scope.ctx)
                (Syntax.make_negation unknown)))
          (Kernel.reflexivity ~context:(Kernel.Context.of_terms unknown_scope.ctx) left) in
      check "unknown atoms are refused before their proof boundary matters"
        (match append_checked ~context:(unknown_scope.ctx @ scope.ctx) prepared
            [checked_clause unknown unknown_proof] with
         | _ -> false
         | exception Refusal.Refused message ->
             String.equal message
               "smt: a checked initial clause contains an unknown atom"
         | exception _ -> false);
      check "every refusal leaves the original prepared problem unchanged"
        (Clausal_refutation.problem prepared = original));
  run "theory certificate hypothesis numbering preserves native literal order" (fun () ->
      let seen = ref [] in
      let ordered = Step.Lemma (number 1,
          [Engine.Positive (number 0); Engine.Negative (number 0);
           Engine.Positive (number 0)], ()) in
      let callback literals certificate = seen := literals :: !seen; prove literals certificate in
      let unit = Step.Lemma (number 2, [Engine.Positive (number 0)], ()) in
      (* Slicing conservatively keeps every hint, including a checked clause
         listed after the hint that actually reaches the contradiction. *)
      let close = Step.Add (number 3, [], [number 2; number 0; number 1]) in
      ignore (replay callback [ordered; unit; close]);
      check "original signs and duplicate positions remain visible to the certificate adapter"
        (List.map (fun literal -> literal.Clause.sign) (List.nth !seen 1) = [true; false; true]));
  run "early conflicts still retain every advertised candidate hypothesis" (fun () ->
      let q = parse "q" in
      let p = parse "p" in
      let inputs = List.map (fun atom -> Clause.of_thm [] [] (Conversion.assumption atom))
          [p; Syntax.make_negation p] in
      let prepared = Clausal_refutation.prepare ~atoms:[q] ~operation:"sat" ~control:(control ()) inputs in
      let steps = ref [Step.Add (number 2, [Engine.Positive (number 1)], [number 0; number 1]);
                       Step.Add (number 3, [], [number 2; number 0; number 1])] in
      let seen = ref false in
      let learned identifier theorem =
        if identifier = 2 then begin
          seen := true;
          check "an unused RUP candidate literal still supplies its exact hypothesis"
            (List.exists (Kernel.alpha_equal (Syntax.make_negation q)) (Kernel.hypotheses theorem))
        end in
      ignore (Clausal_refutation.For_test.reconstruct_next ~learned ~control:(control ()) prepared (fun () ->
          match !steps with [] -> None | step :: rest -> steps := rest; Some step));
      check "the actual learned candidate was inspected" !seen;
      let inputs = [input; Clause.of_thm [] [] (Conversion.assumption (Syntax.make_negation q))] in
      let prepared = Clausal_refutation.prepare ~operation:"smt" ~control:(control ()) inputs in
      let steps = ref [Step.Lemma (number 2,
                                   [Engine.Positive (number 0); Engine.Positive (number 1)], ());
                       Step.Add (number 3, [], [number 1; number 2; number 0])] in
      let seen = ref false in
      let learned _ theorem =
        seen := true;
        check "a theory callback's unused advertised literal is weakened explicitly"
          (List.exists (Kernel.alpha_equal (Syntax.make_negation q)) (Kernel.hypotheses theorem)) in
      let theory = {Clausal_refutation.signature; context = (Tactics.mk_goal ~bound:World.choice q).ctx @ scope.ctx;
                    bound = World.intuitionistic; prove} in
      ignore (Clausal_refutation.For_test.reconstruct_next ~theory ~learned ~control:(control ()) prepared (fun () ->
          match !steps with [] -> None | step :: rest -> steps := rest; Some step));
      check "the actual theory clause was inspected" !seen);
  run "propagated positive units retain their constructive refutation representation" (fun () ->
      let p = parse "p" in
      let denied = Syntax.make_negation p in
      let double_denied = Syntax.make_negation denied in
      let refutation = Logic.modus_ponens
          (Logic.not_elim (Conversion.assumption double_denied)) (Conversion.assumption denied) in
      let positive = Clause.make [] [] [{Clause.sign = true; atom = p}] (lazy refutation) in
      let negative = Clause.of_thm [] [] (Conversion.assumption denied) in
      let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:(control ()) [positive; negative] in
      let theorem = Clausal_refutation.reconstruct ~control:(control ()) prepared
          (Clausal_refutation.Untrimmed [Step.Add (number 2, [], [number 0; number 1])]) in
      check "double denial supplies a valid positive unit without classical extraction"
        (Kernel.grade theorem = World.intuitionistic &&
         List.length (Kernel.hypotheses theorem) = 2 &&
         List.for_all (fun hypothesis -> Kernel.alpha_equal hypothesis denied ||
             Kernel.alpha_equal hypothesis double_denied) (Kernel.hypotheses theorem)));
  run "opposite seed assumptions refute a tautological candidate without hints" (fun () ->
      let steps = ref [Step.Add (number 1,
                                 [Engine.Positive (number 0); Engine.Negative (number 0)], []);
                       lemma 2 0; Step.Add (number 3, [], [number 2; number 0; number 1])] in
      let inspected = ref false in
      let learned identifier theorem = if identifier = 1 then begin
          inspected := true;
          check "the seed conflict keeps both actual opposite assumptions at I"
            (Kernel.grade theorem = World.intuitionistic &&
             List.exists (Kernel.alpha_equal equality) (Kernel.hypotheses theorem) &&
             List.exists (Kernel.alpha_equal (Syntax.make_negation equality)) (Kernel.hypotheses theorem))
        end in
      ignore (Clausal_refutation.For_test.reconstruct_next ~theory:(adapter prove) ~learned
          ~control:(control ()) (prepare ()) (fun () ->
              match !steps with [] -> None | step :: rest -> steps := rest; Some step));
      check "the actual no-hint candidate was reconstructed" !inspected);
  run "malformed dimensions refuse before calling the theory adapter" (fun () ->
      let calls = ref 0 in
      let callback literals certificate = incr calls; prove literals certificate in
      refused_with "a nonconsecutive lemma ID is refused"
        "smt: an addition has a nonconsecutive identifier"
        (fun () -> replay callback [lemma 2 0]);
      refused_with "an out-of-range theory literal is refused"
        "smt: a certificate literal is outside the problem"
        (fun () -> replay callback [lemma 1 1]);
      check "invalid native dimensions never invoke theory reconstruction" (!calls = 0);
      refused_with "theory steps remain forbidden without an adapter"
        "smt: the propositional certificate contains a theory lemma" (fun () ->
          Clausal_refutation.reconstruct ~control:(control ()) (prepare ())
            (Clausal_refutation.Untrimmed [lemma 1 0]));
      refused_with "deleted theory clauses cannot justify a later hint"
        "smt: a hint names a deleted clause" (fun () ->
          replay prove [lemma 1 0; Step.Delete [number 1]; close]));
  run "a declared fresh witness's assumption is discharged by its evidence" (fun () ->
      (* The witness [v] of [⊢ ∃y. y = x], whose assumption [v = x] the
         lemma rests on besides its literal's hypothesis. *)
      let x = List.hd scope.ctx in
      let v = Kernel.make_variable ("v", Kernel.type_of x) in
      let y = Kernel.make_variable ("y", Kernel.type_of x) in
      let statement = Syntax.make_exists (y, Syntax.make_equation (y, x)) in
      let existence = Logic.exists statement x (Conversion.reflexive x) in
      let assumption = Syntax.make_equation (v, x) in
      let resting literals () = Logic.add_assum assumption (prove literals ()) in
      let theorem = Clausal_refutation.reconstruct ~theory:(adapter resting) ~fresh:[v, existence]
          ~control:(control ()) (prepare ()) (Clausal_refutation.Untrimmed [lemma 1 0; close]) in
      check "falsity, with the assumption discharged and the witness out of the context"
        (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term
         && not (List.exists (Kernel.alpha_equal assumption) (Kernel.hypotheses theorem))
         && not (List.exists (Kernel.alpha_equal v) (Kernel.context theorem)));
      refused_with "without the declaration the assumption is an unadvertised hypothesis"
        "smt theory lemma: unexpected hypotheses" (fun () ->
          replay resting [lemma 1 0; close]);
      refused_with "a variable of the context is not fresh"
        "smt: a declared fresh witness occurs in its own evidence" (fun () ->
          Clausal_refutation.reconstruct ~theory:(adapter resting) ~fresh:[x, existence]
            ~control:(control ()) (prepare ()) (Clausal_refutation.Untrimmed [lemma 1 0; close]));
      refused_with "a declaration needs a theory" "smt: a fresh variable is declared without a theory" (fun () ->
          Clausal_refutation.reconstruct ~fresh:[v, existence] ~control:(control ()) (prepare ())
            (Clausal_refutation.Trimmed [lemma 1 0; close])));
  run "untrusted callbacks cannot smuggle evidence into a certified clause" (fun () ->
      refused_with "wrong conclusions refuse"
        "smt theory lemma: the theorem does not prove the goal"
        (fun () -> replay (fun _ () -> Logic.truth) [lemma 1 0; close]);
      refused_with "unadvertised hypotheses refuse"
        "smt theory lemma: unexpected hypotheses"
        (fun () -> replay (fun literals () ->
          Logic.add_assum (parse "extra") (prove literals ())) [lemma 1 0; close]);
      refused_with "escaping variable contexts refuse"
        "smt theory lemma: variables outside the goal's context"
        (fun () -> replay (fun literals () ->
          let extra = Kernel.make_variable ("outside", Kernel.type_of (List.hd scope.ctx)) in
          Kernel.instantiate_variables ~context:(Kernel.Context.of_terms (extra :: scope.ctx)) [] (prove literals ())) [lemma 1 0; close]);
      let stronger literals () =
        let law = Schemas.lem (parse "p") in
        Conversion.cut_hypothesis law (Logic.add_assum (Kernel.conclusion law) (prove literals ())) in
      refused_with "classical theory evidence cannot enter an I proof"
        "smt theory lemma: grade C exceeds the goal's grade I"
        (fun () -> replay stronger [lemma 1 0; close]);
      let theory = { (adapter stronger) with context = (Tactics.mk_goal ~bound:World.choice (parse "p")).ctx @ scope.ctx;
                                            bound = World.classical } in
      let theorem = Clausal_refutation.reconstruct ~theory ~control:(control ()) (prepare ())
          (Clausal_refutation.Untrimmed [lemma 1 0; close]) in
      check "when explicitly allowed, the actual classical grade is retained"
        (Kernel.grade theorem = World.classical));
  run "last-use deletion releases a learned proof during ongoing headless replay" (fun () ->
      let q = parse "q" and r = parse "r" in
      let context = (Tactics.mk_goal ~bound:World.choice (Syntax.make_conjunction (equality, Syntax.make_conjunction (q, r)))).ctx in
      let source = Kernel.assume ~context:(Kernel.Context.of_terms context) (Syntax.make_conjunction (Syntax.make_negation q, r)) in
      let inputs = [Clause.of_thm [] [] (Logic.left_conjunct source);
                    Clause.of_thm [] [] (Kernel.assume ~context:(Kernel.Context.of_terms context) (Syntax.make_negation equality))] in
      let prepared = Clausal_refutation.prepare ~operation:"smt" ~control:(control ()) inputs in
      let trace = [Step.Lemma (number 2,
                               [Engine.Positive (number 1); Engine.Positive (number 0)], ());
                   Step.Add (number 3, [Engine.Positive (number 1)], [number 0; number 2]);
                   Step.Add (number 4, [], [number 3; number 1])] in
      let sliced, _ = Lrat_slice.slice ~operation:"smt" ~control:(control ()) ~input_clauses:2
          ~atoms:2 ~allow_theory:true trace in
      let prove _ () =
        let left, _ = Syntax.destruct_equation equality in
        let denied = Kernel.assume ~context:(Kernel.Context.of_terms context) (Syntax.make_negation equality) in
        Logic.add_assum (Syntax.make_negation q)
          (Logic.modus_ponens (Logic.not_elim denied) (Kernel.reflexivity ~context:(Kernel.Context.of_terms context) left)) in
      let theory = {Clausal_refutation.signature; context; bound = World.intuitionistic; prove} in
      let replay ~retired steps =
        let weak = Weak.create 1 and alive = ref false and inspected = ref false in
        let learned identifier proof = if identifier = 2 then Weak.set weak 0 (Some proof) in
        let remaining = ref steps in
        let next () = match !remaining with
          | [] -> None
          | step :: rest ->
              (match step with
               | Step.Delete _ ->
                   Gc.full_major ();
                   check "the learned proof really remains live before its final-use retirement" (Weak.get weak 0 <> None)
               | Step.Add (identifier, [], _)
                 when Graded_rational.natural_index identifier = Some 4 ->
                   Gc.full_major ();
                   inspected := true;
                   alive := Weak.get weak 0 <> None
               | _ -> ());
              remaining := rest; Some step in
        let theorem = Clausal_refutation.For_test.reconstruct_next ~theory ~learned ~control:(control ()) prepared next in
        check "the exact live-proof object is collectible only after retirement" (!inspected && !alive = not retired);
        theorem in
      let baseline = replay ~retired:false trace and retired = replay ~retired:true sliced in
      check "early proof release preserves grade, assumptions and conclusion" (same_theorem baseline retired));
  run "opaque theory payloads survive retirement of their earlier clause IDs" (fun () ->
      let proof = prove [{Clause.sign = true; atom = equality}] () in
      let trace = [Step.Lemma (number 1, [Engine.Positive (number 0)], proof);
                   Step.Add (number 2, [Engine.Positive (number 0)], [number 1]);
                   Step.Lemma (number 3, [Engine.Positive (number 0)], proof);
                   Step.Add (number 4, [], [number 3; number 0; number 2])] in
      let sliced, _ = Lrat_slice.slice ~operation:"smt" ~control:(control ()) ~input_clauses:1
          ~atoms:1 ~allow_theory:true trace in
      let retired = ref false and checked = ref 0 and previous = ref None and remaining = ref sliced in
      let next () =
        (match !previous with
         | Some (Step.Delete ids)
           when List.exists (fun id -> Graded_rational.natural_index id = Some 1) ids ->
             retired := true
         | _ -> ());
        match !remaining with [] -> None | step :: rest -> remaining := rest; previous := Some step; Some step in
      let callback _ payload =
        incr checked;
        check "the actual opaque kernel evidence is preserved" (payload == proof);
        if !checked = 2 then check "the earlier LRAT ID has already been retired" !retired;
        payload in
      let theorem = Clausal_refutation.reconstruct_next ~theory:(adapter callback) ~control:(control ()) (prepare ()) next in
      check "both payloads are actually checked and derive the intended refutation"
        (!checked = 2 && Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term));
  run "learned-entry observers preserve callback fault identity and clear replay scopes" (fun () ->
      List.iter (fun fault ->
          let remaining = ref [lemma 1 0; close] in
          check "an observer fault cannot be reclassified as malformed inference data" (match
              Clausal_refutation.For_test.reconstruct_next ~theory:(adapter prove)
                ~learned:(fun _ _ -> raise fault) ~control:(control ()) (prepare ()) (fun () ->
                    match !remaining with [] -> None | step :: rest -> remaining := rest; Some step) with
            | _ -> false | exception actual -> actual == fault);
          check "replay observation and work scopes are restored" (not (Work_budget.active ())))
        [Failure "smt: malformed inference"; Control_exception.Cancelled; Out_of_memory; Stack_overflow]);
  run "the work of a replay step does not grow with the input clauses it rests on" (fun () ->
      let short = chain_work 200 and long = chain_work 400 in
      Printf.printf "Implication chains: %d charges for 200 inputs, %d for 400\n%!" short long;
      check "doubling the chain about doubles the work" (10 * long < 22 * short);
      let shared = chain_work ~shared:true 400 in
      Printf.printf "Implication chain of 400 inputs sharing one hypothesis: %d charges\n%!" shared;
      (* Conjoining the inputs and opening each from the conjunction costs
         about as much again as their replay, and a shared hypothesis gains
         nothing from it. *)
      check "inputs sharing one hypothesis are replayed without conjoining them" (4 * shared < 3 * long);
      (* A hint after the one that refutes is never read, so the input
         clause it names is not among the theorem's hypotheses. *)
      let a = parse "a" and b = parse "b" in
      let formulas = [a; Syntax.make_negation a; b] in
      let clauses = List.map (fun formula -> Clause.of_thm [] [] (Conversion.assumption formula)) formulas in
      let request = control () in
      let prepared = Clausal_refutation.prepare ~operation:"sat" ~control:request clauses in
      let theorem = Clausal_refutation.reconstruct ~control:request prepared
          (Clausal_refutation.Trimmed [Step.Add (number 3, [], [number 0; number 1; number 2])]) in
      check "an unread hint adds no hypothesis"
        (List.length (Kernel.hypotheses theorem) = 2
         && not (List.exists (Kernel.alpha_equal b) (Kernel.hypotheses theorem))));
  finish ()
