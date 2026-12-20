(** Congruence and definitional refutation certificates over quoted
    problems replay to kernel proofs of falsity from exactly the problems'
    assertions, at grade I, and a certificate the generated checker refuses
    yields no theorem. The leaf gate passes leaves that have replayers,
    counts them by kind, and classifies the first that has none: each gap
    in coverage as itself, a missing interface or arithmetic laws as the
    goal's context, a string clause that holds only over SMT-LIB's alphabet,
    at a word no asserted membership puts there, as a fact the goal lacks,
    and a definitional or string clause that the engine never emits as
    malformed, the string clause before the interface it would read. *)
open Graded
open Check

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Basic = SMT.Certificate.Basic
module Proof = Engine.Logic.Congruence.Proof
module LRAT = Engine.Logic.Propositional.CNF.Proof.LRAT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Strings = SMT.Strings.Theory.Certificate
module Str = SMT.Strings.Theory.Operator
module Regex = Engine.Computability.FormalLanguage.Regular.Expression.Extended.Basic
let bootstrap = Bootstrap.create ()
let theory = Theory.create ~datatype:bootstrap.datatype ~type_class:bootstrap.type_class
    ~tuple:bootstrap.tuple bootstrap.state ~name:(Theory_name.of_string "CertificateReplay")
let signature = Theory.signature theory
let parse text = Parser.parse_prop (Theory.syntax theory) text
let control () = Search_control.start {Search_control.default with max_steps = 100_000}
let number = Graded_rational.natural_of_small

(* The bit-blasting telescope of a refutation that blasts nothing. *)
let no_blast = {SMT.BitVector.Theory.Blast.Certificate.entries = []; links = []; wire_bound = number 0}

(* A refutation by the one lemma [leaf] that adds the nodes [added] to a
   table. *)
let single ?(added = []) leaf = Basic.Refutation (added, [], no_blast, [LRAT.Lemma (number 1, [], leaf)])

(* a = b, f a and the denial ¬(f b) over an uninterpreted sort, with
   f : α → prop. *)
let assertions = List.map parse ["(a : α) = b"; "(f : α → prop) a"; "¬(f : α → prop) b"]

let quoted () =
  let quotation = Smt_terms.create ~control:(control ()) ~signature () in
  let positions = List.map (Smt_terms.quote quotation) assertions in
  quotation, List.map2 (fun position atom -> position, Conversion.assumption atom) positions assertions

(* The refutation of the assertions, the variables 0 to 2, with f b the
   variable 3: congruence gives f b, by the explanation that [steps] gives,
   and the definitional clause ¬(¬(f b)) ∨ ¬(f b) of the denial refutes it. *)
let certificate quotation steps =
  let position term = Smt_terms.quote quotation (parse term) in
  let fa = position "(f : α → prop) a" and fb = position "(f : α → prop) b" in
  let denial = position "¬(f : α → prop) b" in
  Basic.Refutation ([], [Some (number fb)], no_blast,
    [LRAT.Lemma (number 3, [Engine.Negative (number 0); Engine.Negative (number 1); Engine.Positive (number 3)],
              Basic.Congruence (steps (number fa) (number fb)));
     LRAT.Lemma (number 4, [Engine.Negative (number 2); Engine.Negative (number 3)],
              Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number denial, number 0)));
     LRAT.Add (number 5, [], [number 0; number 1; number 3; number 2; number 4])])

let explanation fa fb =
  [Proof.Given (number 0); Proof.Given (number 1); Proof.Given (number 2); Proof.Congruent (fa, fb, [number 0]);
   Proof.Symmetric (number 1); Proof.Transitive (number 4, number 3); Proof.Transitive (number 5, number 2)]

(* Replay in the context of the assertions' variables. *)
let replay quotation assertions certificate =
  let context = List.sort_uniq Kernel.alpha_compare
      (List.concat_map (fun (_, theorem) -> Kernel.free_variables (Kernel.conclusion theorem)) assertions) in
  Certificate_replay.replay ~control:(control ()) ~signature ~context ~bound:World.intuitionistic
    quotation ~assertions certificate

(* p ∧ q and ¬p, refuted by the definitional clauses ¬(p ∧ q) ∨ p and
   ¬(¬p) ∨ ¬p: the variables 0 and 1 are the assertions, 2 is p. *)
let conjunction = List.map parse ["(p : prop) ∧ q"; "¬(p : prop)"]

let definitional () =
  let quotation = Smt_terms.create ~control:(control ()) ~signature () in
  let positions = List.map (Smt_terms.quote quotation) conjunction in
  let p = Smt_terms.quote quotation (parse "(p : prop)") in
  let assumed = List.map2 (fun position atom -> position, Conversion.assumption atom) positions conjunction in
  let definition at k = Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number at, number k)) in
  let certificate = Basic.Refutation ([], [Some (number p)], no_blast,
    [LRAT.Lemma (number 2, [Engine.Negative (number 0); Engine.Positive (number 2)], definition (List.nth positions 0) 0);
     LRAT.Lemma (number 3, [Engine.Negative (number 1); Engine.Negative (number 2)], definition (List.nth positions 1) 0);
     LRAT.Add (number 4, [], [number 0; number 2; number 1; number 3])]) in
  quotation, assumed, certificate

let () =
  run "a definitional certificate replays to falsity from the assertions at I" (fun () ->
      let quotation, assumed, certificate = definitional () in
      let theorem = replay quotation assumed certificate in
      check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "the hypotheses are the assertions"
        (List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) conjunction)
           (Kernel.hypotheses theorem));
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "a congruence certificate replays to falsity from the assertions at I" (fun () ->
      let quotation, assumed = quoted () in
      let theorem = replay quotation assumed (certificate quotation explanation) in
      check "the conclusion is falsity" (Kernel.alpha_equal (Kernel.conclusion theorem) Syntax.falsity_term);
      check "the hypotheses are the assertions"
        (List.for_all (fun hypothesis -> List.exists (Kernel.alpha_equal hypothesis) assertions)
           (Kernel.hypotheses theorem));
      check "the grade is I" (World.leq (Kernel.grade theorem) World.intuitionistic));
  run "a certificate the checker refuses is not replayed" (fun () ->
      let quotation, assumed = quoted () in
      let truncated fa fb = List.filteri (fun index _ -> index < 6) (explanation fa fb) in
      refused_with "refused"
        "smt: the generated checker refuses the certificate"
        (fun () -> replay quotation assumed (certificate quotation truncated)));
  run "the leaf gate passes leaves with replayers and counts them" (fun () ->
      let quotation, _, definitions = definitional () in
      check "no refusal" (Certificate_replay.unsupported quotation definitions = None);
      check "two rewriting leaves" (Certificate_replay.leaf_counts definitions = [("Rewrite", 2)]);
      let quotation, _ = quoted () in
      let congruent = certificate quotation explanation in
      check "a congruence and a rewriting leaf"
        (Certificate_replay.leaf_counts congruent = [("Congruence", 1); ("Rewrite", 1)]));
  run "the leaf gate names an arithmetic leaf without the goal's laws, and a split" (fun () ->
      let quotation, _, _ = definitional () in
      let farkas = Basic.Refutation ([], [], no_blast,
        [LRAT.Lemma (number 2, [Engine.Negative (number 0)], Basic.Farkas [])]) in
      check "refused without the laws"
        (Certificate_replay.unsupported quotation farkas
         = Some (Certificate_replay.Laws "an arithmetic lemma needs the goal's arithmetic laws")));
  run "a refutation that breaks a symmetry is no gap but an engine defect" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      check "the route's search never breaks one"
        (match Certificate_replay.unsupported quotation
                 (Basic.Symmetric ([], [], single (Basic.Skolem (number 0, [])))) with
         | Some (Certificate_replay.Malformed _) -> true
         | Some (Gap _ | Interface _ | Grade _ | Laws _ | Context _) | None -> false));
  run "the leaf gate classifies each gap in coverage as itself" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let gate certificate = Certificate_replay.unsupported quotation certificate in
      (* The definitional clause of a node of [operator], the first that the
         certificate adds. *)
      let defining operator =
        single ~added:[{Table.operator; arguments = []; sort = Sort.Boolean}]
          (Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (Smt_terms.size quotation), number 0))) in
      let gap what gap certificate =
        check (what ^ " is its gap") (gate certificate = Some (Certificate_replay.Gap gap)) in
      gap "an exclusive or's clause" Certificate_replay.Exclusive_or_definition (defining Operator.Xor);
      gap "a conditional's clause" Certificate_replay.Conditional_definition (defining Operator.IfThenElse);
      gap "a distinctness's clause" Certificate_replay.Distinctness_definition (defining Operator.Distinct);
      gap "a real quotient's clause" Certificate_replay.Quotient_definition (defining Operator.Divide);
      check "an integer part's clause is replayed by the goal's laws, not a gap"
        (gate (single ~added:[{Table.operator = Operator.ToInteger; arguments = [number 0]; sort = Sort.Integer}]
                 (Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (Smt_terms.size quotation), number 0))))
         = Some (Certificate_replay.Laws "the definition of an integer part needs the goal's arithmetic laws"));
      check "an integer test's clause is replayed by the goal's laws, not a gap"
        (gate (single ~added:[{Table.operator = Operator.IsInteger; arguments = [number 0]; sort = Sort.Boolean}]
                 (Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (Smt_terms.size quotation), number 0))))
         = Some (Certificate_replay.Laws "the definition of an integer test needs the goal's arithmetic laws"));
      gap "a read that follows a read" Certificate_replay.Read_out_of_order
        (single (Basic.Datatype (SMT.Datatypes.Certificate.Acyclic
                                   [Engine.Field (number 0, number 0); Engine.Read (number 0);
                                    Engine.Read (number 0)]))));
  run "the leaf gate names the context that a leaf lacks, and a malformed clause" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      (* The definitional clause of the first node past the table. *)
      let definition =
        Basic.Rewrite (SMT.Preprocess.Certificate.Definition (number (Smt_terms.size quotation), number 0)) in
      check "a word equation without the goal's computation lacks it"
        (Certificate_replay.unsupported quotation (single Basic.WordEquation)
         = Some (Certificate_replay.Interface "a lemma on machine words needs the goal's computation"));
      check "a string lemma without the goal's computation lacks it"
        (Certificate_replay.unsupported quotation (single (Basic.String (Strings.LengthLiteral (number 0))))
         = Some (Certificate_replay.Interface "a string lemma needs the goal's computation"));
      check "a definitional clause of an absent node is malformed"
        (Certificate_replay.unsupported quotation (single definition)
         = Some (Certificate_replay.Malformed "a definitional clause names an absent node"));
      check "a definitional clause of a sum is malformed"
        (Certificate_replay.unsupported quotation
           (single ~added:[{Table.operator = Operator.Add; arguments = []; sort = Sort.Integer}] definition)
         = Some (Certificate_replay.Malformed "a definitional clause names a node that has no definitional clauses"));
      check "a string clause that the engine never sends is malformed before the interface it would read"
        (Certificate_replay.unsupported quotation
           (single (Basic.String (Strings.Reduction (number (Smt_terms.size quotation), number 0))))
         = Some (Certificate_replay.Malformed "a reduction names an absent node")));
  run "the leaf gate names the fact that a clause over SMT-LIB's alphabet lacks" (fun () ->
      let quotation = Smt_terms.create ~control:(control ()) ~signature () in
      let base = Smt_terms.size quotation in
      (* A string constant x, the class [a-b] and the membership of x in it,
         whose denial's first clause, [m; ¬(ℓ(x) = 1); x ∈ Σ ∖ [a-b]], holds
         only of a word over the alphabet. *)
      let added = [
        {Table.operator = Operator.Constant (number 0); arguments = []; sort = Sort.String};
        {Table.operator = Operator.Text (Str.Regex (Regex.Characters [Engine.Interval (number 97, number 98)]));
         arguments = []; sort = Sort.RegularLanguage};
        {Table.operator = Operator.Text Str.Member; arguments = [number base; number (base + 1)];
         sort = Sort.Boolean}] in
      let denied = single ~added (Basic.String (Strings.UnfoldNegated (number (base + 2), number 0))) in
      check "the outside clause of an unanchored word lacks an asserted membership"
        (match Certificate_replay.unsupported quotation denied with
         | Some (Certificate_replay.Context reason) ->
             String.starts_with ~prefix:"the outside clause of a denied membership in a class" reason
         | Some _ | None -> false);
      check "an asserted membership of the word anchors it"
        (match Certificate_replay.unsupported ~asserted:[base + 2] quotation denied with
         | Some (Certificate_replay.Context _) -> false
         | Some _ | None -> true));
  finish ()
