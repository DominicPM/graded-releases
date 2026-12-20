(** Well-founded definitions reconstruct kernel proofs before publication. *)
open Graded
open Check
open Kernel

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison";
     "Arithmetic.Natural.WellFounded"; "Relation.Basic"; "Order.WellFounded"] end)
let theory = Theory.import ~name:(Theory_name.of_string "RecursionTest") Fixture.theory []
let theory = List.fold_left (fun theory namespace ->
    fst (Theory.apply theory (Command.Open (Ident.of_string namespace)))) theory
    ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.WellFounded"]
let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems

let source body =
  let document = parse_theory (Source.make ~uri:"file:///RecursionTest.grd" ~version:1
      ("theory RecursionTest where " ^ body ^ " ")) |> success in
  Theory_document.check theory document

let checked body = (success (source body)).Theory_document.theory

let closed name theory =
  let theorems = (Theory.fact theory (Ident.of_string ("RecursionTest." ^ name))).theorems in
  List.iter (fun theorem ->
      check (name ^ " is closed and constructive")
        (grade theorem = World.intuitionistic && hypotheses theorem = [] && context theorem = [])) theorems

let () =
  run "a variable equation retains lazy case branches" (fun () ->
      let theory = checked
          "fun by_case : nat → nat where by_case n = (case n of Zero ⇒ Zero | Suc k ⇒ by_case k) \
           termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)" in
      closed "by_case.equations" theory;
      check "unrestricted equations are not default computation rules"
        (Option.is_none (Theory.find_fact theory (Ident.of_string "RecursionTest.by_case.simps"))));
  run "a terminating function's constant is declared by its command" (fun () ->
      let document = success (source "fun countdown : nat → nat where countdown Zero = Zero | countdown (Suc n) = countdown n \
                                       termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)") in
      let declared = List.concat_map (fun (result : Theory_document.result) -> result.declared) document.results in
      check "the constant is among what the command declares"
        (List.mem {Documentation.kind = Constant; name = Ident.of_string "RecursionTest.countdown"} declared);
      check "so are its equations"
        (List.mem {Documentation.kind = Fact; name = Ident.of_string "RecursionTest.countdown.equations"} declared));
  run "a relation written as an abstraction orders the calls" (fun () ->
      let theory = checked
          "fun settle : nat → nat where settle Zero = Zero | settle (Suc n) = settle n \
           termination relation (λm n. n = Suc m) \
           proof - \
             have ∀P. (∀x. (∀y. x = Suc y ⇒ P y) ⇒ P x) ⇒ ∀x. P x \
             proof intro \
               show P x \
                 by (induct x; auto intro: ‹∀x. (∀y. x = Suc y ⇒ P y) ⇒ P x›) \
             qed \
             then show ?thesis \
               by (auto intro: Prelude.WellFounded.well_founded_intro) \
           qed" in
      closed "settle.equations" theory;
      closed "settle.induct" theory;
      check "the executable entry carries the published functional induction principle"
        (match Code_registry.find (Theory.environment theory).code
                 (constant_symbol (Theory.signature theory) "RecursionTest.settle") with
         | Some {kind = Well_founded induction; _} ->
             List.equal (fun a b -> Syntax.compare_thm a b = 0) [induction]
               (Theory.fact theory (Ident.of_string "RecursionTest.settle.induct")).theorems
         | Some {kind = Plain | Structural | Corecursive _; _} | None -> false));
  run "a false termination proof publishes nothing" (fun () ->
      let at_failure = ref None in
      let outcome =
        Theory_document.check ~options:{Theory_document.default_check_options with on_failure = Some (fun prefix -> at_failure := Some prefix.theory)} theory
          (success (parse_theory (Source.make ~uri:"file:///RecursionTest.grd" ~version:1
             "theory RecursionTest where fun loop : nat → nat where loop n = loop n \
              termination relation Relation.Basic.empty by assumption "))) in
      rejected "self recursion fails" ~code:"proof.failed" ~message:"assumption: no assumption proves the goal" outcome;
      check "the failed command declares no constant"
        (match !at_failure with
         | Some failed -> not (List.mem_assoc "RecursionTest.loop" (Kernel.constants (Theory.signature failed)))
         | None -> false));
  run "a partial application is read as its eta-expansion, whose call needs a decrease at every argument, and malformed termination declarations are rejected" (fun () ->
      List.iter (fun (body, code, message) -> rejected ("declaration rejected: " ^ body) ~code ~message (source body))
        ["fun partial : nat → nat where partial Zero = Zero | partial (Suc n) = Function.Basic.identity partial n termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)",
         "proof.incomplete", "proof: unsolved goals";
         "fun no_argument : nat where no_argument = Zero termination relation Relation.Basic.empty by assumption",
         "declaration.failed", "recursion: expected an explicit argument";
         "fun missing : nat → nat where missing Zero = Zero termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)",
         "declaration.failed", "define: the equations do not cover missing (Suc n')"]);
  run "termination certificates retain their classical dependency" (fun () ->
      (* The certificate genuinely rewrites by excluded middle: a cut whose
         hypothesis the proof never needs charges nothing. *)
      let declaration bound =
        "lemma (at grade C) excluded: shows ∀p : prop. p ∨ ¬p by blast " ^
        "lemma (at grade C) certified: shows Prelude.WellFounded.well_founded (λm n : nat. ¬(∀p : prop. p ∨ ¬p)) " ^
        "using excluded by (simp; auto intro: Prelude.WellFounded.well_founded_intro) " ^
        "fun " ^ bound ^ "tagged : nat → nat where tagged n = Zero " ^
        "termination relation (λm n : nat. ¬(∀p : prop. p ∨ ¬p)) by (exact certified)" in
      rejected "the constructive default rejects a classical dependency" ~code:"proof.failed" ~message:"exact: grade C exceeds the goal's grade I" (source (declaration ""));
      let theory = checked (declaration "(at grade C) ") in
      let expected = World.classical in
      List.iter (fun suffix ->
          let theorem = List.hd (Theory.fact theory (Ident.of_string ("RecursionTest.tagged." ^ suffix))).theorems in
          check (suffix ^ " retains the dependency and closes its context")
            (grade theorem = expected && hypotheses theorem = [] && context theorem = []))
        ["equations"; "induct"; "unique"];
      (* The case rule reads the equations' patterns alone, so it owes
         nothing to the termination certificate. *)
      closed "tagged.cases" theory);
  run "an unfinished termination proof remains available to the editor" (fun () ->
      let prefix = ref None in
      let source = Source.make ~uri:"file:///RecursionTest.grd" ~version:1
          "theory RecursionTest where fun pending : nat → nat where pending n = Zero \
           termination relation Relation.Basic.empty proof show Prelude.WellFounded.well_founded \
           (Relation.Basic.empty : nat → nat → prop) by simp" in
      rejected "an unfinished proof is not accepted" ~code:"proof.missing_qed" ~message:"expected qed"
        (parse_theory ~on_failure:(fun document -> prefix := Some document) source);
      check "the parser retains the recursive declaration and its proof"
        (match !prefix with
         | Some {Theory_syntax.commands = [{node = Recursive_function _; _}]; _} -> true
         | _ -> false));
  run "direct certificate failure and cancellation preserve the builder" (fun () ->
      let presentation = Parser.parse_definition (Theory.syntax theory) ~scope:(Theory.scope theory)
          "fun atomic : nat → nat where atomic Zero = Zero | atomic (Suc n) = atomic n" in
      let order = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) "measure (λn : nat. n)" in
      ignore (Theory.run theory (fun environment ->
          let before = Environment.snapshot environment in
          let prepared = Well_founded_definition.prepare ~order (Well_founded_definition.analyse environment ~tuple:(Theory.tuple theory) presentation) in
          refused_with "a theorem for another obligation is rejected" "termination: the theorem does not prove the goal" (fun () ->
              Well_founded_definition.finish environment ~tuple:(Theory.tuple theory) ~fact ~bound:World.intuitionistic prepared
                (fact "Arithmetic.Natural.WellFounded.less_well_founded"));
          check "no failed declaration is published" (Signature.same_declarations (Environment.snapshot environment).syntax.signature before.syntax.signature);
          let termination = Tactics.prove ~bound:World.intuitionistic (Well_founded_definition.obligation prepared)
              (Reasoner.force ~rs:before.reasoner ~ss:before.simplifier [fact "Arithmetic.Natural.WellFounded.measure_well_founded"]) in
          refused_with "a termination proof above the requested grade is rejected" "termination: grade C exceeds the goal's grade I"
            (fun () -> Well_founded_definition.finish environment ~tuple:(Theory.tuple theory) ~fact ~bound:World.intuitionistic
                prepared (lift World.classical termination));
          check "no declaration of a proof above its grade is published"
            (Signature.same_declarations (Environment.snapshot environment).syntax.signature before.syntax.signature);
          let interrupted_fact name =
            if name = "Prelude.WellFounded.induction" then failwith "interrupted after specification"
            else fact name in
          fails_with "a failure after specification is rolled back" "interrupted after specification" (fun () ->
              Well_founded_definition.finish environment ~tuple:(Theory.tuple theory) ~fact:interrupted_fact ~bound:World.intuitionistic
                prepared termination);
          check "the signature is restored after specification"
            (Signature.same_declarations (Environment.snapshot environment).syntax.signature before.syntax.signature);
          let cancelled = ref false in
          let control = Search_control.start {Search_control.default with cancelled = (fun () -> !cancelled)} in
          cancelled := true;
          (match Well_founded_definition.prepare ~order (Well_founded_definition.analyse environment ~control ~tuple:(Theory.tuple theory) presentation) with
           | _ -> check "cancelled preparation was rejected" false
           | exception Search_control.Cancelled -> ());
          check "cancelled preparation is read only" (Signature.same_declarations (Environment.snapshot environment).syntax.signature before.syntax.signature))));
  (* A call under a local definition is reached with its variable bound to
     the definition's value: the termination obligation keeps the equation,
     without which [m] would be any natural number and the measure could not
     decrease. It is kept when a case analysis of [m] guards the call, and
     a definition bound to a call's result binds that result. *)
  run "a call under a local definition keeps its equation" (fun () ->
      let theory = checked
          "def supply : α → (α → β) → β where supply value body = body value \
           notation local_definition : \"let\" binder x over body \"=\" value:0 \"in\" body:0 at 0 = supply value (λx. body) \
           fun step_down : nat → nat where step_down Zero = Zero | step_down (Suc n) = (let m = n in step_down m) \
           termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded) \
           fun peel : nat → nat where peel Zero = Zero | peel (Suc n) = (let m = n in case m of Zero ⇒ Zero | Suc k ⇒ peel k) \
           termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded) \
           fun settle_twice : nat → nat where settle_twice Zero = Zero | settle_twice (Suc n) = (let m = settle_twice n in m + settle_twice n) \
           termination relation (measure (λn. n)) by (auto intro: Arithmetic.Natural.WellFounded.measure_well_founded)" in
      List.iter (fun name -> closed (name ^ ".equations") theory; closed (name ^ ".induct") theory)
        ["step_down"; "peel"; "settle_twice"]);
  run "preparation names what it refuses" (fun () ->
      let presentation text = Parser.parse_definition (Theory.syntax theory) ~scope:(Theory.scope theory) text in
      let term text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text in
      ignore (Theory.run theory (fun environment ->
          let prepare ?parameters spec order =
            Well_founded_definition.prepare ~order (Well_founded_definition.analyse environment ~tuple:(Theory.tuple theory) ?parameters spec) in
          refused_with "a relation on one argument of two"
            "recursion: the relation must compare tuples of explicit arguments" (fun () ->
              prepare (presentation "fun two : nat → nat → nat where two m Zero = m | two m (Suc n) = two m n")
                (term "measure (λn : nat. n)"));
          let shift = presentation "fun shift : nat → nat → nat where shift k Zero = k | shift k (Suc n) = shift (Suc k) n" in
          let k = Kernel.make_variable ("k", Syntax.nat_type) in
          refused_with "a call that changes a fixed parameter"
            "recursion: the recursive call shift (Suc k) n' changes the fixed parameter k to Suc k; fixed parameters are the same in every call"
            (fun () -> prepare ~parameters:[k] shift (term "measure (λn : nat. n)"));
          refused_with "a fixed parameter named otherwise in a later equation"
            "recursion: equation 2 names the fixed parameter k otherwise; fixed parameters are the same variables in every equation"
            (fun () -> prepare ~parameters:[k]
                (presentation "fun rename : nat → nat → nat where rename k Zero = k | rename j (Suc n) = rename j n")
                (term "measure (λn : nat. n)")))));
  run "a recursive datatype's immediate subterms are well-founded" (fun () ->
      let theory = checked
          "data tree α = Leaf | Node (tree α) α (tree α) \
           data shade = Light | Dark \
           lemma left: shows tree.subterm l (Node l a r) by simp \
           lemma leaf: shows ¬tree.subterm t Leaf by simp \
           lemma deep: shows well_founded (transitive_closure tree.subterm) \
             by (rule transitive_closure_well_founded[OF tree.subterm_well_founded])" in
      let display theorem =
        Printer.string_of_term (Printer.options (Theory.syntax theory)) (conclusion theorem)
        |> String.split_on_char '\n' |> List.map String.trim |> String.concat " " in
      let equations = (Theory.fact theory (Ident.of_string "RecursionTest.tree.subterm.simps")).theorems in
      check_eq ~show:(String.concat "\n") "one equation for each constructor names its recursive arguments"
        ["∀y. RecursionTest.tree.subterm y RecursionTest.Leaf ⇔ ⊥";
         "∀y t1 a t2. RecursionTest.tree.subterm y (RecursionTest.Node t1 a t2) ⇔ y = t1 ∨ y = t2"]
        (List.map display equations);
      closed "tree.subterm.simps" theory;
      closed "tree.subterm_well_founded" theory;
      check_eq ~show:Fun.id "the relation is well-founded"
        "Prelude.WellFounded.well_founded RecursionTest.tree.subterm"
        (display (List.hd (Theory.fact theory (Ident.of_string "RecursionTest.tree.subterm_well_founded")).theorems));
      closed "deep" theory;
      check "a datatype without recursive arguments has no subterm relation"
        (Option.is_none (Theory.find_fact theory (Ident.of_string "RecursionTest.shade.subterm_well_founded"))));

  finish ()
