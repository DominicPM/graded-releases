(** [partial fun] in a theory over the prelude alone: a function whose
    recursion never ends on some arguments, its published laws, and proofs
    that use them. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories = [ "Prelude.Prelude" ] end)

let initial = Theory.import ~name:(Theory_name.of_string "Partial") Fixture.theory []

let checked body = check_theory initial "Partial" body

let half = {|
/// Halving, whose recursion never ends at an odd number.
partial fun half : nat → nat where
  half Zero = Zero |
  half (Suc Zero) = half (Suc Zero) |
  half (Suc (Suc n)) = Suc (half n)
|}

let lemmas = {|
/// Halving terminates at two, where its result is one.
lemma half_two:
  assumes half.argument t = Suc (Suc Zero)
    shows half.result t = Suc Zero
proof -
  have half.graph Zero Zero
    by (rule half.graph.intro) simp
  then have half.terminates Zero
    by (auto simp: half.terminates.def)
  then obtain u where zero: half.argument u = Zero
    using half.terminating.range
    by blast
  have half.result u = Zero
    using half.equations(1) zero
    by blast
  then show ?thesis
    using half.equations(3)[of Zero t u] assms zero
    by simp
qed

/// Halving never terminates at one.
lemma half_one_diverges:
  shows ¬ half.terminates (Suc Zero)
proof -
  have ∀n. half.terminates n ⇒ n ≠ Suc Zero
  proof (rule half.domain_induct)
    fix n r
    assume step: case n of Zero ⇒ r = Zero
                   | Suc n' ⇒ case n' of Zero ⇒ Suc Zero ≠ Suc Zero ∧ half.graph (Suc Zero) r
                                | Suc n'' ⇒ ∃result. (n'' ≠ Suc Zero ∧ half.graph n'' result) ∧ r = Suc result
    show n ≠ Suc Zero
    proof
      assume n = Suc Zero
      then show ⊥
        using step
        by simp
    qed
  qed
  then show ?thesis
    by blast
qed

/// Halving's graph relates no result to one: induction on the graph, the
/// method reading its relation from the chained fact.
lemma half_graph_not_one:
  assumes related: half.graph n r
    shows n ≠ Suc Zero
  using related
  by (induct rule: half.graph.induct) auto
|}

let computed = {|
/// Halving two returns one: the computation unfolds through its call.
lemma half_two_returns:
    shows delay.converges (half (Suc (Suc Zero))) (Suc Zero)
proof -
  have delay.converges (half Zero) Zero
    by (simp add: half.unfold)
  then show ?thesis
    by (simp add: half.unfold delay.bind_converges)
qed

/// Halving one never returns, since one is outside its domain.
lemma half_one_never_returns:
    shows ¬ delay.converges (half (Suc Zero)) r
proof -
  have delay.converges (half (Suc Zero)) r ⇒ half.terminates (Suc Zero)
    using half.converges
    by (auto simp: half.terminates.def)
  then show ?thesis
    using half_one_diverges
    by blast
qed
|}

let local = {|
/// Supply a value to a function of it.
def supply : α → (α → β) → β where
  supply value body = body value

/// `let x = a in b` is `supply a (λx. b)`.
notation local_definition : "let" binder x over body "=" value:0 "in" body:0 at 0 = supply value (λx. body)

/// Counting down, a local definition naming the predecessor.
partial fun shrink : nat → nat where
  shrink Zero = Zero |
  shrink (Suc n) = (let m = n in Suc (shrink m))

/// Doubling, a local definition naming a call's result.
partial fun double : nat → nat where
  double Zero = Zero |
  double (Suc n) = (let m = double n in Suc (Suc m))
|}

let local_lemmas = {|
/// Counting down from one returns one, read through the local definition.
lemma shrink_one:
    shows shrink.graph (Suc Zero) (Suc Zero)
proof -
  have zero: shrink.graph Zero Zero
    by (rule shrink.graph.intro) simp
  show ?thesis
    by (rule shrink.graph.intro) (simp add: supply.def zero)
qed

/// Doubling one returns two, computed through the local definition.
lemma double_one_returns:
    shows delay.converges (double (Suc Zero)) (Suc (Suc Zero))
proof -
  have delay.converges (double Zero) Zero
    by (simp add: double.unfold)
  then show ?thesis
    by (simp add: double.unfold supply.def delay.bind_converges)
qed
|}

let show (checked : Theory_document.checked) theorem =
  Printer.string_of_term_in (Printer.options (Theory.syntax checked.theory)) (Theory.scope checked.theory)
    (Kernel.conclusion theorem)

let facts (checked : Theory_document.checked) name = (Theory.fact checked.theory (Ident.of_string ("Partial." ^ name))).theorems

let constructive checked name =
  let theorems = facts checked name in
  check (name ^ " is published, closed and constructive")
    (theorems <> [] && List.for_all (fun theorem -> Kernel.hypotheses theorem = [] && is_constructive theorem) theorems)

let () =
  run "its laws compute a result and prove a divergence" (fun () ->
      match checked (half ^ lemmas) with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked -> List.iter (constructive checked) [ "half_two"; "half_one_diverges"; "half_graph_not_one" ]);
  run "its computation returns where the graph relates and nowhere else" (fun () ->
      match checked (half ^ lemmas ^ computed) with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked -> List.iter (constructive checked) [ "half_two_returns"; "half_one_never_returns" ]);
  run "a local definition around a call is kept in the laws" (fun () ->
      match checked (local ^ local_lemmas) with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          List.iter (fun name -> constructive checked name)
            [ "shrink.graph.cases"; "shrink.equations"; "shrink.unfold"; "double.graph.cases"; "double.equations";
              "double.unfold"; "shrink_one"; "double_one_returns" ];
          let stated name = String.concat "\n" (List.map (show checked) (facts checked name)) in
          check_eq "the graph keeps the local definition" ~show:Fun.id
            {|∀n r.
  shrink.graph n r ⇔
    (case n of Zero ⇒ r = Zero
       | Suc n' ⇒ let m = n' in
                    ∃result. shrink.graph m result ∧ r = Suc result)|}
            (stated "shrink.graph.cases");
          check_eq "an equation keeps the local definition" ~show:Fun.id
            {|∀t. shrink.argument t = Zero ⇒ shrink.result t = Zero
∀n t.
  shrink.argument t = Suc n ⇒
    (let m = n in
       ∀u. shrink.argument u = m ⇒ shrink.result t = Suc (shrink.result u))|}
            (stated "shrink.equations");
          check_eq "the computation keeps the local definition" ~show:Fun.id
            {|∀n r.
  delay.converges (shrink n) r ⇔
    delay.converges
    (case n of Zero ⇒ Now Zero
       | Suc n' ⇒ let m = n' in
                    delay.bind (shrink m) (λresult. Now (Suc result)))
    r|}
            (stated "shrink.unfold");
          check_eq "a call's result is bound before the local definition" ~show:Fun.id
            {|∀n r.
  double.graph n r ⇔
    (case n of Zero ⇒ r = Zero
       | Suc n' ⇒ ∃result.
                    double.graph n' result ∧
                      (let m = result in r = Suc (Suc m)))|}
            (stated "double.graph.cases");
          check_eq "its equation" ~show:Fun.id
            {|∀t. double.argument t = Zero ⇒ double.result t = Zero
∀n t u.
  double.argument t = Suc n ⇒
    double.argument u = n ⇒
      (let m = double.result u in double.result t = Suc (Suc m))|}
            (stated "double.equations");
          check_eq "its computation" ~show:Fun.id
            {|∀n r.
  delay.converges (double n) r ⇔
    delay.converges
    (case n of Zero ⇒ Now Zero
       | Suc n' ⇒ delay.bind (double n')
                  (λresult. let m = result in Now (Suc (Suc m))))
    r|}
            (stated "double.unfold"));
  run "a call under another combinator's abstraction is refused" (fun () ->
      rejected "a call under an abstraction" ~code:"declaration.failed"
        ~message:"partial recursion: a recursive call under a binder has no graph; call the function outside the abstraction"
        (checked "def repeat : α → (α → α) → α where repeat value body = body (body value)\n\
                  partial fun loop : nat → nat where loop n = repeat n (λm. loop m)"));
  run "a partial function takes no termination proof or attribute" (fun () ->
      rejected "a termination proof" ~code:"theory.syntax"
        ~message:"a partial function needs no termination proof; define it with fun to prove one"
        (checked "partial fun spin : nat → nat where spin n = spin n termination relation (λa b. ⊥) by simp");
      rejected "an attribute" ~code:"parse.expected"
        ~message:"partial fun takes no attributes: only a fun's equations join the simplifier, and [simp del] after a fun's name keeps them out"
        (checked "partial fun spin [simp del] : nat → nat where spin n = spin n"));
  run "partial is still a name" (fun () ->
      check_ok "a definition named partial"
        (checked "def partial : nat → nat where partial n = n\nlemma partial_zero:\n  shows partial Zero = Zero\nby (simp add: partial.def)"));
  finish ()
