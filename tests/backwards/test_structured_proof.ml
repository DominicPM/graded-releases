(** Structured proofs must discharge exactly their original obligations. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Data.Boolean.Basic"; "Data.List.Basic";
        "Foundations.Decidability"; "Sets.Set.Basic"] end)

let initial = Theory.import ~name:(Theory_name.of_string "Example") Fixture.theory []

let document ?(version = 0) body =
  Source.make ~uri:"file:///Example.grd" ~version ("theory Example where\n" ^ body ^ "\n")
  |> parse_theory |> success

let check ?extensions body = Theory_document.check ~options:{Theory_document.default_check_options with extensions = Option.value extensions ~default:[]} initial (document body)

(* A document whose imports reach the decision instances and
   [decidable_elim] only privately, through a theory that imports them
   without re-exporting, as a theory importing the asymptotics does. One
   load gives every theory, so their shared ancestors are one check. *)
let check_hidden_decisions =
  let theory = lazy (
    let hidden = ["Arithmetic.Integer.Order"; "Arithmetic.Natural.Decision"; "Data.List.Equality"; "Data.Nat.Equality";
                  "Foundations.Decidability"] in
    let visible = ["Arithmetic.Integer.Basic"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic";
                   "Arithmetic.Real.Basic"; "Data.List.Basic"; "Order.Linear"] in
    let loaded = Library_fixture.load_all Fixture.foundation (hidden @ visible) in
    let decisions = Theory.import ~name:(Theory_name.of_string "Decisions") Fixture.foundation
        (List.filteri (fun index _ -> index < List.length hidden) loaded) in
    Theory.import ~name:(Theory_name.of_string "Example") Fixture.foundation
      (decisions :: List.filteri (fun index _ -> index >= List.length hidden) loaded)) in
  fun body ->
    let header = "open Arithmetic.Integer.Basic\nopen Arithmetic.Natural.Basic\nopen Arithmetic.Real.Basic\n\
                  open Data.List.Basic\nopen Order.Linear\n" in
    Theory_document.check (Lazy.force theory) (document (header ^ body))

(* A document over an ordered field without Algebra.Ring.Ordered, which
   registers the law 0 < 1, as a theory that does not import it is. *)
let check_ordered_field =
  let field = lazy (Theory.import ~name:(Theory_name.of_string "OrderedField") Fixture.foundation
                      (Library_fixture.load_all Fixture.foundation
                         ["Algebra.Field.Ordered"; "Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Semiring"])) in
  fun body ->
    let header = "open Algebra.Field.Ordered\nopen Algebra.Monoid\n" in
    Theory_document.check (Theory.import ~name:(Theory_name.of_string "Example") (Lazy.force field) []) (document (header ^ body))

(* A document over the rationals, whose imports reach the instances of
   Arithmetic.Rational.CharacteristicZero only through their ancestry, as a
   theory that does not import it directly is. *)
let check_rationals =
  let rationals = lazy (Theory.import ~name:(Theory_name.of_string "Rationals") Fixture.foundation
                          (Library_fixture.load_all Fixture.foundation
                             ["Algebra.AbsoluteValue"; "Algebra.Field.Ordered"; "Algebra.Norm"; "Arithmetic.Rational.Basic";
                              "Arithmetic.Rational.Order"])) in
  fun body ->
    let header = "open Algebra.AbsoluteValue\nopen Algebra.Field.Ordered\nopen Algebra.Norm\n\
                  open Arithmetic.Rational.Basic\nopen Arithmetic.Rational.Order\n" in
    Theory_document.check (Theory.import ~name:(Theory_name.of_string "Example") (Lazy.force rationals) []) (document (header ^ body))

(* A document over the naturals without Arithmetic.Natural.Algebra, which
   declares their monoid instances, as a theory that does not import it is. *)
let check_naturals =
  let naturals = lazy (Theory.import ~name:(Theory_name.of_string "Naturals") Fixture.foundation
                         (Library_fixture.load_all Fixture.foundation
                            ["Algebra.Divisibility"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic";
                             "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Division"])) in
  fun body ->
    let header = "open Algebra.Divisibility\nopen Arithmetic.Natural.Addition\nopen Arithmetic.Natural.Basic\n\
                  open Arithmetic.Natural.Comparison\nopen Arithmetic.Natural.Division\n" in
    Theory_document.check (Theory.import ~name:(Theory_name.of_string "Example") (Lazy.force naturals) []) (document (header ^ body))

let check_bounds =
  let bounds = lazy (Theory.import ~name:(Theory_name.of_string "Bounded") Fixture.foundation
                       (Library_fixture.load_all Fixture.foundation
                          ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.Bounds"; "Arithmetic.Natural.Comparison"])) in
  fun body ->
    let header = "open Arithmetic.Natural.Basic\nopen Arithmetic.Natural.Bounds\nopen Arithmetic.Natural.Comparison\n" in
    Theory_document.check (Theory.import ~name:(Theory_name.of_string "Example") (Lazy.force bounds) []) (document (header ^ body))

let rejects' ?extensions name ~code ~message body =
  rejected name ~code ~message (check_theory ?extensions initial "Example" body)

let rejects name = rejects' name

(* A theory with a proposition [Opaque.c] specified by a classical theorem,
   so its support is classical and a term mentioning it exceeds a pure
   grade I allowance. *)
let opaque = lazy (fst (Theory.run initial (fun environment ->
    Environment.declare environment (fun signature ->
        let x = Kernel.make_variable ("x", Kernel.prop_type) and y = Kernel.make_variable ("y", Kernel.prop_type) in
        let witness = Logic.exists (Syntax.make_exists (x, Syntax.make_equation (x, Syntax.truth_term)))
            Syntax.truth_term (Conversion.reflexive Syntax.truth_term) in
        let both = Syntax.make_conjunction (Syntax.make_equation (x, Syntax.truth_term), Syntax.make_equation (y, Syntax.truth_term)) in
        let left, right = Logic.conjunct_pair (Conversion.assumption both) in
        let unique = Logic.uexists_intro witness
            (Logic.generalise_list [x; y] (Logic.discharge both (Kernel.transitivity left (Conversion.sym right)))) in
        let signature, _ = Kernel.new_specification signature "Opaque.c"
            (Kernel.lift (World.classical) unique) in
        signature, Logic.truth))))

let () =
  run "a numeral slot typed by its expansion is not read as an overlapping numeral notation" (fun () ->
      (* Inside the bundle, 0 and 1 also spell scalars, and $ takes its
         index at application level, where those readings parse; only the
         natural-number reading of the index elaborates, at any depth. *)
      check_ok "the column index is a natural number" (check {|
open Data.List.Basic

data scalar = Column nat | Constant nat | Equal scalar scalar

data query = Values nat | AntiJoin scalar query query

bundle Columns where
  notation column : "$" i:1000 at 1001 = Column i
  notation constant_numeral : n:numeral at 1001 = Constant (numeral (binary One Bit0 Bit1 n))
  notation constant_zero : "0" at 1001 = Constant 0
  notation constant_one : "1" at 1001 = Constant 1
  notation equal : infix "=" at 6 = Equal
  notation values : "VALUES" r:1000 at 1001 = Values r
  notation anti_join : a:14 "ANTI" "JOIN" b:15 "ON" c:0 at 14 = AntiJoin c a b
end

context includes Columns where
  def joined : query where joined = VALUES 3 ANTI JOIN VALUES 4 ON $1 = $0
  def compared : scalar where compared = $1 = 1
end

lemma joined_columns: shows joined = AntiJoin (Equal (Column 1) (Column 0)) (Values 3) (Values 4)
  by (simp add: joined.def)

lemma compared_column: shows compared = Equal (Column 1) (Constant 1)
  by (simp add: compared.def)
|}))

let () =
  run "incomplete proofs retain facts chained into their initial induction" (fun () ->
      let body = {|open Arithmetic.Natural.Basic
open Data.List.Basic
lemma recovered:
    fixes P : nat → prop
      and xs ls : list nat
      and deleted : nat
  assumes h: P deleted
    shows P deleted ∧ length xs = length xs ∧ ls = ls
using h
proof (induct xs arbitrary: ls deleted)
  case (Nil window removed)
  have kept: P removed using Nil.prems by assumption
  show ?case using kept by auto
next
  case (Cons a rest)
  show ?case by (simp add: )
qed
|} in
      let recover body =
        let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where\n" ^ body) in
        let prefix = ref None in
        let diagnostic = match parse_theory ~on_failure:(fun parsed -> prefix := Some parsed) source with
          | Error diagnostic -> diagnostic
          | Ok _ -> failwith "the malformed terminal method must fail parsing" in
        let failed = ref None in
        let result = Theory_document.check ~options:{Theory_document.default_check_options with parse_error = Some diagnostic; on_failure = Some (fun prefix -> failed := Some prefix)} initial (Option.get !prefix) in
        diagnostic, result, Option.get !failed in
      let parsing, result, failed = recover body in
      (match result with
       | Error diagnostic ->
           check_eq "the later syntax error remains the reported cause" ~show:Fun.id parsing.message diagnostic.message;
           check_eq "the later syntax error retains its location" ~show:Fun.id
             (Source.slice parsing.primary) (Source.slice diagnostic.primary)
       | Ok _ -> Check.check "an incomplete proof cannot publish a theorem" false);
      Check.check "the recovered induction exposes its actual premises"
        (List.exists (fun (snapshot : Proof_check.snapshot) ->
             match snapshot.context with
             | Some context -> List.mem_assoc "Nil.prems" context.facts
             | None -> false) (Theory_document.snapshots failed.failed_proof));
      Check.check "the failed theorem is not published"
        (Theory.find_fact failed.theory (Ident.of_string "Example.recovered") = None);
      let earlier = String.split_on_char '\n' body
        |> List.map (fun line -> if String.starts_with ~prefix:"  have kept:" line
            then "  have kept: ⊥ by assumption" else line)
        |> String.concat "\n" in
      let _, result, _ = recover earlier in
      (match result with
       | Error diagnostic ->
           check_eq "an earlier genuine failure is not hidden by recovery" ~show:Fun.id "proof.failed" (Diagnostic.code_name diagnostic.code)
       | Ok _ -> Check.check "a false earlier claim cannot be certified" false));
  (* The generalised variables of an induction and the premises chained under
     them are one block of the case, after the rule's own parameters and
     hypotheses. Naming a variable of the block beyond the parameters
     introduces the block, as the rule's parameters are introduced. *)
  run "naming a generalised variable introduces the chained premises of a case" (fun () ->
      List.iter (fun (name, body) -> check_ok name (check body))
        [ "unnamed remaining variables are fixed with fresh names", {|
open Arithmetic.Natural.Basic
open Data.List.Basic
lemma partly_named:
    fixes xs : list nat
      and m n : nat
      and P : nat → nat → prop
  assumes a: P m n
    shows P m n
  using a
proof (induct xs arbitrary: m n)
  case Nil
  show ?case
    using Nil.prems
    by assumption
next
  case (Cons y ys p)
  show ?case
    using Cons.prems
    by assumption
qed
|};
          "a rule of one's own, with named cases", {|
open Arithmetic.Natural.Basic
lemma custom_rule:
    fixes n m : nat
      and P : nat → prop
  assumes a: P m
    shows P m
  using a
proof (induct n arbitrary: m using nat.induct[case_names initial successor])
  case initial
  show ?case
    using initial.prems
    by assumption
next
  case (successor k j)
  show ?case
    using successor.prems
    by assumption
qed
|};
          "the premises restated after the case still check without names", {|
open Arithmetic.Natural.Basic
open Data.List.Basic
lemma restated:
    fixes xs : list nat
      and k : nat
      and P : nat → prop
  assumes a: P k
    shows ∀v : nat. P k ∧ v = v
  using a
proof (induct xs arbitrary: v)
  case Nil
  show ?case
    using Nil.prems
    by auto
next
  case (Cons y ys)
     fix w : nat
  assume kept: P k
  show P k ∧ w = w
    using kept
    by auto
qed
|} ]);
  run "citing the premises of a case that left them in the goal explains how to introduce them" (fun () ->
      let body = {|
open Arithmetic.Natural.Basic
open Data.List.Basic
lemma unnamed:
    fixes xs : list nat
      and k : nat
      and P : nat → prop
  assumes a: P k
    shows ∀v : nat. P k ∧ v = v
  using a
proof (induct xs arbitrary: v)
  case Nil
  show ?case
    using Nil.prems
    by auto
next
  case (Cons y ys)
  show ?case
    using Cons.prems
    by auto
qed
|} in
      match check body with
      | Ok _ -> Check.check "the unnamed block is not silently introduced" false
      | Error diagnostic ->
          check_eq "the fact is reported as unknown" ~show:Fun.id "fact.unknown" (Diagnostic.code_name diagnostic.code);
          Check.check ("the diagnostic says how to introduce the premises: " ^ diagnostic.message)
            (String.starts_with ~prefix:"unknown fact Cons.prems: case Cons introduced no premise" diagnostic.message
             && Check.contains diagnostic.message "case (Cons fields v)"));
  run "the premises under a quantifier left in the statement are explained without arbitrary" (fun () ->
      let body = {|
open Arithmetic.Natural.Basic
open Data.List.Basic
lemma quantified:
    fixes xs : list nat
      and k : nat
      and P : nat → prop
  assumes a: P k
    shows ∀v : nat. P k ∧ v = v
  using a
proof (induct xs)
  case Nil
  show ?case
    using Nil.prems
    by auto
next
  case (Cons y ys)
  show ?case
    using Cons.prems
    by auto
qed
|} in
      match check body with
      | Ok _ -> Check.check "the quantified premises are not silently introduced" false
      | Error diagnostic ->
          check_eq "the fact is reported as unknown" ~show:Fun.id "fact.unknown" (Diagnostic.code_name diagnostic.code);
          Check.check ("the diagnostic names a quantifier left in the statement: " ^ diagnostic.message)
            (String.starts_with ~prefix:"unknown fact Cons.prems: case Cons introduced no premise" diagnostic.message
             && Check.contains diagnostic.message "any ∀ left at the head of the statement's shows"
             && Check.contains diagnostic.message "case (Cons fields v)"));
  run "case names beyond the generalised variables are rejected" (fun () ->
      rejects "an excess case parameter" ~code:"proof.structured"
        ~message:"case Cons has fewer parameters than the names supplied" {|
open Arithmetic.Natural.Basic
open Data.List.Basic
lemma excess:
    fixes xs : list nat
      and k : nat
      and P : nat → prop
  assumes a: P k
    shows ∀v : nat. P k ∧ v = v
  using a
proof (induct xs arbitrary: v)
  case Nil
  show ?case
    using Nil.prems
    by auto
next
  case (Cons y ys w extra)
  show ?case
    using Cons.prems
    by auto
qed
|});
  (* induct reads the case names of a rule the proof holds by a label, as
     it reads a theory fact's, and names the branches by the rule it
     applied. *)
  run "induct names its branches by a local rule's case names" (fun () ->
      check_ok "a noted rule keeps its case names" (check {|
open Arithmetic.Natural.Basic
lemma noted_rule:
  fixes n : nat
  shows n = n
proof -
  note r = nat.induct[case_names initial successor]
  show ?thesis
  proof (induct n using r)
    case initial
    show ?case
      by refl
  next
    case (successor k)
    show ?case
      by refl
  qed
qed
|}));
  run "OF preserves unrelated polymorphic result types beside fixed caller types" (fun () ->
      let checked = Work_budget.with_limit ~steps:1000000 ~poll:(fun () -> ()) (fun () -> check {|
lemma phantom_rule:
  assumes p
    shows ∀z : β. z = z
by auto
lemma caller:
    fixes marker : β
  assumes h: marker = marker ∧ p
    shows ∀z : γ. z = z
proof -
  have known: p
    using h
    by auto
  show ?thesis
    by (rule phantom_rule[OF known])
qed
|}) |> success in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "caller")).theorems in
      Check.check "the remaining type stays independent in a closed constructive proof"
        (closed_constructive theorem));
  run "witnesses infer polymorphic constants at the existential type" (fun () ->
      let checked = success (check {|open Data.List.Basic
lemma empty_witness:
  fixes a : α
  shows ∃xs : list β. xs = []
by (witness ([])) refl
|}) in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "empty_witness")).theorems in
      Check.check "a polymorphic witness reconstructs a closed constructive theorem"
        (Kernel.hypotheses theorem = [] && Kernel.context theorem = [] && Kernel.grade theorem = World.intuitionistic);
      Check.check "an explicitly incompatible type cannot be reinterpreted"
        (match check {|open Data.List.Basic
lemma wrong_witness:
  fixes xs : list α
  shows ∃ys : list β. ys = []
by (witness xs) refl
|} with
         | Error diagnostic -> diagnostic.phase = Diagnostic.Elaboration
         | Ok _ -> false));
  run "proof auto receives the chained facts" (fun () ->
      let body show = {|lemma chained_auto:
  fixes p q : prop
  shows p ∧ q ⇒ q
proof
  assume h: p ∧ q
  have both: p ∧ q by (rule h)
  |} ^ show ^ {|
qed
|} in
      check_ok "the document checks" (check (body "from both show q proof auto qed"));
      rejects "proof auto does not read an uncited local fact" ~code:"proof.incomplete" ~message:"proof: unsolved goals"
        (body "show q proof auto qed"));
  run "a chained fact is a premise of the method once" (fun () ->
      (* Besides the binding of the claim that proved it, the fact [then]
         or [from] chains was a premise twice: as the current fact and
         again as the chained one. *)
      let variable name = Kernel.make_variable (name, Kernel.prop_type) in
      let q = variable "q" and r = variable "r" in
      let qr = Syntax.make_implication (q, r) in
      let checked = success (check {|lemma chained_once:
    fixes p q r : prop
  assumes pp: p
      and pq: p ⇒ q
      and qr: q ⇒ r
    shows r
proof -
  have q
    using pp pq
    by iprover
  then show r
    using qr
    by iprover
qed

lemma chained_from:
    fixes q r : prop
  assumes qr: q ⇒ r
    shows q ⇒ r
proof -
  from qr show q ⇒ r
    by iprover
qed|}) in
      let goals = List.concat_map (fun result -> List.concat_map (fun (snapshot : Proof_check.snapshot) ->
          if snapshot.focused && snapshot.phase = Proof_check.Before then snapshot.goals else [])
          (Theory_document.snapshots result.Theory_document.proof)) checked.results in
      let method_goal w = match List.find_opt (fun (goal : Tactics.goal) -> Kernel.alpha_equal goal.w w) goals with
        | Some goal -> goal.asl
        | None -> failwith "no method was run on the goal" in
      let chained statement asl = List.filter (fun (name, th) ->
          (name = "" || name = "this") && Kernel.alpha_equal (Kernel.conclusion th) statement) asl in
      Check.check_eq "then and using chain the claim's fact once" ~show:string_of_int 1 (List.length (chained q (method_goal r)));
      Check.check_eq "from chains its fact once" ~show:string_of_int 1 (List.length (chained qr (method_goal qr))));
  run "a chained command is one step, observed once" (fun () ->
      let checked = success (check {|lemma chained_steps:
    fixes q r : prop
  assumes qr: q ⇒ r
      and holds: q
    shows r
proof -
  note holds
  hence q
    by (exact this)
  thus r
    using qr
    by iprover
qed|}) in
      let observed = List.concat_map (fun result -> List.filter_map (fun (snapshot : Proof_check.snapshot) ->
          if snapshot.focused then None
          else match snapshot.phase with
            | Proof_check.Before -> Some ("before " ^ Source.slice snapshot.range)
            | After -> Some ("after " ^ Source.slice snapshot.range)
            | Failed | Finalised _ -> None)
          (Theory_document.snapshots result.Theory_document.proof)) checked.results in
      let count text = List.length (List.filter (String.starts_with ~prefix:text) observed) in
      (* [hence] and [thus] are chained claims; a claim is observed over
         its statement too, before its proof. *)
      List.iter (fun phase ->
          Check.check_eq ("the chained claim is observed once " ^ phase) ~show:string_of_int 1
            (count (phase ^ " hence q\n    by"));
          Check.check_eq ("the chained conclusion is observed once " ^ phase) ~show:string_of_int 1
            (count (phase ^ " thus r\n    using")))
        ["before"; "after"]);
  run "a claim concluding a variable it generalises is reported" (fun () ->
      (* [False] names no constant, so the claim is that [p] implies every
         proposition: almost certainly [⊥] was meant. *)
      let reported claim =
        let checked = success (check ({|lemma contradictory:
    fixes p : prop
  assumes absurd: p ⇒ ⊥
      and holds: p
    shows ⊥
proof -
  have |} ^ claim ^ {|
    using absurd holds that
    by iprover
  then show ⊥
    using absurd holds
    by iprover
qed|})) in
        List.concat_map (fun (result : Theory_document.result) -> List.filter (fun (warning : Diagnostic.t) ->
            warning.code = Diagnostic.Proof_variable_conclusion) result.warnings) checked.results in
      (match reported "missing: False if p" with
       | [warning] ->
           Check.check_eq "the warning is at the claim" ~show:Fun.id "False if p" (Source.slice warning.primary);
           Check.check ("the warning names the variable and falsity: " ^ warning.message)
             (String.starts_with ~prefix:"“False” is read as a proposition variable" warning.message
              && Check.contains warning.message "falsity is written “⊥”")
       | warnings -> Check.check_eq "one warning" ~show:string_of_int 1 (List.length warnings));
      Check.check "a variable named after for is meant" (reported "missing: False if p for False" = []);
      Check.check "a variable a premise mentions is an elimination's" (reported "missing: False if p ⇒ False" = []);
      Check.check "falsity is no variable" (reported "missing: ⊥ if p" = []));
  run "basic methods say what they need of the goal" (fun () ->
      List.iter (fun (script, message) ->
          rejects ("the method " ^ script) ~code:"proof.failed" ~message ("lemma bad: shows ⊤ by " ^ script))
        [ "left", "left: the goal is not a disjunction";
          "right", "right: the goal is not a disjunction";
          "split", "split: the goal is neither a conjunction nor an equivalence";
          "ext", "ext: the goal is not an equation between functions";
          "unique", "unique: the goal is not a unique existence claim";
          "intro", "intro: the goal has no parameter or premise to introduce";
          "(witness (Zero))", "witness: the goal is not an existential claim" ];
      rejects "truth names its own condition" ~code:"proof.failed" ~message:"truth: the goal is not ⊤"
        "lemma bad: shows ⊥ ⇒ ⊥ by truth";
      rejects "exact names its own condition" ~code:"proof.failed" ~message:"exact: the theorem does not prove the goal"
        "lemma bad: fixes p : prop assumes h : p shows p ∧ p by exact h");
  run "intro opens a defined predicate by its one registered introduction rule" (fun () ->
      (* s ⊆ t has no parameter or premise of its own, but Sets.Set.Basic
         registers subset_intro for it, so intro opens it and introduces
         what the rule leaves. Two rules apply to x ∈ s ∪ t, so there is no
         one way to introduce it. *)
      check_ok "the document checks" (check {|open Sets.Set.Basic

lemma included:
  fixes A B : set ν
  assumes h : ∀a. a ∈ A ⇒ a ∈ B
  shows A ⊆ B
using h
by (intro; blast)|});
      rejects "a goal two introduction rules apply to is not introduced" ~code:"proof.failed"
        ~message:"intro: the goal has no parameter or premise to introduce, and several introduction rules apply to it; name one with rule"
        "open Sets.Set.Basic\n\nlemma joined: fixes A B : set ν and x : ν assumes h : x ∈ A shows x ∈ A ∪ B by intro");
  run "fix names a parameter the initial method fixed" (fun () ->
      (* proof (intro) fixes the goal's variable a and leaves a ∈ B: a fix
         of a then names it, and assume names its premise. A fix of a name
         the method did not fix is told which ones it did. *)
      check_ok "the document checks" (check {|open Sets.Set.Basic

lemma pointwise:
  fixes A B : set ν
  assumes inclusion: A ⊆ B
  shows ∀a. a ∈ A ⇒ a ∈ B
proof (intro)
  fix a
  assume member: a ∈ A
  show a ∈ B
    using inclusion member
    by blast
qed|});
      rejects "a name the method did not fix" ~code:"proof.fix_type"
        ~message:"give this fixed variable a type: the goal has no parameter left to fix, and the initial method fixed a; fix a names it"
        {|open Sets.Set.Basic

lemma pointwise:
  fixes A B : set ν
  assumes inclusion: A ⊆ B
  shows ∀a. a ∈ A ⇒ a ∈ B
proof (intro)
  fix b
  assume member: b ∈ A
  show b ∈ B
    using inclusion member
    by blast
qed|});
  run "fix names a parameter the initial method named after a rule" (fun () ->
      (* proof (intro) opens A ⊆ B by subset_intro, whose binder names the
         member it fixes x: the author has not named it, so fix a names it
         a, as after proof (rule subset_intro). *)
      let inclusion fixing = Printf.sprintf {|open Sets.Set.Basic

lemma included:
    fixes A B : set ν
  assumes pointwise: ∀a. a ∈ A ⇒ a ∈ B
    shows A ⊆ B
proof (%s)
  fix a
  assume member: a ∈ A
  show a ∈ B
    using pointwise member
    by blast
qed|} fixing in
      check_ok "fixed after proof (intro)" (check (inclusion "intro"));
      check_ok "fixed after proof (rule subset_intro)" (check (inclusion "rule subset_intro")));
  run "a named rule meets a statement with shows alone under its parameters" (fun () ->
      (* With shows alone the goal is ∀x A B. x ∈ insert x A ∪ B, which
         grow's conclusion meets only once x, A and B are fixed, as fixes
         would have fixed them. A rule that meets no instance of the body
         is refused as it was, for the goal as stated. *)
      let grow = {|open Sets.Set.Basic

lemma grow:
    fixes A B : set ν
      and x : ν
  assumes member: x ∈ A
    shows x ∈ A ∪ B
  using member
  by blast
|} in
      check_ok "the document checks" (check (grow ^ {|
lemma grown:
  shows x ∈ insert x A ∪ B
  by (rule grow; simp)|}));
      rejects "a rule that meets no instance of the body" ~code:"proof.failed"
        ~message:"rule: the theorem's conclusion does not match the goal"
        (grow ^ {|
lemma grown:
  shows x ∈ A ∩ B ⇒ x ∈ A
  by (rule grow; simp)|}));
  run "a term abbreviation is polymorphic in the types nothing fixes" (fun () ->
      (* Nothing fixes the type of w, so ?f is read at ν where it is
         applied to x, rather than at a type variable of its own. *)
      check_ok "the document checks" (check {|open Data.List.Basic

lemma singleton:
    fixes x : ν
    shows [x] = [x]
proof -
  let ?f = λw. [w]
  have ?f x = [x]
    by simp
  then show ?thesis
    by simp
qed|}));
  run "a term abbreviation is not polymorphic in the types an assumption fixes" (fun () ->
      (* Only the assumption mentions α, which fixes it for the whole
         proof as a fixed variable's type would: ?e is the empty list at α,
         not at a type of its own, so the assumption proves the claim. *)
      check_ok "the document checks" (check {|open Data.List.Basic

lemma held:
  assumes empty: length ([] : list α) = 0
    shows ⊤
proof -
  let ?e = ([] : list α)
  have length ?e = 0
    by (rule empty)
  show ?thesis
    by truth
qed|}));
  run "an assumption naming only the goal's parameters is refused" (fun () ->
      (* With shows alone, x and A are quantified in the goal: assuming
         x ∈ A would assume it of every x and A, at a type of its own. *)
      rejects "an assumption about unfixed parameters" ~code:"proof.structured"
        ~message:"an assumption may only use parameters already fixed in this proof; x A are quantified in the goal, not fixed: \
                  a statement with neither fixes nor assumes quantifies its free variables in its goal; the line fixes x A in the \
                  statement fixes them for the whole proof, and fix x A here fixes them"
        {|open Sets.Set.Basic

lemma joined:
  shows x ∈ A ⇒ x ∈ A ∪ B
proof -
  assume member: x ∈ A
  show x ∈ A ∪ B
    using member
    by blast
qed|};
      check_ok "the document checks" (check {|open Sets.Set.Basic

lemma joined:
  shows x ∈ A ⇒ x ∈ A ∪ B
proof -
  fix x A B
  assume member: x ∈ A
  show x ∈ A ∪ B
    using member
    by blast
qed|}));
  run "fix names a variable an induction case fixed" (fun () ->
      (* case Zero fixes the a its statement quantifies, which case (Suc k)
         leaves quantified: fix a is the same step in both. *)
      check_ok "the document checks" (check {|open Arithmetic.Natural.Addition

lemma swapped:
  shows ∀a. plus_nat.add a n = plus_nat.add n a
proof (induct n)
  case Zero
  fix a
  show plus_nat.add a Zero = plus_nat.add Zero a
    by simp
next
  case (Suc k)
  fix a
  show plus_nat.add a (Suc k) = plus_nat.add (Suc k) a
    using Suc
    by (simp add: add_comm)
qed|});
      (* The a that arbitrary: generalises stays fixed outside the cases,
         so in each its generalisation is a', which fix a' names. *)
      let generalised fixing = Printf.sprintf {|open Arithmetic.Natural.Addition

lemma swapped:
    fixes a n : nat
    shows plus_nat.add a n = plus_nat.add n a
proof (induct n arbitrary: a)
  case Zero
  fix a'
  show plus_nat.add a' Zero = plus_nat.add Zero a'
    by simp
next
  case (Suc k)
  fix %s
  show plus_nat.add a' (Suc k) = plus_nat.add (Suc k) a'
    using Suc
    by (simp add: add_comm)
qed|} fixing in
      check_ok "the document checks" (check (generalised "a'"));
      rejects "fix of the generalised variable by the fixed one's name" ~code:"proof.structured"
        ~message:"fixed variable a already exists outside this block, and the goal's parameter a is another variable of that \
                  name, as one arbitrary: generalises in an induction's case is; fix a' names the parameter"
        (generalised "a"));
  run "blast takes a denied inclusion apart for one witness" (fun () ->
      (* An inclusion nothing proves is denied, and subset_intro meets the
         denial at every level, taking it apart for a witness each time;
         under one witness the branch repeats itself, so the search spends
         no more at depth 8 than at depth 4, where it once spent hundreds
         of times more. Cited, the pointwise inclusion still proves it. *)
      let inclusion depth = Printf.sprintf {|open Sets.Set.Basic

lemma included:
    fixes A B : set ν
    shows A ⊆ B
  by (blast (depth %d))|} depth in
      let cost depth = snd (work (fun () ->
          rejects (Printf.sprintf "an inclusion nothing proves at depth %d" depth) ~code:"proof.failed"
            ~message:"blast: no proof found" (inclusion depth))) in
      let shallow = cost 4 and deep = cost 8 in
      Check.check (Printf.sprintf "a refutation of A ⊆ B at depth 8 costs %d units of work, against %d at depth 4" deep shallow)
        (deep <= 2 * shallow);
      check_ok "the document checks" (check {|open Sets.Set.Basic

lemma included:
    fixes A B : set ν
  assumes pointwise: ∀a. a ∈ A ⇒ a ∈ B
    shows A ⊆ B
  using pointwise
  by blast|}));
  run "cases finds the published case theorems of pairs and unit" (fun () ->
      (* Both spellings of cases look the theorem up the same way, under the
         type's own name, as induct looks up type_name.induct. *)
      check_ok "the document checks" (check {|lemma pair_split:
  fixes p : nat × nat
  shows ∃a b. p = (a, b)
proof (cases p)
  case (pair a b)
  show ?thesis by (witness (a); witness (b); exact pair)
qed
lemma pair_split_method:
  shows ∀p : nat × nat. ∃a b. p = (a, b)
by (cases p; witness (a); witness (b); assumption)
lemma unit_split:
  fixes u : Prelude.Unit.unit
  shows u = Prelude.Unit.Unit
proof (cases u)
  case Unit
  show ?thesis by exact Unit
qed
lemma unit_split_method:
  fixes u : Prelude.Unit.unit
  shows u = Prelude.Unit.Unit
by (cases u; assumption)
|});
      rejects "the method form reports the structured form's condition" ~code:"proof.failed"
        ~message:"cases: the term's type is a type variable, which has no case theorem"
        "lemma bad: fixes x : α shows x = x by (cases x)");
  run "fixed variables, named assumptions and intermediate facts" (fun () ->
      let checked = check {|
/// Swap a conjunction using local facts.
lemma (at grade I) swap: shows p ∧ q ⇒ q ∧ p
proof
  fix p : prop
  fix q
  assume premise : p ∧ q

  have left_fact : p by iprover only: premise
  have right_fact : q by iprover only: premise

  apply split
  show q by exact right_fact
  show p by exact left_fact
qed
|} |> success in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "swap")).theorems in
      Check.check "closed kernel theorem" (Kernel.hypotheses theorem = [] && Kernel.context theorem = []);
      Check.check "constructive grade retained" (Kernel.grade theorem = World.intuitionistic);
      Check.check "local facts remain local" (List.for_all (fun fact ->
          not (List.mem (Ident.basename fact.Theory.name) ["premise"; "left_fact"; "right_fact"])) (Theory.facts checked.theory));
      Check.check "editor snapshots retain named assumptions" (List.exists (fun result ->
          List.exists (fun (snapshot : Proof_check.snapshot) ->
              List.exists (fun goal -> List.mem_assoc "left_fact" goal.Tactics.asl) snapshot.goals)
            (Theory_document.snapshots result.Theory_document.proof)) checked.results));

  run "checked induction principles and fixed parameters" (fun () ->
      let checked = check {|
lemma (at grade I) addition: shows Prelude.Addition.plus_nat.add n Zero = n
  by (induct n; repeat (intro | split); simp only: Arithmetic.Natural.Addition.add_zero Arithmetic.Natural.Addition.add_suc; refl)

lemma (at grade I) fixed_addition: shows Prelude.Addition.plus_nat.add n Zero = n
proof
  fix n : nat
  show Prelude.Addition.plus_nat.add n Zero = n
    by (induct n using nat.induct; repeat (intro | split); simp only: Arithmetic.Natural.Addition.add_zero Arithmetic.Natural.Addition.add_suc; refl)
qed

lemma (at grade I) bool_cases: shows Data.Boolean.Basic.bool.case ⊤ ⊤ b
  by (induct b; repeat (intro | split); simp)
|} |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": induction reconstructs a closed constructive theorem")
            (Kernel.context theorem = [] && Kernel.hypotheses theorem = [] && Kernel.grade theorem = World.intuitionistic))
        ["addition"; "fixed_addition"; "bool_cases"];
      rejects "wrong principle cannot prove the target" ~code:"proof.failed"
        ~message:"induct: the principle's predicate cannot be instantiated at this goal" {|
lemma (at grade I) wrong: shows (b:Data.Boolean.Basic.bool) = b by (induct b using nat.induct; simp)
|};
      rejects "arbitrary theorem cannot masquerade as induction" ~code:"proof.failed"
        ~message:"induct: the principle's predicate cannot be instantiated at this goal" {|
lemma (at grade I) wrong: shows n = (n:nat) by (induct n using Arithmetic.Natural.Addition.add_zero; simp)
|};
      ignore (check {|
lemma (at grade I) dependent: shows n = Zero ⇒ n = Zero
proof
  fix n : nat
  assume zero : n = Zero
  show n = Zero using zero by (induct n; simp)
qed
|} |> success));

  run "the assumption of a negation must be its body" (fun () ->
      rejects "the assumption of a negation must be its body" ~code:"proof.structured"
        ~message:"the exported result does not match any available obligation: it shows Q ⇒ ⊥, and the first open obligation is ¬P"
        "lemma bad: fixes P Q : prop assumes f : ⊥ shows ¬P proof assume q : Q show ⊥ by exact f qed");

  run "labels of a nested proof do not escape it" (fun () ->
      rejects "nested labels do not escape" ~code:"fact.unknown" ~message:"unknown fact inner" {|
lemma hidden: shows ⊤
proof
  have outer : ⊤
  proof
    have inner : ⊤ by truth
    show ⊤ by exact inner
  qed
  show ⊤ by exact inner
qed
|});

  run "structured proof boundaries reject unsound shortcuts" (fun () ->
      let unmatched = "the exported result does not match any available obligation" in
      rejects "assumptions must be premises" ~code:"proof.structured"
          ~message:(unmatched ^ ": it shows ⊥ ⇒ ⊤, and the first open obligation is ⊤ ⇒ ⊤")
          "lemma bad: shows ⊤ ⇒ ⊤ proof assume h : ⊥ show ⊤ by truth qed";
      rejects "show must match the current goal" ~code:"proof.structured"
          ~message:(unmatched ^ ": it shows ⊤, and the first open obligation is ⊥")
          "lemma bad: shows ⊥ proof show ⊤ by truth qed";
      rejects "qed does not assert a theorem" ~code:"proof.incomplete" ~message:"proof: unsolved goals"
          "lemma bad: shows ⊥ proof qed";
      rejects "fixed types are checked" ~code:"proof.fix_type"
          ~message:"the fixed variable has a different type from the goal parameter"
          "lemma bad: shows x = x proof fix x : nat show x = x by refl qed";
      rejects "duplicate labels rejected" ~code:"proof.duplicate_fact" ~message:"local fact h already exists"
          "lemma bad: shows ⊤ proof have h : ⊤ by truth have h : ⊤ by truth show ⊤ by truth qed";
      rejects "intermediate facts inherit the grade bound" ~code:"proof.failed"
          ~message:"blast: grade C exceeds the goal's grade I"
          {|lemma (at grade I) bad: shows ⊤ proof have classical : p ∨ ¬p by blast show ⊤ by truth qed|};
      let cheat = Ident.of_string "cheat", (fun _arguments _goal -> [], fun _ -> Logic.truth) in
      (match check ~extensions:[cheat]
          "lemma bad: shows ⊥ proof have false_fact : ⊥ by cheat show ⊥ by exact false_fact qed" with
       | Error diagnostic ->
           check_eq "forged nested tactic justification is the extension's fault" ~show:Fun.id
             "extension.execution: method cheat did not justify its refinement: proof: the proof has the wrong conclusion"
             ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
           check_eq "and is reported at its call" ~show:Fun.id "cheat" (Source.slice diagnostic.primary)
       | Ok _ -> Check.check "forged nested tactic justification rejected (accepted)" false);
      (* A fact's context is checked only as the refinement using it is
         justified, and is reported at that refinement. *)
      (match check "lemma bad: obtains x : α where ⊤ proof show ?thesis by (rule that[of (w:α)]; truth) qed" with
       | Error diagnostic -> check_eq "a late refusal is reported at its refinement" ~show:Fun.id
                               "by (rule that[of (w:α)]; truth)" (Source.slice diagnostic.primary)
       | Ok _ -> Check.check "a witness outside the context (accepted)" false));

  run "proof snapshot provenance follows source edits" (fun () ->
      let body = "lemma same: shows x = x proof fix x show x = x by refl qed" in
      let first = Theory_document.check initial (document body) |> success in
      let next = document ~version:1 ("\n\n" ^ body) in
      let second = Theory_document.check ~options:{Theory_document.default_check_options with previous = Some first} initial next |> success in
      Check.check "proof command reused" (second.reused = 1);
      Check.check "all snapshots point into the new source" (List.for_all (fun result ->
          List.for_all (fun (snapshot : Proof_check.snapshot) -> snapshot.range.source == next.source)
            (Theory_document.snapshots result.Theory_document.proof)) second.results));
  run "named induction branches preserve reconstruction when reordered" (fun () ->
      let checked = check {|
lemma (at grade I) named_addition: fixes n : nat shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n)
  case (Suc k)
  from Suc.IH show ?case by (simp add: Arithmetic.Natural.Addition.add_suc)
next
  case Zero
  show ?case by (simp add: Arithmetic.Natural.Addition.add_zero)
qed
|} |> success in
      let th = List.hd (Theory.fact checked.theory (Ident.of_string "named_addition")).theorems in
      Check.check "reordered cases remain closed" (Kernel.hypotheses th = [] && Kernel.context th = []);
      rejects "a missing case cannot complete" ~code:"proof.incomplete" ~message:"proof: unsolved goals" {|
lemma (at grade I) missing: fixes n : nat shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n)
  case Zero
  show ?case by (simp add: Arithmetic.Natural.Addition.add_zero)
qed
|});
  run "consider rejects missing branches, duplicate names and grade escalation" (fun () ->
      List.iter (fun (name, code, message, source) -> rejects name ~code ~message source)
        [ "a classical elimination exceeds the grade", "proof.failed", "blast: grade C exceeds the goal's grade I",
          {|lemma (at grade I) bad: fixes p : prop shows ⊤
            proof consider (yes) p | (no) ¬p by blast show ⊤ by truth qed|};
          "alternative names must be distinct", "proof.structured", "consider case names must be distinct",
          {|lemma (at grade I) bad: shows ⊤
            proof consider (same) ⊤ | (same) ⊤ by (intro; iprover) show ⊤ by truth qed|};
          "every alternative must be handled", "proof.incomplete", "proof: unsolved goals",
          {|lemma (at grade I) bad: fixes p q : prop assumes h : p ∨ q shows ⊤
            proof consider (a) p | (b) q using h by (intro; iprover)
              then show ⊤ proof cases case a show ⊤ by truth qed qed|};
          "an obtained premise proves nothing more", "proof.failed", "assumption: no assumption proves the goal",
          {|lemma (at grade I) bad: fixes P : α → α → prop assumes h : ∃x y. P x y shows ⊥
            proof from h obtain x y where p : P x y by auto
              show ⊥ by assumption qed|} ]);
  run "local statement inference rejects inconsistent shared parameters" (fun () ->
      rejects "one parameter cannot have two types across a bundle" ~code:"elaboration.application"
        ~message:"cannot unify prop with ℕ" {|
lemma bad: shows ⊤
proof have a : x = ⊤ and b : x = Zero for x by (split; refl) show ⊤ by truth qed
|});
  run "calculations reject missing conditions and mixed accumulation states" (fun () ->
      List.iter (fun (name, message, text) -> rejects name ~code:"proof.structured" ~message text)
        [ "a missing side condition", "no calculation rule composes these facts with the available side conditions", {|
lemma bad:
  fixes R : prop → prop → prop and x y z c : prop
  assumes transitivity : ∀a b d. c ⇒ R a b ⇒ R b d ⇒ R a d
      and a : R x y and b : R y z shows R x z
proof have first : R x y by exact a
  also have second : R y z by exact b
  finally (transitivity) show ?thesis by assumption qed
|}; "a relation calculation cannot accumulate", "finish the relation calculation before accumulating separate facts",
    {|lemma bad: shows ⊤ proof have a : ⊤ = ⊤ by refl also moreover show ⊤ by truth qed|} ]);
  run "routes to one calculation result take the weakest grade" (fun () ->
      (* A registered transitivity rule at grade C and equality's own
         transitivity reach one statement; that is no ambiguity, and the
         calculation rests on grade I alone. *)
      let variable name = Kernel.make_variable (name, Kernel.prop_type) in
      let x = variable "x" and y = variable "y" and z = variable "z" in
      let equation a b = Syntax.make_equation (a, b) in
      let classical_rule =
        let first = equation x y and second = equation y z in
        Kernel.lift World.classical
          (Logic.generalise_list [ x; y; z ]
             (Logic.discharge first (Logic.discharge second
                (Kernel.transitivity (Conversion.assumption first) (Conversion.assumption second))))) in
      let rules = Calculation_rules.add_trans Calculation_rules.empty [ classical_rule ] in
      let control = Search_control.start Search_control.default in
      let composed = Calculation_rules.compose ~control ~bound:World.classical ~facts:[] rules
          (Conversion.assumption (equation x y)) (Conversion.assumption (equation y z)) in
      Check.check "the composition is equality's, at grade I"
        (Kernel.alpha_equal (Kernel.conclusion composed) (equation x z)
         && World_name.name (Kernel.grade composed) = "I"));
  run "proof-local rule declarations inherit into nested claims and stay scoped" (fun () ->
      ignore (check {|
lemma (at grade I) local_rules: fixes p q : prop assumes h : p = q shows p = q
proof -
  declare h [simp]
  have nested : p = q by (simp (no_asm))
  show ?thesis by (simp (no_asm))
qed
|} |> success);
      rejects "nested registrations do not escape" ~code:"proof.failed" ~message:"simp: nothing to simplify" {|
lemma (at grade I) no_leak: fixes p q : prop assumes h : p = q shows p = q
proof -
  have nested : ⊤
  proof -
    declare h [simp]
    have local : p = q by (simp (no_asm))
    show ⊤ by truth
  qed
  show ?thesis by (simp (no_asm); refl)
qed
|});
  run "proof-local notation is inherited by nested proofs but not later lemmas" (fun () ->
      let prefix = {|
lemma (at grade I) local_syntax: shows Zero = Zero
proof -
  notation zero_mark : "local_zero" at 1001 = Zero
  have equal : local_zero = Zero by refl
  show ?thesis by exact equal
qed
|} in
      ignore (check prefix |> success);
      (* Without the notation, local_zero is a variable and the goal is
         quantified over it. *)
      rejects "local notation is restored on leaving the proof" ~code:"proof.failed" ~message:"refl: the goal is not an equation" (prefix ^ {|
lemma bad: shows local_zero = Zero by refl
|}));
  run "show rejects ambiguous refinements and unavailable branch dependencies" (fun () ->
      ignore (check {|lemma halves: shows ⊤ ∧ ⊤ proof show ⊤ by truth show ⊤ by truth qed
lemma same: fixes p : prop assumes hp : p shows p ∧ p proof show p by exact hp show p by exact hp qed|} |> success);
      rejects "a claim matching either conjunct differently is ambiguous" ~code:"proof.structured"
        ~message:"show matches more than one obligation; prove the combined claim or select a case explicitly"
        {|lemma bad: fixes a b : nat shows a = a ∧ b = b
proof
  have r: ∀x:nat. x = x by (intro; refl)
  show ∀x:nat. x = x by exact r
qed|};
      rejects "a branch assumption cannot reach a sibling branch" ~code:"fact.unknown" ~message:"unknown fact hp"
        {|lemma bad: fixes p q : prop assumes s: p ⇒ q shows (p ⇒ q) ∧ q
             proof apply split assume hp : p show q by (rule s; exact hp) show q by (rule s; exact hp) qed|});
  run "obtain splits its conditions at and, as have does" (fun () ->
      let checked = check {|
lemma (at grade I) pair: obtains x : nat where x = Zero and Zero = x
proof show ?thesis by (rule that[of Zero]; refl) qed
lemma (at grade I) use: shows ∃x:nat. x = Zero
using pair proof cases
  case (that x)
  show ?case by (witness x; exact that.hyps(1))
qed
|} |> success in
      let statement = Kernel.conclusion (List.hd (Theory.fact checked.theory (Ident.of_string "pair")).theorems) in
      check_eq ~equal:Kernel.alpha_equal "each obtains condition is its own premise" ~show:(Printer.string_of_term (Printer.options (Theory.syntax checked.theory)))
        (Parser.parse_prop (Theory.syntax checked.theory) "∀thesis. (∀x:nat. x = Zero ⇒ Zero = x ⇒ thesis) ⇒ thesis") statement;
      rejects "obtain takes no if clause" ~code:"proof.structured"
        ~message:"obtain states its conditions with where and and, not with if or for"
        "lemma bad: shows ⊤ proof obtain x : nat where h: x = x if ⊤ by (witness Zero; refl) show ⊤ by truth qed");
  run "obtain elaborates its parameters and conditions together" (fun () ->
      (* Alone, [y = x + x] leaves the type at which + is needed undetermined;
         the other condition fixes it, whichever clause comes first. *)
      ignore (check {|open Prelude.Operations
lemma (at grade I) later: shows ⊤
proof
  obtain x y where hx: x = Zero and hy: y = x + x by auto
  show ⊤ by truth
qed
lemma (at grade I) earlier: shows ⊤
proof
  obtain x y where hy: y = x + x and hx: x = Zero by auto
  show ⊤ by truth
qed
|} |> success);
      (* Alone, [point = n] leaves the type of n open, and the one pointed
         dictionary in scope, at α, would settle it there; the condition
         [H n = H n] settles it at nat, where the instance supplies the
         dictionary. What the claim determines wins over what the scope
         merely offers. *)
      ignore (check {|class pointed α where point : α
instance pointed nat where
  def point : nat where
    point = Zero
by truth
lemma (at grade I) scoped:
    fixes α : {pointed}
      and H : nat → α
    shows ⊤
proof
  obtain n where hp: point = n and hh: H n = H n by auto
  have H m = H m if point = m for m by simp
  show ⊤ by truth
qed
|} |> success);
      (* Typed together, the clauses leave the type of s open while
         [⟪x; s⟫] is read, but [identified] would need a marked dictionary
         at β, the fixed type of x, which neither the scope nor any
         instance supplies, and no later clause or default can change β.
         That reading is ill-typed when it is tried, so [tagged] is the
         only reading, in a statement and in a local claim alike. *)
      let ambiguous = {|class pointed α where point : α
class marked α where mark : α
def tag : β → α → prop where tag x r = ⊤
def same : marked α ⇒ α → α → prop where same x y = (x = y)
notation tagged : "⟪" x:0 ";" r:0 "⟫" at 1001 = tag x r
notation identified : "⟪" x:0 ";" r:0 "⟫" at 1001 = same x r
|} in
      ignore (check (ambiguous ^ {|lemma (at grade I) stated:
    fixes α : {pointed}
      and x : β
  assumes h: ⟪x; point⟫
    shows ⊤
by truth
|}) |> success);
      ignore (check (ambiguous ^ {|lemma (at grade I) claimed:
    fixes α : {pointed}
      and x : β
    shows ⊤
proof
  obtain s where hp: point = s and hr: ⟪x; s⟫
    by (auto simp: tag.def)
  show ⊤ by truth
qed
|}) |> success);
      (* A condition naming an implicit theorem parameter fixes it, and the
         parameters before it, as fix would, rather than generalising over
         it inside the existential. *)
      ignore (check {|
lemma (at grade I) implicit: shows ∃y:nat. a = a ∧ y = Suc b
proof -
  obtain x where hx: x = Suc b by auto
  show ?thesis by (witness x; simp add: hx)
qed
|} |> success);
      rejects "an unused, unannotated parameter still needs a type" ~code:"proof.obtain_type"
        ~message:"give the unused parameter y a type"
        "lemma bad: shows ⊤ proof obtain x y where h: x = Zero by (witness Zero; witness Zero; refl) show ⊤ by truth qed";
      (* A parameter the conditions use, but whose type they leave open, is
         introduced at a type variable of the claim's own: no fact can be
         about it, so the step is refused rather than searched for a witness
         at every type. *)
      rejects "a parameter whose type the conditions leave open" ~code:"proof.obtain_type"
        ~message:"nothing in the conditions fixes the type of the parameter f, read as α → ℕ: inference left α open, a type of the claim's own that no fact of the proof is about; annotate f with the type meant"
        "lemma bad: shows ⊤ proof obtain f where h: ∀x. f x = Zero by auto show ⊤ by truth qed";
      (* A fact of the open locale is about type variables of its own, so
         one that shares the open type's name does not determine it. *)
      rejects "a parameter whose open type only a locale fact's type shares" ~code:"proof.obtain_type"
        ~message:"nothing in the conditions fixes the type of the parameter f, read as α → ℕ: inference left α open, a type of the claim's own that no fact of the proof is about; annotate f with the type meant"
        {|locale Pointed = fixes c : β assumes reflexive: c = c
context Pointed where
  lemma everywhere: shows ∀y : α. y = y by auto
  lemma bad: shows ⊤ proof obtain f where h: ∀x. f x = Zero by auto show ⊤ by truth qed
end|});
  run "proof-step words inside a claim's statement are read as mathematics" (fun () ->
      let maybe = {|
namespace Maybe where
data maybe α = Nothing | Just α
fun case : β → (α → β) → maybe α → β where case d f Nothing = d | case d f (Just x) = f x
end
open Example.Maybe
|} in
      ignore (check (maybe ^ {|
lemma (at grade I) absent: shows case Zero (λx:nat. x) Nothing = Zero
proof
  have h: case Zero (λx:nat. x) Nothing = Zero by (simp add: Example.Maybe.case.simps)
  then show case Zero (λx:nat. x) Nothing = Zero by exact this
qed
lemma (at grade I) present: fixes n : nat shows ∃m:nat. case Zero (λx:nat. x) (Just n) = m
proof
  obtain m : nat where same: case Zero (λx:nat. x) (Just n) = m by (auto simp: Example.Maybe.case.simps)
  consider (found) k : nat where case Zero (λx:nat. x) (Just n) = k by (intro; iprover only: same)
  hence ?thesis proof cases case (found k) show ?case by (witness k; assumption) qed
  thus ?thesis by exact this
qed
|}) |> success);
      List.iter (fun (word, role, step) ->
          rejects (word ^ " as " ^ role) ~code:"proof.syntax" ~message:("“" ^ word ^ "” is a reserved word and cannot be " ^ role)
            ("lemma bad: shows ⊤ proof " ^ step ^ " show ⊤ by truth qed"))
        ["case", "a local name", "fix case : nat"; "next", "a label", "have next: ⊤ by truth";
         "finally", "a local name", "let ?finally = ⊤";
         "then", "a local name", "obtain then : nat where Zero = then by (witness Zero; refl)"]);
  run "proof-step words inside a forward step are read as mathematics until a step begins" (fun () ->
      let names = {|
namespace Names where
def apply : (α → α) → α → α where apply f x = f x
def next : nat → nat where next n = Suc n
end
open Example.Names
|} in
      ignore (check (names ^ {|
lemma (at grade I) leading: fixes f : α → α and a : α shows apply f a = a ⇒ apply f a = a
proof
  assume apply f a = a
  then show apply f a = a by exact this
qed
lemma (at grade I) inner: fixes f : α → α and a b : α
  shows (∀x. f x = x ⇒ apply f x = x) ∧ apply f a = b ⇒ apply f a = b
proof
  assume hyps: (∀x. f x = x ⇒ apply f x = x) ∧ apply f a = b
  show apply f a = b by (iprover only: hyps)
qed
lemma (at grade I) successor: fixes m n : nat shows next m = next n ⇒ next n = next m
proof
  assume same: next m = next n
  let ?left = next m
  define right where right = next n
  from same have ?left = right by (simp only: right_def)
  thus next n = next m by (simp only: right_def)
qed
lemma (at grade I) single: fixes f : α → α and a : α shows a = apply f a ⇒ a = apply f a
proof assume h: a = apply f a show a = apply f a by exact h qed
|}) |> success);
      let steps text = match Proof_text.parse (Source.whole (Source.make ~uri:"file:///Steps.grd" ~version:0 text)) with
        | Ok {node = Block steps; _} -> List.map (fun (step : Proof_text.step) -> match step.node with
            | Default -> "default" | Assume (_, range) -> "assume " ^ Source.slice range
            | Presume (_, range) -> "presume " ^ Source.slice range | Let (_, range) -> "let " ^ Source.slice range
            | Note (_, range) -> "note " ^ Source.slice range | From range -> "from " ^ Source.slice range
            | Apply script -> "apply " ^ Source.slice script.range | Moreover _ -> "moreover" | Next -> "next"
            | Show (range, _) -> "show " ^ Source.slice range | Have (_, range, _) -> "have " ^ Source.slice range
            | Chained _ -> "chained" | _ -> "other") steps
        | Ok _ -> ["not a block"]
        | Error diagnostic -> [Diagnostic.to_string diagnostic] in
      List.iter (fun (text, expected) ->
          check_eq ("the steps of " ^ String.escaped text) ~show:(String.concat " | ") expected (steps text))
        ["proof -\n  presume apply p a = a\n  show ⊤ by truth\nqed", ["presume apply p a = a"; "show ⊤"];
         "proof -\n  assume h: x = apply p a\n  show ⊤ by truth\nqed", ["assume x = apply p a"; "show ⊤"];
         "proof -\n  note ‹x = apply p a›\n  show ⊤ by truth\nqed", ["note ‹x = apply p a›"; "show ⊤"];
         "proof -\n  let ?x = next n = apply p a\nqed", ["let next n = apply p a"];
         (* A step word first on its line, or followed by the step it
            begins, begins it. *)
         "proof -\n  assume h: x = y\n  apply (rule foo)\nqed", ["assume x = y"; "apply (rule foo)"];
         "proof -\n  assume h: x = apply p a apply simp\nqed", ["assume x = apply p a"; "apply simp"];
         "proof -\n  from h apply simp\nqed", ["from h"; "apply simp"];
         "proof -\n  note h moreover have ⊤ by truth\nqed", ["note h"; "moreover"; "have ⊤"];
         "proof -\n  assume h: ⊥ next show ⊤ by truth\nqed", ["assume ⊥"; "next"; "show ⊤"]];
      (* First on its line, apply is the command, so a malformed script is
         reported as one rather than read into the assumption. *)
      Check.check "a line-initial apply is a command"
        (match Proof_text.parse (Source.whole (Source.make ~uri:"file:///Steps.grd" ~version:0
                                                 "proof -\n  assume h: x = y ∧\n  apply p a = b\nqed")) with
         | Error diagnostic -> (Diagnostic.code_name diagnostic.code) = "parse.expected" && Source.slice diagnostic.primary = "="
         | Ok _ -> false));
  run "fact selection accepts exactly multi-digit decimal indices everywhere" (fun () ->
      let prefix = {|
lemma (at grade I) zero: shows Zero = Zero by refl
lemma (at grade I) eleven: fixes p : prop assumes h: p shows p ∧ Zero = Zero
proof
  note big = h h h h h h h h h h zero h
|} in
      ignore (check (prefix ^ {|
  note selected = big(11)
  have a: Zero = Zero using big(11) by exact this
  have b: Zero = Zero by (iprover only: big(11))
  have c: Zero = Zero by exact big(11)[symmetric]
  have d: Zero = Zero by exact big(11)
  show ?thesis by (split; (exact big(12) | exact selected))
qed
|}) |> success);
      List.iter (fun spelling ->
          List.iter (fun (place, step) ->
              rejects (spelling ^ " " ^ place) ~code:"proof.fact_syntax" ~message:Fact_expression.selection_message
                (prefix ^ Printf.sprintf step spelling ^ "\n  show ?thesis by (split; (exact h | refl))\nqed"))
            ["in note", "  note selected = big(%s)";
             "in a method", "  have d: Zero = Zero by exact big(%s)";
             "in a section", "  have b: Zero = Zero by (iprover only: big(%s))";
             "before a transformation", "  have c: Zero = Zero by exact big(%s)[symmetric]"])
        ["0xb"; "0b1011"; "1_1"; "+11"; "1 1"; "0"]);
  run "method combinators recover from method failure alone, uniformly" (fun () ->
      ignore (check {|
lemma (at grade I) recovered: shows ⊤ ∧ ⊤ by (repeat (split | truth); try refl; (refl | truth))
|} |> success);
      List.iter (fun script ->
          rejects ("an elaboration error propagates through " ^ script) ~code:"fact.unknown" ~message:"unknown fact missing"
            ("lemma bad: shows ⊤ by " ^ script))
        ["(exact missing | truth)"; "(try (exact missing); truth)"; "(repeat (exact missing); truth)"]);
  run "cases handles a parameter the goal still quantifies, as induct does" (fun () ->
      ignore (check {|
lemma (at grade I) implicit: shows (n:nat) = n
proof (cases n)
  case Zero show ?case by refl
next
  case (Suc k) show ?case by refl
qed
lemma (at grade I) inner: shows ∀m:nat. ∀n:nat. n = n
proof (cases n)
  case Zero show ?case by refl
next
  case (Suc k) show ?case by refl
qed
|} |> success);
      rejects "a type variable has no case theorem" ~code:"proof.structured"
        ~message:"cases: the term's type is a type variable, which has no case theorem"
        "lemma bad: fixes x : α shows x = x proof (cases x) qed");
  run "misplaced steps are rejected with messages that say why" (fun () ->
      rejects "show after every obligation" ~code:"proof.structured"
        ~message:"there is nothing left to show: every obligation has been discharged"
        "lemma bad: shows ⊤ proof show ⊤ by truth show ⊤ by truth qed";
      rejects "ultimately without facts" ~code:"proof.structured" ~message:"ultimately requires a current fact"
        "lemma bad: shows ⊤ proof ultimately show ⊤ by truth qed";
      rejects "moreover without facts" ~code:"proof.structured" ~message:"moreover requires a current fact"
        "lemma bad: shows ⊤ proof moreover show ⊤ by truth qed";
      List.iter (fun (chaining, next) ->
          rejects (chaining ^ " before " ^ next) ~code:"proof.syntax"
            ~message:(List.hd (String.split_on_char ' ' chaining)
                      ^ " must be followed by a claim: have, show, hence, thus, obtain, consider, presume or apply")
            (Printf.sprintf "lemma bad: fixes p : prop assumes h: p shows ⊤ proof have k: ⊤ by truth %s %s show ⊤ by truth qed" chaining next))
        ["then", "{ have x: ⊤ by truth }"; "then", "note copy = h"; "from h", "fix q : prop"; "with h", "next"];
      rejects "an unused fixed variable" ~code:"proof.structured"
        ~message:"the exported result does not match any available obligation: the result is generalised over x, which the claim does not use; fix only variables the goal quantifies"
        "lemma bad: fixes p : prop assumes h: p shows p proof fix x : nat show p by exact h qed");
  run "unnamed facts have labels no source name can spell" (fun () ->
      let checked = check {|
lemma (at grade I) unnamed: fixes p : prop assumes h: p shows p
proof
  have p by exact h
  have fact_1: p by exact this
  have p by exact fact_1
  from this show p by exact this
qed
|} |> success in
      let labels = List.concat_map (fun result -> List.concat_map (fun (snapshot : Proof_check.snapshot) ->
          match snapshot.context with Some context -> List.map fst context.facts | None -> [])
          (Theory_document.snapshots result.Theory_document.proof)) checked.results |> List.sort_uniq compare in
      Check.check "observations show each unnamed fact by its position"
        (List.mem "‹fact 1›" labels && List.mem "‹fact 2›" labels && List.mem "fact_1" labels));
  run "case parameter names are checked where the case is entered" (fun () ->
      let located name ~message ~at body =
        match check body with
        | Error diagnostic ->
            check_eq name ~show:Fun.id ("proof.structured: " ^ message) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
            check_eq (name ^ " (location)") ~show:Fun.id at (Source.slice diagnostic.primary)
        | Ok _ -> Check.check (name ^ " (accepted)") false in
      located "a parameter clashing with a fixed variable"
        ~message:"case parameter k is already a fixed variable; choose a fresh name" ~at:"case (Suc k)" {|
lemma bad: fixes n k : nat shows n = n
proof (induct n)
  case Zero show ?case by refl
next
  case (Suc k) show ?case by refl
qed
|};
      located "a repeated parameter" ~message:"case Node names the parameter l twice" ~at:"case (Node l l)" {|
data tree = Leaf | Node tree tree
lemma bad: fixes t : tree shows t = t
proof (cases t)
  case Leaf show ?case by refl
next
  case (Node l l) show ?case by refl
qed
|});
  run "abbreviations cannot escape scope or introduce parameters" (fun () ->
      List.iter (fun (name, code, message, source) -> rejects name ~code ~message source)
        [ "an abbreviation cannot introduce a parameter", "proof.structured", "a term abbreviation may only use parameters already fixed in this proof",
          {|lemma bad: shows ⊤ proof let ?value = unknown show ⊤ by truth qed|};
          "an abbreviation does not escape its block", "elaboration.unknown", "no term abbreviation ?local in this context",
          {|lemma bad: shows ⊤ proof have h : ⊤ proof let ?local = ⊤ show ⊤ by truth qed show ?local by truth qed|};
          "the claim abbreviation cannot be rebound", "proof.structured", "the enclosing claim abbreviation cannot be rebound",
          {|lemma bad: shows ⊤ proof let ?thesis = ⊥ show ⊤ by truth qed|};
          "the ellipsis needs a previous relation", "elaboration.unknown", "no term abbreviation ... in this context",
          {|lemma bad: shows ⊤ proof show ... by truth qed|} ]);
  run "induction validates parameter requests and missing default rules" (fun () ->
      List.iter (fun (method_, code, message) ->
          rejects method_ ~code ~message ("lemma bad: fixes n m : nat shows n = n proof (" ^ method_ ^ ") qed"))
        ["induct missing", "proof.failed", "induct: no parameter named missing";
         "induct n arbitrary: n", "proof.method", "induct: the induction and arbitrary parameters must be distinct";
         "induct n arbitrary: m m", "proof.method", "induct: the induction and arbitrary parameters must be distinct";
         "induct n arbitrary: missing", "proof.failed", "induct: no parameter named missing";
         "induct n using nat.induct using nat.induct", "proof.method", "induct: more than one using clause"];
      rejects "a polymorphic parameter has no implicit principle" ~code:"proof.failed"
        ~message:"induct: a type variable has no default induction principle; supply using fact"
        "lemma bad: fixes x : α shows x = x proof (induct x) qed");
  run "implicit case parameters avoid fixed names across types" (fun () ->
      let result = Work_budget.with_limit ~steps:1_000_000 ~poll:(fun () -> ()) (fun () -> check {|
inductive accepted : α → prop where accepted env
lemma (at grade I) different_type_parameters:
  fixes env : α
  shows accepted env
proof -
  have total: ∀env. accepted env ⇒ accepted env
  proof (induct rule: accepted.induct)
    case case1
    then show ?case by (rule accepted.intros)
  qed
  show ?thesis by (rule accepted.intros)
qed
|} |> success) in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "different_type_parameters")).theorems in
      Check.check "freshened case parameters reconstruct a closed constructive proof" (closed_constructive theorem));
  run "relation induction provides named branches and distinguishes ordinary premises" (fun () ->
      let result = check {|
inductive reach (r : nat → nat → prop) : nat → nat → prop where
  r x y ⇒ reach x y | reach x y ∧ reach y z ⇒ reach x z
lemma (at grade I) relation_induction:
  fixes r s : nat → nat → prop
  assumes included : ∀x y. r x y ⇒ s x y
  shows ∀x y. reach r x y ⇒ reach s x y
using included
proof (induct rule: reach.induct[of (r)])
  case (case1 x y)
  have edge : s x y by iprover only: included case1.hyps
  show ?case by (rule reach.intros(1); exact edge)
next
  case (case2 x y z)
  then show ?case by (auto intro: reach.intros(2))
qed
|} |> success in
      let snapshots = List.concat_map (fun result -> (Theory_document.snapshots result.Theory_document.proof)) result.results in
      Check.check "ordinary premises are not advertised as induction hypotheses"
        (List.exists (fun (snapshot : Proof_check.snapshot) ->
             List.exists (fun goal -> List.mem_assoc "case1.hyps" goal.Tactics.asl) snapshot.goals) snapshots
         && not (List.exists (fun (snapshot : Proof_check.snapshot) ->
             List.exists (fun goal -> List.mem_assoc "case1.IH" goal.Tactics.asl) snapshot.goals) snapshots));
      Check.check "both recursive assumptions are induction hypotheses"
        (List.exists (fun (snapshot : Proof_check.snapshot) ->
             List.exists (fun goal -> List.length (List.filter (fun (name, _) -> name = "case2.IH") goal.Tactics.asl) = 2) snapshot.goals) snapshots));
  run "a chained relation fact is inducted on when the goal's premise is not the rule's relation form" (fun () ->
      (* Each property is an implication under a quantifier, but not over
         the relation's varying arguments: [t] is fixed, and the second
         premise is a set membership. The chained fact is the major
         premise, and the property mentions the rule's parameter [r]. *)
      let result = check {|
open Sets.Set.Basic
inductive path (r : nat → nat → prop) : nat → nat → prop where
  r x y ⇒ path x y | r x y ∧ path y z ⇒ path x z
lemma transitive:
  fixes r : nat → nat → prop
  assumes first: path r a b
      and second: path r b c
    shows path r a c
proof -
  have ∀w. path r t w ⇒ path r s w if path r s t for s t
    using that
  proof (induct rule: path.induct)
    case (case1 x y)
    then show ?case by (blast intro: path.intros)
  next
    case (case2 x y z)
    then show ?case by (blast intro: path.intros)
  qed
  then show ?thesis using first second by blast
qed
lemma transitive_set:
  fixes r : nat → nat → prop
  assumes first: path r a b
      and second: path r b c
    shows path r a c
proof -
  have ∀w. w ∈ {v | path r t v} ⇒ path r s w if path r s t for s t
    using that
  proof (induct rule: path.induct)
    case (case1 x y)
    then show ?case by (auto intro: path.intros)
  next
    case (case2 x y z)
    then show ?case by (auto intro: path.intros)
  qed
  then show ?thesis using first second by auto
qed
|} |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ " reconstructs a closed constructive proof") (closed_constructive theorem))
        ["transitive"; "transitive_set"]);
  run "a relation's cases equivalence destructs membership evidence" (fun () ->
      (* [path.cases] is an equivalence, used forwards: evidence of a path
         is evidence of one of its rules. As an elimination rule it is
         refused, with the bucket it belongs in. *)
      let relation = {|inductive path (r : nat → nat → prop) : nat → nat → prop where
  r x y ⇒ path x y | r x y ∧ path y z ⇒ path x z
|} in
      let result = check (relation ^ {|lemma first_step:
  fixes r : nat → nat → prop
  assumes path r x y
    shows ∃z. r x z
using assms
by (auto dest: path.cases)
|}) |> success in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "first_step")).theorems in
      Check.check "the destruction reconstructs a closed constructive proof" (closed_constructive theorem);
      rejects "an equivalence is not an elimination rule" ~code:"proof.argument"
        ~message:"rule registration: its conclusion is not one of the variables it quantifies; register it with dest: to use it forwards"
        (relation ^ {|lemma first_step:
  fixes r : nat → nat → prop
  assumes path r x y
    shows ∃z. r x z
using assms
by (auto elim: path.cases)
|}));
  run "a conditional equivalence destructs to the whole equivalence" (fun () ->
      (* Only an equivalence without premises is read forwards; one with a
         premise chains from it to the equivalence, which serves in either
         direction, here backwards from [f b] to [f a]. *)
      let result = check {|def same : nat → nat → prop where same a b = (a = b)
lemma same_agree:
  fixes f : nat → prop
  assumes same a b
    shows f a ⇔ f b
using assms by (simp add: same.def)
lemma backwards:
  fixes f : nat → prop
  assumes same a b
      and f b
    shows f a
using assms by (auto dest: same_agree)
|} |> success in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "backwards")).theorems in
      Check.check "the destruction reconstructs a closed constructive proof" (closed_constructive theorem));
  run "rule induction without a relation reports its requirement" (fun () ->
      rejects "rule induction without a relation reports its requirement"
        ~code:"proof.failed" ~message:"induct: rule induction needs a relation premise or a chained relation fact" {|
inductive reaches : nat → prop where reaches Zero | reaches n ⇒ reaches (Suc n)
lemma bad: shows ⊤ by (induct rule: reaches.induct)
|});
  run "rule induction over a class-context relation names its cases on a quantified goal" (fun () ->
      let result = check {|
class marker α where mark : α
inductive linked : marker α ⇒ α → α → prop where
  linked x x | linked x y ∧ linked y z ⇒ linked x z
lemma reversed:
  fixes α : {marker}
  shows ∀x y : α. linked x y ⇒ linked y x
proof (induct rule: linked.induct)
  case case1
  then show ?case by (blast intro: linked.intros)
next
  case case2
  then show ?case by (blast intro: linked.intros)
qed
lemma reversed_renamed:
  fixes β : {marker}
  shows ∀x y : β. linked x y ⇒ linked y x
proof (induct rule: linked.induct)
  case (case2 x y z)
  have first : linked z y using case2.IH by blast
  have second : linked y x using case2.IH by blast
  show ?case using first second by (blast intro: linked.intros)
next
  case case1
  then show ?case by (blast intro: linked.intros)
qed
|} |> success in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "reversed")).theorems in
      Check.check "the cases reconstruct a closed constructive proof" (closed_constructive theorem);
      let snapshots = List.concat_map (fun result -> (Theory_document.snapshots result.Theory_document.proof)) result.results in
      Check.check "the dictionary is not read as a predicate: both recursive assumptions are induction hypotheses"
        (List.exists (fun (snapshot : Proof_check.snapshot) ->
             List.exists (fun goal -> List.length (List.filter (fun (name, _) -> name = "case2.IH") goal.Tactics.asl) = 2) snapshot.goals) snapshots));
  run "rule induction on a goal's relation premise takes the relation's parameters and types from it" (fun () ->
      let spanned = {|
open Data.List.Basic
open Sets.Set.Basic
class marker α where mark : α
inductive spanned (features : set (α → β)) (step : β → β) : marker β ⇒ (α → β) → prop where
  p ∈ features ⇒ spanned p | spanned f ⇒ spanned (λx. step (f x))
|} in
      let result = check (spanned ^ {|
lemma spanned_functions:
    fixes β : {marker}
      and features : set ((ι → β) → β)
      and step : β → β
      and closed : ((ι → β) → β) → prop
  assumes included: ∀p ∈ features. closed p
      and preserved: ∀f. closed f ⇒ closed (λx. step (f x))
    shows ∀g. spanned features step g ⇒ closed g
proof (induct rule: spanned.induct)
  case (case1 p)
  show ?case using included case1 by iprover
next
  case (case2 f)
  show ?case using preserved case2 by iprover
qed
lemma spanned_lists_taking:
    fixes β : {marker}
      and features : set (list γ → β)
      and step : β → β
      and closed : (list γ → β) → prop
  assumes included: ∀p ∈ features. closed p
      and preserved: ∀f. closed f ⇒ closed (λx. step (f x))
    shows ∀g. spanned features step g ⇒ closed g
proof (induct rule: spanned.induct taking (closed))
  case (case1 p)
  show ?case using included case1 by iprover
next
  case (case2 f)
  show ?case using preserved case2 by iprover
qed
lemma spanned_lists_chained:
    fixes β : {marker}
      and features : set (list γ → β)
      and step : β → β
      and closed : (list γ → β) → prop
      and g : list γ → β
  assumes included: ∀p ∈ features. closed p
      and preserved: ∀f. closed f ⇒ closed (λx. step (f x))
      and member: spanned features step g
    shows closed g
  using member
proof (induct rule: spanned.induct)
  case (case1 p)
  show ?case using included case1 by iprover
next
  case (case2 f)
  show ?case using preserved case2 by iprover
qed
|}) |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ " reconstructs a closed constructive proof") (closed_constructive theorem))
        ["spanned_functions"; "spanned_lists_taking"; "spanned_lists_chained"];
      rejects "a parameter the goal quantifies is not read from its premise" ~code:"proof.failed"
        ~message:"induct: the goal quantifies a parameter of the rule's relation; fix it in the statement or instantiate the rule explicitly"
        (spanned ^ {|
lemma bad:
    fixes β : {marker}
    shows ∀(features : set (γ → β)) step g. spanned features step g ⇒ spanned features step g
proof (induct rule: spanned.induct)
  case (case1 p)
  show ?case using case1 by (rule spanned.intros(1))
next
  case (case2 f)
  show ?case using case2 by (rule spanned.intros(2))
qed
|}));
  run "relations defined together are used through their own facts and their joint induction" (fun () ->
      let result = check {|
inductive even : nat → prop and odd : nat → prop where
  even Zero | odd n ⇒ even (Suc n) | even n ⇒ odd (Suc n)
lemma one_odd: shows odd (Suc Zero)
by (rule odd.intros; rule even.intros(1))
lemma odd_successor:
  shows ∀n. odd n ⇒ (∃m. n = Suc m)
proof (induct rule: odd.induct taking (λn. ⊤) (λn. ∃m. n = Suc m))
  case case1
  show ?case by truth
next
  case case2
  show ?case by truth
next
  case (case3 n)
  show ?case by (witness (n); refl)
qed
lemma parity:
  shows (∀n. even n ⇒ ⊤) ∧ (∀n. odd n ⇒ (∃m. n = Suc m))
by (rule even.mutual_induct; auto)
lemma odd_cases:
  assumes odd n
    shows ∃m. n = Suc m ∧ even m
using assms by (simp add: odd.cases)
|} |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": a closed constructive proof") (closed_constructive theorem))
        ["one_odd"; "odd_successor"; "parity"; "odd_cases"];
      Check.check "each relation publishes its own facts and the first the joint induction"
        (List.for_all (fun name -> match Theory.fact result.theory (Ident.of_string name) with _ -> true | exception Refusal.Refused _ -> false)
           ["even.intros"; "even.cases"; "even.induct"; "odd.intros"; "odd.cases"; "odd.induct"; "even.mutual_induct"]
         && List.length (Theory.fact result.theory (Ident.of_string "odd.intros")).theorems = 1));
  run "datatypes declared together are used through their own facts and their joint induction" (fun () ->
      let result = check {|
data tree α = Node α (forest α)
and forest α = Empty | Grow (tree α) (forest α)
lemma shapes_by_induction:
  shows (∀t : tree α. ∃a f. t = Node a f) ∧ (∀f : forest α. f = Empty ∨ (∃t g. f = Grow t g))
proof (induct rule: tree.mutual_induct taking (λt. ∃a f. t = Node a f) (λf. f = Empty ∨ (∃t g. f = Grow t g)))
  case case1
  show ?case
    by auto
next
  case case2
  show ?case
    by auto
next
  case case3
  show ?case
    by auto
qed
|} |> success in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "shapes_by_induction")).theorems in
      Check.check "joint induction reconstructs a closed constructive proof" (closed_constructive theorem);
      Check.check "each type publishes its own facts and the first the joint induction and recursion"
        (List.for_all (fun name -> match Theory.fact result.theory (Ident.of_string name) with _ -> true | exception Refusal.Refused _ -> false)
           ["tree.induct"; "tree.cases"; "tree.recursion"; "tree.injective"; "tree.inhabited"; "tree.case.simps";
            "forest.induct"; "forest.cases"; "forest.recursion"; "forest.injective"; "forest.distinct"; "forest.inhabited";
            "tree.mutual_induct"; "tree.mutual_recursion"]));
  run "functions defined together recurse over datatypes declared together" (fun () ->
      let result = check {|
data tree α = Node α (forest α)
and forest α = Empty | Grow (tree α) (forest α)
fun mirror : tree α → tree α and mirror_forest : forest α → forest α where
  mirror (Node a f) = Node a (mirror_forest f)
| mirror_forest Empty = Empty
| mirror_forest (Grow t f) = Grow (mirror t) (mirror_forest f)
fun count : tree α → nat → nat and count_forest : forest α → nat → nat where
  count (Node a f) n = count_forest f (Suc n)
| count_forest Empty n = n
| count_forest (Grow t f) n = count t (count_forest f n)
lemma mirror_involution:
  shows (∀t : tree α. mirror (mirror t) = t) ∧ (∀f : forest α. mirror_forest (mirror_forest f) = f)
proof (induct rule: mirror.mutual_induct taking (λt. mirror (mirror t) = t) (λf. mirror_forest (mirror_forest f) = f))
  case (mirror_eq1 a f)
  show ?case
    using mirror_eq1.IH
    by simp
next
  case mirror_forest_eq1
  show ?case
    by simp
next
  case (mirror_forest_eq2 t f)
  show ?case
    using mirror_forest_eq2.IH
    by simp
qed
|} |> success in
      let display name =
        let theory = result.theory in
        List.map (Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory))
          (List.map Kernel.conclusion (Theory.fact theory (Ident.of_string name)).theorems) in
      check_eq "the joint induction follows the functions' equations" ~show:(String.concat "\n")
        ["∀P1 P2.\n  (∀a f. P2 f ⇒ P1 (Node a f)) ∧\n    P2 Empty ∧ (∀t f. P1 t ⇒ P2 f ⇒ P2 (Grow t f)) ⇒ (∀t. P1 t) ∧ (∀f. P2 f)"]
        (display "mirror.mutual_induct");
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": a closed constructive proof") (closed_constructive theorem))
        ["mirror_involution"; "mirror.simps"; "mirror_forest.simps"; "count.simps";
         "count_forest.induct"; "mirror_forest.cases"; "mirror.mutual_induct"; "count.mutual_induct"];
      Check.check "each function publishes its own equations and rules"
        (List.for_all (fun name -> match Theory.fact result.theory (Ident.of_string name) with _ -> true | exception Refusal.Refused _ -> false)
           ["mirror.simps"; "mirror.induct"; "mirror.cases"; "mirror_forest.simps"; "mirror_forest.induct"; "mirror_forest.cases"]));
  run "functions defined together that do not recurse structurally are refused" (fun () ->
      let refused name ~message body = match check body with
        | Ok _ -> Check.check (name ^ ": refused") false
        | Error diagnostic ->
            Check.check (name ^ ": " ^ diagnostic.message) (String.starts_with ~prefix:message diagnostic.message) in
      refused "a call on the value itself" ~message:"define: the call"
        {|
data tree α = Node α (forest α)
and forest α = Empty | Grow (tree α) (forest α)
fun loop : tree α → nat and loop_forest : forest α → nat where
  loop (Node a f) = loop_forest (Grow (Node a f) f)
| loop_forest Empty = Zero
| loop_forest (Grow t f) = loop t
|};
      refused "rich patterns" ~message:"functions defined together match constructors only"
        {|
data tree α = Node α (forest α)
and forest α = Empty | Grow (tree α) (forest α)
fun guarded : tree α → nat and guarded_forest : forest α → nat where
  guarded (Node a f) when ⊤ = guarded_forest f
| guarded_forest Empty = Zero
| guarded_forest (Grow t f) = guarded t
|};
      refused "functions with no order of their arguments"
        ~message:("define: stuck recurses on a type declared alone, so functions defined together with it cannot recurse on "
                  ^ "others, and no lexicographic order of the arguments decreases along their subterms in every call:")
        {|
fun stuck : nat → prop and stuck_again : nat → prop where
  stuck Zero = ⊤
| stuck (Suc n) = stuck_again (Suc n)
| stuck_again Zero = ⊥
| stuck_again (Suc n) = stuck (Suc n)
|};
      refused "a termination clause for functions of different arguments"
        ~message:"define: functions defined together by well-founded recursion take arguments of the same types, but size_forest's are not size's"
        {|
data tree α = Node α (forest α)
and forest α = Empty | Grow (tree α) (forest α)
fun size : tree α → nat and size_forest : forest α → nat where
  size (Node a f) = Suc (size_forest f)
| size_forest Empty = Zero
| size_forest (Grow t f) = size t
termination relation (λa b. ⊥)
by auto
|});
  run "functions defined together over the numbers are one tupled function" (fun () ->
      let result = check {|
fun even : nat → prop and odd : nat → prop where
  even Zero = ⊤
| even (Suc n) = odd n
| odd Zero = ⊥
| odd (Suc n) = even n
lemma even_two: shows even (Suc (Suc Zero))
by simp
lemma either:
  shows (∀n. even n ∨ odd n) ∧ (∀n. odd n ∨ even n)
proof (induct rule: even.mutual_induct taking (λn. even n ∨ odd n) (λn. odd n ∨ even n))
  case even_eq1
  show ?case
    by simp
next
  case (even_eq2 n)
  show ?case
    using even_eq2.IH
    by simp
next
  case odd_eq1
  show ?case
    by simp
next
  case (odd_eq2 n)
  show ?case
    using odd_eq2.IH
    by simp
qed
|} |> success in
      let display name =
        let theory = result.theory in
        List.map (Printer.string_of_term_in (Printer.options (Theory.syntax theory)) (Theory.scope theory))
          (List.map Kernel.conclusion (Theory.fact theory (Ident.of_string name)).theorems) in
      check_eq "each function has its own equations" ~show:(String.concat "\n")
        ["(even Zero ⇔ ⊤) ∧ (∀n. even (Suc n) ⇔ odd n)"; "(odd Zero ⇔ ⊥) ∧ (∀n. odd (Suc n) ⇔ even n)"]
        (display "even.simps" @ display "odd.simps");
      check_eq "the joint induction has a hypothesis for each call, at the called function's predicate" ~show:(String.concat "\n")
        ["∀P1 P2.\n  P1 Zero ∧ (∀n. P2 n ⇒ P1 (Suc n)) ∧ P2 Zero ∧ (∀n. P1 n ⇒ P2 (Suc n)) ⇒\n    (∀n. P1 n) ∧ (∀n. P2 n)";
         "∀P. P Zero ∧ (∀n. P (Suc n)) ⇒ (∀n. P n)"]
        (display "even.mutual_induct" @ display "even.induct");
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": a closed constructive proof") (closed_constructive theorem))
        ["even_two"; "either"; "even.simps"; "odd.simps"; "even.induct"; "odd.cases"; "even.mutual_induct"]);
  run "coinduction checks preservation and the initial invariant separately" (fun () ->
      let source = {|
coinductive forever : nat → prop where forever (Suc n) ⇒ forever n
lemma (at grade I) every_number: fixes n : nat shows forever n
proof (coinduct (λk. ⊤) using forever.coinduct)
  case initial
  show ?case by truth
next
  case (preservation k)
  show ?case by (witness (k); split; (refl | truth))
qed
|} in
      let result = check source |> success in
      let th = List.hd (Theory.fact result.theory (Ident.of_string "every_number")).theorems in
      Check.check "coinduction retains no assumptions or local parameters"
        (Kernel.hypotheses th = [] && Kernel.context th = [] && Kernel.grade th = World.intuitionistic);
      rejects "an empty invariant cannot establish membership" ~code:"proof.failed" ~message:"truth: the goal is not ⊤" {|
coinductive forever : nat → prop where forever (Suc n) ⇒ forever n
lemma bad: fixes n : nat shows forever n
proof (coinduct (λk:nat. ⊥) using forever.coinduct)
  case initial show ⊥ by truth
qed
|});
  run "coinduction keeps an explicitly typed invariant rigid" (fun () ->
      Check.check "an explicitly incompatible invariant type remains rigid"
        (match check {|
codata stream α where head : α, tail : stream α
lemma bad: fixes s : stream α shows s = s
by (coinduct (λx y : stream nat. x = y) using stream.coinduct; auto)
|} with
         | Error diagnostic -> diagnostic.phase = Diagnostic.Elaboration
         | Ok _ -> false));
  run "conjunctive predicates keep branch boundaries and complete IH bundles" (fun () ->
      let result = check {|
lemma (at grade I) paired_induction: fixes n : nat shows n = n ∧ ⊤
proof (induct n)
  case Zero show ?case by (split; (refl | truth))
next
  case (Suc k)
  note both = Suc.IH
  show ?case by (split; (refl | truth))
qed
|} |> success in
      Check.check "both components of the instantiated predicate remain IHs"
        (List.exists (fun result -> List.exists (fun (snapshot : Proof_check.snapshot) ->
             List.exists (fun goal -> List.length (List.filter (fun (name, _) -> name = "Suc.IH") goal.Tactics.asl) = 2) snapshot.goals)
             (Theory_document.snapshots result.Theory_document.proof)) result.results));
  run "mutual induction accepts explicit predicate families through a checked rule" (fun () ->
      let rules = {|
lemma (at grade I) paired_rule:
  shows ∀P Q:nat → prop. (P Zero ∧ Q Zero ∧ (∀k. P k ∧ Q k ⇒ P (Suc k) ∧ Q (Suc k))) ⇒ ∀n. P n ∧ Q n
proof
  fix P : nat → prop
  fix Q : nat → prop
  assume premises : P Zero ∧ Q Zero ∧ (∀k. P k ∧ Q k ⇒ P (Suc k) ∧ Q (Suc k))
  show ∀n. P n ∧ Q n
  proof (induct n)
    case Zero show ?case by iprover only: premises
  next
    case (Suc k) show ?case by iprover only: premises Suc.IH
  qed
qed
|} in
      let result = check (rules ^ {|
lemma (at grade I) paired: shows ∀n:nat. n = n ∧ ⊤
proof (induct rule: paired_rule taking (λn:nat. n = n) (λn:nat. ⊤))
  case case1 show ?case by refl
next
  case case2 show ?case by truth
next
  case (case3 k) show ?case by (split; (refl | truth))
qed
lemmas named_pair = paired_rule[case_names left_base right_base step]
lemma named_paired: shows ∀n:nat. n = n ∧ ⊤
proof (induct rule: named_pair taking (λn:nat. n = n) (λn:nat. ⊤))
  case left_base show ?case by refl
next
  case right_base show ?case by truth
next
  case (step k)
  have previous: k = k by exact step.IH(1)
  show ?case by (split; (refl | truth))
qed
|}) |> success in
      let theorem = List.hd (Theory.fact result.theory (Ident.of_string "paired")).theorems in
      Check.check "mutual rule reconstruction closes both predicate families"
        (Kernel.hypotheses theorem = [] && Kernel.context theorem = [] && Kernel.grade theorem = World.intuitionistic);
      rejects "predicate families cannot disagree on shared argument types" ~code:"proof.failed"
        ~message:"the 2nd term has a type that parameter Q cannot take" (rules ^ {|
lemma bad: shows ∀n:nat. n = n ∧ ⊤
proof (induct rule: paired_rule taking (λn:nat. n = n) (λn:Data.Boolean.Basic.bool. ⊤)) qed
|}));
  run "declaration bundles activate captured rules and notation lexically" (fun () ->
      let bundles = {|
namespace Vocabulary where
def origin : nat where origin = Zero
bundle Words where
  declare origin.def [simp]
  notation origin_word : "origin_mark" at 1001 = origin
end
bundle Combined where include Words end
end
|} in
      let local = {|
lemma (at grade I) bundled: shows Example.Vocabulary.origin = Zero
proof
  include Example.Vocabulary.Combined
  include Example.Vocabulary.Words
  have nested : origin_mark = Zero by (simp (no_asm))
  show ?thesis by exact nested
qed
|} in
      ignore (check (bundles ^ local) |> success);
      rejects "definition does not activate bundled rules" ~code:"proof.failed" ~message:"simp: nothing to simplify" (bundles ^ {|
lemma bad: shows Example.Vocabulary.origin = Zero by (simp (no_asm); refl)
|});
      rejects "proof inclusion does not escape to later lemmas" ~code:"proof.failed" ~message:"simp: nothing to simplify" (bundles ^ local ^ {|
lemma bad: shows origin_mark = Zero by (simp (no_asm); refl)
|});
      ignore (check (bundles ^ {|
context includes Example.Vocabulary.Combined where
  lemma (at grade I) global: shows origin_mark = Zero by (simp (no_asm))
end
|}) |> success));
  run "presumptions defer independent obligations without circular evidence" (fun () ->
      let result = check {|
lemma (at grade I) delayed: shows ⊤ ∧ (Zero = Zero)
proof
  presume h: ⊤
  show ?thesis by (split; (exact h | refl))
  show ⊤ by truth
qed
lemma (at grade I) identical: shows ⊤
proof
  presume h: ⊤
  show ⊤ by exact h
  show ⊤ by truth
qed
lemma (at grade I) multiple: shows ⊤
proof
  presume a: ⊤ and b: Zero = Zero
  presume c: ⊤
  show ⊤ by exact c
  show ⊤ ∧ (Zero = Zero) by (split; (truth | refl))
  show ⊤ by truth
qed
lemma (at grade I) scoped: fixes p : prop assumes known: p shows p ∧ ⊤
proof
  presume h: p
  show ?thesis by (split; (exact h | truth))
  show p by exact known
qed
lemma (at grade I) repeated: shows ⊤
proof
  presume a: ⊤
  presume b: ⊤
  show ⊤ by exact b
  presume c: ⊤
  show ⊤ by exact c
  show ⊤ by truth
  show ⊤ by truth
qed
|} |> success in
      List.iter (fun name ->
          let th = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": presumptions are discharged by reconstruction")
            (Kernel.hypotheses th = [] && Kernel.context th = [] && Kernel.grade th = World.intuitionistic))
        ["delayed"; "identical"; "multiple"; "scoped"; "repeated"];
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "an unproved presumption", "proof.incomplete", "proof: unsolved goals",
        "lemma bad: shows ⊥ proof presume h: ⊥ show ⊥ by exact h qed";
        "a presumption cannot prove itself by name", "fact.unknown", "unknown fact h",
        "lemma bad: shows ⊥ proof presume h: ⊥ show ⊥ by exact h show ⊥ by exact h qed";
        "a presumption cannot prove itself anonymously", "proof.failed", "assumption: no assumption proves the goal",
        "lemma bad: shows ⊥ proof presume h: ⊥ show ⊥ by exact h show ⊥ by assumption qed";
        "presumed names are distinct", "proof.duplicate_fact", "presumed facts must have distinct names",
        "lemma bad: shows ⊤ proof presume h: ⊤ and h: ⊤ show ⊤ by truth show ⊤ ∧ ⊤ by (split; truth) qed"]);
  run "notepads check local reasoning but publish no facts or declarations" (fun () ->
      let result = check {|
notepad proof
  fix p : prop
  assume h: p
  have copied: p by exact h
  let ?value = Zero
  notation scratch_zero : "scratch_zero" at 1001 = Zero
  have identity: scratch_zero = ?value by refl
  { fix q : prop assume k: q have local_copy: q by exact k }
  note exported_locally = this
qed
lemma afterwards: shows ⊤ by truth
|} |> success in
      let scratch = List.hd result.results in
      Check.check "notepad returns its original persistent theory and no theorem"
        (scratch.theory == result.initial && scratch.theorem = None);
      let outer = match (List.hd result.document.commands).node with
        | Notepad body -> body.range | _ -> failwith "expected a notepad" in
      let finalised = List.filter (fun (snapshot : Proof_check.snapshot) ->
          match snapshot.phase with Finalised _ -> true | _ -> false) (Theory_document.snapshots scratch.proof) in
      Check.check "only nested local proofs are finalised"
        (List.length finalised = 3 && List.for_all (fun (snapshot : Proof_check.snapshot) -> snapshot.proof <> outer) finalised);
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "a notepad fact does not escape", "fact.unknown", "unknown fact hidden",
        "notepad proof have hidden: ⊤ by truth qed lemma bad: shows ⊤ by exact hidden";
        "notepad notation does not escape", "proof.failed", "refl: the goal is not an equation",
        "notepad proof notation scratch : \"scratch_zero\" at 1001 = Zero qed lemma bad: shows scratch_zero = Zero by refl"]);
  run "notepads preserve locale assumptions and reject incomplete or goal-directed work" (fun () ->
      ignore (check {|
locale L = fixes p : prop assumes h: p where
notepad proof have copied: p by exact h qed
end
|} |> success);
      let goalless = "a notepad has no goal; use have to prove a local claim" in
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "an invalid local proof", "proof.failed", "truth: the goal is not ⊤", "notepad proof have impossible: ⊥ by truth qed";
        "show in a notepad", "proof.notepad", goalless, "notepad proof show ⊤ by truth qed";
        "apply in a notepad", "proof.notepad", goalless, "notepad proof apply truth qed";
        "presume in a notepad", "proof.notepad", goalless, "notepad proof presume h: ⊤ qed";
        "?thesis in a notepad", "elaboration.unknown", "no term abbreviation ?thesis in this context",
        "notepad proof have fake: ?thesis by truth qed"]);
  run "named theorem collections preserve transformations, order and locale export" (fun () ->
      let result = check {|
lemma (at grade I) identity: shows ∀x:nat. x = x by (intro; refl)
lemma (at grade I) truth_fact: shows ⊤ by truth
lemmas collected = truth_fact identity[of Zero]
lemma (at grade I) selection: shows Zero = Zero by exact collected(2)
lemmas generalised = identity[of (n:nat)]
lemma (at grade I) generalised_use: fixes k : nat shows k = k by exact generalised[of k]
locale L = fixes p : prop assumes h: p where
  lemmas copied = h
end
interpretation Known: L (⊤) by truth
lemma (at grade I) interpreted: shows ⊤ by exact Known.copied
|} |> success in
      let collection = (Theory.fact result.theory (Ident.of_string "collected")).theorems in
      Check.check "collection order and selection are stable"
        (List.length collection = 2 && Kernel.alpha_equal (Kernel.conclusion (List.hd collection)) Syntax.truth_term);
      List.iter (fun name -> List.iter (fun th ->
          Check.check (name ^ ": published collections are closed checked theorems")
            (Kernel.hypotheses th = [] && Kernel.context th = [] && Kernel.grade th = World.intuitionistic))
          (Theory.fact result.theory (Ident.of_string name)).theorems)
        ["collected"; "generalised"; "Known.copied"];
      rejects "duplicate collection names are rejected" ~code:"declaration.failed" ~message:"fact Example.reused is already declared" {|
lemma a: shows ⊤ by truth
lemmas reused = a
lemmas reused = a
|});
  run "obtains statements derive closed cases and refuse malformed witnesses" (fun () ->
      let result = check {|
lemma (at grade I) zero_exists: obtains x : nat where x = Zero
proof
  show ?thesis by (rule that[of Zero]; refl)
qed
lemma (at grade I) cases_obtained: shows ∃x:nat. x = Zero
using zero_exists proof cases
  case (that x)
  show ?case by (witness x; assumption)
qed
lemma (at grade I) result_name: fixes thesis : nat obtains x : nat where x = thesis
proof
  show ?thesis by (rule that[of thesis]; refl)
qed
|} |> success in
      List.iter (fun name ->
          let th = List.hd (Theory.fact result.theory (Ident.of_string name)).theorems in
          Check.check (name ^ ": obtains rules have no remaining hypotheses or context")
            (Kernel.hypotheses th = [] && Kernel.context th = [] && Kernel.grade th = World.intuitionistic))
        ["zero_exists"; "cases_obtained"; "result_name"];
      let clashing = "assumptions and obtains cases must have distinct names" in
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "the thesis is not true", "proof.failed", "truth: the goal is not ⊤",
        "lemma bad: obtains x : α where ⊤ proof show ?thesis by truth qed";
        "a witness outside the context", "proof.incomplete", "proof: the proof uses variables outside the goal's context",
        "lemma bad: obtains x : α where ⊤ proof show ?thesis by (rule that[of (w:α)]; truth) qed";
        "the continuation cannot prove falsehood", "proof.failed", "rule: the theorem's conclusion does not match the goal",
        "lemma bad: obtains x : nat where x = Zero proof have forged: ⊥ by (rule that[of Zero]; refl) show ?thesis by (rule that[of Zero]; refl) qed";
        "an obtained parameter must be fresh", "declaration.failed", "obtained parameters must have fresh, distinct names",
        "lemma bad: fixes x : nat obtains x : nat where x = Zero by truth";
        "a case cannot reuse an assumption's name", "declaration.failed", clashing,
        "lemma bad: assumes that: ⊤ obtains x : nat where x = Zero by truth";
        "case names are distinct", "declaration.failed", clashing,
        "lemma bad: obtains (same) where ⊤ | (same) where ⊤ by truth"]);
  run "obtains case names survive collections, local scopes and interpretations" (fun () ->
      let result = check {|
lemma witness: fixes n : nat obtains (found) x : nat where x = n
proof show ?thesis by (rule found[of n]; refl) qed
lemmas specialised = witness[of Zero]
lemmas witnesses = specialised witness[where n = (Suc Zero)]
lemma consume: shows ∃x:nat. x = Suc Zero
proof
  note selected = witnesses(2)
  { note exported = selected }
  then show ?thesis proof cases
    case (found x)
    show ?case by (witness x; exact found.hyps)
  qed
qed
locale L = fixes n : nat assumes h: n = Zero where
  lemma result: obtains (local_found) x : nat where x = n
  proof show ?thesis by (rule local_found[of n]; refl) qed
  lemma local_use: shows ∃x:nat. x = n
  using result proof cases
    case (local_found x)
    show ?case by (witness x; assumption)
  qed
end
interpretation Z: L (Zero) by refl
lemma interpreted: shows ∃x:nat. x = Zero
using Z.result proof cases
  case (local_found x)
  show ?case by (witness x; assumption)
qed
lemma alternatives: fixes p q : prop assumes either: p ∨ q
  obtains (left_side) where p | (right_side) where q
proof show ?thesis by iprover only: either left_side right_side qed
lemma eliminate: fixes p q : prop assumes either: p ∨ q shows q ∨ p
using alternatives[OF either] proof cases
  case left_side
  show ?case by (right; assumption)
next
  case right_side
  show ?case by (left; assumption)
qed
|} |> success in
      let imported = Theory.import ~name:(Theory_name.of_string "Consumer") Fixture.theory [result.theory] in
      List.iter (fun (name, names) ->
          let fact = Theory.fact imported (Ident.of_string name) in
          Check.check (name ^ ": published annotations survive import")
            (List.map Fact_value.case_names fact.values = names))
        ["Example.specialised", [Some ["found"]];
         "Example.witnesses", [Some ["found"]; Some ["found"]];
         "Example.Z.result", [Some ["local_found"]]];
      Check.check "named alternatives reach editor observations"
        (List.exists (fun result -> List.exists (fun (snapshot : Proof_check.snapshot) ->
            match snapshot.context with Some context -> context.cases = [Some "left_side"; Some "right_side"] | None -> false)
          (Theory_document.snapshots result.Theory_document.proof)) result.results));
  run "case annotations are per fact and cannot survive consuming their alternatives" (fun () ->
      let checked = check {|
lemma rule: obtains (original) x : nat where x = Zero
proof show ?thesis by (rule original[of Zero]; refl) qed
lemmas rewritten = rule[simplified]
|} |> success in
      let value = List.hd (Theory.fact checked.theory (Ident.of_string "rule")).values in
      let renamed = Fact_value.name_cases ["renamed"] value in
      let goal = Tactics.{ctx = []; asl = ["both", value.theorem; "both", renamed.theorem]; ambient = [];
                          w = Syntax.truth_term; bound = Theory.allowance} in
      let context = Proof_context.create ~values:["both", [value; renamed]] (Theory.signature checked.theory) goal in
      Check.check "equal theorems in one bundle retain separate annotations"
        (List.map Fact_value.case_names
          (Option.get (Proof_context.find_values context "both")) = [Some ["original"]; Some ["renamed"]]);
      let specialised = Fact_value.map (Logic.specialise Syntax.truth_term) value in
      Check.check "fixing the result discards continuation names" (Fact_value.case_names specialised = None);
      Check.check "rewriting discards branch annotations"
        (Fact_value.case_names (List.hd (Theory.fact checked.theory (Ident.of_string "rewritten")).values) = None);
      refused_with "incompatible metadata cannot be attached to truth" "case names require a continuation or induction rule with the same number of branches"
        (fun () -> Fact_value.name_cases ["forged"] (Fact_value.make Logic.truth));
      refused_with "wrong branch count is rejected" "case names require a continuation or induction rule with the same number of branches"
        (fun () -> Fact_value.name_cases ["one"; "two"] value);
      Check.check "metadata cannot change the underlying checked theorem" (Syntax.compare_thm renamed.theorem value.theorem = 0);
      let name = Ident.of_string "Shared.rule" in
      let left = Theory.publish_values initial name [value] and right = Theory.publish_values initial name [renamed] in
      refused_with "conflicting metadata cannot silently depend on import order" "conflicting imported fact Shared.rule"
        (fun () -> Theory.import ~name:(Theory_name.of_string "Joined") Fixture.theory [left; right]));
  run "user case names preserve induction roles through aliases and locale transport" (fun () ->
      let checked = check {|
lemmas natural_induction = nat.induct[case_names base step]
lemma named_induction: shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n using natural_induction)
  case (step k)
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_suc step.IH; refl)
next
  case base
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_zero; refl)
qed
locale Induction = fixes p : prop assumes h: p where
  lemmas local_induction = natural_induction
end
interpretation NI: Induction (⊤) by truth
lemma transported: shows Prelude.Addition.plus_nat.add n Zero = n
proof
  note selected = NI.local_induction
  apply induct n using selected
  case base
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_zero; refl)
next
  case (step k)
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_suc step.IH; refl)
qed
lemma inline: shows Prelude.Addition.plus_nat.add n Zero = n
proof (induct n using nat.induct[case_names initial successor])
  case initial
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_zero; refl)
next
  case (successor k)
  show ?case by (simp (no_asm) only: Arithmetic.Natural.Addition.add_suc successor.IH; refl)
qed
lemma zero_rule: obtains (old) x : nat where x = Zero
proof show ?thesis by (rule old[of Zero]; refl) qed
lemmas renamed_rule = zero_rule[case_names witness]
lemma renamed_use: shows ∃x:nat. x = Zero
using renamed_rule proof cases
  case (witness x)
  show ?case by (witness x; assumption)
qed
|} |> success in
      let value = List.hd (Theory.fact checked.theory (Ident.of_string "NI.local_induction")).values in
      Check.check "induction names and roles survive locale interpretation"
        (match value.cases with
         | Some (Fact_value.Induction {predicates = 1; branches = [_; step]}) ->
             step.name = "step" && step.premises = [Proof_case.Induction]
         | _ -> false);
      let branches = "case_names: case names require a continuation or induction rule with the same number of branches" in
      List.iter (fun (annotation, message) ->
          rejects ("case_names " ^ annotation) ~code:"proof.fact_transformation" ~message
            ("lemmas invalid = nat.induct[case_names " ^ annotation ^ "]"))
        ["only_one", branches; "one two three", branches];
      (* A name may repeat over adjacent branches, as one group, but not
         apart from its group. *)
      rejects "case_names repeated apart" ~code:"proof.fact_transformation"
        ~message:"case_names: case names must be nonempty, and a repeated name must name adjacent branches"
        "data three = One | Two | Three\nlemmas invalid = three.induct[case_names a b a]");
  run "proof-local bundles capture facts and activate declarations only on inclusion" (fun () ->
      let checked = check {|
lemma (at grade I) captured:
  fixes p q r : prop assumes original: p = q and other: q = r shows p = q
proof -
  bundle Local where
    declare original [simp]
    notation origin_word : "origin_mark" at 1001 = Zero
  end
  bundle Combined where include Local end
  {
    note original = other
    include Combined
    have equality: p = q by (simp (no_asm))
    have notation_works: origin_mark = Zero by refl
    note result = equality
  }
  then show ?thesis by exact this
qed
notepad proof
  note local_rewrite = Arithmetic.Natural.Addition.add_zero
  bundle Local where declare local_rewrite [simp] end
  include Local
  have repeated: Prelude.Addition.plus_nat.add Zero Zero = Zero by (simp (no_asm))
qed
|} |> success in
      let th = List.hd (Theory.fact checked.theory (Ident.of_string "captured")).theorems in
      Check.check "captured hypotheses are discharged by the enclosing theorem"
        (Kernel.hypotheses th = [] && Kernel.context th = [] && Kernel.grade th = World.intuitionistic);
      refused_with "proof-local bundles are not published" "unknown declaration bundle Local"
        (fun () -> Theory.execute checked.theory "include Local"));
  run "bundle definitions do not activate or escape lexical proof scopes" (fun () ->
      let unknown = "unknown declaration bundle Local" in
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "a defined bundle is not active", "proof.failed", "simp: nothing to simplify",
        {|lemma bad: fixes p q : prop assumes h: p = q shows p = q
          proof bundle Local where declare h [simp] end show ?thesis by (simp (no_asm)) qed|};
        "a proof's bundle does not reach the theory", "declaration.failed", unknown,
        {|lemma first: shows ⊤ proof bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end show ⊤ by truth qed
          context includes Local where end|};
        "a block's bundle does not leave it", "proof.structured", unknown,
        {|lemma bad: shows ⊤ proof { bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end have h:⊤ by truth }
          include Local show ⊤ by truth qed|};
        "a case's bundle does not reach the next case", "proof.structured", unknown,
        {|lemma bad: fixes b : Data.Boolean.Basic.bool shows b = b proof (cases b)
          case True bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end show ?case by refl
          next case False include Local show ?case by refl qed|};
        "bundle names are distinct", "declaration.failed", "declaration bundle Example.Local already exists",
        {|lemma bad: shows ⊤ proof bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end
          bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end show ⊤ by truth qed|} ];
      ignore (check {|
lemma shared: fixes b : Data.Boolean.Basic.bool shows b = b
proof
  bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] end
  apply cases b
  case True include Local show ?case by refl
next
  case False include Local show ?case by refl
qed
|} |> success));
  run "malformed local bundles keep source ranges and never publish their theorem" (fun () ->
      List.iter (fun body ->
          let source = Source.make ~uri:"file:///Example.grd" ~version:0 ("theory Example where " ^ body ^ " ") in
          Check.check ("bundle syntax rejects empty bodies, logical commands and missing ends: " ^ body)
            (match parse_theory source with Error diagnostic -> Source.uri diagnostic.primary.source = Source.uri source | Ok _ -> false))
        ["lemma bad: shows ⊤ proof bundle Local where end show ⊤ by truth qed";
         "lemma bad: shows ⊤ proof bundle Local where have h:⊤ by truth end show ⊤ by truth qed";
         "lemma bad: shows ⊤ proof bundle Local where declare Arithmetic.Natural.Addition.add_zero [simp] show ⊤ by truth qed"]);
  run "rejection paths of statements, induction requests, case rules and calculations" (fun () ->
      List.iter (fun (name, code, message, body) -> rejects name ~code ~message body) [
        "a for clause needs a name", "proof.statement", "expected a simple local name, found “:”", "lemma bad: shows ⊤ proof have h: ⊤ for : nat by truth show ⊤ by truth qed";
        "an empty clause after and", "proof.statement", "expected a proposition or parameter type, found the end of the input", "lemma bad: shows ⊤ proof have h: ⊤ and by truth show ⊤ by truth qed";
        "two arbitrary clauses", "proof.method", "induct: more than one arbitrary clause", "lemma bad: fixes n m k : nat shows n = n proof (induct n arbitrary: m using nat.induct arbitrary: k) qed";
        "an empty arbitrary clause", "proof.method", "induct: arbitrary requires at least one parameter", "lemma bad: fixes n m : nat shows n = n proof (induct n arbitrary:) qed";
        "induct without a parameter", "proof.method", "induct: a parameter is required", "lemma bad: fixes n : nat shows n = n proof (induct) qed";
        "induct on a qualified name", "proof.method", "induct: expected simple parameter names", "lemma bad: fixes n : nat shows n = n proof (induct Prelude.Nat.n) qed";
        "a type without a principle", "proof.failed", "induct: no induction principle for prop; supply using fact", "lemma bad: fixes p : prop shows p = p proof (induct p) qed";
        "taking needs parenthesised predicates", "proof.method", "induct: taking expects parenthesised predicate terms", "lemma bad: fixes n : nat shows n = n proof (induct rule: nat.induct taking P) qed";
        "a rule instance that concludes something else", "proof.failed", "induct: the instantiated rule does not conclude this goal; supply its parameters and predicates explicitly",
        "lemma bad: shows ∀n:nat. n = n proof (induct rule: nat.induct taking (λn:nat. ⊤)) qed";
        "cases on a fact that is no case rule", "proof.structured", "a case rule must quantify its result proposition", "lemma bad: fixes p : prop assumes h: p shows p using h proof cases qed";
        "cases on a rule concluding something else", "proof.structured", "a case rule must conclude its quantified result",
        "lemma r: shows ∀q:prop. q ⇒ ⊤ by (intro; truth) lemma bad: shows ⊤ using r proof cases qed";
        "induct using a bundle", "proof.failed", "induct: expected exactly one induction theorem",
        "lemma bad: fixes n : nat shows n = n proof note two = nat.induct nat.induct apply (induct n using two) qed";
        "a rule followed by something other than taking", "proof.method", "induct: expected induct rule: fact [taking (predicate) ...]",
        "lemma bad: shows ∀n:nat. n = n proof (induct rule: nat.induct (λn:nat. ⊤)) qed";
        "a malformed induct clause", "proof.method", "induct: expected simple parameter names", "lemma bad: fixes n : nat shows n = n proof (induct n (n)) qed";
        "a case result assumed in its own alternative", "proof.structured", "the case result must not occur in its assumptions",
        "lemma r: shows ∀q:prop. ((q ⇒ q) ⇒ q) ⇒ q by (intro; iprover) lemma bad: shows ⊤ using r proof cases qed";
        "a relation rule that composes nothing", "declaration.failed", "trans: expected premises relating x to y and y to z, with a conclusion relating x to z", "lemma bad [trans]: fixes p : prop shows p ⇒ p by (intro; assumption)";
        "a symmetry rule that reverses nothing", "declaration.failed", "sym: expected a rule that reverses the endpoints of a binary relation", "lemma bad [sym]: fixes p : prop shows p ⇒ p by (intro; assumption)"]);
  (* Each rejection in the next four runs is the only thing standing between
     its input and acceptance; each was confirmed by disabling the check. *)
  run "a notepad refuses a terminal proof in place of a forward block" (fun () ->
      let proof text = match Proof_text.parse (Source.whole (Source.make ~uri:"file:///Notepad.grd" ~version:0 text)) with
        | Ok proof -> proof | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      List.iter (fun text ->
          rejected ("a notepad refuses " ^ text) ~code:"proof.notepad" ~message:"a notepad requires a forward proof block"
            (Result.map ignore (Proof_check.notepad initial ~variables:[] ~facts:["h", Logic.truth] (proof text))))
        ["by truth"; "using h by truth"]);
  run "a let abbreviation or an assumption beyond the grade allowance is refused" (fun () ->
      let opaque = Lazy.force opaque in
      let within theory body = Theory_document.check theory (document body) in
      rejected "a let abbreviation cannot exceed the allowance" ~code:"proof.structured"
        ~message:"the term abbreviation exceeds the enclosing grade allowance"
        (within opaque "lemma (at grade I) bad: shows ⊤ proof let ?x = Opaque.c show ⊤ by truth qed");
      rejected "an assumption cannot exceed the allowance" ~code:"proof.structured"
        ~message:"proof: term exceeds the enclosing grade allowance"
        (within opaque "lemma (at grade I) bad: shows ⊤ proof assume h: Opaque.c show ⊤ by truth qed"));
  run "case names need a rule with as many induction branches or alternatives" (fun () ->
      (* A rule whose second branch does not conclude its predicate is no
         induction rule, and one whose alternative does not conclude the
         result is no continuation, so neither takes two case names. *)
      let branches = "case_names: case names require a continuation or induction rule with the same number of branches" in
      rejects "a premise concluding something else is not an induction branch" ~code:"proof.fact_transformation" ~message:branches {|
lemma (at grade I) not_induction: shows ∀P:nat → prop. (P Zero ∧ ⊤) ⇒ P Zero by (intro; iprover)
lemmas named = not_induction[case_names a b]
|};
      rejects "an alternative concluding something else is not a continuation" ~code:"proof.fact_transformation" ~message:branches {|
lemma (at grade I) not_continuation: shows ∀thesis:prop. thesis ⇒ (⊤ ⇒ ⊤) ⇒ thesis by (intro; assumption)
lemmas named = not_continuation[case_names a b]
|});
  run "a method that hands back a goal from another signature is refused where it does so" (fun () ->
      let foreign = Kernel.make_constant (Theory.signature (Lazy.force opaque)) ("Opaque.c", []) in
      let smuggle = Ident.of_string "smuggle", (fun _arguments (goal : Tactics.goal) ->
          [{goal with w = foreign}], (function [th] -> th | _ -> failwith "smuggle")) in
      rejects' ~extensions:[smuggle] "a subgoal outside the signature is refused" ~code:"proof.failed"
        ~message:"proof: goal refers to declarations outside its signature"
        "lemma bad: shows ⊤ proof apply smuggle show Opaque.c by truth qed");
  run "a classical locale lemma leaves later constructive lemmas usable" (fun () ->
      let locale = {|
locale L = fixes n : nat assumes z: n = Zero where
lemma (at grade C) cl: fixes p : prop shows p ∨ ¬p by blast
lemma (at grade I) ok: shows n = Zero by exact z
lemma (at grade I) structured: shows n = Zero proof show ?thesis by exact z qed
|} in
      ignore (check (locale ^ "end") |> success);
      rejects "the classical lemma is refused only where it is used"
        ~code:"proof.failed" ~message:"exact: grade C exceeds the goal's grade I"
        (locale ^ "lemma (at grade I) bad: fixes p : prop shows p ∨ ¬p by exact cl\nend"));
  run "fact transformations unify types and report the failing transformation" (fun () ->
      let checked = check {|
lemma (at grade I) two: shows ∀x:nat. ∀y:nat. x = x ∧ y = y by (intro; split; refl)
lemmas positional = two[of zz aa]
lemmas named = two[where y = zz]
|} |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact checked.theory (Ident.of_string name)).theorems in
          Check.check (name ^ " instantiation takes the parameter's type")
            (List.for_all (fun v -> Kernel.type_equal (Kernel.type_of v) Syntax.nat_type)
               (fst (Syntax.strip_forall (Kernel.conclusion theorem)))))
        ["positional"; "named"];
      let located name ~message ~at body =
        match check body with
        | Error diagnostic ->
            check_eq name ~show:Fun.id ("proof.fact_transformation: " ^ message) ((Diagnostic.code_name diagnostic.code) ^ ": " ^ diagnostic.message);
            check_eq (name ^ " (location)") ~show:Fun.id at (Source.slice diagnostic.primary)
        | Ok _ -> Check.check (name ^ " (accepted)") false in
      located "a fact without premises" ~message:"OF: the fact has no premise left for the 1st supplied fact" ~at:"OF t" {|
lemma t: shows ⊤ by truth
lemma bad: shows ⊤ proof note h = t[OF t] show ⊤ by truth qed
|};
      located "a premise that does not match" ~message:"OF: the 1st supplied fact does not match the fact's next premise" ~at:"OF hq" {|
lemma bad: fixes p q : prop assumes s: p ⇒ q and hq: q shows ⊤ proof note h = s[OF hq] show ⊤ by truth qed
|};
      located "a type the parameter cannot take" ~message:"of: the 2nd term has a type that parameter y cannot take" ~at:"of Zero Data.Boolean.Basic.True" {|
lemma two: shows ∀x:nat. ∀y:nat. x = x ∧ y = y by (intro; split; refl)
lemmas bad = two[of Zero Data.Boolean.Basic.True]
|};
      located "a rigid type is never instantiated"
        ~message:"of: the 1st term would instantiate the rigid type α of parameter y; this proof's variables or the fact's assumptions depend on α"
        ~at:"of Zero" {|
lemma bad: fixes x : α shows ⊤
proof
  have h: ∀y:α. y = x ⇒ y = x by (intro; assumption)
  note g = h[of Zero]
  show ⊤ by truth
qed
|});
  run "theorem collections generalise leftover variables in order of occurrence" (fun () ->
      let checked = check {|
lemma (at grade I) two: shows ∀x y:nat. x = x ∧ y = y by (intro; split; refl)
lemmas specialised = two[of (zz:nat) (aa:nat)]
|} |> success in
      let theorem = List.hd (Theory.fact checked.theory (Ident.of_string "specialised")).theorems in
      check_eq "zz is quantified before aa" ~show:(String.concat " ")
        ["zz"; "aa"] (List.map (fun v -> fst (Syntax.destruct_variable v)) (fst (Syntax.strip_forall (Kernel.conclusion theorem)))));
  run "a locale lemma that presents nothing fixes only the locale parameters" (fun () ->
      (* Were the lemma's own variable fixed as well, fix m would be refused as
         an existing variable, as it is when the lemma presents m. *)
      ignore (check {|
lemma (at grade I) outside: shows m = (m:nat) proof fix m : nat show m = m by refl qed
locale L = fixes n : nat assumes h: n = Zero where
lemma (at grade I) inside: shows m = (m:nat) proof fix m : nat show m = m by refl qed
lemma (at grade I) parameter: shows n = Zero by exact h
end
|} |> success);
      rejects "a presented variable is fixed" ~code:"proof.structured" ~message:"fixed variable m already exists" {|
locale L = fixes n : nat where
lemma bad: fixes m : nat shows m = m proof fix m : nat show m = m by refl qed
end
|});
  run "presumptions belong to their case and case names end with it" (fun () ->
      ignore (check {|
lemma (at grade I) inside: fixes n : nat shows n = n
proof (induct n)
  case Zero
  presume h: Zero = Zero
  show ?case by exact h
  show Zero = Zero by refl
next
  case (Suc k)
  presume p: k = k
  show ?case by refl
  show k = k by refl
qed
|} |> success);
      rejects "a case's facts are out of scope after next" ~code:"fact.unknown" ~message:"unknown fact Suc.IH" {|
lemma bad: fixes n : nat shows n = n
proof (induct n)
  case Zero
  show ?case by refl
next
  case (Suc k)
  presume p: k = k
  show ?case by refl
next
  note leaked = Suc.IH
  show k = k by refl
qed
|});
  run "next starts each branch from the enclosing context" (fun () ->
      ignore (check {|
lemma (at grade I) shared: fixes n : nat shows n = n ∧ Zero = Zero
proof
  have before: Zero = Zero by refl
  show n = n
  proof (cases n)
    case Zero
    have again: Zero = Zero by (exact before)
    show ?case by refl
  next
    case (Suc m)
    have again: Zero = Zero by (exact before)
    show ?case by refl
  qed
next
  show Zero = Zero by refl
qed
|} |> success);
      List.iter (fun (label, body) ->
          rejects label ~code:"fact.unknown" ~message:"unknown fact leaked" body) [
        "a fact from an earlier cases branch", {|
lemma bad: fixes n : nat shows n = n
proof (cases n)
  case Zero
  have leaked: Zero = Zero by refl
  show ?thesis by refl
next
  case (Suc m)
  have Zero = Zero by (exact leaked)
  show ?thesis by refl
qed
|};
        "a fact from an earlier induction branch", {|
lemma bad: fixes n : nat shows n = n
proof (induct n)
  case Zero
  have leaked: Zero = Zero by refl
  show ?case by refl
next
  case (Suc k)
  have Zero = Zero by (exact leaked)
  show ?case by refl
qed
|};
        "a fact from an earlier show", {|
lemma bad: shows ⊤ ∧ ⊤
proof
  have leaked: ⊤ by truth
  show ⊤ by (exact leaked)
next
  show ⊤ by (exact leaked)
qed
|}];
      rejects "an unnamed fact from an earlier branch" ~code:"proof.failed" ~message:"assumption: no assumption proves the goal" {|
lemma bad: shows ⊤ ∧ ⊤
proof
  have ⊤ by truth
  show ⊤ by (exact this)
next
  show ⊤ using this by assumption
qed
|};
      rejects "an abbreviation from an earlier branch" ~code:"elaboration.unknown" ~message:"no term abbreviation ?z in this context" {|
lemma bad: fixes n : nat shows n = n
proof (cases n)
  case Zero
  let ?z = Zero
  show ?thesis by refl
next
  case (Suc m)
  have ?z = ?z by refl
  show ?thesis by refl
qed
|});
  run "a presumption is never available in its own deferred obligation" (fun () ->
      List.iter (fun assumptions ->
          rejects "the presumption's name is out of scope" ~code:"fact.unknown" ~message:"unknown fact ready"
            (Printf.sprintf {|
lemma bad: fixes p : prop %s shows p ∨ p
proof
  presume ready: p
  show ?thesis by (left; exact ready)
  show p by exact ready
qed
|} assumptions)) [""; "assumes available: p"]);
  run "assms refuses what it does not bundle" (fun () ->
      rejects "the continuations of an obtains statement are not assumptions" ~code:"proof.method"
        ~message:"fact assms has 1 member; member 2 does not exist"
        "lemma bad: fixes p : prop assumes p obtains x : nat where p proof show ?thesis by (exact assms(2)) qed";
      rejects "a single assumption cannot be named assms" ~code:"declaration.failed"
        ~message:"assms names all of the assumptions together and cannot name one of them"
        "lemma bad: fixes p : prop assumes assms: p shows p by (exact assms)");
  run "a failed goal lists each bundled assumption once" (fun () ->
      match check "lemma bad: fixes p q r : prop assumes first: p and q and third: r shows ⊥ by truth" with
      | Ok _ -> Check.check "the proof fails" false
      | Error diagnostic ->
          let listed = List.concat_map (function
              | Diagnostic.Proof_state goals -> List.concat_map (fun (goal : Diagnostic.goal) -> goal.assumptions) goals
              | _ -> []) diagnostic.details in
          Check.check "one line per assumption, under its own label"
            (List.sort compare (List.map fst listed) = ["assms_2"; "first"; "third"]
             && List.sort compare (List.map snd listed) = ["p"; "q"; "r"]));
  run "only fixed parameters refine the displayed goal and ?thesis" (fun () ->
      ignore (check {|
lemma (at grade I) obtained: fixes Q : nat → prop assumes ex : ∃x. Q x shows ∀n:nat. n = n
proof
  from ex obtain x where qx : Q x by auto
  show ?thesis by (intro; refl)
qed
lemma (at grade I) defined: shows ∀n:nat. n = n
proof
  define c where c = Zero
  have general: ?thesis by (intro; refl)
  show ?thesis by exact general
qed
lemma (at grade I) fixed: shows ∀n:nat. n = n
proof
  fix k : nat
  show ?thesis by refl
qed
|} |> success);
      rejects "an obtained witness is not a goal parameter" ~code:"proof.failed" ~message:"refl: the goal is not an equation" {|
lemma bad: fixes Q : nat → prop assumes ex : ∃x. Q x shows ∀n:nat. n = n
proof
  from ex obtain x where qx : Q x by auto
  show ?thesis by refl
qed
|});
  run "long proofs and large fact bundles are checked in near-linear time" (fun () ->
      (* Before contexts were built incrementally, a thousand steps took
         minutes.  Quadrupling the proof and the bundle must not multiply the
         kernel work by much more than four, as quadratic checking would by
         sixteen. *)
      let document n =
        let steps = String.concat "" (List.init n (fun i -> Printf.sprintf "  have h%d: p by exact a\n" i)) in
        let bundle = String.concat " " (List.init (8 * n) (fun _ -> "one")) in
        Printf.sprintf {|
lemma (at grade I) long: fixes p : prop assumes a: p shows p
proof
%s  show p by exact a
qed
lemma (at grade I) one: shows ⊤ by truth
lemma (at grade I) wide: shows ⊤
proof
  note many = %s
  show ⊤ by exact many(%d)
qed
|} steps bundle (8 * n) in
      let cost n = snd (work (fun () -> ignore (check (document n) |> success))) in
      let small = cost 250 and large = cost 1000 in
      Check.check (Printf.sprintf "a 1000-step proof and an 8000-fact bundle cost %d units of work, against %d for a quarter of each"
                     large small) (large <= 8 * small));
  run "rule methods refuse chained facts out of order" (fun () ->
      let rules = {|open Sets.Set.Basic
lemma three: fixes p q r : prop assumes p and q and r shows p ∧ q ∧ r using assms by auto
lemma through: fixes x y z : nat assumes x = y and y = z shows x = z using assms by auto
lemma split_conj: fixes p q r : prop assumes p ∧ q and p ⇒ q ⇒ r shows r using assms by auto
lemma apply_imp: fixes p q : prop assumes p ⇒ q and p shows q using assms by auto
lemma lift: fixes R : nat → prop and n : nat assumes ∀m. R m shows R n using assms by auto
|} in
      List.iter (fun (name, message, body) -> rejects name ~code:"proof.failed" ~message (rules ^ body)) [
        "a fact out of order", "rule: the 2nd chained fact a = b does not match the rule's premise c = z",
        "lemma bad: fixes a b c : nat assumes h1: a = b and h2: b = c shows a = c\n\
         proof - from h2 h1 show ?thesis by (rule through) qed";
        "no registered rule takes the facts", "rule: no introduction rule applies to the goal and the chained facts",
        "lemma both [intro]: fixes p q : prop assumes p and q shows p ∧ q using assms by auto\n\
         lemma bad: fixes a b : prop assumes ha: a and hb: b shows a ∧ b\n\
         proof - from ha hb ha show ?thesis by rule qed";
        "a fact too many", "rule: the rule has no premise left for the 4th chained fact a",
        "lemma bad: fixes a b c : prop assumes ha: a and hb: b and hc: c shows a ∧ b ∧ c\n\
         proof - from ha hb hc ha show ?thesis by (rule three) qed";
        "a chosen instance that fails the goal", "rule: the theorem's conclusion does not match the goal",
        "lemma bad: fixes a b c d : nat assumes h1: a = b and h3: a = d shows b = c\n\
         proof - from h3 show ?thesis by (rule through) qed";
        "an elimination whose major premise is not chained", "erule: the 1st chained fact a ⇒ a does not match the rule's premise p ∧ q",
        "lemma bad: fixes a b : prop assumes k: a ⇒ a and h: a ∧ b shows b\n\
         proof - from k show b by (erule split_conj; assumption) qed";
        "a destruction whose major premise is not chained", "drule: the 1st chained fact a does not match the rule's premise p ⇒ q",
        "lemma bad: fixes a b : prop assumes imp: a ⇒ b and ha: a shows b\n\
         proof - from ha imp show b by (drule apply_imp; assumption) qed" ]);
  (* A rule a section names but cannot register, and a deletion that removes
     nothing, are mistakes in the call, not goals it failed to prove: no [try]
     or [|] hides them. *)
  let rules = {|def zz : nat where zz = Zero
lemma zz_zero [simp]:
  shows zz = Zero
by (simp add: zz.def)
lemma reflexive:
  fixes n : nat
  shows n = n
by refl
lemma trivial:
  shows ⊤
by truth
|} in
  run "a rule section that cannot be honoured is rejected through try" (fun () ->
      List.iter (fun (call, message) ->
          rejects ("rejected: " ^ call) ~code:"proof.argument" ~message
            (rules ^ "lemma t: shows zz = Zero by (try (" ^ call ^ ") | simp)"))
        ["simp simp: reflexive", "simp registration: its left side is a variable";
         "auto elim: trivial", "rule registration: its conclusion is not one of the variables it quantifies";
         "simp del: zz_zero trivial", "del: removed no rule; trivial is not registered here"];
      check_ok "a deletion of registered rules is accepted"
        (check (rules ^ "lemma t: shows zz = Zero by (try (simp del: zz_zero); simp add: zz.def)")));
  (* As in Isabelle, a method sees its goal, the facts chained into it and
     the facts its sections name; the rest of the proof context reaches it
     only when cited. The library shows the cited forms at work; these are
     the uncited ones it cannot show. *)
  (* Each goal needs the uncited fact to rewrite a term inside it, so the
     assumption step that ends a by proof cannot stand in for it. *)
  let unused = "simp: nothing to simplify" in
  run "facts in scope reach a method only when cited" (fun () ->
      rejects "a statement's assumption" ~code:"proof.failed" ~message:unused
        "lemma a: fixes f : nat → nat and m n : nat assumes m = n shows f m = f n by simp";
      rejects "a local equation" ~code:"proof.failed" ~message:unused {|lemma a:
    fixes f : nat → nat
      and m n : nat
  assumes h: m = n
    shows f m = f n
proof -
  have m = n
    using h by simp
  show ?thesis
    by simp
qed|};
      rejects "a case's facts" ~code:"proof.failed" ~message:unused {|lemma a:
    fixes f : nat → nat
      and n : nat
    shows f n = f n
proof (cases n)
  case Zero
  have f n = f Zero
    by simp
  then show ?case
    by simp
next
  case (Suc k)
  show ?case
    by simp
qed|};
      rejects "no_asm leaves a chained fact unused" ~code:"proof.failed" ~message:unused
        "lemma a: fixes f : nat → nat and m n : nat assumes m = n shows f m = f n using assms by (simp (no_asm))");
  run "assumption closes with assumptions, not with proved facts" (fun () ->
      rejects "a have fact is no assumption" ~code:"proof.failed"
        ~message:"assumption: no assumption proves the goal" {|lemma a:
  fixes n : nat
  shows n + Zero = n
proof -
  have n + Zero = n
    by simp
  show ?thesis
    by assumption
qed|};
      rejects "a variable no assumption determines has no witness" ~code:"proof.failed"
        ~message:"assumption: no assumption proves the goal"
        "lemma a: fixes p : nat → prop assumes p Zero shows ∃(x : nat) (y : nat). p x using assms by assumption");
  (* As Isabelle's cases "P", cases on a proposition splits into True and
     False: constructively where the simplifier shows the proposition
     decidable, and otherwise by excluded middle, at the classical grade. *)
  run "cases splits on a proposition" (fun () ->
      check_ok "a decidable proposition, unparenthesised" (check {|open Data.Boolean.Basic
lemma decided:
    fixes b c : bool
    shows lift b ∧ lift c ∨ ¬(lift b ∧ lift c) ∨ ⊤
proof (cases lift b)
  case True
  then show ?thesis by blast
next
  case False
  then show ?thesis by blast
qed|});
      (* The term of an unparenthesised [cases] ends in a character of
         several bytes: no argument reading may take its range for a
         parenthesised one and cut inside that character. *)
      check_ok "an unparenthesised term ending in a multibyte symbol, inside a method" (check {|lemma (at grade C) split_falsity:
    fixes p q : prop
    shows ((p ∨ ⊥) ∨ ¬(p ∨ ⊥)) ∧ ((q ∧ ⊤) ∨ ¬(q ∧ ⊤))
  by (cases p ∨ ⊥; cases q ∧ ⊤; blast)|});
      Check.check "an undecided proposition is classical"
        (match check {|lemma undecided:
    fixes p : prop
    shows p ∨ ¬p
proof (cases p ∧ p)
  case True
  then show ?thesis by blast
next
  case False
  then show ?thesis by blast
qed|} with
         | Error diagnostic -> Diagnostic.(diagnostic.phase = Proof)
         | Ok _ -> false));
  (* Deciding the proposition is the method's own side condition, so it
     draws on the whole loaded ancestry, as choosing a principle does,
     while the names a proof writes still resolve under its imports. *)
  run "cases decides a proposition from the loaded ancestry" (fun () ->
      let split ~fixes ~proposition = Printf.sprintf {|lemma split:
  fixes %s
  shows %s ∨ ¬(%s)
proof (cases %s)
  case True
  then show ?thesis by blast
next
  case False
  then show ?thesis by blast
qed|} fixes proposition proposition proposition in
      check_ok "a natural comparison" (check_hidden_decisions (split ~fixes:"N n : ℕ" ~proposition:"N ≤ n"));
      (* A comparison with a numeral is decided by the decidable order,
         whatever the numeral, without simplifying the comparison first. *)
      check_ok "a comparison with a large numeral" (check_hidden_decisions (split ~fixes:"n : ℕ" ~proposition:"n < 0x800"));
      check_ok "a natural equation" (check_hidden_decisions (split ~fixes:"g : ℕ → ℕ and k : ℕ" ~proposition:"g k = 0"));
      check_ok "an integer equation" (check_hidden_decisions (split ~fixes:"g : ℕ → ℤ and k : ℕ" ~proposition:"g k = 0"));
      check_ok "an equation at a type with an equality test"
        (check_hidden_decisions (split ~fixes:"xs ys : list ℕ" ~proposition:"xs = ys"));
      rejected "an undecidable equation is classical" ~code:"proof.structured"
        ~message:"cases: grade C exceeds the goal's grade I"
        (check_hidden_decisions (split ~fixes:"x y : ℝ" ~proposition:"x = y")));
  (* As Isabelle's clasimp, auto simplifies a fact it derives by
     instantiating an assumed universal: here [a < a], which [less_irrefl]
     makes [⊥]. No backward step reaches it, since [⊥] is not what the
     universal concludes. *)
  run "auto simplifies an instance of an assumed universal" (fun () ->
      check_ok "the instance simplifies to falsity" (check {|lemma instance_false:
    fixes α : {preorder}
      and a : α
  assumes ∀x. P x ⇒ a < x
      and P a
    shows ⊥
using assms
by auto|});
      rejects "an instance no assumption supports is not taken" ~code:"proof.incomplete" ~message:"proof: unsolved goals"
        {|lemma no_instance:
    fixes α : {preorder}
      and a : α
  assumes ∀x. P x ⇒ a < x
    shows ⊥
using assms
by auto|});
  (* The terms of [of] and [where] are elaborated jointly, each at the type
     of the parameter it replaces once the others determine it, so a
     numeral takes its type from a variable beside it, in either order. *)
  run "instantiation terms take their parameters' types" (fun () ->
      check_ok "a numeral is read at its neighbour's type" (check {|lemma both_le:
    fixes α : {preorder}
      and x y : α
  shows x ≤ y ⇒ x ≤ y
by auto
lemma after:
    fixes b : ℕ
  shows b ≤ 0 ⇒ b ≤ 0
using both_le[of b 0]
by auto
lemma before:
    fixes b : ℕ
  shows 0 ≤ b ⇒ 0 ≤ b
using both_le[of 0 b]
by auto
lemma named:
    fixes b : ℕ
  shows 0 ≤ b ⇒ 0 ≤ b
using both_le[where y = b and x = 0]
by auto|});
      (* The fact's own type variable α is not the α the proof fixes, so the
         empty list is read at the type [n] gives it, not at the proof's α. *)
      check_ok "a fact's type variable is not the proof's" (check {|open Data.List.Basic
lemma swapped:
    fixes xs ys : list α
  shows xs = ys ⇒ ys = xs
by auto
lemma apart:
    fixes a : α
      and n : ℕ
  shows [n] = [] ⇒ [] = [n]
using swapped[of ([n]) ([])]
by auto|}));
  (* An assumed universal is instantiated at its binders' types, even where
     a dictionary of the proof's own type variable could read the numeral;
     a term of the wrong type is reported as such. *)
  run "an assumed universal is instantiated at its binders' types" (fun () ->
      check_ok "the numerals are natural numbers" (check {|lemma additive:
    fixes α : {zero}
      and f : ℕ → α
  assumes h: ∀x y. f (x + y) = f x
    shows f (0 + 0) = f 0
using h[of 0 0]
by auto|});
      rejects "a term of the wrong type" ~code:"proof.fact_transformation"
        ~message:"of: the 1st term has a type that parameter x cannot take" {|lemma wrong:
    fixes α : {zero}
      and f : ℕ → α
      and a : α
  assumes h: ∀x. f x = a
    shows f 0 = a
using h[of a]
by auto|});
  run "a class law's dictionary meets a universal premise the goal's dictionary settled" (fun () ->
      (* A class law exported as [∀dictionary. ∀x y. …] meets the premise
         [∀x y. …] only with its dictionary opened; matching cannot settle
         it, the premise's being the goal's own, so it is unified. *)
      check_ok "the law's dictionary is the goal's" (check {|open Sets.Set.Basic
def below : preorder α ⇒ α → α → prop where below x y = (x ≤ y)
lemma below_law:
    fixes α : {preorder}
  shows ∀x y : α. below x y ⇒ below x y
by auto
lemma below_rule:
    fixes α : {preorder}
      and a : α
  assumes tie: below a a
      and law: ∀x y : α. below x y ⇒ below x y
    shows below a a
using tie
by auto
lemma use:
    fixes α : {preorder}
      and a : α
  assumes tie: below a a
    shows below a a
by (rule below_rule[OF tie below_law])|}));
  run "a nested OF requantifies a dictionary its result does not mention" (fun () ->
      (* [mono[OF generic[OF based]]]: [generic] quantifies a dictionary
         that its statement does not use, as a lemma fixing [α : {weak}] for
         its proof's sake does. Matching [mono]'s premise opens that
         dictionary, and the result mentions it nowhere: it is quantified
         again rather than left in the result's context, where it would hold
         [α] fixed, so that the rule still meets the goal at [nat]. *)
      check_ok "the nested fact's dictionary resolves at the goal's type" (check {|open Sets.Set.Basic
class weak α where
  weakly : α → prop
  satisfying
    stable: weakly x ⇒ weakly x
class weak α ⇒ strong α where
  strongly : α → prop
  satisfying
    stronger: strongly x ⇒ strongly x
instance weak nat where
  def weakly : nat → prop where
    weakly n = ⊤
by simp
instance strong nat where
  def strongly : nat → prop where
    strongly n = ⊤
by simp
def closed : (β → prop) → set α → prop where closed Q A = (∀x. x ∈ A ⇒ (∀y. Q y))
def schema : set α where schema = {x | ⊤}
def base : (β → prop) → prop where base Q = (∀y. Q y)
def trivial : bool → prop where trivial b = ⊤
lemma generic:
    fixes α : {weak}
  assumes base Q
    shows closed Q {x : α | x ∈ schema}
using assms
by (simp add: closed.def base.def)
lemma mono:
    fixes α : {strong}
      and A B : set α
  assumes closed Q A
      and B ⊆ A
    shows closed Q B
using assms
by (auto simp: closed.def subset.def)
lemma based: shows base trivial by (simp add: base.def trivial.def)
lemma use:
    fixes B : set nat
  assumes contained: B ⊆ {x | x ∈ schema}
    shows closed trivial B
using contained
by (rule mono[OF generic[OF based]])|}));
  run "an OF leaves the dictionary of a class no coercion touches in the goal's context" (fun () ->
      (* [pick[OF generic[OF based] member]]: [generic] quantifies a [leaf]
         dictionary that its statement does not use. A class no coercion
         touches is not requantified by the match, so the dictionary stays
         in the result's context, where it must be the goal's own for the
         proof to be about the goal: it is settled to the goal's
         dictionary, not left under the name the fact was transformed
         with. *)
      check_ok "the fact's dictionary is the goal's" (check {|open Sets.Set.Basic
class leaf α where
  focus : α → prop
  satisfying
    stable: focus x ⇒ focus x
def closed : (β → prop) → set α → prop where closed Q A = (∀x. x ∈ A ⇒ (∀y. Q y))
def schema : set α where schema = {x | ⊤}
def base : (β → prop) → prop where base Q = (∀y. Q y)
def trivial : bool → prop where trivial b = ⊤
lemma generic:
    fixes α : {leaf}
  assumes base Q
    shows closed Q {x : α | x ∈ schema}
using assms
by (simp add: closed.def base.def)
lemma pick:
    fixes S : set α
      and x : α
  assumes closed Q S
      and x ∈ S
    shows Q b
using assms
by (auto simp: closed.def)
lemma based: shows base trivial by (simp add: base.def trivial.def)
lemma use:
    fixes α : {leaf}
      and x : α
  assumes member: x ∈ {y | y ∈ schema}
    shows trivial b
by (rule pick[OF generic[OF based] member])|}));
  run "a parameter left open by where meets the proof's variable of the same name" (fun () ->
      (* [step[where a = Suc Zero]] leaves the parameter [n] quantified, and
         the proof has a variable [n]. A fact the proof states about [n]
         holds for every [n], so the simplifier rewrites the parameter's
         body with it, as it does a body about the proof's variable: the
         parameter is not renamed apart from a variable of the proof. *)
      check_ok "a chained fact's parameter is rewritten by a fact about the goal's variable" (check {|lemma step: shows ∀a n : nat. a + n + Zero = a + n
by simp
lemma use:
    fixes n : nat
    shows Suc n + Zero = Suc n
proof -
  have w: Suc Zero + n = Suc n
    by simp
  show ?thesis
    using step[where a = (Suc Zero)]
    by (simp only: w)
qed|}));
  run "an OF leaves a dictionary it has closed unquantified" (fun () ->
      (* [read_exact[OF le_refl below]]: [le_refl] quantifies its
         [preorder] dictionary, which the match closes at [ℕ] and the
         result never mentions. Nothing is left to settle at a closed type,
         so the dictionary is not quantified again: the result is the
         rewrite [read i i = i + i] itself, not a universal over
         [preorder ℕ] that simp cannot instantiate. *)
      check_ok "the rewrite of a closed dictionary's instance applies" (check {|def read : ℕ → ℕ → ℕ where read hi lo = hi + lo
lemma read_exact:
  assumes ordered: lo ≤ hi
      and fits: hi < n
    shows read hi lo = hi + lo
by (simp add: read.def)
lemma read_single:
  assumes below: i < n
    shows read i i = i + i
by (simp only: read_exact[OF le_refl below])|}));
  run "an OF leaves unquantified a dictionary the match replaced" (fun () ->
      (* [conclude[OF based]]: [based] quantifies a [weak] dictionary,
         which the match settles as the projection of [conclude]'s [strong]
         one, as [abs_metric]'s ordered-ring dictionary meets a metric
         space's field. The settlement replaces it, so the result neither
         mentions it nor holds it in its context, and it is not quantified
         again: the rewrite stays usable by simp. *)
      check_ok "the rewrite through a settled dictionary applies" (check {|class weak α where
  weakly : α → prop
  satisfying
    stable: weakly x ⇒ weakly x
class weak α ⇒ strong α where
  strongly : α → prop
  satisfying
    stronger: strongly x ⇒ strongly x
def good : (weak α) ⇒ (α → prop) → prop where good P = (∀x. P x ⇒ weakly x)
def carried : (strong α) ⇒ (α → prop) → prop where carried P = (∀x. strongly x ∨ P x)
lemma based:
    fixes α : {weak}
    shows good (weakly : α → prop)
by (simp add: good.def)
lemma conclude:
    fixes α : {strong}
      and P : α → prop
  assumes good P
    shows carried P = (∀x. strongly x ∨ P x)
by (simp add: carried.def)
lemma use:
    fixes α : {strong}
    shows carried (weakly : α → prop) = (∀x. strongly x ∨ weakly x)
by (simp only: conclude[OF based])|}));
  run "an OF meets a premise through a derived instance's superclass route" (fun () ->
      (* [consumer[OF reflexive]]: [reflexive] is stated over [sub], whose
         [base] operation it reaches through [sub]'s superclass, while
         [consumer]'s premise reaches the same operation through [other]'s.
         The [sub] dictionary resolves at the goal's type through the
         instance [other α ⇒ sub α], whose superclass projection is
         [other]'s own, as [rule] resolves it. *)
      check_ok "the supplied fact's dictionary resolves through the instance" (check {|class base α where
  op : α → prop
  satisfying
    stable: op x ⇒ op x
class base α ⇒ sub α where
  narrow : α → prop
  satisfying
    narrowed: narrow x ⇒ narrow x
class base α ⇒ other α where
  wide : α → prop
  satisfying
    widened: wide x ⇒ wide x
instance other α ⇒ sub α where
  def narrow : α → prop where
    narrow x = wide x
by (simp add: narrow.def)
def holds : (α → prop) → prop where holds P = (∀x. P x ⇒ P x)
lemma reflexive:
    fixes α : {sub}
    shows holds (op : α → prop)
by (simp add: holds.def)
lemma consumer:
    fixes α : {other}
  assumes given: holds (op : α → prop)
    shows holds (op : α → prop)
using given
by assumption
lemma use:
    fixes α : {other}
    shows holds (op : α → prop)
by (rule consumer[OF reflexive])|}));
  run "an unconstrained existential witness is an inhabitant of its type" (fun () ->
      (* A witness no conjunct constrains is a variable of the context at its
         type or a constructor without arguments; a type known to have
         neither may be empty, so nothing is chosen there. *)
      check_ok "a natural" (check "lemma some_natural: shows ∃n : nat. ⊤ by auto");
      check_ok "a list" (check "open Data.List.Basic\nlemma some_list: shows ∃xs : list nat. ⊤ by auto");
      check_ok "a variable of the context" (check "lemma some_element: fixes x : α shows ∃y : α. ⊤ by auto");
      check_ok "beside a constrained witness" (check "lemma pair: shows ∃m n : nat. m = Suc Zero by auto");
      (match check "lemma none: shows ∃y : α. ⊤ by auto" with
       | Error (diagnostic : Diagnostic.t) -> Check.check ("a type that may be empty: " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.incomplete")
       | Ok _ -> Check.check "a type that may be empty (accepted)" false));
  run "arith names the law a false constant comparison needs and who registers it" (fun () ->
      match check_ordered_field "lemma one_positive:\n    fixes α : {linear_ordered_field}\n    shows (0 : α) < 1\nby arith" with
      | Ok _ -> Check.check "0 < 1 should be refused without the law" false
      | Error diagnostic ->
          let text = Diagnostic.to_string diagnostic in
          Check.check ("not an internal failure: " ^ diagnostic.message) (not (Text.contains diagnostic.message "internal"));
          Check.check ("the law is named: " ^ diagnostic.message)
            (Text.contains diagnostic.message "the facts reduce to 1 ≤ 0, which is false, but"
             && Text.contains diagnostic.message "α has no law 0 < 1 from the [algebra] laws visible here");
          Check.check ("the theory registering it is named: " ^ text) (Text.contains text "Algebra.Ring.Ordered (1 algebra law"));
  run "a premise met through a superclass instance only the ancestry imports" (fun () ->
      (* [inverse_pos] at ℚ reaches the order of its premise through ℚ's
         linear ordered field, whose characteristic-zero superclass is an
         instance of Arithmetic.Rational.CharacteristicZero, which no import
         here makes visible; the fact states it at ℚ's own order. The
         instance's equations, recorded in the ancestry, join the two. *)
      check_ok "a chained fact" (check_rationals
        "lemma chained:\n    fixes b : ℚ\n  assumes 0 < b\n    shows 0 < b⁻¹\nusing assms\nby (rule inverse_pos)");
      check_ok "a supplied fact" (check_rationals
        "lemma supplied:\n    fixes b : ℚ\n  assumes positive: 0 < b\n    shows 0 < b⁻¹\nby (rule inverse_pos[OF positive])"));
  run "a conclusion unmet for an instance no import makes visible names it" (fun () ->
      match check_naturals "lemma power:\n    fixes p k m : ℕ\n  assumes k ≤ m\n    shows p ^ k ∣ p ^ m\n\
                            by (rule power_divides_power) (rule assms)" with
      | Ok _ -> Check.check "the rule should be refused" false
      | Error diagnostic ->
          Check.check ("the instance is named: " ^ diagnostic.message)
            (Text.contains diagnostic.message "the theorem's conclusion does not match the goal: the theorem needs \
                                               multiplicative_monoid ℕ, whose instance is declared in \
                                               Arithmetic.Natural.Algebra, which is not imported here: import it"));
  run "a stronger sort inside a locale meets its own dictionary through the base coherence premise" (fun () ->
      (* [Ordered] fixes [α : {preordered}], whose dictionary [preordered_a]
         writes [below] in its theorems. One that asks for [α : {complete}]
         assumes [↑complete_a = preordered_a], the projection of the
         stronger dictionary being the weaker one, and a top-level
         [{complete}] lemma reaches [below] through that projection. The
         lemma's premises meet the theorem's facts by [OF] and by [intro:],
         the goal a rule leaves is written through [preordered_a] as the
         theorem's own statement is, and the reasoner reads the premise as
         the dictionaries' agreement rather than an equation to substitute,
         which would write every goal through the projection. *)
      let classes = {|class preordered α where
  below : α → α → prop
  satisfying
    transitive: below x y ⇒ below y z ⇒ below x z
class preordered α ⇒ complete α where
  bound : α
lemma squeeze:
    fixes α : {complete}
      and a b : α
  assumes first: below a b
      and second: below b a
    shows below a a
using first second
by (rule preordered.transitive)
|} in
      let strengthened = {|lemma by_of:
    fixes α : {complete}
      and a b : α
  assumes first: below a b
      and second: below b a
    shows below a a
  by (rule squeeze[OF first second])
lemma by_intro:
    fixes α : {complete}
      and a b : α
  assumes first: below a b
      and second: below b a
    shows below a a
  using first second
  by (auto intro: squeeze)
lemma by_search:
    fixes α : {complete}
      and a b : α
  assumes first: below a b
    shows ∀x. below x a ⇒ below x b
  using first
  by (auto intro: preordered.transitive)
|} in
      let in_locale body = classes ^ "locale Ordered = fixes α : {preordered} and c : α assumes reflexive: below c c where\n"
                           ^ body ^ "end\n" in
      let left = {|lemma left_over:
    fixes α : {complete}
      and a b : α
  assumes first: below a b
    shows below a a
  by (rule squeeze[OF first])
|} in
      let goal_left text = match check text with
        | Ok _ -> failwith "a rule given one of two premises leaves the other"
        | Error diagnostic -> Diagnostic.to_string diagnostic in
      (* Without the premises, as at the top level, the same goal is left. *)
      let plain = goal_left (classes ^ left) in
      Check.check ("the top-level goal left is the premise: " ^ plain) (contains plain "Goal 1: below b a");
      let result = check (in_locale strengthened) |> success in
      List.iter (fun name ->
          let theorem = List.hd (Theory.fact result.theory (Ident.of_string ("Ordered." ^ name))).theorems in
          Check.check (name ^ " reconstructs a closed constructive proof") (closed_constructive theorem))
        ["by_of"; "by_intro"; "by_search"];
      let text = goal_left (in_locale left) in
      Check.check ("the goal left is written as the theorem writes it: " ^ text)
        (contains text "Goal 1: below b a" && not (contains text "@below")));
  run "a text read by another notation names the one out of scope that it writes" (fun () ->
      match check "def pick : Data.Boolean.Basic.bool → ℕ where pick b = (if b then 0 else 1)" with
      | Ok _ -> Check.check "the conditional should not elaborate" false
      | Error diagnostic ->
          Check.check ("the note names the notation: " ^ diagnostic.message)
            (Text.contains diagnostic.message "; the notation Data.Boolean.Basic.conditional, written with “if”, “then” \
                                               and “else”, is not in scope here: open Data.Boolean.Basic"));
  run "a claim whose constant inference leaves at a type of its own says so" (fun () ->
      (* [[]] in the claim is fixed by nothing, so inference leaves it at a
         type variable of the claim's own: a different term from the [[]]
         of the assumption, which displays exactly as it does. *)
      match check {|open Data.List.Basic

def ignoring : prop → list α → prop where ignoring p xs = p

lemma probe:
    fixes p : prop
  assumes holds: ignoring p ([] : list β)
    shows ignoring p ([] : list β)
proof -
  have ignoring p []
    using holds by assumption
  then show ?thesis by assumption
qed|} with
      | Ok _ -> Check.check "the claim should not be proved" false
      | Error diagnostic ->
          let notes = List.filter_map (function Diagnostic.Explanation text -> Some text | _ -> None) diagnostic.details in
          let noted text = List.exists (fun note -> Text.contains note text) notes in
          Check.check ("the open type is named: " ^ diagnostic.message ^ " | " ^ String.concat " | " notes)
            (noted "nothing in the claim fixes the type of [] : list α");
          Check.check "the goal and the assumption are told apart by their types"
            (noted "goal 1 is holds but for its types: they differ in [] : list α against [] : list β"));
  run "type mismatch notes inspect conjuncts in order" (fun () ->
      let target = "ignoring p []" in
      let source parts =
        "open Data.List.Basic\n\ndef ignoring : prop → list α → prop where ignoring p xs = p\n\n" ^
        "lemma probe: fixes p : prop assumes holds: ignoring p ([] : list β) shows ⊤\n" ^
        "proof -\n  have " ^ String.concat " ∧ " parts ^ "\n    using holds by assumption\nqed" in
      let noted parts = match check (source parts) with
        | Ok _ -> false
        | Error diagnostic -> List.exists (function
            | Diagnostic.Explanation text -> Text.contains text "but for its types"
            | _ -> false) diagnostic.details in
      let rest = ["⊤"] in
      Check.check "a mismatch in the first conjunct is explained" (noted (target :: rest));
      Check.check "a mismatch in the second conjunct is explained" (noted (rest @ [target])));
  run "a Greek letter a notation claims is not a type variable" (fun () ->
      (* With [ε] a literal in scope, a type annotation cannot use it, and
         says why; nor does inference name an open type variable by it,
         since it could not be written back. *)
      rejects "an annotation at the claimed letter" ~code:"parse.claimed_letter"
        ~message:"“ε” is a literal of the notation “Example.empty_thing” in scope, so it is not a type variable here; write another letter"
        {|notation empty_thing : "ε" at 1001 = Zero

lemma claimed:
    fixes x : ε
  shows x = x
by auto|};
      match check {|open Data.List.Basic

notation empty_thing : "ε" at 1001 = Zero

def five : α → β → γ → δ → ζ → prop where five a b c d e = ⊤

lemma open_types:
  shows five [] [] [] [] []
by (simp add: five.def)|} with
      | Error diagnostic -> Check.check ("the lemma should check: " ^ diagnostic.message) false
      | Ok checked ->
          let fact = Option.get (Theory.find_fact checked.theory (Ident.of_string "Example.open_types")) in
          let named = List.concat_map (fun th -> Kernel.term_type_variables (Kernel.conclusion th)) fact.theorems
            |> List.map Syntax.destruct_type_variable in
          Check.check ("the open type variables skip ε: " ^ String.concat " " named) (not (List.mem "ε" named)));
  run "a refusal in a locale lists the goal's premises, not the locale's lemmas" (fun () ->
      match check {|locale Holds = fixes p : prop assumes holds: p where
  lemma still: shows p by (rule holds)
  lemma refused: shows p ∧ ⊥ by (rule conjI)
end|} with
      | Ok _ -> Check.check "the proof should be refused" false
      | Error diagnostic ->
          let listed = List.concat_map (function
              | Diagnostic.Proof_state goals -> List.concat_map (fun (goal : Diagnostic.goal) -> List.map fst goal.assumptions) goals
              | _ -> []) diagnostic.details in
          Check.check ("the locale's lemma is not listed: " ^ String.concat ", " listed) (not (List.mem "still" listed));
          Check.check "the locale's premise is" (List.mem "holds" listed);
          Check.check "a note counts the lemmas left out" (List.mem (Diagnostic.Explanation "1 fact of the open locale is held but not listed")
                                                       diagnostic.details));
  run "a fact's fixed variable that its statement never mentions is named when its witness is left" (fun () ->
      (* [unused_variable] fixes [b], which occurs in neither its assumption
         nor its conclusion. Types may be empty, so using the fact asks for a
         witness of [b], and the goal left says only [∃b. ⊤]. *)
      let lemma = {|lemma unused_variable:
    fixes α : {preorder}
      and a b : α
  assumes a ≤ a
    shows a = a
by simp
lemma use:
    fixes c : nat
  assumes h: c ≤ c
    shows c = c
|} in
      (match check (lemma ^ "by (rule unused_variable[OF h])") with
       | Ok _ -> Check.check "the unwitnessed use is accepted" false
       | Error (diagnostic : Diagnostic.t) ->
           Check.check_eq "the proof is incomplete" ~show:Fun.id "proof.incomplete" (Diagnostic.code_name diagnostic.code);
           Check.check "the variable left without a witness is named, and its origin explained"
             (List.exists (function
                  | Diagnostic.Explanation text ->
                      Text.contains text "goal 1 asks for a witness of (b:ℕ), which its statement does not mention"
                      && Text.contains text "occurring in neither its assumptions nor its conclusion"
                  | Expected_actual _ | Candidates _ | Goals _ | Proof_state _ -> false) diagnostic.details));
      check_ok "the fact instantiated at its variable by name is used" (check (lemma ^ "by (rule unused_variable[where b = c][OF h])"));
      check_ok "the witness may be left to a later method" (check (lemma ^ "by (rule unused_variable[OF h]; auto)")));
  run "a rule that equates values does not apply to an equation between functions, and says so" (fun () ->
      (* [extensionality] of sets concludes an equation between sets; function
         extensionality is the [ext] method, which automation applies itself. *)
      let body = {|open Sets.Set.Basic
lemma pointwise:
    fixes f g : nat → nat
  assumes ∀x. f x = g x
    shows f = g
|} in
      rejects "the diagnostic names the method that reduces a function equation"
        ~code:"proof.failed"
        ~message:"rule: the theorem's conclusion does not match the goal: the goal equates functions but the theorem \
                  equates values of another type; the ext method reduces an equation between functions to pointwise equality"
        (body ^ "by (rule extensionality)");
      check_ok "the ext method proves it" (check (body ^ "using assms\nby (ext; auto)")));
  run "a simplification rule of a theory no import makes visible is named, and importing it proves the goal" (fun () ->
      let body = {|lemma bound:
    fixes N₁ N₂ : nat
    shows N₁ ≤ N₁ + N₂
by simp|} in
      (match check body with
       | Ok _ -> Check.check "the goal is proved without the import" false
       | Error (diagnostic : Diagnostic.t) ->
           Check.check "the hidden theory is named as one to import"
             (List.exists (function
                  | Diagnostic.Explanation text ->
                      Text.contains text "Arithmetic.Natural.Bounds (1 simp rule)" && Text.contains text "import those the proof needs directly"
                  | Expected_actual _ | Candidates _ | Goals _ | Proof_state _ -> false) diagnostic.details));
      check_ok "with that theory imported, simp proves it" (check_bounds body));
  finish ()
