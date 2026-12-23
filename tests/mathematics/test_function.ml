(** Functions by pattern matching over the library: nested, tuple and
    overlapping patterns in several arguments, their completed equations,
    and functional induction, for structural and well-founded recursion. *)
open Graded
open Check

module Fixture = Fixture.Make (struct let theories =
    ["Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Comparison";
         "Arithmetic.Natural.WellFounded"; "Data.Boolean.Basic"; "Data.List.Basic"; "Data.List.Sort.Basic";
         "Order.Linear"] end)

let initial = Theory.import ~name:(Theory_name.of_string "Functions") Fixture.theory []

let preamble = {|open Data.List.Basic
open Data.List.Sort.Basic
open Data.Boolean.Basic
open Order.Linear
open Arithmetic.Natural.WellFounded
open Arithmetic.Natural.Comparison

data colour = Red | Black

data tree α = Leaf | Node (tree α) α (tree α)

|}

let checked body = check_theory initial "Functions" (preamble ^ body)

let conjuncts theory name =
  List.concat_map (fun th -> Syntax.strip_conjunctions (Kernel.conclusion th)) (Theory.fact theory (Ident.of_string name)).theorems

let shown theory name =
  let options = Printer.options (Theory.syntax theory) in
  List.map (Printer.string_of_term_in options (Theory.scope theory)) (conjuncts theory name)

let names theory name =
  match (Theory.fact theory (Ident.of_string name)).values with
  | [value] -> Option.value ~default:[] (Fact_value.case_names value)
  | _ -> []

let balance = {|
fun balance : tree (α × colour) → α → tree (α × colour) → tree (α × colour) where
  balance (Node (Node t1 (a, Red) t2) (b, Red) t3) c t4 = Node (Node t1 (a, Black) t2) (b, Red) (Node t3 (c, Black) t4) |
  balance (Node t1 (a, Red) (Node t2 (b, Red) t3)) c t4 = Node (Node t1 (a, Black) t2) (b, Red) (Node t3 (c, Black) t4) |
  balance t1 a (Node (Node t2 (b, Red) t3) (c, Red) t4) = Node (Node t1 (a, Black) t2) (b, Red) (Node t3 (c, Black) t4) |
  balance t1 a (Node t2 (b, Red) (Node t3 (c, Red) t4)) = Node (Node t1 (a, Black) t2) (b, Red) (Node t3 (c, Black) t4) |
  balance t1 a t2 = Node t1 (a, Black) t2

lemma balance_leaves:
  shows balance Leaf a Leaf = Node Leaf (a, Black) Leaf
by simp

lemma balance_left_left:
  shows balance (Node (Node Leaf (x, Red) Leaf) (y, Red) Leaf) z Leaf
    = Node (Node Leaf (x, Black) Leaf) (y, Red) (Node Leaf (z, Black) Leaf)
by simp

lemma balance_black_root:
  shows balance (Node Leaf (x, Black) Leaf) y (Node Leaf (z, Red) Leaf)
    = Node (Node Leaf (x, Black) Leaf) (y, Black) (Node Leaf (z, Red) Leaf)
by simp
|}

let merge = {|
fun merge : decidable_order α ⇒ list α → list α → list α where
  merge [] ys = ys |
  merge xs [] = xs |
  merge (x # xs) (y # ys) = if x ≤? y then x # merge xs (y # ys) else y # merge (x # xs) ys
termination relation (measure (λ(xs, ys). length xs + length ys))
by (auto simp: uncurry.def intro: measure_well_founded)

lemma merge_length:
  fixes α : {decidable_order}
    and xs ys : list α
  shows length (merge xs ys) = length xs + length ys
proof (induct xs ys rule: merge.induct)
  case (eq1 vs)
  show ?case
    by simp
next
  case (eq2 u us)
  show ?case
    by simp
next
  case (eq3 u us v vs)
  show ?case
    using eq3.IH
    by (cases (u ≤? v)) auto
qed

lemma merge_member:
  fixes α : {decidable_order}
    and xs ys : list α
  shows z ∈ merge xs ys ⇔ z ∈ xs ∨ z ∈ ys
proof (induct xs ys rule: merge.induct)
  case (eq1 vs)
  show ?case
    by simp
next
  case (eq2 u us)
  show ?case
    by simp
next
  case (eq3 u us v vs)
  show ?case
    using eq3.IH
    by (cases (u ≤? v)) auto
qed

lemma merge_cases:
  fixes α : {decidable_order}
    and xs ys : list α
  shows xs = [] ∨ ∃x xs'. xs = x # xs'
by (rule merge.cases[of xs ys]) auto
|}

let zip = {|
fun zip2 : list α → list β → list (α × β) where
  zip2 (x # xs) (y # ys) = (x, y) # zip2 xs ys |
  zip2 _ _ = []

lemma zip2_empty:
  shows zip2 xs ys = [] ⇔ xs = [] ∨ ys = []
by (induct xs ys rule: zip2.induct) auto

lemma zip2_shorter:
  shows length (zip2 xs ys) ≤ length xs
proof (induct xs ys rule: zip2.induct)
  case (eq1 x xs y ys)
  show ?case
    using eq1.IH
    by simp
next
  case (eq2 ys)
  show ?case
    by simp
next
  case (eq2 x xs)
  show ?case
    by simp
qed

fun swap : α × β → β × α where
  swap (a, b) = (b, a)

fun shade : tree (α × colour) → colour where
  shade Leaf = Black |
  shade (Node _ (_, c) _) = c

fun pairs : list α → list (α × α) where
  pairs (x # y # rest) = (x, y) # pairs rest |
  pairs _ = []
termination relation (measure length)
by (auto intro: measure_well_founded le_suc)

lemma pairs_member:
  shows (a, b) ∈ pairs xs ⇒ a ∈ xs ∧ b ∈ xs
by (induct xs rule: pairs.induct) auto
|}

let () =
  run "nested, tuple and overlapping patterns complete to disjoint equations" (fun () ->
      match checked (balance ^ zip) with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let theory = checked.theory in
          check_eq "the first equation is its own completed instance" ~show:Fun.id
            "∀t1 a t2 b t3 c t4.\n  balance (Node (Node t1 (a, Red) t2) (b, Red) t3) c t4 =\n    Node (Node t1 (a, Black) t2) (b, Red) (Node t3 (c, Black) t4)"
            (List.hd (shown theory "balance.simps"));
          check "completion instantiates the overlapping equations"
            (List.length (conjuncts theory "balance.simps") > 5);
          check_eq "a later overlapping equation is completed over the missing constructors" ~show:(String.concat "\n")
            ["∀(x : α) (xs : list α) (y : β) (ys : list β).\n  zip2 (x # xs) (y # ys) = (x, y) # zip2 xs ys"; "∀l. zip2 [] l = []"; "∀x xs. zip2 (x # xs) [] = []"]
            (shown theory "zip2.simps");
          check_eq "a tuple pattern" ~show:(String.concat "\n") ["∀a b. swap (a, b) = (b, a)"] (shown theory "swap.simps");
          check_eq "a tuple nested in a constructor, with wildcards" ~show:(String.concat "\n")
            ["shade Leaf = Black"; "∀t x c t'. shade (Node t (x, c) t') = c"] (shown theory "shade.simps");
          check_eq "a nested pattern in a well-founded definition" ~show:(String.concat "\n")
            ["∀x y rest. pairs (x # y # rest) = (x, y) # pairs rest"; "pairs [] = []"; "∀x. pairs [x] = []"]
            (shown theory "pairs.simps");
          check_eq "cases are named by equation, its instances alike" ~show:(String.concat " ")
            ["eq1"; "eq2"; "eq2"] (names theory "zip2.induct");
          check_eq "the case rule is named alike" ~show:(String.concat " ")
            ["eq1"; "eq2"; "eq2"] (names theory "zip2.cases"));
  run "well-founded recursion on several arguments and functional induction" (fun () ->
      match checked merge with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let theory = checked.theory in
          check_eq "the completed equations" ~show:(String.concat "\n")
            ["∀(decidable_order_a : decidable_order α) ys. merge [] ys = ys";
             "∀(decidable_order_a : decidable_order α) x xs. merge (x # xs) [] = x # xs";
             "∀(decidable_order_a : decidable_order α) x xs y ys.\n  merge (x # xs) (y # ys) =\n    (if x ≤? y then x # merge xs (y # ys) else y # merge (x # xs) ys)"]
            (shown theory "merge.simps");
          check_eq "one case per equation, each call's hypothesis under its guard" ~show:(String.concat "\n")
            ["∀(decidable_order_a : decidable_order α) P.\n  (∀ys. P [] ys) ∧\n    (∀x xs. P (x # xs) []) ∧\n      (∀x xs y ys.\n         ((x ≤? y) = True ⇒ P xs (y # ys)) ⇒\n           ((x ≤? y) = False ⇒ P (x # xs) ys) ⇒ P (x # xs) (y # ys)) ⇒\n    (∀xs ys. P xs ys)"]
            (shown theory "merge.induct");
          check_eq "the case rule states what each equation requires of the arguments" ~show:(String.concat "\n")
            ["∀(decidable_order_a : decidable_order α) (xs : list α) (ys : list α)\n  (thesis : prop).\n  (xs = [] ⇒ thesis) ⇒\n    (∀(x : α) (xs' : list α). xs = x # xs' ⇒ ys = [] ⇒ thesis) ⇒\n      (∀(x : α) (xs' : list α) (y : α) (ys' : list α).\n         xs = x # xs' ⇒ ys = y # ys' ⇒ thesis) ⇒ thesis"]
            (shown theory "merge.cases"));
  run "a termination clause the search makes unnecessary is warned of" (fun () ->
      match checked merge with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          check_eq "the warning" ~show:(String.concat "\n")
            ["recursion.unnecessary_termination"]
            (List.concat_map (fun (result : Theory_document.result) ->
                 List.map (fun (warning : Diagnostic.t) -> Diagnostic.code_name warning.code) result.warnings) checked.results));
  run "the equations of a fun written [simp del] are recorded but stay out of the simplifier" (fun () ->
      let kept = {|fun double [simp del] : list α → list α where
  double [] = [] |
  double (x # xs) = x # x # double xs

fun halve [simp del] : list α → list α where
  halve (x # y # rest) = x # halve rest |
  halve _ = []
termination relation (measure length)
by (auto intro: measure_well_founded le_suc)

lemma double_single:
  shows double (a # []) = a # a # []
by (simp add: double.simps)

lemma halve_pair:
  shows halve (a # b # []) = a # []
by (simp add: halve.simps)
|} in
      (match checked kept with
       | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
       | Ok _ -> ());
      let unsolved name lemma =
        match checked (kept ^ "\n" ^ lemma) with
        | Error (diagnostic : Diagnostic.t) -> check (name ^ ": " ^ (Diagnostic.code_name diagnostic.code)) ((Diagnostic.code_name diagnostic.code) = "proof.failed" || (Diagnostic.code_name diagnostic.code) = "proof.incomplete")
        | Ok _ -> check (name ^ " (proved)") false in
      unsolved "a structural equation is not a simp rule" "lemma by_simp:\n  shows double (a # []) = a # a # []\nby simp";
      unsolved "a well-founded equation is not a simp rule" "lemma by_simp:\n  shows halve (a # b # []) = a # []\nby simp";
      let refused name ~message source =
        match checked source with
        | Error (diagnostic : Diagnostic.t) ->
            check (name ^ ": " ^ diagnostic.message) (String.starts_with ~prefix:message diagnostic.message)
        | Ok _ -> check (name ^ " (accepted)") false in
      refused "a def" ~message:"a def takes only the attribute [oracle]"
        "def one [simp del] : ℕ where\n  one = Suc Zero";
      refused "simp without del" ~message:"a fun's equations join the simplifier already"
        "fun pred [simp] : ℕ → ℕ where\n  pred Zero = Zero |\n  pred (Suc n) = n";
      refused "another attribute" ~message:"a fun takes only the attribute [simp del]"
        "fun pred [intro] : ℕ → ℕ where\n  pred Zero = Zero |\n  pred (Suc n) = n";
      refused "a lemma" ~message:"a theorem's attributes register it"
        "lemma trivial [simp del]:\n  shows ⊤\nby simp";
      refused "a registration" ~message:"a registration cannot be withdrawn"
        "fun pred : ℕ → ℕ where\n  pred Zero = Zero |\n  pred (Suc n) = n\ndeclare pred.simps [simp del]");
  run "functions defined together decrease along a termination clause's order" (fun () ->
      let source = {|
fun weave : list α → list α → list α and weave_back : list α → list α → list α where
  weave [] ys = ys |
  weave (x # xs) ys = x # weave_back ys xs |
  weave_back [] xs = xs |
  weave_back (y # ys) xs = y # weave xs ys
termination relation (measure (λ(xs, ys). length xs + length ys))
by (auto simp: uncurry.def intro: measure_well_founded)

lemma weave_length:
  shows (∀xs ys : list α. length (weave xs ys) = length xs + length ys)
    ∧ (∀ys xs : list α. length (weave_back ys xs) = length xs + length ys)
proof (induct rule: weave.mutual_induct
         taking (λxs ys. length (weave xs ys) = length xs + length ys)
                (λys xs. length (weave_back ys xs) = length xs + length ys))
  case (weave_eq1 ys)
  show ?case
    by simp
next
  case (weave_eq2 x xs ys)
  show ?case
    using weave_eq2.IH
    by simp
next
  case (weave_back_eq1 xs)
  show ?case
    by simp
next
  case (weave_back_eq2 y ys xs)
  show ?case
    using weave_back_eq2.IH
    by simp
qed
|} in
      match checked source with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let theory = checked.theory in
          check_eq "each function's completed equations" ~show:(String.concat "\n")
            ["∀ys. weave [] ys = ys"; "∀x xs ys. weave (x # xs) ys = x # weave_back ys xs";
             "∀xs. weave_back [] xs = xs"; "∀y ys xs. weave_back (y # ys) xs = y # weave xs ys"]
            (shown theory "weave.simps" @ shown theory "weave_back.simps");
          check_eq "the joint induction has a hypothesis for each call, at the called function's predicate"
            ~show:(String.concat "\n")
            ["∀(P1 : list α → list α → prop) (P2 : list α → list α → prop).\n"
             ^ "  (∀(ys : list α). P1 [] ys) ∧\n"
             ^ "    (∀(x : α) (xs : list α) (ys : list α). P2 ys xs ⇒ P1 (x # xs) ys) ∧\n"
             ^ "      (∀(xs : list α). P2 [] xs) ∧\n"
             ^ "        (∀(y : α) (ys : list α) (xs : list α). P1 xs ys ⇒ P2 (y # ys) xs) ⇒\n"
             ^ "    (∀(l : list α) (ys : list α). P1 l ys) ∧\n"
             ^ "      (∀(l : list α) (xs : list α). P2 l xs)"]
            (shown theory "weave.mutual_induct");
          check_eq "a function's own induction has hypotheses only for its own calls" ~show:(String.concat "\n")
            ["∀(P : list α → list α → prop).\n"
             ^ "  (∀(xs : list α). P [] xs) ∧\n"
             ^ "    (∀(y : α) (ys : list α) (xs : list α). P (y # ys) xs) ⇒\n"
             ^ "    (∀(l : list α) (xs : list α). P l xs)"]
            (shown theory "weave_back.induct");
          check "the property of both is proved by their joint induction" (conjuncts theory "weave_length" <> []);
          check "the clause is needed"
            (List.for_all (fun (result : Theory_document.result) ->
                 List.for_all (fun (warning : Diagnostic.t) -> warning.code = Diagnostic.Syntax_redundant_parentheses) result.warnings)
               checked.results));
  run "incomplete, redundant and non-structural equations are rejected" (fun () ->
      rejected "a missing case is named" ~code:"declaration.failed"
        ~message:"define: the equations do not cover partial (Data.List.Basic.Cons x xs) (Data.List.Basic.Cons x' l')"
        (checked "fun partial : list α → list α → ℕ where\n  partial [] ys = 0 |\n  partial (x # xs) [] = 1");
      rejected "an equation that can never apply" ~code:"declaration.failed"
        ~message:"define: equation 2 is never used, since earlier equations match everything it matches"
        (checked "fun shadowed : list α → ℕ where\n  shadowed xs = 0 |\n  shadowed [] = 1");
      rejected "a call on no subterm needs a termination proof" ~code:"declaration.failed"
        ~message:("define: the recursive call looping (Data.List.Basic.Cons x xs) ys in equation 2 is not on an immediate "
                  ^ "subterm of a pattern, and no lexicographic order of the arguments decreases along their subterms in every call:\n"
                  ^ "          l  ys\n  call 1  =  =\n  (< smaller, = unchanged, ? unknown)\n"
                  ^ "For well-founded recursion along another order, give a `termination` clause")
        (checked "fun looping : list α → list α → ℕ where\n  looping [] ys = 0 |\n  looping (x # xs) ys = looping (x # xs) ys");
      rejected "a repeated variable is not a pattern" ~code:"declaration.failed"
        ~message:"define: equation 1 binds x more than once in its patterns"
        (checked "fun same : ℕ → ℕ → prop where\n  same (Suc x) x = ⊤"));

  run "the completed instances of an equation share its case and readable names" (fun () ->
      let source = {|
fun probe : tree colour → tree colour → tree colour where
  probe (Node t₁ Red t₂) t₃ = Node (Node t₁ Black t₂) Red t₃ |
  probe t₁ (Node (Node t₂ Black t₃) Red t₄) = Node (Node t₁ Black t₂) Red (Node t₃ Black t₄) |
  probe t₁ t₂ = Node t₁ Red t₂

lemma probe_node:
  shows probe l r ≠ Leaf
proof (induct l r rule: probe.induct)
  case (eq1 a b c)
  show ?case
    by simp
next
  case (eq2 u v w)
  show ?case
    by simp
next
  case (eq2 a b u v w)
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
next
  case eq3
  show ?case
    by simp
qed
|} in
      match checked source with
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let theory = checked.theory in
          let grouped = ["eq1"; "eq2"; "eq2"] @ List.init 8 (fun _ -> "eq3") in
          check_eq "every instance is named after its equation" ~show:(String.concat " ") grouped (names theory "probe.induct");
          check_eq "the case rule is named alike" ~show:(String.concat " ") grouped (names theory "probe.cases");
          let rule = String.concat "\n" (shown theory "probe.induct") in
          check ("no variable the completion introduces is primed: " ^ rule) (not (String.contains rule '\''));
          check ("a completion's variables are numbered apart from the clause's own: " ^ rule)
            (contains rule "P (Node t₁ Black t₂) (Node (Node t₃ Red t₄) c t₅)"));
  finish ()
