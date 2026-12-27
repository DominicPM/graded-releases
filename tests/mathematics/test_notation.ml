(* The library's notation as the printer writes it back.  Checking the
   library parses every notation it declares, many times over; it never
   prints one, so what is checked here is the display: that each notation is
   written as itself, that what is written reads back to the same term, and
   the few readings the library has no occasion to spell (a binder scoped
   past its domain, a missing dictionary, a captured variable). *)
open Graded
open Kernel
open Check

module Fixture = Fixture.Make (struct
  let theories =
    ["Algebra.BigOperators.FiniteSet"; "Algebra.BigOperators.Interval"; "Algebra.BigOperators.List";
     "Algebra.BigOperators.Maximum"; "Algebra.Divisibility";
     "Algebra.Group.Basic"; "Algebra.Monoid"; "Algebra.Repetition"; "Algebra.Ring.Basic"; "Algebra.Semiring";
     "Arithmetic.Integer.Basic"; "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Basic"; "Arithmetic.Natural.Division";
     "Data.Boolean.Basic";
     "Data.List.Basic"; "Data.List.Enumeration"; "Sets.Finite.Set";
     "Data.List.Deduplicate"; "Data.Map"; "Data.Maybe.Basic"; "Data.Nat.Equality"; "Data.Product.Basic";
     "Function.Basic"; "Function.Update"; "Relation.Basic"; "Order.Apartness"; "Order.Bounds";
     "Order.Linear"; "Sets.Map.Basic"; "Sets.Set.Basic"; "Topology.Filter.Basic"; "Topology.Filter.Order"]
end)
open Fixture

let syntax = Theory.syntax theory

(* The fixture theory's scope, which opens the prelude as every theory does,
   with the given theories opened as well. *)
let opening names = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope) (Theory.scope theory) names

let parse_in scope text = Parser.parse_term ~scope syntax text

let print_in ?(fixed = []) scope term = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term

(* A term that prints as the text it was read from. *)
let prints_as_written name scope text =
  check_eq name ~show:Fun.id text (print_in scope (parse_in scope text))

(* A term, read from one text, that prints as another. *)
let prints name scope ~from expected =
  check_eq name ~show:Fun.id expected (print_in scope (parse_in scope from))

(* A term whose display reads back to it. *)
let reads_back name scope term =
  check (name ^ ": " ^ print_in scope term) (Kernel.alpha_equal term (parse_in scope (print_in scope term)))

let () =
  run "tuples and pattern abstractions" (fun () ->
      let scope = opening ["Data.Product.Basic"] in
      prints "a pair prints as a tuple" scope ~from:"∀a b. swap (pair a b) = pair b a" "∀a b. swap (a, b) = (b, a)";
      prints "a pattern abstraction applied prints as a case" scope
        ~from:"∀g x y. uncurry (λa b. g a b) (pair x y) = g x y" "∀g x y. (case (x, y) of (a, b) ⇒ g a b) = g x y");
  run "sets" (fun () ->
      let scope = opening ["Sets.Set.Basic"] in
      prints "a denied membership and a comprehension" scope ~from:"¬(x ∈ s) ∧ y ∈ {z | z = y}" "x ∉ s ∧ y ∈ {z | z = y}";
      prints "a bounded universal" scope ~from:"Sets.Set.Basic.subset s t ⇔ (∀x. x ∈ s ⇒ x ∈ t)" "s ⊆ t ⇔ (∀x ∈ s. x ∈ t)";
      prints "a union of a set of sets" scope ~from:"x ∈ big_union S ⇔ (∃s. s ∈ S ∧ x ∈ s)" "x ∈ ⋃S ⇔ (∃s ∈ S. x ∈ s)";
      prints "an enumeration" scope ~from:"insert a (insert b ∅)" "{a, b}";
      prints "the empty set" scope ~from:"(∅ : set α)" "∅";
      refused_at "a bound set cannot mention its variable" ~at:"1:6"
        "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]"
        (fun () -> parse_in scope "∀x ∈ f x. x = x"));
  run "functions and relations" (fun () ->
      let scope = opening ["Arithmetic.Natural.Basic"; "Data.Product.Basic"; "Function.Basic"; "Relation.Basic"] in
      prints "a local definition" scope ~from:"λx. let_in (Suc x) (λy. y + y)" "λx. let y = Suc x in y + y";
      prints_as_written "a pair taken apart by a local definition" scope "λp. let (q, r) = p in q + Suc r";
      prints "a flipped relation prints as a converse" scope
        ~from:"∀R S x y. flip (R ⨾ S) x y ⇔ (flip S ⨾ flip R) x y" "∀R S x y. (R ⨾ S)˘ x y ⇔ (S˘ ⨾ R˘) x y";
      prints_as_written "a flipped function that is not a relation prints as a flip" scope "∀f. flip (flip f) = f";
      prints_as_written "the closure prints as a postfix star" scope "∀R x y z. R x y ⇒ R∗ y z ⇒ R∗ x z";
      prints_as_written "a pairing prints in angle brackets" scope "∀f g h. ⟨f, g⟩ ∘ h = ⟨f ∘ h, g ∘ h⟩";
      refused_at "the converse applies only to relations" ~at:"1:1"
        "cannot unify prop with ℕ [elaboration.application]" (fun () -> parse_in scope "(f : nat → nat → nat)˘");
      let update = Namespace.open_namespace (Ident.of_string "Function.Update") scope in
      prints "an update prints attached to its function" update
        ~from:"λ(f : nat → nat) x y. update f x y" "λ(f : ℕ → ℕ) (x : ℕ) (y : ℕ). f(x := y)";
      prints "chained updates print chained" update
        ~from:"λ(f : nat → nat) a b. update (update f Zero a) (Suc Zero) b" "λ(f : ℕ → ℕ) (a : ℕ) (b : ℕ). f(Zero := a)(Suc Zero := b)";
      refused_at "updating needs decidable equality of arguments" ~at:"1:17"
        "there is no instance eq prop [elaboration.dictionary]" (fun () -> parse_in update "(f : prop → nat)(⊤ := Zero)");
      prints "a singleton map prints as a literal and entries as updates" (Namespace.open_namespace (Ident.of_string "Data.Map") update)
        ~from:"λ(a : nat) (b : nat). update (update Data.Map.empty Zero (Data.Maybe.Basic.Just a)) (Suc Zero) (Data.Maybe.Basic.Just b)"
        "λ(a : ℕ) (b : ℕ). [Zero ↦ a](Suc Zero ↦ b)";
      prints "a direct image prints attached to its relation" (Namespace.open_namespace (Ident.of_string "Sets.Map.Basic") scope)
        ~from:"λ(R : nat → nat → prop) A. Sets.Map.Basic.image R A" "λ(R : ℕ → ℕ → prop) (A : Sets.Set.Basic.set ℕ). R[A]";
      reads_back "an image indexing the final argument of an application reads back" (opening ["Sets.Map.Basic"])
        (parse_in (opening ["Sets.Map.Basic"]) "map R A S[B]"));
  run "a preferred notation settles a reading two notations share" (fun () ->
      (* A relation is a function to propositions, so the image of a function,
         written the same way as the preferred relational image, reads a
         relation's image both ways. *)
      let declare theory text =
        fst (Theory.apply theory (Parser.parse_command (Theory.syntax theory) ~scope:(opening ["Sets.Set.Basic"]) text)) in
      let functional = "notation function_image : f:1001 \"[\" A:0 \"]\" at 1001 = Sets.Set.Basic.image f A" in
      let images = declare theory functional in
      let scope = Namespace.open_namespace (Ident.of_string "Sets.Map.Basic") (opening ["Sets.Set.Basic"]) in
      let parse text = Parser.parse_term ~scope (Theory.syntax images) text in
      let print term = Printer.string_of_term_in (Printer.options (Theory.syntax images)) scope term in
      check "a relation's image is the relational image"
        (Kernel.alpha_equal (parse "λ(R : nat → nat → prop) A. R[A]") (parse "λ(R : nat → nat → prop) A. Sets.Map.Basic.image R A"));
      check "a function's image is still the function image"
        (Kernel.alpha_equal (parse "λ(f : nat → nat) A. f[A]") (parse "λ(f : nat → nat) A. Sets.Set.Basic.image f A"));
      (* Of nested images, the outer one is read as the relational image as
         well, though every reading takes the inner one so: the result's type
         need not be given. *)
      List.iter (fun (written, meant) ->
          check ("nested relational images: " ^ written) (Kernel.alpha_equal (parse written) (parse meant)))
        ["λ(S : nat → nat → prop) (R : nat → nat → prop) D C. S[R[D]] = C",
         "λ(S : nat → nat → prop) (R : nat → nat → prop) D C. Sets.Map.Basic.image S (Sets.Map.Basic.image R D) = C";
         "λ(S : nat → nat → prop) (R : nat → nat → prop) D x. x ∈ S[R[D]]",
         "λ(S : nat → nat → prop) (R : nat → nat → prop) D x. x ∈ Sets.Map.Basic.image S (Sets.Map.Basic.image R D)"];
      let relational = parse "λ(R : nat → nat → prop) A. Sets.Map.Basic.image R A" in
      check_eq "the relational image prints in notation" ~show:Fun.id
        "λ(R : ℕ → ℕ → prop) (A : set ℕ). R[A]" (print relational);
      let functional_of_relation = parse "λ(R : nat → nat → prop) A. Sets.Set.Basic.image R A" in
      check ("the function image of a relation does not print as the relational image: " ^ print functional_of_relation)
        (Kernel.alpha_equal functional_of_relation (parse (print functional_of_relation)));
      let both = declare (declare theory functional)
          "notation also_image : f:1001 \"[\" A:0 \"]\" at 1001 preferred = Sets.Set.Basic.image f A" in
      check "two preferred readings stay ambiguous"
        (match Parser.parse_term ~scope (Theory.syntax both) "λ(R : nat → nat → prop) A. R[A]" with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} ->
             let code = "[elaboration.ambiguous]" in
             let rec contains index = index + String.length code <= String.length message
               && (String.sub message index (String.length code) = code || contains (index + 1)) in
             contains 0));
  run "the binary maximum reads beside the finite maximum" (fun () ->
      (* [max] opens the finite maximum [max(a; i ∈ S. f i)], and remains the
         binary maximum wherever that shape does not follow it. *)
      let scope = opening ["Order.Linear"; "Algebra.BigOperators.Maximum"; "Sets.Finite.Set"] in
      let reads written meant =
        check ("max: " ^ written) (Kernel.alpha_equal (parse_in scope written) (parse_in scope meant)) in
      reads "λ(a : (α : {linear_order})) b. max a b = max b a" "λ(a : (α : {linear_order})) b. Order.Linear.max a b = Order.Linear.max b a";
      reads "λ(a : (α : {linear_order})) b. max (a) b" "λ(a : (α : {linear_order})) b. Order.Linear.max a b";
      reads "λ(f : ι → (α : {linear_order})) g. (λx. max (f x) (g x))" "λ(f : ι → (α : {linear_order})) g. (λx. Order.Linear.max (f x) (g x))";
      reads "λ(a : (α : {linear_order})) S f. max(a; i ∈ S. f i)" "λ(a : (α : {linear_order})) S f. Algebra.BigOperators.Maximum.maximum_with a S (λi. f i)";
      reads "λ(a : (α : {linear_order})) S f. max a max(a; i ∈ S. f i)"
        "λ(a : (α : {linear_order})) S f. Order.Linear.max a (Algebra.BigOperators.Maximum.maximum_with a S (λi. f i))";
      let term = parse_in scope "λ(a : (α : {linear_order})) b S f. max (max a b) max(a; i ∈ S. f i)" in
      check ("max round-trips: " ^ print_in scope term) (Kernel.alpha_equal term (parse_in scope (print_in scope term))));
  run "bar notations juxtaposed under a binary operator" (fun () ->
      (* A magnitude written between bars, which needs a class, beside a
         list's size compared with a number, as the absolute value beside a
         set's cardinality.  Either spelling could read a phrase's bars; the
         magnitude of a list has no instance, so that reading is no reading,
         and the phrase means its sizes. *)
      let declare theory text =
        fst (Theory.apply theory (Parser.parse_command (Theory.syntax theory) ~scope:(opening ["Data.List.Basic"]) text)) in
      let bars = List.fold_left declare theory [
          "notation magnitude : \"|\" x:0 \"|\" at 1001 = negate x";
          "notation size_equal : \"|\" xs:0 \"|\" \"=\" n:7 at 6 = (length xs = n)";
          "notation size_at_most : \"|\" xs:0 \"|\" \"≤\" n:7 at 6 = (length xs ≤ n)" ] in
      let scope = opening ["Data.List.Basic"; "Prelude.Operations"; "Arithmetic.Integer.Basic"] in
      let parse text = Parser.parse_term ~scope (Theory.syntax bars) text in
      let failure text = match parse text with _ -> None | exception Refusal.Refused {reason = message; _} -> Some message in
      List.iter (fun (source, expected) ->
          check ("bars read by type under a binary operator: " ^ source ^ Option.fold ~none:"" ~some:(( ^ ) ": ") (failure source))
            (match parse source with
             | term -> Kernel.alpha_equal term (parse expected)
             | exception Failure _ -> false))
        ["|(xs : list nat)| = n ∧ |(ys : list nat)| = m", "length (xs : list nat) = n ∧ length (ys : list nat) = m";
         "|(xs : list nat)| ≤ n ∧ |(ys : list nat)| ≤ m", "length (xs : list nat) ≤ n ∧ length (ys : list nat) ≤ m";
         "|(xs : list nat)| ≤ n ∨ |(ys : list nat)| = m", "length (xs : list nat) ≤ n ∨ length (ys : list nat) = m";
         "|(xs : list nat)| ≤ n ∧ |(i : int)| = j", "length (xs : list nat) ≤ n ∧ negate (i : int) = j";
         "|(i : int)| = j ∧ |(xs : list nat)| = n", "negate (i : int) = j ∧ length (xs : list nat) = n"];
      (* Where nothing settles the type, both readings stand, and the
         ambiguity is what is reported. *)
      check "undetermined bars report their ambiguity"
        (match failure "|x| = n ∧ |y| = m" with
         | Some message -> Text.find message "[elaboration.ambiguous]" <> None
         | None -> false));
  run "numerals, case analyses and conditionals" (fun () ->
      prints_as_written "a numeral prints as its digits" (opening ["Prelude.Operations"]) "Suc Zero + 6 = 7";
      let scope = opening ["Data.List.Basic"; "Data.Boolean.Basic"] in
      prints "a case on a natural" scope ~from:"nat.case (Data.Maybe.Basic.Just h) (λk. nth t k) n"
        "case n of Zero ⇒ Data.Maybe.Basic.Just h | Suc k ⇒ nth t k";
      prints "a conditional" scope ~from:"Data.Boolean.Basic.bool.case xs ys b" "if b then xs else ys";
      prints "list arms" scope ~from:"Data.List.Basic.list.case a (λh t. f h t) xs" "case xs of [] ⇒ a | h # t ⇒ f h t";
      let flat text = String.concat " " (List.filter (( <> ) "")
          (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) text))) in
      let equal_arms = parse_in Namespace.empty "∀x b. Data.Boolean.Basic.bool.case x x b = x" in
      check_eq "a case with equal arms still writes each in full" ~show:Fun.id
        "∀x b. (case b of Data.Boolean.Basic.True ⇒ x | Data.Boolean.Basic.False ⇒ x) = x"
        (flat (Printer.string_of_term (Printer.options syntax) equal_arms)));
  run "shared notation resolves by type and round-trips" (fun () ->
      let scope = opening ["Algebra.BigOperators.FiniteSet"; "Algebra.BigOperators.List"; "Prelude.Operations"; "Data.List.Basic";
                           "Data.Map"; "Function.Basic"; "Relation.Basic"; "Sets.Finite.Set"; "Sets.Set.Basic"] in
      List.iter (fun (source, expected) ->
          let term = parse_in scope source in
          check ("notation denotes its intended operation: " ^ source) (Kernel.alpha_equal term (parse_in scope expected));
          reads_back ("notation reads back: " ^ source) scope term)
        ["(∅ : finite_set nat)", "(Sets.Finite.Set.empty : finite_set nat)";
         "(∅ : set nat)", "(Sets.Set.Basic.empty : set nat)";
         "(∅ : nat → nat → prop)", "(Relation.Basic.empty : nat → nat → prop)";
         "(∅ : nat ⇀ nat)", "(Data.Map.empty : nat ⇀ nat)";
         "({x} : finite_set nat)", "Sets.Finite.Set.singleton (x : nat)";
         "({x} : set nat)", "Sets.Set.Basic.insert (x : nat) Sets.Set.Basic.empty";
         "(s : finite_set nat) ∪ t", "Sets.Finite.Set.union (s : finite_set nat) t";
         "(A : set nat) ∪ B", "Sets.Set.Basic.union (A : set nat) B";
         "(R : nat → nat → prop) ∪ S", "Relation.Basic.union (R : nat → nat → prop) S";
         "(x : nat) ∈ (xs : list nat)", "Data.List.Basic.member (x : nat) xs";
         "(x : nat) ∈ (A : set nat)", "Sets.Set.Basic.member (x : nat) A"]);
  run "finite-set membership is explicitly scoped" (fun () ->
      let scope = opening ["Sets.Finite.Set"; "Sets.Set.Basic"] in
      List.iter (fun (written, intended) ->
          check ("ordinary predicate-set notation remains unchanged: " ^ written)
            (Kernel.alpha_equal (parse_in scope written) (parse_in scope intended)))
        ["x ∈ A", "Sets.Set.Basic.member x A";
         "x ∉ A", "¬Sets.Set.Basic.member x A";
         "y ∈ {x}", "Sets.Set.Basic.member y (Sets.Set.Basic.insert x Sets.Set.Basic.empty)";
         "z ∈ {x} ⇒ y ∈ {x} ∧ z ∈ {x}",
         "Sets.Set.Basic.member z (Sets.Set.Basic.insert x Sets.Set.Basic.empty) ⇒ Sets.Set.Basic.member y (Sets.Set.Basic.insert x Sets.Set.Basic.empty) ∧ Sets.Set.Basic.member z (Sets.Set.Basic.insert x Sets.Set.Basic.empty)"];
      let disabled name =
        refused_at name ~at:"1:11" "cannot unify set α with finite_set α [elaboration.application]"
          (fun () -> parse_in scope "(x : α) ∈ (s : finite_set α)") in
      disabled "opening the finite-set theory does not activate membership";
      let local = Theory.include_bundles theory [Ident.of_string "Sets.Finite.Set.FiniteMembership"] in
      let syntax = Theory.syntax local in
      let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope local) ["Sets.Finite.Set"; "Sets.Set.Basic"; "Data.List.Basic"] in
      let parse text = Parser.parse_term ~scope syntax text in
      List.iter (fun (written, intended, unicode, ascii) ->
          let term = parse written in
          check ("local membership denotes its intended operation: " ^ written)
            (Kernel.alpha_equal term (parse intended));
          let fixed = free_variables term in
          List.iter (fun (unicode_mode, expected) ->
              let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed; unicode = unicode_mode} scope term in
              check_eq ("local membership prints mathematically: " ^ written) ~show:Fun.id expected printed;
              check ("local membership reads back: " ^ printed)
                (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
            [true, unicode; false, ascii])
        ["(x : α) ∈ (s : finite_set α)", "Sets.Set.Basic.member (x : α) (Sets.Finite.Set.elements s)", "x ∈ s", "x ∈ s";
         "(x : α) ∉ (s : finite_set α)", "¬Sets.Set.Basic.member (x : α) (Sets.Finite.Set.elements s)", "x ∉ s", "x notin s";
         "(x : α) notin (s : finite_set α)", "¬Sets.Set.Basic.member (x : α) (Sets.Finite.Set.elements s)", "x ∉ s", "x notin s"];
      (* Membership is written only as ∈: the term keyword in, which closes a
         let, is never read as membership. *)
      refused_at "the keyword in is not local membership" ~at:"1:9" "found “in” [parse.expected]"
        (fun () -> parse "(x : α) in (s : finite_set α)");
      let parse_let text =
        Parser.parse_term ~scope:(Namespace.open_namespace (Ident.of_string "Function.Basic") scope) syntax text in
      check "a let body opened by in is not read as membership"
        (Kernel.alpha_equal (parse_let "let y = (x : α) in y ∈ (s : finite_set α)")
           (parse_let "let y = (x : α) in Sets.Set.Basic.member y (Sets.Finite.Set.elements (s : finite_set α))"));
      List.iter (fun (written, intended) ->
          check ("typed predicate/list membership coexists locally: " ^ written)
            (Kernel.alpha_equal (parse written) (parse intended)))
        ["(x : α) ∈ (A : set α)", "Sets.Set.Basic.member (x : α) A";
         "(x : α) ∈ (xs : list α)", "Data.List.Basic.member (x : α) xs"];
      disabled "finite membership does not escape its local theory");
  run "finite-set binders preserve typed and legacy readings" (fun () ->
      let scope = opening ["Sets.Finite.Set"; "Sets.Set.Basic"; "Data.List.Basic"] in
      List.iter (fun (written, intended) ->
          check ("untyped bounded domains retain predicate-set meaning: " ^ written)
            (Kernel.alpha_equal (parse_in scope written) (parse_in scope intended)))
        ["∀x ∈ A. P x", "∀x. Sets.Set.Basic.member x A ⇒ P x";
         "∃x ∈ A. P x", "∃x. Sets.Set.Basic.member x A ∧ P x";
         "!x in A. P x", "∀x. Sets.Set.Basic.member x A ⇒ P x";
         "?x in A. P x", "∃x. Sets.Set.Basic.member x A ∧ P x"];
      let local = Theory.include_bundles theory [Ident.of_string "Sets.Finite.Set.FiniteBoundedQuantifiers"] in
      let syntax = Theory.syntax local in
      let scope = List.fold_left (fun scope name -> Namespace.open_namespace (Ident.of_string name) scope)
          (Theory.scope local) ["Sets.Finite.Set"; "Sets.Set.Basic"; "Data.List.Basic"] in
      let parse text = Parser.parse_term ~scope syntax text in
      List.iter (fun (written, intended) ->
          check ("typed finite binders denote actual membership: " ^ written)
            (Kernel.alpha_equal (parse written) (parse intended)))
        ["∀x y ∈ (s : finite_set α). P x y", "∀x. Sets.Set.Basic.member x (Sets.Finite.Set.elements (s : finite_set α)) ⇒ ∀y. Sets.Set.Basic.member y (Sets.Finite.Set.elements s) ⇒ P x y";
         "∃x y ∈ (s : finite_set α). P x y", "∃x. Sets.Set.Basic.member x (Sets.Finite.Set.elements (s : finite_set α)) ∧ (∃y. Sets.Set.Basic.member y (Sets.Finite.Set.elements s) ∧ P x y)";
         "!x in (s : finite_set α). P x", "∀x. Sets.Set.Basic.member x (Sets.Finite.Set.elements (s : finite_set α)) ⇒ P x";
         "?x in (s : finite_set α). P x", "∃x. Sets.Set.Basic.member x (Sets.Finite.Set.elements (s : finite_set α)) ∧ P x"];
      refused_at "a finite bounded domain remains outside its binder" ~at:"1:6"
        "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]"
        (fun () -> parse "∀x ∈ f x. x = x");
      List.iter (fun (written, unicode, ascii) ->
          let term = parse written in
          let fixed = free_variables term in
          List.iter (fun (unicode_mode, expected) ->
              let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed; unicode = unicode_mode} scope term in
              check_eq ("finite bounded binder prints in its mathematical notation: " ^ written) ~show:Fun.id expected printed;
              check ("the typed finite binder reads back: " ^ printed)
                (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
            [true, unicode; false, ascii])
        ["∀x ∈ (s : finite_set α). P x", "∀x ∈ s. P x", "!x in s. P x";
         "∃x ∈ (s : finite_set α). P x", "∃x ∈ s. P x", "?x in s. P x"]);
  run "finite-set binders preserve domain scope" (fun () ->
      let scope = opening ["Sets.Finite.Set"; "Sets.Set.Basic"; "Data.List.Basic"] in
      refused_at "a finite-set domain cannot capture its bound variable" ~at:"1:6"
        "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]"
        (fun () -> parse_in scope "∀x ∈ f x. x = x");
      let term = parse_in scope "∀x : α. Sets.Set.Basic.member x (Sets.Finite.Set.elements (f x)) ⇒ P x" in
      reads_back "a dependent domain does not print as an invalid bounded binder" scope term;
      let plain = opening ["Sets.Set.Basic"] in
      refused_at "finite-set notation stays outside a scope that does not open it" ~at:"1:11"
        "cannot unify set α with Sets.Finite.Set.finite_set α [elaboration.application]"
        (fun () -> parse_in plain "(x : α) ∈ (s : Sets.Finite.Set.finite_set α)"));
  run "operators of one precedence and opposite associativity print grouped" (fun () ->
      let scope = opening ["Prelude.Operations"; "Algebra.Repetition"; "Prelude.Nat"] in
      (* As in a goal, the variables are the proof's fixed parameters. *)
      let print text = let term = parse_in scope text in print_in ~fixed:(free_variables term) scope term in
      check_eq "a product scaled keeps its parentheses" ~show:Fun.id "m • (x ⋅ x)" (print "(m : ℕ) • ((x : ℕ) ⋅ x)");
      check_eq "a scaled factor keeps its parentheses" ~show:Fun.id "(m • x) ⋅ x" (print "((m : ℕ) • (x : ℕ)) ⋅ x");
      check_eq "a product of scaled factors groups both" ~show:Fun.id "(m • x) ⋅ (m • x)" (print "((m : ℕ) • (x : ℕ)) ⋅ (m • x)"));
  run "a class-generic fact at an instance prints in notation" (fun () ->
      (* [negation_power] at the integers reaches [one] and [times] through
         the superclasses of the ring instance, not as the instances the
         reader would insert; the two are coherent, so the display elides
         them. *)
      let scope = opening ["Algebra.Ring.Basic"; "Arithmetic.Integer.Basic"; "Prelude.Operations"] in
      let law = snd (Syntax.strip_forall (conclusion (fact "Algebra.Ring.Basic.negation_power"))) in
      let dictionaries = List.filter (fun v -> Dictionary.class_of syntax (type_of v) <> None) (free_variables law) in
      let integer = Syntax.type_match (type_of (List.hd (List.filter (fun v -> fst (Syntax.destruct_variable v) = "x") (free_variables law))))
          (type_ "Arithmetic.Integer.Basic.int" []) [] in
      let at_integers = instantiate integer law in
      let resolved = List.map (fun v ->
          let v = instantiate integer v in
          match Dictionary.resolve syntax ~scope:[] (type_of v) with
          | Ok dictionary -> (dictionary, to_variable v)
          | Error message -> failwith message) dictionaries in
      let instantiated = substitute resolved at_integers in
      let variables = List.filter (fun v -> Dictionary.class_of syntax (type_of v) = None) (free_variables instantiated) in
      let printed = print_in ~fixed:variables scope instantiated in
      check_eq "printed in notation" ~show:Fun.id "(-x) ^ n = x ^ n ∨ (-x) ^ n = -x ^ n" printed;
      check "and reads back coherently"
        (Dictionary.equal_up_to_coherence syntax instantiated (Parser.parse_prop syntax ~scope ~fixed:variables printed));
      (* Two dictionaries of one class at one carrier are genuinely
         ambiguous: neither is elided, and the display is exact. *)
      let other = List.map (fun v -> (make_variable (fst (Syntax.destruct_variable v) ^ "'", type_of v), to_variable v)) dictionaries in
      let both = Syntax.make_conjunction (law, substitute other law) in
      let fixed = dictionaries @ List.map fst other in
      let human = print_in ~fixed scope both in
      check "ambiguous dictionary observations contain no internal serialisation"
        (not (List.exists (contains human) Statement_round_trip.explicit_syntax));
      check "ambiguous observations name their dictionaries publicly, bounded, and read back exactly"
        (contains human "@" && not (contains human "[display ") && String.length human < 4200
         && Kernel.alpha_equal both (Parser.parse_prop syntax ~scope ~fixed human));
      let printed = Printer.Round_trip.string_of_term_in {(Printer.options syntax) with fixed} scope both in
      check "source output exposes ambiguous dictionaries with readable explicit methods"
        (contains printed "@" && not (contains printed "@c("));
      check "selected source output reads back exactly" (Kernel.alpha_equal both (Parser.parse_prop syntax ~scope ~fixed printed)));
  run "a term whose only ambiguity is its carrier is annotated" (fun () ->
      let scope = opening ["Algebra.Divisibility"; "Prelude.Operations"; "Arithmetic.Integer.Basic"] in
      let term = Parser.parse_prop syntax ~scope "(0 : ℤ) ∣ 0 ⋅ 0" in
      let printed = print_in scope term in
      check_eq "annotated rather than explicit" ~show:Fun.id "(0 : ℤ) ∣ 0 ⋅ 0" printed;
      check "and reads back" (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope printed)));
  run "a symbol ending in a word or a bracket group stands apart from its operand" (fun () ->
      let scope = opening ["Order.Apartness"; "Order.Bounds"; "Order.Linear"; "Sets.Set.Basic"; "Topology.Filter.Basic"; "Topology.Filter.Order"] in
      let print text =
        let term = Parser.parse_prop syntax ~scope text in
        let printed = print_in ~fixed:(free_variables term) scope term in
        check ("reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed:(free_variables term) printed));
        String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) printed))) in
      check_eq "neighbourhoods, eventually and principal filters" ~show:Fun.id
        "f ⟶ 𝓝 l along 𝓝[>] a ∧ f ⟶ 𝓝 (f a) along 𝓝[S] a ∧ (∀ᶠ n in at_top. f n = l) ∧ (∀ᶠ x in 𝓟 S. f x = l)"
        (print "((f : (α : {pseudo_order}) → α) ⟶ 𝓝 l along 𝓝[>] a) ∧ (f ⟶ 𝓝 (f a) along 𝓝[S] a) \
                ∧ (∀ᶠ n in at_top. f n = l) ∧ (∀ᶠ x in 𝓟 S. f x = l)");
      check_eq "every restricted neighbourhood alike" ~show:Fun.id
        "(∃ᶠ x in 𝓝[<] a. f x = l) ∧ (∃ᶠ x in 𝓝[≠] a. f x = l)"
        (print "(∃ᶠ x in 𝓝[<] (a : (α : {pseudo_order})). (f : α → α) x = l) ∧ (∃ᶠ x in 𝓝[≠] a. f x = l)");
      check_eq "a script power set" ~show:Fun.id "⋃S ∈ 𝒫 (⋃S)" (print "⋃(S : set (set α)) ∈ 𝒫 (⋃S)");
      (* Symbols and binders that are not words keep their operands close. *)
      check_eq "negation, binders, complements and comprehensions" ~show:Fun.id
        "¬P ∧ (∀x. Q x) ∧ (∃x. Q x) ∧ (λx. x) = R ∧ sᶜ = {x | Q x}"
        (print "¬P ∧ (∀x. Q x) ∧ (∃x. Q x) ∧ (λ(x : α). x) = R ∧ sᶜ = {x | Q x}");
      check_eq "intervals" ~show:Fun.id "]a, b[ ⊆ [a, b] ∧ [a, b[ ⊆ ]a, b]"
        (print "](a : (α : {linear_order})), b[ ⊆ [a, b] ∧ [a, b[ ⊆ ]a, b]");
      (* A symbol is written against the brackets of its own pattern, word or
         not, and so is each group after the first. *)
      let text = String.concat "\n" [
          "theory Glued where"; "open import Sets.Set.Basic";
          "def centred : α → α → set α where"; "  centred c r = {x | x = c ∨ x = r}";
          "def distance : α → α → α where"; "  distance x y = x";
          "def walks : α → α → set α where"; "  walks n a = {a, n}";
          "notation absolute_ball : \"𝓑\" \"(\" c:0 \";\" r:0 \")\" at 1001 = centred c r";
          "notation metric_distance : \"d\" \"(\" x:0 \",\" y:0 \")\" at 1001 = distance x y";
          "notation walk_set : \"W\" \"[\" n:0 \"]\" \"(\" a:0 \")\" at 1001 = walks n a";
          "def evaluates : α → α → α → prop where"; "  evaluates p x y = (p = x ∧ x = y)";
          "def slope : (α → α) → α → α → prop where"; "  slope f c t = (f t = c)";
          "def slope_within : (α → α) → α → set α → α → prop where"; "  slope_within f c S t = (t ∈ S ∧ f t = c)";
          "def approaches : (α → α) → α → α → prop where"; "  approaches f a l = (f a = l)";
          "notation evaluation : P:1000 \"(\" x:0 \")\" \"=\" y:7 at 6 = evaluates P x y";
          "notation derivative_at : f:1000 \"′\" \"(\" t:0 \")\" \"=\" c:7 at 6 = slope f c t";
          "notation derivative_within : f:1000 \"′\" \"[\" S:0 \"]\" \"(\" t:0 \")\" \"=\" c:7 at 6 = slope_within f c S t";
          "notation right_approach : \"lim\" binder x over body \"→\" a:1001 \"⁺\" \".\" body:7 \"=\" l:7 at 6 = approaches (λx. body) a l";
          "" ] in
      let theory = (Library_fixture.load_text foundation "Glued" text).Theory_loader.theory in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed glued: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["(x : α) ∈ 𝓑 (c ; r)", "x ∈ 𝓑(c; r)";
         "d ((x : α) , y) = x", "d(x, y) = x";
         "(x : α) ∈ W [n] (a)", "x ∈ W[n](a)";
         "(p : α) (x) = y", "p(x) = y";
         "(f : α → α) ′ (t) = c ∧ (λx. f x) ′ (t) = c", "f′(t) = c ∧ (λx. f x)′(t) = c";
         "(f : α → α) ′ [S] (t) = c", "f′[S](t) = c";
         "lim x → (a : α) ⁺ . x = l", "lim x → a⁺. x = l"]);
  run "a notation applied to more operands than it has prints applied to the rest" (fun () ->
      (* Pointwise operations on functions, as an analysis library declares
         them, make a function-valued operation take one operand more. An
         interval sum counts from the natural [0], whose instance the theory
         imports as any user of the notation does. *)
      let pointwise operation clazz value =
        Printf.sprintf "instance %s β ⇒ %s (α → β) where\n  def %s : %s where\n    %s\nby truth\n"
          clazz clazz operation (fst value) (snd value) in
      let text = String.concat "" [
          "theory Pointwise where\nopen import Algebra.BigOperators.Interval\nimport Arithmetic.Natural.Addition\n\
           open import Function.Basic\n";
          pointwise "zero_value" "zero" ("α → β", "zero_value = λx. 0");
          pointwise "one_value" "one" ("α → β", "one_value = λx. 1");
          pointwise "add" "plus" ("(α → β) → (α → β) → α → β", "add f g = λx. f x + g x");
          pointwise "multiply" "times" ("(α → β) → (α → β) → α → β", "multiply f g = λx. f x ⋅ g x");
          pointwise "negate" "uminus" ("(α → β) → α → β", "negate f = λx. -f x");
          pointwise "invert" "inverse" ("(α → β) → α → β", "invert f = λx. (f x)⁻¹") ] in
      let theory = (Library_fixture.load_text foundation "Pointwise" text).Theory_loader.theory in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed applied: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["((f : α → (β : {one, times})) ^ n) x = y", "(f ^ n) x = y";
         "((f : α → (β : {plus})) + g) x = y", "(f + g) x = y";
         "(-(f : α → (β : {uminus}))) x = y", "(-f) x = y";
         "(f : α → (β : {inverse}))⁻¹ x = y", "f⁻¹ x = y";
         "(f : α → (β : {inverse}))⁻¹⁻¹ x = y", "f⁻¹⁻¹ x = y";
         "((g : β → γ) ∘ (f : α → β)) x = y", "(g ∘ f) x = y";
         "(Σi < n. (f : ℕ → α → (β : {zero, plus})) i) x = y", "(Σi < n. f i) x = y"]);
  run "a cast that reads back at several types is ascribed its type" (fun () ->
      (* The casts as the library's bundles declare them. [↑↑n] from the
         naturals reads back through either embedding at the inner step, the
         naturals' own into the naturals included, so the inner cast is
         ascribed its type rather than written in explicit syntax. *)
      let text = "theory Casts where\nopen import Arithmetic.Integer.Basic\nimport Arithmetic.Integer.Cast as IntegerCast\n\
                  import Arithmetic.Natural.Cast as NaturalCast\nimport Algebra.Ring.Basic\n\
                  notation integer_cast : prefix \"↑\" at 999 = IntegerCast.of_int\n\
                  notation natural_cast : prefix \"↑\" at 999 = NaturalCast.of_nat\n" in
      let theory = (Library_fixture.load_text foundation "Casts" text).Theory_loader.theory in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed cast: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["(↑(↑(n : ℕ) : ℤ) : (α : {Algebra.Ring.Basic.ring})) = 0", "↑(↑n : ℤ) = 0"];
      (* A goal report writes its variables' types with the notation in
         scope, as it writes its conclusion. *)
      let term = Parser.parse_prop syntax ~scope "(↑(a : ℤ) : (α : {Algebra.Ring.Basic.ring})) = 0" in
      match Proof_report.goals theory [Tactics.mk_goal ~bound:World.choice ~ctx:(free_variables term) term] with
      | [goal] ->
          check_eq "a goal's variable" ~show:(Option.value ~default:"none") (Some "ℤ")
            (List.assoc_opt "a" goal.Diagnostic.variables);
          check_eq "and its conclusion" ~show:Fun.id "↑a = 0" goal.conclusion
      | _ -> check "one goal reported" false);
  run "a notation for a constant at a more specific type is the one its instances print in" (fun () ->
      (* A logic's satisfaction is membership of its own resources in
         assertions, written at the model's type and so at each
         interpretation's: a proposition's membership is satisfaction there,
         though the bundle that declares it is nearer than none of the
         theory's opens, and another type's membership is still written ∈. *)
      let text = String.concat "\n" [
          "theory Satisfaction where";
          "open import Sets.Set.Basic";
          "locale Model =";
          "    fixes unit : α";
          "where";
          "  bundle Notation where";
          "    notation satisfaction : infix \"⊨\" at 6 = @c(\"Sets.Set.Basic.member\", α → set α → prop)";
          "  end";
          "end";
          "interpretation Truths: Model (⊤) by truth";
          "" ] in
      let theory = (Library_fixture.load_text foundation "Satisfaction" text).Theory_loader.theory in
      let theory = Theory.include_bundles ~local:true theory [Ident.of_string "Truths.Notation"] in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed membership: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["(p : prop) ∈ S", "p ⊨ S";
         "(x : α) ∈ A", "x ∈ A"]);
  run "a finite cardinality bound prints beside exact cardinality and absolute value" (fun () ->
      (* [|A| ≤ n] and [|x| ≤ y] share their brackets and relation; the
         operand's type decides between a set's bound and an absolute
         value, as it does for [|A| = n]. *)
      let text = "theory CardinalityBound where\nopen import Algebra.Ring.Absolute\nimport Algebra.Ring.Ordered\n\
                  open import Arithmetic.Natural.Basic\nopen import Sets.Finite.Cardinality\nopen import Sets.Set.Basic\n" in
      let loaded = (Library_fixture.load_text foundation "CardinalityBound" text).Theory_loader.theory in
      let theory = Theory.include_bundles loaded [Ident.of_string "Sets.Finite.Cardinality.CardinalityNotation"] in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed bound: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["cardinality_at_most (A : set α) n", "|A| ≤ n";
         "cardinality_at_most (A : set α) n ⇔ (∃k ≤ n. has_cardinality A k)", "|A| ≤ n ⇔ (∃k ≤ n. |A| = k)";
         "|(A : set α)| ≤ n ∨ |{x | x ∈ A}| = Suc n", "|A| ≤ n ∨ |{x | x ∈ A}| = Suc n";
         "|(A : set α)| = n ∧ |(B : set α)| = m", "|A| = n ∧ |B| = m";
         "|(A : set α)| ≤ n ∧ |(x : (β : {Algebra.Ring.Ordered.linear_ordered_comm_ring}))| ≤ y", "|A| ≤ n ∧ |x| ≤ y";
         "abs (x : (β : {Algebra.Ring.Ordered.linear_ordered_comm_ring})) ≤ y", "|x| ≤ y"]);
  run "an existential assertion prints as one binder over its variables" (fun () ->
      (* [∃ₐ x y. P x y] nests one existential per variable, as [∃x y. p]
         does; inside a satisfaction it keeps its parentheses. *)
      let text = "theory ExistentialAssertion where\nopen import Logic.Separation.Basic\nopen import Sets.Set.Basic\n" in
      let loaded = (Library_fixture.load_text foundation "ExistentialAssertion" text).Theory_loader.theory in
      let theory = Theory.include_bundles loaded [Ident.of_string "Logic.Separation.Basic.AssertionNotation"] in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed existential: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["z ⊨ existential (λ(x : α). existential (λ(y : β). (P : α → β → set γ) x y))", "z ⊨ (∃ₐ x y. P x y)";
         "(P : α → set β) a ⊢ EXA x. P x", "P a ⊢ (∃ₐ x. P x)"]);
  run "a frontier in a fixed topology prints as ∂S" (fun () ->
      (* [∂S] abbreviates [frontier T S] only for the locale's own topology
         [T]; another topology keeps the named form. *)
      let text = "theory FrontierNotation where\nopen import Sets.Set.Basic\nopen import Topology.Space\n" in
      let loaded = (Library_fixture.load_text foundation "FrontierNotation" text).Theory_loader.theory in
      let local = Theory.enter_locale loaded (Ident.of_string "Topology.Space.TopologicalSpace") in
      let theory = Theory.include_bundles local [Ident.of_string "Topology.Space.TopologicalSpace.FrontierNotation"] in
      let syntax = Theory.syntax theory and scope = Theory.scope theory in
      let topology = Locale.parameters (snd (Option.get (Theory.target theory))) in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope ~fixed:topology text in
          let fixed = topology @ List.filter (fun variable ->
              not (List.exists (Kernel.alpha_equal variable) topology)) (free_variables term) in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed frontier: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["closed_in T (frontier T (S : set α))", "closed_in T ∂S";
         "frontier T (S ∪ U : set α) ⊆ carrier T", "∂(S ∪ U) ⊆ carrier T";
         "x ∈ frontier T (carrier T ∖ (S : set α))", "x ∈ ∂(carrier T ∖ S)";
         "frontier U (S : set α) = frontier T S", "frontier U S = ∂S"]);
  run "a function image prints as f[A] beside the relational image R[A]" (fun () ->
      (* Both images share the bracket form. A relation is also a function to
         propositions, so the relational reading is preferred where both fit;
         the functional image of a relation keeps its name. Application to a
         list literal and polynomial rings K[X] are unaffected. *)
      let text = "theory ImageNotation where\nopen import Algebra.Polynomial.Coefficients\nimport Algebra.Semiring\n\
                  open import Data.List.Basic\nopen import Relation.Type\nopen import Sets.Map.Basic as Map\n\
                  open import Sets.Set.Basic as Set\n" in
      let loaded = (Library_fixture.load_text foundation "ImageNotation" text).Theory_loader.theory in
      let syntax = Theory.syntax loaded and scope = Theory.scope loaded in
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed image: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["Set.image (f : α → β) (A : set α) = B", "f[A] = B";
         "x ∈ Set.image (f : α → β) ((A : set α) ∪ B)", "x ∈ f[A ∪ B]";
         "Set.image (g : β → γ) (Set.image (f : α → β) (A : set α)) = C", "g[f[A]] = C";
         "Map.image (R : relation α β) (A : set α) = B", "R[A] = B";
         "(R : relation α β)[(A : set α)] = Map.image R A", "R[A] = R[A]";
         "(f : α → β)[(A : set α)] = Set.image f A", "f[A] = f[A]";
         "(f : list α → β) [(x : α)] = y", "f [x] = y";
         "polynomials_over (K : set (α : {Algebra.Semiring.semiring})) = P", "K[X] = P"];
      let functional = Parser.parse_prop syntax ~scope "Set.image (R : relation α β) (A : set α) = C" in
      let fixed = free_variables functional in
      let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope functional in
      check ("a relation's functional image reads back as itself: " ^ printed)
        (Kernel.alpha_equal functional (Parser.parse_prop syntax ~scope ~fixed printed));
      (* The preferred relational image decides only between readings that
         type the text alike. An untyped f fits both, but the relational
         reading needs f : α → α → prop where the functional one takes
         f : α → α: preferring either would silently say something else of
         f, so the text is ambiguous until f is typed. A constant is no
         different: snd fits the relational reading at a pair whose second
         component is a predicate. *)
      let reads text meant = Kernel.alpha_equal (Parser.parse_prop syntax ~scope text) (Parser.parse_prop syntax ~scope meant) in
      (* The image's bracket is glued to its operand: written against it,
         f[A] is the image, and with a space, f [x] applies f to a list,
         whatever f's type. *)
      check "a spaced bracket applies a function to a list" (reads "f [x] = y" "f ([x]) = y");
      check "a spaced bracket applies a function to a longer list" (reads "f [x; z] = y" "f ([x; z]) = y");
      check "a glued bracket after a closing parenthesis is an image"
        (reads "((h : γ → α → β) c)[A] = C" "Set.image ((h : γ → α → β) c) A = C");
      check "a bracket inside parentheses opens a list" (reads "f ([x]) = y" "f (x # []) = y");
      List.iter (fun (text, expected) ->
          let term = Parser.parse_prop syntax ~scope text in
          let fixed = free_variables term in
          let printed = Printer.string_of_term_in {(Printer.options syntax) with fixed} scope term in
          check_eq ("printed bracket: " ^ text) ~show:Fun.id expected printed;
          check ("and reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_prop syntax ~scope ~fixed printed)))
        ["(f : list α → β) [x; z] = y", "f [x; z] = y";
         "Set.image (f : α → β) (Set.image (g : γ → α) A) = C", "f[g[A]] = C";
         "(f : list (set α) → set β) [(A : set α)] = Set.image (g : α → β) A", "f [A] = g[A]"];
      check "a typed function's image is the function image" (reads "(f : α → β)[A] = C" "Set.image (f : α → β) A = C");
      check "a typed relation's image is the relational image"
        (reads "(R : α → β → prop)[A] ⊆ R[B]" "Map.image (R : α → β → prop) A ⊆ Map.image R B");
      (* What the readings make of the text around the image follows from
         the notation chosen: univ is a set of β beside the relational image
         and a set of predicates beside the function image. *)
      (* Each image of a typed relation is relational, though a predicate
         over two sets of any types also takes one or both as a function's
         image, as the heterogeneous ≃ of R[univ] ⊎ univ ≃ R[univ] does. *)
      check "every image of a typed relation is the relational image"
        (reads "Q ((R : α → β → prop)[A]) (R[A])" "Q (Map.image (R : α → β → prop) A) (Map.image R A)");
      check "a typed relation's image beside a polymorphic constant is the relational image"
        (reads "(R : α → β → prop)[A] = univ" "Map.image (R : α → β → prop) A = univ");
      List.iter (fun (written, meant) -> check ("nested typed images: " ^ written) (reads written meant))
        ["(S : α → β → prop)[(R : γ → α → prop)[D]] = C", "Map.image (S : α → β → prop) (Map.image (R : γ → α → prop) D) = C";
         "x ∈ (S : α → β → prop)[(R : γ → α → prop)[D]]", "x ∈ Map.image (S : α → β → prop) (Map.image (R : γ → α → prop) D)"];
      refused_at "an untyped function's image is ambiguous" ~at:"1:1"
        "multiple well-typed readings of overloaded notation (reading 1 reads through Sets.Map.Basic.direct_image; \
         reading 2 reads through Sets.Set.Basic.function_image), and the preferred notation does not decide between \
         readings that type the text unequally: f has type relation α α in reading 1, α → α in reading 2; \
         add a type annotation, as a typed fixes does [elaboration.ambiguous]"
        (fun () -> Parser.parse_prop syntax ~scope "(P : set α → prop) A ⇒ P (f[A])");
      refused_at "a constant's image is ambiguous" ~at:"1:1"
        "multiple well-typed readings of overloaded notation (reading 1 reads through Sets.Map.Basic.direct_image; \
         reading 2 reads through Sets.Set.Basic.function_image), and the preferred notation does not decide between \
         readings that type the text unequally: G has type set (α × (β → prop)) in reading 1, set (α × β) in reading 2; \
         add a type annotation, as a typed fixes does [elaboration.ambiguous]"
        (fun () -> Parser.parse_prop syntax ~scope "snd[G] = C"));
  run "readings the library has no occasion to spell" (fun () ->
      refused_at "deduplication requires an equality dictionary" ~at:"1:1"
        "no dictionary for Foundations.DecidableEquality.eq α is in scope [elaboration.dictionary]"
        (fun () -> parse_in Namespace.empty "Data.List.Deduplicate.deduplicate (xs : Data.List.Basic.list α)");
      let scope = opening ["Prelude.Operations"; "Algebra.BigOperators.Interval"; "Algebra.BigOperators.List"] in
      check "an interval sum's bound is outside its binder"
        (Kernel.alpha_equal (parse_in scope "Σn < n. n") (parse_in scope "Algebra.BigOperators.List.sum (Data.List.Enumeration.interval_list 0 n) (λn:nat. n)"));
      check "and so is an interval product's"
        (Kernel.alpha_equal (parse_in scope "∏n < n. n") (parse_in scope "Algebra.BigOperators.List.product (Data.List.Enumeration.interval_list 0 n) (λn:nat. n)")));
  run "the library test's statement round trip reads back mixfix, overloading, numerals and sets" (fun () ->
      let text = String.concat "\n" [
          "theory RoundTrip where";
          "import Arithmetic.Natural.Addition";
          "open import Arithmetic.Natural.Basic";
          "open import Algebra.Monoid";
          "open import Sets.Set.Basic";
          "def between : ℕ → ℕ → ℕ → prop where";
          "  between a b c = (a ≤ b ∧ b ≤ c)";
          "notation betweenness : a:7 \"≤\" b:7 \"≤\" c:7 at 6 = between a b c";
          "lemma mixfix: shows 1 ≤ n + 1 ≤ n + 2 ⇒ 1 ≤ n + 1 ≤ n + 2 by auto";
          "lemma overloaded:";
          "  fixes α : {additive_comm_semigroup}";
          "    and x y z : α";
          "  shows x + (y + z) = y + (x + z) ∧ (2 : ℕ) + n = n + 2 ⇒ x + (y + z) = y + (x + z)";
          "by auto";
          "lemma numerals: shows (12 : ℕ) + 30 = 12 + 30 by auto";
          "lemma sets:";
          "  fixes A B : set ℕ";
          "  shows {1, 2} ∪ {x | x ∈ A ∧ x + 1 ∈ B} ⊆ {1, 2} ∪ {x ∈ A | x + 1 ∈ B} ⇒ ∅ ⊆ A ∩ B ∪ Aᶜ";
          "by auto";
          "" ] in
      match (Theory_loader.checked (Library_fixture.load_text foundation "RoundTrip" text)) with
      | None -> check "the round-trip fixture checks" false
      | Some checked ->
          let report = Statement_round_trip.check checked in
          check_eq "the definition's equation and every lemma are examined" ~show:string_of_int 5 report.theorems;
          check_eq "every fixture statement reads back" ~show:(String.concat "\n") [] report.failures);
  run "functions of one operand print as operator sections" (fun () ->
      let scope = opening ["Arithmetic.Natural.Basic"; "Arithmetic.Natural.Division"; "Arithmetic.Integer.Basic"; "Data.Product.Basic"; "Function.Basic";
                           "Order.Bounds"; "Algebra.Divisibility"; "Sets.Set.Basic"] in
      (* The shapes of the library's own lambdas: an order or membership test
         against a bound, an offset or a scaling, a remainder, a divisor, a
         composition before or after a function, a set operation. *)
      let sections = [
        "λx. x ≤ (n : ℕ)", "(· ≤ n)";
        "λy. (n : ℕ) < y", "(n < ·)";
        "λk. (n : ℕ) ≤ k", "(n ≤ ·)";
        "λd. d + (c : ℕ)", "(· + c)";
        "λi. (offset : ℕ) + i", "(offset + ·)";
        "λy. y mod (n : ℕ)", "(· mod n)";
        "λd. d ∣ (n : ℕ)", "(· ∣ n)";
        "λx. x + (t : ℤ)", "(· + t)";
        "λx. (s : ℤ) ⋅ x", "(s ⋅ ·)";
        "λx. x - (s : ℤ)", "(· - s)";
        "λa. a - (b : ℤ)", "(· - b)";
        "λa. (p : ℤ) - q - a", "(p - q - ·)";
        "λa. (m : ℤ) - a", "(m - ·)";
        "λf. f ∘ (g : α → α)", "(· ∘ g)";
        "λf. (g : α → α) ∘ f", "(g ∘ ·)";
        "λx. x ∈ (A : set α)", "(· ∈ A)";
        "λx. x ∪ (B : set α)", "(· ∪ B)";
        "λx. ¬(x ∈ (A : set α))", "(· ∉ A)";
        "λz. z + (a : ℤ) + b", "(· + a + b)";
        "λz. (a : ℤ) + b + z", "(a + b + ·)" ] in
      (* Free variables are the statement's fixed parameters. *)
      let displayed text =
        let term = parse_in scope text in
        let fixed = free_variables term in
        term, fixed, print_in ~fixed scope term in
      List.iter (fun (from, expected) ->
          let term, fixed, printed = displayed from in
          check_eq ("a function of one operand: " ^ from) ~show:Fun.id expected printed;
          check ("the section reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_term ~scope ~fixed syntax printed))) sections;
      (* A negation is no subtraction section, a section nests, and one
         stands in a comprehension as in any term. *)
      let same left right = check (left ^ " is " ^ right) (Kernel.alpha_equal (parse_in scope left) (parse_in scope right)) in
      same "(f : ℕ × ℕ → ℕ)(a, ·)" "curry (f : ℕ × ℕ → ℕ) a";
      same "(· ≤ (f : ℕ × ℕ → ℕ)(a, ·) (b : ℕ))" "λx. x ≤ curry (f : ℕ × ℕ → ℕ) a (b : ℕ)";
      same "(- (1 : ℤ))" "- (1 : ℤ)";
      same "(· ≤ (c + ·) (2 : ℕ))" "λx. x ≤ (λy. (c : ℕ) + y) 2";
      same "{z | (· ≤ (n : ℕ)) z}" "{z | (λx. x ≤ (n : ℕ)) z}";
      same "∀y. (· + y) (x : ℤ) = y + x" "∀y. (λz. z + y) (x : ℤ) = y + x";
      (* A numeral alone cannot fix the operand's type, so the section would
         not read back at it: the lambda keeps its binder's type. *)
      List.iter (fun (from, expected) ->
          let _, _, printed = displayed from in
          check_eq ("a numeral leaves the type open: " ^ from) ~show:Fun.id expected printed)
        ["λk. (0 : ℕ) < k", "λ(k : ℕ). 0 < k"; "λd. d + (48 : ℕ)", "λ(d : ℕ). d + 48"];
      (* Anything else keeps its lambda. *)
      List.iter (fun from ->
          let term, fixed, printed = displayed from in
          check ("not a section: " ^ printed) (not (Text.contains printed "(·"));
          check ("the lambda reads back: " ^ printed) (Kernel.alpha_equal term (Parser.parse_term ~scope ~fixed syntax printed)))
        ["λx. x + (x : ℕ)"; "λx. (x + (1 : ℕ)) ⋅ 2"; "λn. n ≤ n + (1 : ℕ)"; "λx. (f : ℕ → ℕ) (x + 1)"; "λx. x ∈ (A : set α) ∧ x ∈ B"]);

  run "the statement round trip names a fact whose display cannot be read back" (fun () ->
      (* Two constants spelled alike: the display of the second cannot use
         the spelling, which reads as the first. *)
      let text = String.concat "\n" [
          "theory Clash where";
          "def first_flag : prop where";
          "  first_flag = ⊤";
          "def second_flag : prop where";
          "  second_flag = ⊤";
          "notation first_symbol : \"FLAG\" at 1001 = first_flag";
          "notation second_symbol : \"FLAG\" at 1001 = second_flag";
          "lemma clash: shows Clash.second_flag ⇒ Clash.second_flag by auto";
          "" ] in
      match (Theory_loader.checked (Library_fixture.load_text foundation "Clash" text)) with
      | None -> check "the clashing fixture checks" false
      | Some checked ->
          let report = Statement_round_trip.check checked in
          List.iter (fun failure ->
              check "validation diagnostics never expose internal term serialisations"
                (not (List.exists (fun prefix -> Text.find failure prefix <> None)
                        Statement_round_trip.explicit_syntax));
              check "validation diagnostics stay bounded" (String.length failure < 900)) report.failures;
          check ("the clashing statement is reported: " ^ String.concat "\n" report.failures)
            (List.exists (fun failure -> String.starts_with ~prefix:"Clash.clash: " failure) report.failures));
  finish ()
