(** An infix operator has sections with a placeholder operand, [(· ⊕ b)] and
    [(a ⊕ ·)]: read as a function of the open operand, hygienically, and
    printed back from the lambda that has that shape and no other. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

let theory name = Theory.import ~name:(Theory_name.of_string name) base []

let execute theory text = fst (Theory.execute theory text)

let equal theory left right = Kernel.alpha_equal (Theory.parse_term theory left) (Theory.parse_term theory right)

(* The operators of these prelude-free fixtures: left-associative meet and
   join at neighbouring precedences, a right-associative power, a
   nonassociative relation with an ASCII alternative, a backticked word, an
   operator that applies its right operand to its left, composition, and the
   curry sections of [Data.Product.Basic], whose literal is the same middle
   dot. *)
let operators =
  theory "Sections"
  |> fun t -> execute t {|def meet : prop → prop → prop where meet p q = (p ∧ q)|}
  |> fun t -> execute t {|notation meet : infixl "⊓" at 52 = meet|}
  |> fun t -> execute t {|def join : prop → prop → prop where join p q = (p ∨ q)|}
  |> fun t -> execute t {|notation join : infixl "⊔" at 53 = join|}
  |> fun t -> execute t {|def power : prop → prop → prop where power p q = (p ⇒ q)|}
  |> fun t -> execute t {|notation power : infixr "^^" at 60 = power|}
  |> fun t -> execute t {|def below : α → α → prop where below x y = (x = y)|}
  |> fun t -> execute t {|notation below : infix "⊑" | "[=" at 50 = below|}
  |> fun t -> execute t {|def apart : α → α → prop where apart x y = (x ≠ y)|}
  |> fun t -> execute t {|notation apart_operator : infix "`apart`" at 50 = apart|}
  |> fun t -> execute t {|def remainder : prop → prop → prop where remainder p q = (p ∧ ¬q)|}
  |> fun t -> execute t {|notation remainder : infixl "mod" at 9 = remainder|}
  |> fun t -> execute t {|def pipe : α → (α → β) → β where pipe x f = f x|}
  |> fun t -> execute t {|notation pipeline : infixl "▷" at 7 = pipe|}
  |> fun t -> execute t {|def twice : (prop → prop) → prop → prop where twice f p = f (f p)|}
  |> fun t -> execute t {|def after : (β → γ) → (α → β) → α → γ where after g f x = g (f x)|}
  |> fun t -> execute t {|notation after : infixr "∘" at 55 = after|}
  |> fun t -> execute t {|def real_part : prop → prop where real_part p = (p ∧ p)|}
  |> fun t -> execute t {|notation real_component : prefix "Re" at 999 = real_part|}
  |> fun t -> execute t {|def curry_left : (prop → prop → prop) → prop → prop → prop where curry_left f a = f a|}
  |> fun t -> execute t {|notation left_section : f:1001 "(" a:0 "," "·" ")" at 1001 = curry_left f a|}
  |> fun t -> execute t {|def curry_right : (prop → prop → prop) → prop → prop → prop where curry_right f b = (λx. f x b)|}
  |> fun t -> execute t {|notation right_section : f:1001 "(" "·" "," b:0 ")" at 1001 = curry_right f b|}

let () =
  let t = operators in
  let reads source expected = check (source ^ " reads as " ^ expected) (equal t source expected) in
  let print term = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) term in
  (* A term prints as expected, and the display reads back as the term. *)
  let prints source expected =
    let printed = print (Theory.parse_term t source) in
    check_eq ("printing " ^ source) ~show:Fun.id expected printed;
    check ("the display reads back: " ^ printed) (equal t printed source) in
  let rejected name ~at message source = refused_at name ~at message (fun () -> Theory.parse_term t source) in
  let notice = "the placeholder · stands for an operand of an operator in a parenthesised section, as (· ≤ n)" in
  run "a section leaves one operand of an operator open" (fun () ->
      reads "(· ⊓ q)" "λx. x ⊓ q";
      reads "(p ⊓ ·)" "λx. p ⊓ x";
      reads "(· ⊑ q)" "λx. x ⊑ q";
      reads "(p ⊑ ·)" "λx. p ⊑ x";
      reads "(· ∘ twice)" "λg. g ∘ twice";
      reads "(twice ∘ ·)" "λf. twice ∘ f";
      reads "(· ⊓ q) p" "(λx. x ⊓ q) p";
      reads "twice (p ⊓ ·) q" "twice (λy. p ⊓ y) q";
      check "a section is not an eta-contracted application" (not (equal t "(p ⊓ ·)" "meet p")));

  run "every spelling of an operator has its sections" (fun () ->
      reads "(· [= q)" "(· ⊑ q)";
      reads "(· `apart` q)" "λx. apart x q";
      reads "(p `apart` ·)" "λx. apart p x";
      reads "(· mod q)" "λx. remainder x q";
      reads "(p mod ·)" "λx. remainder p x";
      reads "(p [= ·)" "(p ⊑ ·)";
      reads "(· ▷ twice)" "λx. x ▷ twice";
      reads "(p ▷ ·)" "λf. p ▷ f";
      reads "(p ▷ ·) twice" "(λf. p ▷ f) twice");

  run "a name in backticks has sections too" (fun () ->
      reads "(· `below` q)" "λx. below x q";
      reads "(p `below` ·)" "λx. below p x";
      reads "(· `Sections.below` q)" "λx. below x q";
      rejected "a name in backticks alone is still no section" ~at:"1:1"
        "an operator in backticks has no section: the function is written “below” alone [parse.section]"
        "(`below`)";
      rejected "a second placeholder" ~at:"1:12" (notice ^ " [parse.placeholder]") "(· `below` ·)");

  run "a chain keeps the open operand at its open end" (fun () ->
      reads "(· ⊓ a ⊓ b)" "λz. z ⊓ a ⊓ b";
      reads "(a ⊓ b ⊓ ·)" "λz. a ⊓ b ⊓ z";
      reads "(· ^^ a ^^ b)" "λz. z ^^ (a ^^ b)";
      reads "(a ^^ b ^^ ·)" "λz. a ^^ (b ^^ z)";
      reads "(· ⊓ a ⊔ b)" "λz. z ⊓ (a ⊔ b)";
      reads "(a ⊔ b ⊓ ·)" "λz. a ⊔ b ⊓ z";
      reads "(· ⊔ a ⊔ b)" "λz. z ⊔ a ⊔ b";
      reads "(· ∘ f ∘ g)" "λz. z ∘ (f ∘ g)";
      rejected "the open operand of a tighter operator is no section" ~at:"1:8" "found “⊓” [parse.expected]"
        "(· ⊔ a ⊓ b)");

  run "prefix sections read beside placeholder sections" (fun () ->
      reads "(Re) ∘ g" "after real_part g";
      reads "(· ⊓ q) ∘ (Re)" "after (λx. x ⊓ q) real_part";
      reads "(· ∘ (Re))" "λg. g ∘ real_part";
      reads "twice (Re) p" "twice real_part p";
      reads "twice (Re) ((· ⊓ q) p)" "twice real_part ((λx. x ⊓ q) p)");

  run "a section does not capture" (fun () ->
      reads "(· ⊓ x)" "λy. y ⊓ x";
      check "the free variable stays free" (not (equal t "(· ⊓ x)" "λx. x ⊓ x"));
      reads "λx. (· ⊓ x)" "λx. λy. y ⊓ x";
      reads "λy. (y ⊓ ·)" "λy. λz. y ⊓ z";
      reads "(· ⊓ (p ⊓ ·) q)" "λx. x ⊓ ((λy. p ⊓ y) q)";
      reads "(· ⊓ (· ⊓ (· ⊓ r) q) p)" "λx. x ⊓ ((λy. y ⊓ ((λz. z ⊓ r) q)) p)");

  run "a section's variable is named as a hand-written binder would be" (fun () ->
      (* Binder names count here: each section reads as exactly this lambda. *)
      let named source expected =
        check (source ^ " binds as " ^ expected)
          (Kernel.term_equal (Theory.parse_term t source) (Theory.parse_term t expected)) in
      named "(· ⊓ q)" "λx. x ⊓ q";
      named "(p ⊓ ·)" "λx. p ⊓ x";
      named "(· ∘ twice)" "λf. f ∘ twice";
      named "(p ▷ ·)" "λf. p ▷ f";
      named "(· ⊓ x)" "λy. y ⊓ x";
      named "(· ⊓ (x ⊓ y ⊓ z))" "λx'. x' ⊓ (x ⊓ y ⊓ z)";
      named "λx. (· ⊓ x)" "λx y. y ⊓ x";
      named "(· ⊓ (p ⊓ ·) q)" "λy. y ⊓ ((λx. p ⊓ x) q)";
      named "(· ∘ (f ∘ ·))" "λh. h ∘ (λg. f ∘ g)";
      named "∀x. (· ⊓ x) p = (p ⊓ x)" "∀x. (λy. y ⊓ x) p = (p ⊓ x)");

  run "a section sits inside binders and notation" (fun () ->
      reads "∀x. (· ⊓ x) p = (p ⊓ x)" "∀x. (λy. y ⊓ x) p = (p ⊓ x)";
      reads "∃x. twice (x ⊓ ·) p" "∃x. twice (λy. x ⊓ y) p";
      reads "(· ∘ (f ∘ ·))" "λg. g ∘ (λh. f ∘ h)");

  run "the product's curry sections read beside operator sections" (fun () ->
      reads "meet(p, ·)" "curry_left meet p";
      reads "meet(·, q)" "curry_right meet q";
      reads "twice (meet(p, ·)) ((· ⊓ q) p)" "twice (curry_left meet p) ((λx. x ⊓ q) p)";
      reads "twice meet(·, q) ((p ⊓ ·) q)" "twice (curry_right meet q) ((λx. p ⊓ x) q)";
      reads "(· ⊓ meet(p, ·) q)" "λx. x ⊓ (curry_left meet p q)";
      reads "(meet(p, ·) q ⊓ ·)" "(curry_left meet p q ⊓ ·)");

  run "the placeholder stands only for an operand of a section" (fun () ->
      rejected "outside parentheses" ~at:"1:1" (notice ^ " [parse.placeholder]") "· ⊓ q";
      rejected "beyond a section's parentheses" ~at:"1:11" (notice ^ " [parse.placeholder]") "(· ⊓ q) ⊓ ·";
      rejected "under an application" ~at:"1:7" (notice ^ " [parse.placeholder]") "twice ·";
      rejected "within an application's argument" ~at:"1:8" (notice ^ " [parse.placeholder]") "twice (·) p";
      rejected "in a binder" ~at:"1:2" (notice ^ " [parse.placeholder]") "λ·. p";
      rejected "twice in one section" ~at:"1:6"
        "a section has one placeholder “·”; the operator alone is written (⊓) [parse.placeholder]" "(· ⊓ ·)";
      rejected "twice around a longer operator" ~at:"1:10" (notice ^ " [parse.placeholder]") "(· ⊓ a ⊓ ·)";
      rejected "alone" ~at:"1:2" (notice ^ " [parse.placeholder]") "(·)";
      check "the operator alone is still its section" (equal t "(⊓)" "meet");
      check "negation of a numeral-free operand stays prefix" (equal t "(¬ p)" "¬ p"));

  run "a function prints as a section when its body is an operator's open operand" (fun () ->
      prints "(· ⊓ q)" "(· ⊓ q)";
      prints "(p ⊓ ·)" "(p ⊓ ·)";
      prints "(p ▷ ·)" "(p ▷ ·)";
      prints "(· ⊑ q)" "(· ⊑ q)";
      prints "(· [= q)" "(· ⊑ q)";
      prints "(· `apart` q)" "(· `apart` q)";
      prints "(· mod q)" "(· mod q)";
      prints "(p mod ·)" "(p mod ·)";
      prints "(· ⊓ a ⊓ b)" "(· ⊓ a ⊓ b)";
      prints "(a ⊓ b ⊓ ·)" "(a ⊓ b ⊓ ·)";
      prints "(a ^^ b ^^ ·)" "(a ^^ b ^^ ·)";
      prints "(· ^^ a ^^ b)" "(· ^^ a ^^ b)";
      prints "(· ⊓ a ⊔ b)" "(· ⊓ a ⊔ b)";
      prints "(a ⊔ b ⊓ ·)" "(a ⊔ b ⊓ ·)";
      prints "twice (· ⊓ q) p" "twice (· ⊓ q) p";
      prints "λx. (· ⊓ x)" "λx y. y ⊓ x";
      prints "(· ⊓ (p ⊓ ·) q)" "(· ⊓ (p ⊓ ·) q)";
      prints "(· ∘ (f ∘ ·))" "(· ∘ (f ∘ ·))";
      prints "(· ⊓ (p ⊔ q))" "(· ⊓ p ⊔ q)";
      prints "λx. x ⊓ (q ⊓ r)" "(· ⊓ (q ⊓ r))";
      prints "λx. (q ⊓ r) ⊓ x" "(q ⊓ r ⊓ ·)";
      prints "(p ▷ ·) twice" "(p ▷ ·) twice";
      prints "(Re) ∘ g" "(Re) ∘ g";
      prints "(· ∘ (Re))" "(· ∘ (Re))");

  run "any other function keeps its lambda" (fun () ->
      prints "λx. x ⊓ x" "λx. x ⊓ x";
      prints "λx. x ⊓ (x ⊔ q)" "λx. x ⊓ x ⊔ q";
      prints "λx. (x ⊓ q) ⊔ p" "λx. (x ⊓ q) ⊔ p";
      prints "λx. p ⊓ (q ⊓ x)" "λx. p ⊓ (q ⊓ x)";
      prints "λx. ¬ x" "λx. ¬x";
      prints "λx. twice (· ⊓ x) p" "λx. twice (· ⊓ x) p";
      prints "λx. x ⊓ q ⊓ x" "λx. x ⊓ q ⊓ x";
      prints "λx. (x ⊔ q) ⊓ p" "λx. x ⊔ q ⊓ p");

  run "a display without Unicode keeps the lambda, which it can spell" (fun () ->
      let term = Theory.parse_term t "(· ⊓ q)" in
      let ascii = Printer.string_of_term_in {(Printer.options (Theory.syntax t)) with unicode = false} (Theory.scope t) term in
      check ("the placeholder has no ASCII spelling: " ^ ascii) (not (Text.contains ascii "·"));
      check ("the lambda reads back: " ^ ascii) (equal t ascii "(· ⊓ q)"));

  run "the section a function could be written as is offered only where it prints as one" (fun () ->
      let options = Printer.options (Theory.syntax t) in
      let available ?(options = options) source = Printer.available_section options (Theory.scope t) (Theory.parse_term t source) in
      let sectioned ?(options = options) source = Printer.prints_as_section options (Theory.scope t) (Theory.parse_term t source) in
      check "the open left operand" (available "λx. x ⊓ q" = Some "(· ⊓ q)");
      check "the open right operand" (available "λx. p ⊓ x" = Some "(p ⊓ ·)");
      check "an end of a chain" (available "λx. x ⊓ q ⊓ p" = Some "(· ⊓ q ⊓ p)");
      check "the operator by its preferred spelling" (available "λx. x [= q" = Some "(· ⊑ q)");
      check "the section is the shape of what is available" (sectioned "λx. x ⊓ q" && not (sectioned "λx. x ⊓ x"));
      check "a variable on both sides" (available "λx. x ⊓ x" = None);
      check "a body that is no operator's expression" (available "λf. f p" = None && available "λx. ¬ x" = None);
      check "an operator below the chain's" (available "λx. (x ⊔ q) ⊓ p" = None);
      check "a term that is no function" (available "p ⊓ q" = None && not (sectioned "p ⊓ q"));
      let ascii = {options with unicode = false} in
      check "no display without Unicode" (available ~options:ascii "λx. x ⊓ q" = None && not (sectioned ~options:ascii "λx. x ⊓ q"));
      let annotated = {options with print_types = true} in
      check "no display with annotated types" (available ~options:annotated "λx. x ⊓ q" = None));

  run "the operators alone and their prefixes print as before" (fun () ->
      prints "(⊓)" "(⊓)";
      prints "twice ((⊓) p) q" "twice ((⊓) p) q");
  finish ()
