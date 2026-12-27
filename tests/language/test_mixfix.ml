(** Custom syntax is scoped, type-directed and independent of import order. *)
open Graded
open Check

let bootstrap = Bootstrap.create ()

let base = Foundation.create bootstrap

(* The theories here import no prelude, so a datatype standing for any
   type gives a constructor an argument: an enumeration numbers its
   constructors by the prelude's natural numerals. *)

let theory name = Theory.import ~name:(Theory_name.of_string name) base []

let execute theory text = fst (Theory.execute theory text)

let equal theory left right = Kernel.alpha_equal (Theory.parse_term theory left) (Theory.parse_term theory right)

let () =
  run "notation names are ordered as they are spelled" (fun () ->
      (* A prime sorts before the dot that joins components, so the order of
         spellings is not the order of their components. *)
      let names = List.map Ident.of_string ["a"; "a'"; "a.b"; "a.b'"; "a'.b"; "ab"; "a.ba"; "b"; "a_b.c"] in
      List.iter (fun left -> List.iter (fun right ->
          check (Printf.sprintf "%s against %s" (Ident.to_string left) (Ident.to_string right))
            (Int.compare (Ident.compare_spelling left right) 0
             = Int.compare (String.compare (Ident.to_string left) (Ident.to_string right)) 0)) names) names);
  run "a named constant whose name begins as an explicit form reads and prints as itself" (fun () ->
      let names = ["card"; "value"; "type_x"; "absolute"; "abs"] in
      let t = List.fold_left (fun t name -> execute t (Printf.sprintf "def %s : prop → prop where %s p = p" name name))
          (theory "Explicit") names in
      let round_trips term =
        List.for_all (fun human ->
            let options = Printer.options (Theory.syntax t) in
            let printed =
              if human then Printer.string_of_term_in options (Theory.scope t) term
              else Printer.Round_trip.string_of_term_in options (Theory.scope t) term in
            Kernel.alpha_equal term (Theory.parse_term t printed)) [true; false] in
      let is_constant name = function
        | Kernel.Application (Kernel.Constant (symbol, _), _, _) -> symbol.name = "Explicit." ^ name
        | _ -> false in
      List.iter (fun name ->
          let term = Theory.parse_term t ("@" ^ name ^ " ⊤") in
          check ("@" ^ name ^ " is the constant " ^ name) (is_constant name term);
          check ("@" ^ name ^ " round-trips") (round_trips term))
        ["card"; "value"; "type_x"; "absolute"];
      (* A binder of the same name makes the printer name the constant
         explicitly, which for [abs] cannot be [@abs]. *)
      List.iter (fun name ->
          let term = Theory.parse_term t (Printf.sprintf "λ(%s : prop). Explicit.%s %s" name name name) in
          check ("the constant " ^ name ^ " under a binder of its name round-trips") (round_trips term))
        names);

  run "calculation ellipses survive a shorter notation literal" (fun () ->
      let t = execute (theory "Ellipsis")
          {|notation span : "span" a:7 ".." b:7 at 1001 = a = b|} in
      check "the two-dot notation still reads" (equal t "span p..q" "p = q");
      let syntax = Theory.syntax t in
      let p = Kernel.make_variable ("p", Kernel.prop_type) in
      check "the calculation abbreviation is one structural token"
        (Kernel.alpha_equal (Parser.parse_prop syntax ~abbreviations:["...", p] "... = p")
           (Syntax.make_equation (p, p)));
      let source = Source.make ~uri:"file:///Ellipsis.grd" ~version:0 {|theory Ellipsis where

lemma calculation:
  fixes a : α
  shows a = a
proof -
  have a = a
    by simp
  also have ... = a
    by simp
  finally show ?thesis
    by (exact this)
qed|} in
      match parse_theory source |> success |> Theory_document.check t with
      | Ok _ -> ()
      | Error diagnostic -> check (Diagnostic.to_string diagnostic) false);

  run "an ambiguity report names the notations that tell the readings apart" (fun () ->
      let t = theory "Readings"
        |> fun t -> execute t {|notation hash_negation : "#" a:1001 at 1001 = ¬ a|}
        |> fun t -> execute t {|notation hash_conjunction : a:51 "#" b:51 at 50 = a ∧ b|} in
      let notation = Notation.in_scope (Theory.scope t) (Theory.syntax t).notation in
      let read text = Math_syntax.parse notation Math_syntax.Term
          (Source.whole (Source.make ~uri:"file:///Readings.grd" ~version:0 text)) |> success in
      check_eq "an application against an infix" ~show:Fun.id
        ", one reads through “Readings.hash_conjunction”, another through “Readings.hash_negation”"
        (Math_syntax.ambiguity (read "p # q"));
      check_eq "a reading alone is not ambiguous" ~show:Fun.id "" (Math_syntax.ambiguity (read "# q")));

  run "positive-precedence slots preserve binder scope" (fun () ->
      let scoped = theory "Relations"
        |> fun t -> execute t {|notation related : left:7 "REL" right:7 at 6 = (=) left right|} in
      check "a quantifier encloses the relation"
        (equal scoped "∀p : prop. p REL q" "∀p : prop. p = q");
      check "a parenthesized quantifier may be an operand"
        (equal scoped "(∀p : prop. p) REL q" "(∀p : prop. p) = q"));

  run "shorthands declare associativity, spellings and sections" (fun () ->
      let t = theory "Shorthands"
        |> fun t -> execute t {|notation equivalent : infixl "≑" | "===" at 60 = (=)|}
        |> fun t -> execute t {|notation both : infixr "⋏" | "&&&" at 52 = (∧)|}
        |> fun t -> execute t {|notation same : infix "≍" at 60 = (=)|}
        |> fun t -> execute t {|def meet : prop → prop → prop where meet p q = (p ∧ q)|}
        |> fun t -> execute t {|notation meet : infixr "⊓" | "/-\\" at 52 = meet|}
        |> fun t -> execute t {|notation every : binder "⋀" | "EVERY" = (!)|}
        |> fun t -> execute t {|def follows : prop → prop → prop where follows p q = (q ⇒ p)|}
        |> fun t -> execute t {|notation follows : infixl "⇐" | "<==" at 60 = follows|} in
      let print ?(unicode = true) text =
        Printer.string_of_term_in {(Printer.options (Theory.syntax t)) with unicode} (Theory.scope t) (Theory.parse_term t text) in
      check "infixl associates to the left" (equal t "p === q === r" "(p = q) = r");
      check "infixr associates to the right" (equal t "p &&& q &&& r" {|p ∧ (q ∧ r)|});
      check "every spelling is read" (equal t "p ⋏ q &&& r" "p &&& q ⋏ r");
      refused_at "infix does not associate" ~at:"1:7" "“≍” does not associate; add parentheses [parse.associativity]" (fun () -> Theory.parse_term t "p ≍ q ≍ r");
      check "the first spelling prints" (print "p &&& q &&& r" = "p ⋏ q ⋏ r");
      check "the ASCII spelling prints in ASCII" (print ~unicode:false "p ⋏ q ⋏ r" = "p &&& q &&& r");
      check "a left-associated chain prints unparenthesised" (print "(p ⇐ q) ⇐ r" = "p ⇐ q ⇐ r");
      check "a right operand of a left-associative operator is parenthesised" (print "p ⇐ (q ⇐ r)" = "p ⇐ (q ⇐ r)");
      check "an operator more specific at an instance takes precedence" (print "(p : prop) = q" = "p ⇔ q");
      check "a section denotes the operator" (equal t "(⊓) p" "meet p");
      check "an operator alone prints as its section" (print "meet" = "(⊓)");
      check "a partially applied operator prints as its section" (print "meet p" = "(⊓) p");
      check "a binder shorthand iterates" (equal t "EVERY x y. x = y" "∀x. ∀y. x = y");
      check "iterated binders may be typed" (equal t "⋀(x : nat) y. x = y" "∀(x : nat) y. x = y");
      check "a binder chain prints collapsed" (print "∀x y : nat. x = y" = "⋀(x : nat) (y : nat). x ≑ y");
      check "a longer binder chain prints collapsed"
        (print "∀x y z : nat. x = y ∧ y = z" = "⋀(x : nat) (y : nat) (z : nat). x ≑ y ⋏ y ≑ z");
      check "a word binder prints spaced" (print ~unicode:false "∀x y : nat. x = y" = "EVERY (x : nat) (y : nat). x === y");
      check "a binder section denotes the operator" (equal t "(⋀) (λx : nat. x = x)" "∀x : nat. x = x"));

  run "a shorthand operator may be several literals" (fun () ->
      let t = theory "WordOperators"
        |> fun t -> execute t {|def meet : prop → prop → prop where meet p q = (p ∧ q)|}
        |> fun t -> execute t {|notation meet : infixl "CROSS" "JOIN" | "⋈" at 12 = meet|}
        |> fun t -> execute t {|notation both : infixr "AND" "ALSO" at 11 = (∧)|}
        |> fun t -> execute t {|def never : prop → prop where never p = ¬p|}
        |> fun t -> execute t {|notation never : prefix "NOT" "EVER" at 13 = never|} in
      let print text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "the literals are read in order, the last with its alternatives"
        (equal t "p CROSS JOIN q CROSS ⋈ r" "meet (meet p q) r");
      check "an infixr shorthand associates to the right" (equal t "p AND ALSO q AND ALSO r" "p ∧ (q ∧ r)");
      check "a prefix shorthand reads its operand" (equal t "NOT EVER p CROSS JOIN q" "meet (never p) q");
      check "a section is written with every literal" (equal t "(CROSS JOIN) p" "meet p");
      List.iter (fun (source, expected) ->
          let printed = print source in
          check_eq ("the operator prints with its literals: " ^ source) ~show:Fun.id expected printed;
          check ("the display reads back: " ^ printed) (equal t printed source))
        ["meet (meet p q) r", "p CROSS JOIN q CROSS JOIN r"; "meet p (meet q r)", "p CROSS JOIN (q CROSS JOIN r)";
         "meet", "(CROSS JOIN)"; "meet p", "(CROSS JOIN) p"]);

  run "a prefix operator alone in parentheses is its section" (fun () ->
      let t = theory "PrefixSections"
        |> fun t -> execute t {|def real_part : prop → prop where real_part p = (p ∧ p)|}
        |> fun t -> execute t {|notation real_component : prefix "Re" at 999 = real_part|}
        |> fun t -> execute t {|def meet : prop → prop → prop where meet p q = (p ∧ q)|}
        |> fun t -> execute t {|notation meet : infixr "⊓" at 52 = meet|}
        |> fun t -> execute t {|def twice : (prop → prop) → prop → prop where twice f p = f (f p)|}
        |> fun t -> execute t {|def bumped : prop → prop where bumped p = (p ∨ p)|}
        |> fun t -> execute t {|notation bumped : postfix "‼" at 1001 = bumped|} in
      let print text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a prefix section denotes the expansion" (equal t "(Re)" "real_part");
      check "a prefix section applies as the operator does" (equal t "(Re) p" "Re p");
      check "a prefix section is an argument" (equal t "twice (Re) p" "twice real_part p");
      check "a parenthesised operand is not a section" (equal t "(Re p)" "real_part p");
      check "nor is a parenthesised application of the operator" (equal t "(Re p) ⊓ q" "meet (real_part p) q");
      check "an infix section is an argument" (equal t "twice ((⊓) p) q" "twice (meet p) q");
      List.iter (fun (source, expected) ->
          let printed = print source in
          check_eq ("the operator prints as its section: " ^ source) ~show:Fun.id expected printed;
          check ("the display reads back: " ^ printed) (equal t printed source))
        ["real_part", "(Re)"; "twice real_part p", "twice (Re) p"; "real_part p", "Re p";
         "meet", "(⊓)"; "twice (meet p) q", "twice ((⊓) p) q"; "meet (real_part p) q", "Re p ⊓ q"];
      refused_at "the bare operator is not a term" ~at:"1:7" "found “Re” [parse.expected]" (fun () -> Theory.parse_term t "twice Re p");
      refused_at "a postfix operator has no section" ~at:"1:8" "found “‼” [parse.expected]" (fun () -> Theory.parse_term t "twice (‼) p"));

  run "a section a prefix and an infix operator share is told apart by type" (fun () ->
      let t = theory "SharedSections"
        |> fun t -> execute t {|def flipped : prop → prop where flipped p = ¬p|}
        |> fun t -> execute t {|def without : prop → prop → prop where without p q = (p ∧ ¬q)|}
        |> fun t -> execute t {|notation without : infixl "⊖" at 65 = without|}
        |> fun t -> execute t {|notation flipped : prefix "⊖" at 70 = flipped|}
        |> fun t -> execute t {|def twice : (prop → prop) → prop → prop where twice f p = f (f p)|} in
      let print text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a unary place reads the prefix operator" (equal t "twice (⊖) p" "twice flipped p");
      check "a binary place reads the infix operator" (equal t "twice ((⊖) p) q" "twice (without p) q");
      List.iter (fun source ->
          let printed = print source in
          check ("the display reads back: " ^ printed) (equal t printed source))
        ["twice flipped p"; "twice (without p) q"; "flipped"; "without"]);

  run "a name in backticks is an infix operator at a relation's precedence" (fun () ->
      let t = theory "Backticks"
        |> fun t -> execute t {|def relate : prop → prop → prop where relate p q = (p ⇒ q)|}
        |> fun t -> execute t {|def join : prop → prop → prop where join p q = (p ∨ q)|}
        |> fun t -> execute t {|notation join : infixl "⊕" at 8 = join|}
        |> fun t -> execute t {|def flip : prop → prop where flip p = ¬p|} in
      let print text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "the operator applies the name to its operands" (equal t "p `relate` q" "relate p q");
      check "a qualified name" (equal t "p `Backticks.relate` q" "relate p q");
      check "a bound variable" (equal t "∀R : prop → prop → prop. p `R` q" "∀R : prop → prop → prop. R p q");
      check "an operator binds less tightly than arithmetic" (equal t "p ⊕ q `relate` r ⊕ s" "relate (p ⊕ q) (r ⊕ s)");
      check "and more tightly than a connective" (equal t "p `relate` q ∧ r" "relate p q ∧ r");
      check "on either side" (equal t "r ∨ p `relate` q" "r ∨ relate p q");
      check "an equation's right side is a relation" (equal t "p = q `relate` r" "p = relate q r");
      check "a binder is its last operand" (equal t "p `relate` ∀x : prop. x" "relate p (∀x : prop. x)");
      check "parentheses group a chain" (equal t "(p `relate` q) `relate` r" "relate (relate p q) r");
      refused_at "a chain does not associate" ~at:"1:14"
        "operators in backticks do not associate; add parentheses [parse.associativity]"
        (fun () -> Theory.parse_term t "p `relate` q `relate` r");
      refused_at "nor does one beside a relation" ~at:"1:14" "[parse.expected]" (fun () -> Theory.parse_term t "p `relate` q = r");
      refused_at "an operator alone in parentheses is no section" ~at:"1:1"
        "an operator in backticks has no section: the function is written “relate” alone [parse.section]"
        (fun () -> Theory.parse_term t "(`relate`) p q");
      check "a function of one argument does not elaborate"
        (match Theory.parse_term t "p `flip` q" with _ -> false | exception Refusal.Refused _ -> true);
      refused_at "an unclosed backtick" ~at:"1:3" "[lex.unterminated]" (fun () -> Theory.parse_term t "p `relate q");
      refused_at "a term between backticks" ~at:"1:3" "[lex.backtick]" (fun () -> Theory.parse_term t "p `p ∧ q` r");
      List.iter (fun source ->
          let printed = print source in
          check ("an application prints as written: " ^ printed) (not (String.contains printed '`'));
          check ("and reads back: " ^ printed) (equal t printed source))
        ["p `relate` q"; "relate"; "(p `relate` q) `relate` r"]);

  run "a notation in backticks gives a name's operator a precedence and a display" (fun () ->
      let t = theory "DeclaredBackticks"
        |> fun t -> execute t {|def relate : prop → prop → prop where relate p q = (p ⇒ q)|}
        |> fun t -> execute t {|def other : prop → prop → prop where other p q = (p ∧ q)|}
        |> fun t -> execute t {|notation relate : infixr "`relate`" at 3 = relate|} in
      let print text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "the declared operator associates" (equal t "p `relate` q `relate` r" "relate p (relate q r)");
      check "at its declared precedence" (equal t "p ∧ q `relate` r" "relate (p ∧ q) r");
      check "a qualified spelling is still the operator at a relation's precedence"
        (equal t "p `DeclaredBackticks.relate` q ∧ r" "relate p q ∧ r");
      List.iter (fun (source, expected) ->
          let printed = print source in
          check_eq ("the declared operator prints: " ^ source) ~show:Fun.id expected printed;
          check ("the display reads back: " ^ printed) (equal t printed source))
        ["relate p q", "p `relate` q"; "relate p (relate q r)", "p `relate` q `relate` r";
         "relate (relate p q) r", "(p `relate` q) `relate` r"; "relate", "relate"; "relate p", "relate p";
         "other p q", "other p q"];
      refused_at "the declared operator has no section" ~at:"1:1"
        "an operator in backticks has no section: the function is written “relate” alone [parse.section]"
        (fun () -> Theory.parse_term t "(`relate`) p q");
      refused_at "the expansion is the enclosed name" ~at:"1:18"
        "an operator in backticks applies the name it encloses, so the expansion of `relate` is relate itself [notation.invalid]"
        (fun () -> execute t {|notation wrong : infix "`relate`" at 6 = other|});
      refused_at "only an infix shorthand is spelled in backticks" ~at:"1:21"
        "a name in backticks is only the one spelling of an infix, infixl or infixr term operator, as in infix \"`coprime`\" at 6 = coprime [notation.invalid]"
        (fun () -> execute t {|notation prefixed : prefix "`relate`" at 6 = relate|});
      refused_at "one name between backticks" ~at:"1:21"
        "a literal with a backtick is one name between backticks, as `coprime` [notation.invalid]"
        (fun () -> execute t {|notation symbolic : infix "`+`" at 6 = relate|}));

  run "declared binder scopes keep notation hygienic" (fun () ->
      let t = theory "Scopes"
        |> fun t -> execute t {|notation bounded : "ALLIN" binders x over body "∈" s:7 "." body:0 at 0 = ∀x. x = s ⇒ body|}
        |> fun t -> execute t {|notation image : "IMG" e:0 "SUCH" binder x over e body "." body:0 "END" at 1001 = λy. ∃x. body ∧ y = e|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a bounded binder iterates" (equal t "ALLIN x y ∈ a. x = y" "∀x. x = a ⇒ ∀y. y = a ⇒ x = y");
      check "and prints collapsed" (print "∀x : nat. x = a ⇒ (∀y : nat. y = a ⇒ x = y)" = "ALLIN (x : nat) (y : nat) ∈ a. x = y");
      refused_at "a bound set mentioning its own variable is rejected" ~at:"1:11" "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]" (fun () -> Theory.parse_term t "ALLIN x ∈ f x. x = x");
      refused_at "as is one mentioning an earlier variable of the chain" ~at:"1:13" "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]" (fun () -> Theory.parse_term t "ALLIN x y ∈ f x. x = y");
      check "a term the binder captures does not print with it"
        (let printed = print "∀x : nat. x = f x ⇒ x = x" in not (String.starts_with ~prefix:"ALLIN" printed));
      check "a template variable is fresh"
        (equal t "IMG f x SUCH x. P x END" "λz. ∃x. P x ∧ z = f x");
      check "and cannot capture the source" (equal t "IMG y SUCH x. P x END" "λz. ∃x. P x ∧ z = y");
      check "the scoped arguments are bound" (equal t "IMG x SUCH x. x = a END" "λz. ∃x. x = a ∧ z = x");
      refused_at "a scoped slot placed outside its binder is rejected" ~at:"1:42" "notation Scopes.bad: slot e is in the scope of x but placed outside its abstraction [notation.invalid]" (fun () -> execute t
          {|notation bad : "BAD" binder x over e "." e:0 at 0 = (λx. x = x) = (λy. e)|}));

  run "numerals spell binary constructors" (fun () ->
      let t = theory "Numerals"
        |> fun t -> execute t "data positive = One | Double positive | Next positive"
        |> fun t -> execute t {|notation numerals : n:numeral at 1001 = binary One Double Next n|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "two" (equal t "2" "Double One");
      check "six" (equal t "6" "Double (Next One)");
      check "thirteen" (equal t "13" "Next (Double (Next One))");
      refused_at "one is not a numeral" ~at:"1:1" "found “1” [parse.expected]" (fun () -> Theory.parse_term t "1");
      refused_at "nor is a leading zero" ~at:"1:1" "a numeral has no leading zeros; write “7” [parse.numeral]" (fun () -> Theory.parse_term t "07");
      check_eq "a numeral prints as its digits" ~show:Fun.id "13" (print "Next (Double (Next One))");
      check_eq "one keeps its constructor" ~show:Fun.id "One" (print "One");
      let large = "340282366920938463463374607431768211457" in
      check_eq "a numeral beyond machine integers round-trips" ~show:Fun.id large (print large);
      check "Mixfix converts both ways" (Mixfix.decimal (Mixfix.bits large) = large && Mixfix.bits "0" = []);
      check "a hexadecimal literal is the decimal numeral" (equal t "0xFF" "255" && equal t "0XfF" "255");
      check "and so is a binary one" (equal t "0b1010" "10" && equal t "0B11" "3");
      check "and an octal one" (equal t "0o17" "15" && equal t "0O777" "511");
      check "leading zeros after the prefix do not matter" (equal t "0x0010" "16" && equal t "0b0011" "3");
      check "a sixty-four bit literal" (equal t "0xFFFFFFFFFFFFFFFF" "18446744073709551615");
      check "a literal beyond machine integers" (equal t "0x100000000000000000000000000000001" large);
      check "a hexadecimal literal of many digits is a power of two"
        (equal t ("0x1" ^ String.make 50 '0') "1606938044258990275541962092341162602522202993782792835301376");
      check "and is the same value in every radix"
        (equal t ("0x1" ^ String.make 200 '0') ("0b1" ^ String.make 800 '0')
         && equal t ("0x1" ^ String.make 200 '0') ("0o4" ^ String.make 266 '0')
         && equal t ("0x" ^ String.make 300 'F') ("0b" ^ String.make 1200 '1')
         && not (equal t ("0x" ^ String.make 300 'F') ("0b" ^ String.make 1199 '1')));
      refused_at "0x1 is one, which is not a numeral here" ~at:"1:1" "found “1” [parse.expected]" (fun () -> Theory.parse_term t "0x1");
      refused_at "as is 0x0 zero" ~at:"1:1" "found “0” [parse.expected]" (fun () -> Theory.parse_term t "0x0");
      check_eq "a literal prints in decimal" ~show:Fun.id "255" (print "0xFF"));

  run "a literal ending in an opening bracket is followed by no space" (fun () ->
      let t = theory "Glued"
        |> fun t -> execute t "data leaf = Leaf nat"
        |> fun t -> execute t "data twice α = Twice α"
        |> fun t -> execute t "data twice_more α = Twice_more α"
        |> fun t -> execute t "data sized α = Sized α"
        |> fun t -> execute t {|notation type width : n:numeral at 1001 = binary leaf twice twice_more n|}
        |> fun t -> execute t {|notation type adic : "ℤ_[" n:0 "]" at 1001 = sized n|}
        |> fun t -> execute t {|def estimate : γ → α → α → prop where estimate L f g = (f = g)|}
        |> fun t -> execute t {|notation estimate : f:7 "=o[" L:0 "]" g:7 at 6 = estimate L f g|}
        |> fun t -> execute t {|notation closed : "⦃" a:0 "]]" b:0 "⦄" at 1001 = a ∧ b|}
        |> fun t -> execute t {|def sized_value : α → β → α where sized_value x p = x|}
        |> fun t -> execute t {|notation sized_value : "|" x:0 "|_[" p:0 "]" at 1001 = sized_value x p|}
        |> fun t -> execute t {|def related : γ → α → α → prop where related L f g = (f = g)|}
        |> fun t -> execute t {|notation related : f:7 "∼" "[" L:0 "]" g:7 at 6 = related L f g|}
        |> fun t -> execute t {|def near : γ → α → α → prop where near L f g = (f = g)|}
        |> fun t -> execute t {|notation near : f:7 "≈" "[" L:0 "]" g:7 at 6 = near L f g|}
        |> fun t -> execute t {|notation near_by : "≈[" f:0 "]" at 1001 = near f f f|} in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      let parse_type text = Parser.parse_type syntax ~scope text in
      let print_type ty = Printer.string_of_type_in (Printer.options syntax) scope ty in
      let print text = Printer.string_of_term_in (Printer.options syntax) scope (Theory.parse_term t text) in
      check_eq "a type notation" ~show:Fun.id "ℤ_[5]" (print_type (parse_type "sized 5"));
      check "reads back" (equal_type (parse_type "ℤ_[5]") (parse_type "sized 5"));
      check_eq "an infix notation" ~show:Fun.id "f =o[L] g" (print "estimate L f g");
      check "reads back" (equal t "f =o[L] g" "estimate L f g");
      check_eq "a literal beginning with a closing bracket is preceded by no space" ~show:Fun.id "⦃p]] q⦄"
        (print "p ∧ q");
      check_eq "a literal beginning with the symbol that opens the pattern closes it unspaced" ~show:Fun.id
        "|x|_[p]" (print "sized_value x p");
      check "reads back" (equal t "|x|_[p]" "sized_value x p");
      check_eq "a bracket literal is written against the symbol literal before it" ~show:Fun.id
        "f ∼[L] g" (print "related L f g");
      check "reads back" (equal t "f ∼[L] g" "related L f g");
      check_eq "unless the two would be read as another literal" ~show:Fun.id
        "f ≈ [L] g" (print "near L f g");
      check "reads back" (equal t "f ≈ [L] g" "near L f g"));

  run "type numerals spell chains of digit constructors" (fun () ->
      let t = theory "TypeNumerals"
        |> fun t -> execute t "data leaf = Leaf nat"
        |> fun t -> execute t "data twice α = Twice α"
        |> fun t -> execute t "data twice_more α = Twice_more α"
        |> fun t -> execute t "data sized α = Sized α"
        |> fun t -> execute t {|notation type width : n:numeral at 1001 = binary leaf twice twice_more n|}
        |> fun t -> execute t {|notation type width_one : "1" at 1001 = leaf|} in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      let parse text = Parser.parse_type syntax ~scope text in
      let options = Printer.options syntax in
      let print ?(unicode = true) ty = Printer.string_of_type_in {options with unicode} scope ty in
      check "one is its own literal" (equal_type (parse "sized 1") (parse "sized leaf"));
      check "two" (equal_type (parse "sized 2") (parse "sized (twice leaf)"));
      check "three" (equal_type (parse "sized 3") (parse "sized (twice_more leaf)"));
      check "twelve is 1100 in binary"
        (equal_type (parse "sized 12") (parse "sized (twice (twice (twice_more leaf)))"));
      check "a numeral may be written in hexadecimal" (equal_type (parse "sized 0xC") (parse "sized 12"));
      check "thirty-two is five doublings"
        (equal_type (parse "sized 32") (parse "sized (twice (twice (twice (twice (twice leaf)))))"));
      check "a numeral is an atom"
        (equal_type (parse "sized 5 → sized 6") (parse "sized (twice_more (twice leaf)) → sized (twice (twice_more leaf))"));
      refused_at "zero is not a numeral" ~at:"1:7" "found “0” [parse.expected]" (fun () -> parse "sized 0");
      refused_at "nor is a leading zero" ~at:"1:7" "a numeral has no leading zeros; write “12” [parse.numeral]" (fun () -> parse "sized 012");
      check_eq "a chain ending in the base prints as its numeral" ~show:Fun.id "sized 12"
        (print (parse "sized (twice (twice (twice_more leaf)))"));
      check_eq "the base alone keeps its literal" ~show:Fun.id "sized 1" (print (parse "sized leaf"));
      check_eq "a chain that does not end in the base does not print as one" ~show:Fun.id "sized (twice (twice_more α))"
        (print (parse "sized (twice (twice_more α))"));
      check_eq "an inner numeral prints inside" ~show:Fun.id "sized 6 → sized 7"
        (print (parse "sized 6 → sized 7"));
      check_eq "and prints in ASCII" ~show:Fun.id "sized 12"
        (print ~unicode:false (parse "sized 12"));
      let big = "340282366920938463463374607431768211457" in
      check_eq "a numeral beyond machine integers round-trips" ~show:Fun.id ("sized " ^ big) (print (parse ("sized " ^ big)));
      let hundreds = String.concat "" (List.init 12 (fun _ -> "1234567890123456789012345678901234567890")) in
      check_eq "a numeral of hundreds of digits round-trips" ~show:Fun.id ("sized " ^ hundreds) (print (parse ("sized " ^ hundreds)));
      check_eq "a power of two round-trips" ~show:Fun.id "sized 65536" (print (parse "sized 65536"));
      check "a mismatch between numerals is reported in numerals"
        (match Theory.parse_term t "(a : sized 12) = (b : sized 6)" with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} -> Check.contains message "sized 12" && Check.contains message "sized 6");
      let make name arguments = Kernel.make_type (Theory.signature t) ("TypeNumerals." ^ name, arguments) in
      let sixteen_doublings = List.fold_left (fun ty () -> make "twice" [ty]) (make "leaf" []) (List.init 16 (fun _ -> ())) in
      check "a power of two is the base under that many doublings"
        (equal_type (parse "sized 65536") (make "sized" [sixteen_doublings]));
      (* A type of the same shape as [sized 12] is printed as its numeral only where the notation is in scope. *)
      let unopened = theory "Unopened" |> fun t -> execute t "data leaf = Leaf nat" in
      refused_at "a theory without the notation reads no numeral" ~at:"1:6" "found “12” [parse.expected]"
        (fun () -> Parser.parse_type (Theory.syntax unopened) ~scope:(Theory.scope unopened) "leaf 12"));

  run "type numerals are scoped to their namespace and to open" (fun () ->
      let declared = theory "Declaring"
        |> fun t -> execute t "data leaf = Leaf nat"
        |> fun t -> execute t "data twice α = Twice α"
        |> fun t -> execute t "data twice_more α = Twice_more α"
        |> fun t -> execute t "data sized α = Sized α"
        |> fun t -> execute t "namespace Widths where"
        |> fun t -> execute t {|notation type width : n:numeral at 1001 = binary leaf twice twice_more n|}
        |> fun t -> execute t "end" in
      let parse t text = Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) text in
      let reads t text = match parse t text with _ -> true | exception Refusal.Refused _ -> false in
      check "the declaration is not visible outside its namespace" (not (reads declared "sized 12"));
      let opened = execute declared "open Declaring.Widths" in
      check "open brings it into scope"
        (equal_type (parse opened "sized 12") (parse opened "sized (twice (twice (twice_more leaf)))"));
      let printed t ty = Printer.string_of_type_in (Printer.options (Theory.syntax t)) (Theory.scope t) ty in
      let ty = parse opened "sized 12" in
      check_eq "and into printing" ~show:Fun.id "sized 12" (printed opened ty);
      check_eq "which is off again outside" ~show:Fun.id "sized (twice (twice (twice_more leaf)))" (printed declared ty);
      let inside = declared |> fun t -> execute t "namespace Widths where" in
      check "the namespace itself reads it" (reads inside "sized 12"));

  run "type numerals reject what they cannot mean" (fun () ->
      let t = theory "BadTypeNumerals"
        |> fun t -> execute t "data leaf = Leaf nat"
        |> fun t -> execute t "data twice α = Twice α"
        |> fun t -> execute t "data pair_type α β = Pair_type α β" in
      refused_at "the base must be nullary" ~at:"1:48"
        "type constructor BadTypeNumerals.twice takes 1 argument, but the base of a numeral needs 0 [notation.invalid]" (fun () ->
          execute t {|notation type bad : n:numeral at 1001 = binary twice twice twice n|});
      refused_at "a digit constructor must be unary" ~at:"1:59"
        "type constructor BadTypeNumerals.pair_type takes 2 arguments, but a digit needs 1 [notation.invalid]" (fun () ->
          execute t {|notation type bad : n:numeral at 1001 = binary leaf twice pair_type n|});
      refused_at "constructors are resolved" ~at:"1:59" "unknown type constructor missing [notation.invalid]" (fun () ->
          execute t {|notation type bad : n:numeral at 1001 = binary leaf twice missing n|});
      refused_at "the numeral must be used" ~at:"1:25" "notation BadTypeNumerals.bad: unused slot n [notation.invalid]" (fun () ->
          execute t {|notation type bad : "b" n:numeral at 1001 = leaf|}));

  run "syntax categories translate declaratively and print by inversion" (fun () ->
      let t = theory "Tuples"
        |> fun t -> execute t "data duo α β = Duo α β"
        |> fun t -> execute t {|syntax last_component : tuple_rest ::= x:0|}
        |> fun t -> execute t {|syntax more_components : tuple_rest ::= x:0 "," rest:tuple_rest|}
        |> fun t -> execute t {|notation tuple : "⟨" x:0 "," rest:tuple_rest "⟩" at 1001
  where tuple x (last_component y) = Duo x y
      | tuple x (more_components y rest) = Duo x (tuple y rest)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a pair" (equal t "⟨a, b⟩" "Duo a b");
      check "a triple nests to the right" (equal t "⟨a, b, c⟩" "Duo a (Duo b c)");
      check "components are ordinary terms" (equal t "⟨a ∧ b, ⟨c, d⟩, e⟩" "Duo (a ∧ b) (Duo (Duo c d) e)");
      check_eq "a pair prints as one" ~show:Fun.id "⟨p, q⟩" (print "Duo p q");
      check_eq "a nested pair prints as a triple" ~show:Fun.id "⟨p, q, r⟩" (print "Duo p (Duo q r)");
      refused_at "a translation must cover every production" ~at:"1:10" "no equation translates Tuples.more_components [notation.invalid]" (fun () -> execute t {|notation partial : "⟪" x:0 "," rest:tuple_rest "⟫" at 1001
  where partial x (last_component y) = Duo x y|});
      refused_at "a translation calls itself only on smaller syntax" ~at:"2:26" "a translation calls itself only on syntax its equation took apart [notation.invalid]" (fun () -> execute t {|notation looping : "⟪" x:0 "," rest:tuple_rest "⟫" at 1001
  where looping x rest = Duo x (looping x rest)|});
      refused_at "syntax is not a term" ~at:"2:25" "syntax rest is used as a term [notation.invalid]" (fun () -> execute t {|notation misuse : "⟪" x:0 "," rest:tuple_rest "⟫" at 1001
  where misuse x rest = Duo x rest|});
      refused_at "an unknown category is rejected" ~at:"1:39" "unknown syntax category missing [notation.invalid]" (fun () -> execute t {|syntax orphan : nowhere ::= x:0 "," y:missing|});
      let t = execute t {|syntax angled : bracketed ::= "⦉" x:50 "⦊"|}
        |> fun t -> execute t {|notation bracket : "⟦" b:bracketed "⟧" at 1001 where bracket (angled x) = x|} in
      check "a production slot may read at a precedence no notation uses" (equal t "⟦⦉a⦊⟧" "a");
      check "and later reading in its scope is unaffected" (equal t "⟨a ∧ b, c⟩" "Duo (a ∧ b) c"));

  run "the most specific translation equation prints" (fun () ->
      let t = theory "Punning"
        |> fun t -> execute t "data duo α β = Duo α β"
        |> fun t -> execute t {|syntax labelled : entries ::= label:1001 "↦" value:1001|}
        |> fun t -> execute t {|syntax punned : entries ::= label:1001|}
        |> fun t -> execute t {|syntax more_labelled : entries ::= earlier:entries "," label:1001 "↦" value:1001|}
        |> fun t -> execute t {|syntax more_punned : entries ::= earlier:entries "," label:1001|}
        |> fun t -> execute t {|notation record : "⟪" es:entries "⟫" at 1001
  where record (labelled l v) = Duo l v
      | record (punned l) = Duo l l
      | record (more_labelled earlier l v) = Duo (record earlier) (Duo l v)
      | record (more_punned earlier l) = Duo (record earlier) (Duo l l)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "the punned entry reads as its expansion" (equal t "⟪p⟫" "Duo p p");
      check_eq "a pun prints punned, though the general entry also inverts" ~show:Fun.id "⟪p⟫" (print "Duo p p");
      check_eq "a general entry prints in full" ~show:Fun.id "⟪p ↦ q⟫" (print "Duo p q");
      check_eq "each entry of a sequence prints by its own most specific equation" ~show:Fun.id "⟪p ↦ q, r⟫"
        (print "Duo (Duo p q) (Duo r r)");
      check "and the display reads back" (equal t "⟪p ↦ q, r⟫" "Duo (Duo p q) (Duo r r)"));

  run "a bundle may read a juxtaposition of slots as its own application" (fun () ->
      let t = theory "Juxtaposed"
        |> fun t -> execute t "data expr = Leaf prop | Call expr expr"
        |> fun t -> execute t {|syntax only_argument : arguments ::= e:1001|}
        |> fun t -> execute t {|syntax more_argument : arguments ::= earlier:arguments e:1001|} in
      let call = {|notation call : f:1001 args:arguments at 999
    where call f (only_argument e) = Call f e
        | call f (more_argument earlier e) = Call (call f earlier) e|} in
      refused_reporting "a juxtaposition is no atom, or g a b would also read g (a b)"
        "a juxtaposition of slots reads below application, at a precedence under 1000"
        (fun () -> execute t {|notation atomic : f:1001 args:arguments at 1001 where atomic f (only_argument e) = Call f e
        | atomic f (more_argument earlier e) = Call (atomic f earlier) e|});
      refused_reporting "nor is a juxtaposition of term slots alone"
        "a pattern needs a literal token, a numeral, a character or a string, or two slots, one of them a category's"
        (fun () -> execute t {|syntax only_operand : operand ::= e:1001|}
                   |> fun t -> execute t {|notation pair : f:1001 e:1001 at 999 where pair f e = Call f e|});
      refused_with "juxtaposition already means application outside a bundle"
        "notation Juxtaposed.call: a juxtaposition of slots is declared in a bundle, and read only where the bundle is included"
        (fun () -> execute t call);
      let source = Source.make ~uri:"file:///Juxtaposed.grd" ~version:0
          ("theory Juxtaposed where\n\nbundle CallNotation where\n  " ^ call ^ "\nend\n" ^ {|
context includes CallNotation where
  lemma called:
    fixes f x y : expr
    shows f x y = Call (Call f x) y
    by simp
end
|}) in
      let t = match parse_theory source |> success |> Theory_document.check t with
        | Ok checked ->
            let report = Graded.Statement_round_trip.check checked in
            check "the statement in the bundle's scope is examined" (report.theorems >= 1);
            check_eq "and displays as a call that reads back" ~show:(String.concat "; ") [] report.failures;
            checked.theory
        | Error diagnostic -> failwith (Diagnostic.to_string diagnostic) in
      let read t text = Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t)
          (Source.whole (Source.make ~uri:"file:///Juxtaposed.grd" ~version:0 text)) in
      check "without the bundle, an expression is not a function"
        (Result.is_error (read t "(f : expr) x"));
      let t = execute t "include CallNotation" in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "with it, juxtaposed expressions are a call" (equal t "(f : expr) x y" "Call (Call f x) y");
      check "a function is still applied" (equal t "Leaf p" "Leaf p");
      check "arguments are atoms" (equal t "(f : expr) (Leaf p) y" "Call (Call f (Leaf p)) y");
      check "a long call reads" (equal t "(f : expr) a b c d e g h" "Call (Call (Call (Call (Call (Call (Call f a) b) c) d) e) g) h");
      check_eq "a call prints juxtaposed, its operands parenthesised as atoms" ~show:Fun.id "(Leaf p) (Leaf q) (Leaf r)"
        (print "Call (Call (Leaf p) (Leaf q)) (Leaf r)");
      check "and reads back" (equal t "(Leaf p) (Leaf q) (Leaf r)" "Call (Call (Leaf p) (Leaf q)) (Leaf r)");
      check_eq "a nested call is parenthesised as an argument" ~show:Fun.id "(Leaf p) ((Leaf q) (Leaf r))"
        (print "Call (Leaf p) (Call (Leaf q) (Leaf r))");
      check_eq "where the variables' types are not otherwise fixed, the display fixes them" ~show:Fun.id
        "(f:expr) (x:expr) (y:expr)" (print "Call (Call f x) y");
      (match read t "f x" with
       | Ok _ -> check "untyped juxtaposition is both an application and a call" false
       | Error diagnostic -> check "so it is ambiguous" (diagnostic.code = Diagnostic.Elaboration_ambiguous)));

  run "a glued literal reads against the glued literal before it" (fun () ->
      let t = theory "Fields"
        |> fun t -> execute t "data record = Record prop | Compare"
        |> fun t -> execute t {|notation hash_field : e:1001 glued "." glued "hash" at 1001 = Record e|}
        |> fun t -> execute t {|notation compare_value : "E" glued "." glued "compare" at 1001 = Compare|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a field after an operand" (equal t "p.hash" "Record p");
      check "a field after a parenthesised operand" (equal t "(p ∧ q).hash" "Record (p ∧ q)");
      check "a value of a capitalised module" (equal t "E.compare" "Compare");
      check_eq "a field prints glued" ~show:Fun.id "p.hash" (print "Record p");
      check_eq "and so does the value" ~show:Fun.id "E.compare" (print "Compare");
      refused_reporting "a name apart from its dot is refused for where it stands"
        "found “compare”, which is read here only written against the item before it"
        (fun () -> Theory.parse_term t "E. compare"));

  run "a glued symbol is written against the operand after it" (fun () ->
      let t = theory "Sends"
        |> fun t -> execute t "data message = Send prop prop | Located prop prop"
        |> fun t -> execute t {|notation send : e:1001 glued "#" m:1001 at 1001 = Send e m|}
        |> fun t -> execute t {|notation located : "loc" glued "@" l:1001 e:1001 at 1001 = Located l e|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check_eq "a call is written solid" ~show:Fun.id "p#q" (print "Send p q");
      check_eq "and so is a location after a word" ~show:Fun.id "loc@p q" (print "Located p q");
      check_eq "a parenthesised operand too" ~show:Fun.id "p#(q ∧ r)" (print "Send p (q ∧ r)");
      check "each reads back" (equal t "p#q" "Send p q" && equal t "loc@p q" "Located p q" && equal t "p#(q ∧ r)" "Send p (q ∧ r)"));

  run "a symbol after a list's earlier elements heads the next element" (fun () ->
      let t = theory "Labels"
        |> fun t -> execute t "data labels_value = One prop | More labels_value prop prop"
        |> fun t -> execute t {|syntax only_label : labels ::= "~" l:1001|}
        |> fun t -> execute t {|syntax more_label : labels ::= earlier:labels "~" l:1001 glued ":" e:1001|}
        |> fun t -> execute t {|syntax more_plain : labels ::= earlier:labels "," e:1001|}
        |> fun t -> execute t {|notation tagged : "TAGS" ls:labels at 1001
  where tagged (only_label l) = One l
      | tagged (more_label earlier l e) = More (tagged earlier) l e
      | tagged (more_plain earlier e) = More (tagged earlier) e e|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check_eq "every label is written against its name" ~show:Fun.id "TAGS ~p ~q:r ~s:t"
        (print "More (More (One p) q r) s t");
      check_eq "a separator still precedes a space" ~show:Fun.id "TAGS ~p, q" (print "More (One p) q q");
      check "it reads back" (equal t "TAGS ~p ~q:r ~s:t" "More (More (One p) q r) s t"));

  run "recursive translations decrease the whole category argument vector" (fun () ->
      let t = theory "TranslationBounds"
        |> fun t -> execute t {|syntax zero : tree ::= "Z"|}
        |> fun t -> execute t {|syntax step : tree ::= "S" child:tree|} in
      refused_reporting "a child cannot justify duplicating another recursive argument"
        "a translation calls itself only on syntax its equation took apart"
        (fun () -> execute t {|notation loop : "LOOP" a:tree ";" b:tree ";" c:tree at 1001
  where loop (zero) y z = ⊤ | loop (step x) y z = ¬(loop y y x)|});
      let t = execute t {|notation descend : "DOWN" a:tree ";" b:tree at 1001
  where descend (zero) y = ⊤ | descend (step x) y = ¬(descend x y)|} in
      check "unchanged later arguments remain valid"
        (equal t "DOWN S S Z; S Z" "¬¬⊤");
      let exploding = execute t {|notation explode : "EXPLODE" a:tree at 1001
  where explode (zero) = ⊤ | explode (step x) = (explode x) ∧ (explode x)|} in
      let input = Source.whole (Source.make ~uri:"translation:work" ~version:0
          ("EXPLODE " ^ String.concat "" (List.init 17 (fun _ -> "S ")) ^ "Z")) in
      rejected "duplicated recursive translations are bounded before allocation"
        ~code:"parse.resource" ~message:"notation translation exceeds its work limit of 100000 nodes"
        (Math_syntax.parse (Notation.in_scope (Theory.scope exploding) (Theory.syntax exploding).notation)
           Math_syntax.Term input);
      (* Structured clients cannot be trusted to have run the source reader's
         termination check. Expansion must still return a bounded diagnostic. *)
      let raw = Mixfix.make ~name:(Ident.of_string "TranslationBounds.raw")
          ~pattern:[Literal ["RAW"]; Category ("a", "TranslationBounds.tree")]
          ~precedence:1001
          ~expansion:(Equations [{arguments = [Variable "x"];
            body = Application (Constant "~", Call ("TranslationBounds.raw", [Parameter "x"]))}]) () in
      let notation = Notation.add_mixfix (Theory.syntax t).notation raw |> Notation.in_scope (Theory.scope t) in
      let input = Source.whole (Source.make ~uri:"translation:cycle" ~version:0 "RAW Z") in
      rejected "structured recursive translations are bounded during decoding"
        ~code:"parse.resource" ~message:"notation translation nests more than 512 calls"
        (Math_syntax.parse notation Math_syntax.Term input));

  run "keyword constructs survive the outer splitters" (fun () ->
      let source = Source.make ~uri:"file:///Keywords.grd" ~version:0 {|
theory Keywords where

notation conditional : "if" c:0 "then" a:0 "else" b:0 at 0 = (c ⇒ a) ∧ (¬c ⇒ b)

lemma chosen:
  assumes c
    shows if c then c else ⊥
proof -
  have if c then ⊤ else ⊥ if c
    using that
    by iprover
  with assms show ?thesis
    by iprover
qed

lemma nested:
  shows (if p then (if q then p else p) else ⊤) ⇒ ⊤
by iprover


|} in
      (match parse_theory source |> success |> Theory_document.check (theory "Keywords") with
       | Ok checked ->
           check "a conditional reads" (equal checked.theory "if p then q else r" "(p ⇒ q) ∧ (¬p ⇒ r)");
           check "nested conditionals read" (equal checked.theory "if p then if q then r else s else t"
                                               "(p ⇒ ((q ⇒ r) ∧ (¬q ⇒ s))) ∧ (¬p ⇒ t)")
       | Error diagnostic -> check ("keyword constructs: " ^ Diagnostic.to_string diagnostic) false));

  run "local definitions are term constructs beside the let proof step" (fun () ->
      let source = Source.make ~uri:"file:///Locals.grd" ~version:0 {|
theory Locals where

def let_in : α → (α → β) → β where
  let_in value body = body value

notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)

data duo α β = Duo α β

fun split : (α → β → γ) → duo α β → γ where
  split f (Duo a b) = f a b

syntax duo_pattern : binder ::= "⟨" binder a "," binder b "⟩" binding body = split (λa b. body)

lemma inside_claims:
  shows let p = ⊤ in p
proof
  let ?q = let r = ⊤ in r
  have let s = ⊤ in let t = s in t
    by (simp add: let_in.def)
  show ?thesis
    by (simp add: let_in.def)
qed


|} in
      match parse_theory source |> success |> Theory_document.check (theory "Locals") with
      | Error diagnostic -> check ("local definitions: " ^ Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let t = checked.theory in
          let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
          check "a local definition reads" (equal t "let x = a in f x" "let_in a (λx. f x)");
          check "the bound name scopes over the body only"
            (equal t "let x = x in f x" "let_in x (λy. f y)");
          check "local definitions nest" (equal t "let x = a in let y = f x in g x y" "let_in a (λx. let_in (f x) (λy. g x y))");
          check "a pattern takes the value apart" (equal t "let ⟨a, b⟩ = p in a ∧ b" "let_in p (split (λa b. a ∧ b))");
          refused_at "in is a keyword while the notation is in scope" ~at:"1:2" "found “in” [parse.expected]" (fun () -> Theory.parse_term t "λin. in");
          check_eq "a local definition prints as one" ~show:Fun.id "let x = a in f x" (print "let_in a (λx. f x)");
          check_eq "nested local definitions print nested" ~show:Fun.id
            "let x = a in let y = f x in g x y" (print "let_in a (λx. let_in (f x) (λy. g x y))");
          check_eq "a pattern prints in a local definition" ~show:Fun.id
            "let ⟨a, b⟩ = p in a ∧ b" (print "let_in p (split (λa b. a ∧ b))"));

  run "a local definition and a binding notation share the let keyword" (fun () ->
      let source = Source.make ~uri:"file:///Bindings.grd" ~version:0 {|
theory Bindings where

def let_in : α → (α → β) → β where
  let_in value body = body value

notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)

def bind : (α → prop) → (α → β → prop) → β → prop where
  bind p f y = ∃x. p x ∧ f x y

notation binding : "let" binder x over body "←" p:1 "in" body:0 at 0 = bind p (λx. body)

data duo α β = Duo α β

fun split : (α → β → γ) → duo α β → γ where
  split f (Duo a b) = f a b

syntax duo_pattern : binder ::= "⟨" binder a "," binder b "⟩" binding body = split (λa b. body)

def double : (α → α → α) → α → α where
  double f x = (let y = f x x in y)

|} in
      match parse_theory source |> success |> Theory_document.check (theory "Bindings") with
      | Error diagnostic -> check ("bindings: " ^ Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let t = checked.theory in
          check "a local definition reads" (equal t "let x = a in f x" "let_in a (λx. f x)");
          check "a binding reads" (equal t "let x ← p in f x" "bind p (λx. f x)");
          check "a binding inside a local definition reads"
            (equal t "let x = a in let y ← p in f x y" "let_in a (λx. bind p (λy. f x y))");
          check "a local definition inside a binding reads"
            (equal t "let y ← p in let x = a in f x y" "bind p (λy. let_in a (λx. f x y))");
          check "a pattern local definition reads" (equal t "let ⟨a, b⟩ = q in a ∧ b" "let_in q (split (λa b. a ∧ b))");
          check "a pattern binding reads" (equal t "let ⟨a, b⟩ ← q in f a b" "bind q (split (λa b. f a b))");
          check "an ascribed local definition reads" (equal t "let x : prop = a in x" "let_in a (λx : prop. x)");
          check "an ascribed binding reads" (equal t "let x : prop ← p in f x" "bind p (λx : prop. f x)");
          refused_at "a let with neither keyword names both" ~at:"1:7" "expected “:”, “=” or “←”, found “in” [parse.expected]"
            (fun () -> Theory.parse_term t "let x in f x"));

  run "a local definition out of scope beside a binding notation is named" (fun () ->
      let read name =
        let text = match Theory_name.to_string name with
          | "Locals" -> {|theory Locals where

def let_in : α → (α → β) → β where
  let_in value body = body value

notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)
|}
          | "Monad" -> {|theory Monad where

open import Locals

def bind : (α → prop) → (α → β → prop) → β → prop where
  bind p f y = ∃x. p x ∧ f x y

notation binding : "let" binder x over body "←" p:1 "in" body:0 at 0 = bind p (λx. body)
|}
          | "Both" -> {|theory Both where

open import Locals
open import Monad

def double : (α → α → α) → α → α where
  double f x = (let y = f x x in y)

def twice : (α → prop) → (α → α → prop) → α → prop where
  twice p f = (let x ← p in let y = x in f y)
|}
          | "Missing" -> {|theory Missing where

open import Monad

def double : (α → α → α) → α → α where
  double f x = (let y = f x x in y)
|}
          | _ -> "" in
        if text = "" then Error "no source" else
          Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
      let loader = Theory_loader.create base in
      let loader, _ = Theory_loader.load ~jobs:1 loader ~read (Theory_name.of_string "Both") |> success in
      match Theory_loader.load ~jobs:1 loader ~read (Theory_name.of_string "Missing") with
      | Ok _ -> check "a local definition without its notation should not read" false
      | Error diagnostic ->
          check ("the visible notation's keyword is expected: " ^ diagnostic.message)
            (Text.contains diagnostic.message "expected “:” or “←”, found “=”");
          check ("the owner of the local definition is named: " ^ diagnostic.message)
            (Text.contains diagnostic.message
               "; the notation Locals.let_binding, written with “let”, “=” and “in”, is not in scope here: open import Locals"));

  run "a local definition with no let notation in scope fails at its let" (fun () ->
      let read name =
        let text = match Theory_name.to_string name with
          | "Locals" -> {|theory Locals where

def let_in : α → (α → β) → β where
  let_in value body = body value

notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)
|}
          | "Colours" -> {|theory Colours where

import Locals

data colour = Red | Green | Blend colour colour

|}
          | "Missing" -> {|theory Missing where

open import Colours

def swap : colour → colour where
  swap c = (let d = c in
    case d of Red ⇒ Green | Green ⇒ Red)
|}
          | _ -> "" in
        if text = "" then Error "no source" else
          Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
      match Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (Theory_name.of_string "Missing") with
      | Ok _ -> check "a local definition without its notation should not read" false
      | Error diagnostic ->
          let position = Source.position diagnostic.primary.source diagnostic.primary.start in
          check_eq "the failure is at the let, not where the misreading gives out" ~show:Fun.id "6:13 let"
            (Printf.sprintf "%d:%d %s" (position.line + 1) (position.character + 1) (Source.slice diagnostic.primary));
          check_eq "the notation and its owner are named" ~show:Fun.id
            "“let” begins no notation in scope; the notation Locals.let_binding, written with “let”, “=” and “in”, \
             is not in scope here: open import Locals" diagnostic.message;
          check "the parse error is related at the case"
            (List.exists (fun (related : Diagnostic.related) -> Source.slice related.range = "of"
                           && Text.contains related.message "found “of”") diagnostic.related));

  (* A symbol of several characters out of scope is read as shorter ones,
     as [x <? y] is read as [x < ?y] where only [<] is in scope; the failure,
     at an abbreviation [?y] that no proof binds, names the notation. *)
  run "a symbol out of scope read as shorter ones names its notation" (fun () ->
      let read body name =
        let text = match Theory_name.to_string name with
          | "Less" -> {|theory Less where

def below : nat → nat → prop where
  below x y = (x = y)

notation less : infix "<" at 6 = below
|}
          | "Tests" -> {|theory Tests where

data flag = Up | Down nat

def compare_less : nat → nat → flag where
  compare_less x y = Up

notation strict_comparison_test : infix "<?" at 6 = compare_less
|}
          | "Flags" -> "theory Flags where\n\nimport Tests\n"
          | "Missing" -> "theory Missing where\n\nopen import Flags\nopen import Less\n\n" ^ body
          | _ -> "" in
        if text = "" then Error "no source" else
          Ok (Source.make ~uri:("memory:///" ^ Theory_name.to_string name ^ ".grd") ~version:0 text) in
      let note = "the notation Tests.strict_comparison_test, written with “<?”, is not in scope here: open import Tests" in
      let names ?(abbreviation = true) place body =
        match Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read:(read body) (Theory_name.of_string "Missing") with
        | Ok _ -> check (place ^ ": the text should not elaborate") false
        | Error diagnostic ->
            if abbreviation then
              check (place ^ ": the abbreviation is reported: " ^ diagnostic.message)
                (Text.contains diagnostic.message "no term abbreviation ?y");
            check (place ^ ": the notation and its owner are named: " ^ diagnostic.message)
              (Text.contains diagnostic.message note) in
      names "in a statement" {|lemma tested:
  fixes x y : nat
  shows Up = (x <? y)
by rule
|};
      names "in a statement that then fails to parse" ~abbreviation:false {|lemma tested:
  fixes x y : nat
  shows x <? y = Up
by rule
|};
      names "in a method's argument" {|lemma kept:
  fixes x y : nat
  shows x = x
by (cases (x <? y)) (rule refl)
|});

  run "a failure is not laid on notation that reads, nor on another fragment's" (fun () ->
      let failure body =
        let source text = Ok (Source.make ~uri:"memory:///Uses.grd" ~version:0 text) in
        let read name = match Theory_name.to_string name with
          | "Locals" -> source {|theory Locals where

def let_in : α → (α → β) → β where
  let_in value body = body value

def pair_or : prop → prop → prop where
  pair_or p q = (p ∨ q)

notation let_binding : "let" binder x over body "=" value:0 "in" body:0 at 0 = let_in value (λx. body)
notation either : "Σ" p:60 "entry" q:60 at 60 = pair_or p q
|}
          | "Uses" -> source ({|theory Uses where

import Locals

def itself : prop → prop where
  itself p = p

notation alone : "Σ" p:60 at 60 = itself p

|} ^ body)
          | _ -> Error "no source" in
        match Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (Theory_name.of_string "Uses") with
        | Ok _ -> "read"
        | Error diagnostic ->
            let position = Source.position diagnostic.primary.source diagnostic.primary.start in
            Printf.sprintf "line %d, %s" (position.line - 8)
              (if String.starts_with ~prefix:"expected " diagnostic.message then Source.slice diagnostic.primary else diagnostic.message) in
      let fails what expected body = check_eq what ~show:Fun.id expected (failure body) in
      (* [Σ] and [entry] are the literals of a notation out of scope, but
         [Σ] begins one in scope, which read it. *)
      fails "a method's error stays in the method" "line 3, ]"
        "lemma entries: fixes p : prop assumes entry: Σ p shows\n  Σ p\nby (rule entry; simp add: ])\n";
      fails "a term's error stays at the term" "line 2, ∨"
        "lemma entries: fixes p entry : prop shows (Σ p ∨\n  entry ∨ ∨) by simp\n";
      (* [let] and [=] are a proof step's own, and [in] a variable. *)
      fails "a step's words are not read with a later term's" "line 5, ∨"
        "lemma steps: fixes p in : prop shows p ⇒ p\nproof -\n  let ?q = p\n  have in ⇒ in by blast\n  show ?q ∨ ∨ p by blast\nqed\n");

  run "case expressions elaborate through the derived eliminator" (fun () ->
      let source = Source.make ~uri:"file:///Shapes.grd" ~version:0 {|
theory Shapes where

data shape = Dot | Line nat | Box nat nat

lemma total:
  shows case s of Dot ⇒ ⊤ | _ ⇒ ⊤
by (cases s) auto


|} in
      match parse_theory source |> success |> Theory_document.check (theory "Shapes") with
      | Error diagnostic -> check ("case expressions: " ^ Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let t = checked.theory in
          let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
          let full = "shape.case a (λn. f n) (λm n. g m n) s" in
          check "arms in constructor order" (equal t "case s of Dot ⇒ a | Line n ⇒ f n | Box m n ⇒ g m n" full);
          check "arms in any order" (equal t "case s of Box m n ⇒ g m n | Dot ⇒ a | Line n ⇒ f n" full);
          check "a wildcard covers the rest" (equal t "case s of Dot ⇒ a | _ ⇒ b" "shape.case a (λx. b) (λx y. b) s");
          refused_at "a missing arm is rejected" ~at:"1:1" "match: the case expression does not cover (Box n n') [elaboration.failed]" (fun () -> Theory.parse_term t "case s of Dot ⇒ a | Line n ⇒ f n");
          refused_at "a repeated arm is rejected" ~at:"1:1" "match: clause 2 is unreachable [elaboration.failed]" (fun () -> Theory.parse_term t "case s of Dot ⇒ a | Dot ⇒ a | _ ⇒ a");
          refused_at "a nested case expression is refused where it is written" ~at:"1:17"
            "match: clause 2 is unreachable [elaboration.failed]"
            (fun () -> Theory.parse_term t "case s of Dot ⇒ (case t of Dot ⇒ a | Dot ⇒ a | _ ⇒ a) | _ ⇒ a");
          refused_at "a wrong number of fields is rejected" ~at:"1:1" "match: constructor has the wrong number of fields [elaboration.failed]" (fun () -> Theory.parse_term t "case s of Line ⇒ a | _ ⇒ a");
          check_eq "the combinator prints as a case expression" ~show:Fun.id
            "case s of Dot ⇒ a | Line n ⇒ f n | Box m n ⇒ g m n" (print full);
          check_eq "a nested case in an earlier arm is parenthesised" ~show:Fun.id
            "case s of Dot ⇒ (case t of Dot ⇒ a | _ ⇒ b) | _ ⇒ a"
            (print "case s of Dot ⇒ (case t of Dot ⇒ a | _ ⇒ b) | Line n ⇒ a | Box m n ⇒ a"));

  run "an arm's pattern cannot contain its arrow" (fun () ->
      let source = Source.make ~uri:"file:///Digits.grd" ~version:0 {|
theory Digits where

data digit = D0 | D1 | D2 | D3 | D4 | D5 | D6 | D7 | D8

data chain = End | Link digit chain

notation link : infixr "⊲" at 7 = Link


|} in
      (* The case analysis of an enumeration, which the synthetic prelude's
         numerals number. *)
      let digits = Theory.import ~name:(Theory_name.of_string "Digits") (Numeral_prelude.over base) [] in
      match parse_theory source |> success |> Theory_document.check digits with
      | Error diagnostic -> check ("case arms: " ^ Diagnostic.to_string diagnostic) false
      | Ok checked ->
          let t = checked.theory in
          let arms = List.init 9 (fun index -> Printf.sprintf "D%d ⇒ p ⇒ q ⇒ r" index) in
          check "arms whose bodies are implications read one way each"
            (equal t ("case d of " ^ String.concat " | " arms)
               ("digit.case" ^ String.concat "" (List.init 9 (fun _ -> " (p ⇒ q ⇒ r)")) ^ " d"));
          check "a pattern is read at an infix constructor"
            (equal t "case c of End ⇒ p ⇒ q | d ⊲ rest ⇒ p ⇒ d = D0" "chain.case (p ⇒ q) (λd rest. p ⇒ d = D0) c"));

  run "pattern binders abstract through declared templates" (fun () ->
      let t = theory "Patterns"
        |> fun t -> execute t "data duo α β = Duo α β"
        |> fun t -> execute t {|fun split : (α → β → γ) → duo α β → γ where split f (Duo a b) = f a b|}
        |> fun t -> execute t {|syntax duo_pattern : binder ::= "⟨" binder a "," binder b "⟩" binding body = split (λa b. body)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a pattern abstraction" (equal t "λ⟨a, b⟩. a ∧ b" "split (λa b. a ∧ b)");
      check "nested patterns" (equal t "λ⟨⟨a, b⟩, c⟩. a ∧ b ∧ c" "split (split (λa b c. a ∧ b ∧ c))");
      check "typed components" (equal t "λ⟨a : prop, b⟩. a ∧ b" "split (λ(a : prop) b. a ∧ b)");
      check "a quantifier over a pattern" (equal t "∀⟨a, b⟩. a ∧ b" "(∀) (split (λa b. a ∧ b))");
      check_eq "a pattern abstraction prints as one" ~show:Fun.id "λ⟨a, b⟩. a ∧ b" (print "split (λa b. a ∧ b)");
      check_eq "a nested pattern prints nested" ~show:Fun.id "λ⟨⟨a, b⟩, c⟩. a ∧ b ∧ c" (print "split (split (λa b c. a ∧ b ∧ c))");
      check_eq "a quantifier prints its pattern" ~show:Fun.id "∀⟨a, b⟩. a ∧ b" (print "(∀) (split (λa b. a ∧ b))");
      let bounded = execute t {|notation bounded : "∀" binders x over body "∈" s:7 "." body:0 at 0 = ∀x. x = s ⇒ body|} in
      check "a template refers to a variable bound by a notation's binder"
        (equal bounded "∀a ∈ s. a" "∀a. a = s ⇒ a");
      check "a template refers to a pattern through a variable the pattern takes apart"
        (equal bounded "∀⟨a, b⟩ ∈ s. a ∧ b" "∀p. (split (λa b. p = s ⇒ a ∧ b)) p");
      check "patterns and variables mix in one binder list"
        (equal bounded "∀c ⟨a, b⟩ ∈ s. a ∧ c = c" "∀c. c = s ⇒ (∀p. (split (λa b. p = s ⇒ a ∧ c = c)) p)"));

  run "a category of patterns makes a pattern binder n-ary" (fun () ->
      let t = theory "Rows"
        |> fun t -> execute t "data duo α β = Duo α β"
        |> fun t -> execute t {|fun split : (α → β → γ) → duo α β → γ where split f (Duo a b) = f a b|}
        |> fun t -> execute t {|syntax last_entry : entries ::= binder a binding body = λa. body|}
        |> fun t -> execute t {|syntax more_entries : entries ::= binder a "," rest:entries binding body = split (λa rest. body)|}
        |> fun t -> execute t {|syntax row_pattern : binder ::= "⟨" binder a "," rest:entries "⟩" binding body = split (λa rest. body)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "a pair" (equal t "λ⟨a, b⟩. a ∧ b" "split (λa b. a ∧ b)");
      check "a triple nests to the right" (equal t "λ⟨a, b, c⟩. a ∧ b ∧ c" "split (λa. split (λb c. a ∧ b ∧ c))");
      check "as the pair of a pair does" (equal t "λ⟨a, ⟨b, c⟩⟩. a ∧ b ∧ c" "split (λa. split (λb c. a ∧ b ∧ c))");
      check "a component is a pattern" (equal t "λ⟨a, ⟨b, c⟩, d⟩. a ∧ b ∧ c ∧ d" "split (λa. split (split (λb c d. a ∧ b ∧ c ∧ d)))");
      check "a component is typed" (equal t "λ⟨a, b : prop, c⟩. a ∧ b ∧ c" "split (λa. split (λ(b : prop) c. a ∧ b ∧ c))");
      check "a quantifier binds a row" (equal t "∀⟨a, b, c⟩. a ∧ b ∧ c" "(∀) (split (λa. split (λb c. a ∧ b ∧ c)))");
      check_eq "a triple prints flat" ~show:Fun.id "λ⟨a, b, c⟩. a ∧ b ∧ c" (print "split (λa. split (λb c. a ∧ b ∧ c))");
      check_eq "a pattern component prints in its place" ~show:Fun.id "λ⟨a, ⟨b, c⟩, d⟩. a ∧ b ∧ c ∧ d"
        (print "split (λa. split (split (λb c d. a ∧ b ∧ c ∧ d)))");
      check_eq "a quantifier prints its row" ~show:Fun.id "∀⟨a, b, c⟩. a ∧ b ∧ c" (print "(∀) (split (λa. split (λb c. a ∧ b ∧ c)))");
      let terms = execute t {|syntax only_component : components ::= x:0|} in
      refused_at "a category of patterns has no term productions" ~at:"1:21"
        "the productions of Rows.entries are patterns, so this one needs a binding [notation.invalid]" (fun () ->
          execute terms {|syntax term_entry : entries ::= x:0|});
      refused_at "a category of terms has no pattern productions" ~at:"1:26"
        "the productions of Rows.components are terms, so this one cannot bind [notation.invalid]" (fun () ->
          execute terms {|syntax bound_component : components ::= binder a binding body = λa. body|});
      refused_at "a pattern reads no term category" ~at:"1:46"
        "the productions of Rows.components are terms, so a pattern cannot read one [notation.invalid]" (fun () ->
          execute terms {|syntax bad_row : binder ::= "[" binder a "," rest:components "]" binding body = split (λa rest. body)|});
      refused_at "a term notation reads no pattern category" ~at:"1:34"
        "the productions of Rows.entries are patterns, so only a pattern can read one [notation.invalid]" (fun () ->
          execute terms {|notation bad_tuple : "⟪" x:0 "," rest:entries "⟫" at 1001 where bad_tuple x (last_entry y) = Duo x y|}));

  run "modes, hiding and line breaks" (fun () ->
      let t = theory "Modes"
        |> fun t -> execute t {|notation (input) typed_and : infixr "&&&&" at 4 = (∧)|}
        |> fun t -> execute t {|notation (output) shown_or : infixr "⩔" at 3 = (∨)|}
        |> fun t -> execute t {|notation both_long : "BOTH" a:0 / "AND" b:0 at 0 = a ∧ ¬b|} in
      let print t text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check "an input notation reads" (equal t "p &&&& q" "p ∧ q");
      check_eq "but does not print" ~show:Fun.id "p ∧ q" (print t "p ∧ q");
      refused_at "an output notation does not read" ~at:"1:3" "found “⩔” [parse.expected]" (fun () -> Theory.parse_term t "p ⩔ q");
      check_eq "but prints" ~show:Fun.id "p ⩔ q" (print t "p ∨ q");
      let long = "BOTH some_rather_long_proposition_name ∨ another_long_proposition_name AND yet_another_long_proposition_name" in
      check "a long display breaks only where declared"
        (let printed = print t long in
         String.contains printed '\n' && (let line = List.hd (String.split_on_char '\n' printed) in
                                          not (String.ends_with ~suffix:"AND" (String.trim line))));
      let hidden = execute t "hide notation Foundation.conjunction" in
      refused_at "hidden notation does not read" ~at:"1:3" "found “∧” [parse.expected]" (fun () -> Theory.parse_term hidden "p ∧ q");
      check "hiding does not reach an importer"
        (let importer = Theory.import ~name:(Theory_name.of_string "Importer") base [hidden] in
         equal importer "p ∧ q" "p ∧ q");
      let local = execute (execute (execute t "namespace Local where") "hide notation Foundation.conjunction") "end" in
      check "hiding ends with its namespace" (equal local "p ∧ q" "(∧) p q");
      refused_with "an unknown notation cannot be hidden" "hide notation: no notation nothing_here is in scope" (fun () -> execute t "hide notation nothing_here"));

  run "ambiguity names the competing notations" (fun () ->
      let t = theory "Competing"
        |> fun t -> execute t {|notation left_op : infixr "⊕" at 5 = (∧)|}
        |> fun t -> execute t {|notation right_op : infixr "⊕" at 5 = (∨)|} in
      let source = Source.make ~uri:"file:///Competing.grd" ~version:0 "p ⊕ q" in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) (Source.whole source) with
      | Ok _ -> check "competing notations are ambiguous" false
      | Error diagnostic ->
          let mentions part = contains diagnostic.message part in
          check "the diagnostic names both notations" (mentions "left_op" && mentions "right_op");
          check "and points at the literal for each" (List.length diagnostic.related = 2));

  run "an ambiguity says whether types or parentheses tell its readings apart" (fun () ->
      let t = theory "Overloads"
        |> fun t -> execute t {|notation left_op : infixr "⊕" at 5 = (∧)|}
        |> fun t -> execute t {|notation right_op : infixr "⊕" at 5 = (∨)|}
        |> fun t -> execute t {|notation hash_negation : "#" a:1001 at 1001 = ¬ a|}
        |> fun t -> execute t {|notation hash_conjunction : a:51 "#" b:51 at 50 = a ∧ b|} in
      let read text = Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t)
          (Source.whole (Source.make ~uri:"file:///Overloads.grd" ~version:0 text)) in
      rejected "one spelling of two meanings asks for a type, not parentheses" ~code:"elaboration.ambiguous"
        ~message:"multiple well-typed readings of overloaded notation (reading 1 reads through left_op; reading 2 reads through right_op); add a type annotation or use the underlying qualified constants"
        (read "p ⊕ q");
      rejected "readings grouped differently ask for parentheses" ~code:"elaboration.ambiguous"
        ~message:"multiple well-typed readings group the syntax differently (reading 1 reads through hash_conjunction; reading 2 reads through hash_negation); add parentheses"
        (read "p # q");
      let notation = Notation.in_scope (Theory.scope t) (Theory.syntax t).notation in
      let readings text = Math_syntax.parse notation Math_syntax.Term
          (Source.whole (Source.make ~uri:"file:///Overloads.grd" ~version:0 text)) |> success in
      check_eq "a declaration's overloaded part is not parenthesised away" ~show:Fun.id
        "ambiguous expansion, one reads through “Overloads.left_op”, another through “Overloads.right_op”; one spelling has several meanings here, so write the meaning meant without its notation"
        (Math_syntax.ambiguous "ambiguous expansion" (readings "p ⊕ q"));
      check_eq "but a regrouped one is" ~show:Fun.id
        "ambiguous expansion, one reads through “Overloads.hash_conjunction”, another through “Overloads.hash_negation”; add parentheses"
        (Math_syntax.ambiguous "ambiguous expansion" (readings "p # q")));

  run "independently overloaded operators are each settled where they occur, in linear work" (fun () ->
      let t = theory "Settled"
        |> fun t -> execute t "def pick : nat → nat → nat where pick m n = m"
        |> fun t -> execute t {|notation picked : a:10 "⊕" b:10 at 9 = pick a b|}
        |> fun t -> execute t {|notation joined : a:10 "⊕" b:10 at 9 = (∧) a b|} in
      let conjunction count piece = String.concat " ∧ " (List.init count piece) in
      let source count = conjunction count (fun index -> if index mod 2 = 0 then "Zero ⊕ Zero = Zero" else "⊤ ⊕ ⊥") in
      let meaning count = conjunction count (fun index -> if index mod 2 = 0 then "pick Zero Zero = Zero" else "(⊤ ∧ ⊥)") in
      let options = Printer.options (Theory.syntax t) in
      let round_trip count = work (fun () ->
          let term = Theory.parse_term t (source count) in
          let printed = Printer.string_of_term_in options (Theory.scope t) term in
          term, printed, Theory.parse_term t printed) in
      (* Twelve operators of two readings each are 4096 readings of the whole,
         more than the 256 trees a grammar ambiguity is ever expanded to. *)
      let (term, printed, reread), twelve = round_trip 12 in
      check "each operator reads as its operands' types say" (Kernel.alpha_equal term (Theory.parse_term t (meaning 12)));
      check ("the display keeps the overloaded notation where nothing else says it, and ∧ where it does: " ^ printed)
        (contains printed "Zero ⊕ Zero" && contains printed "⊤ ∧ ⊥" && not (contains printed "⊤ ⊕ ⊥"));
      check "and reads back" (Kernel.alpha_equal term reread);
      let _, twenty_four = round_trip 24 in
      check (Printf.sprintf "twice the operators cost about twice the work (%d units for 24 against %d for 12)" twenty_four twelve)
        (twenty_four <= 3 * twelve));

  run "a chain of nested overloaded operators is settled by its expected type" (fun () ->
      (* As in a query language: equality and conjunction of clauses spelt
         as the logic's, and a literal spelt as a number, inside a chain
         whose operators each group several ways. *)
      let t = theory "Clauses"
        |> fun t -> execute t "data positive = One | Double positive | Next positive"
        |> fun t -> execute t "data clause = Column nat | Literal positive | Equal clause clause | Both clause clause"
        |> fun t -> execute t {|notation clause_column : "col" i:1001 at 1001 = Column i|}
        |> fun t -> execute t {|notation clause_literal : n:numeral at 1001 = Literal (binary One Double Next n)|}
        |> fun t -> execute t {|notation clause_equal : infix "=" at 6 = Equal|}
        |> fun t -> execute t {|notation clause_and : infixr "AND" at 4 = Both|}
        |> fun t -> execute t {|notation logic_and : infixr "AND" at 4 = (∧)|} in
      let chain count piece = String.concat " AND " (List.init count (fun _ -> piece)) in
      let meaning count piece =
        List.fold_right (fun left right -> Printf.sprintf "Both (%s) (%s)" left right)
          (List.init (count - 1) (fun _ -> piece)) piece in
      let settled count piece written =
        let term, units = work (fun () -> Theory.parse_term t (Printf.sprintf "(%s : clause)" (chain count piece))) in
        check (Printf.sprintf "%d clauses %s read as one clause" count piece)
          (Kernel.alpha_equal term (Theory.parse_term t (meaning count written)));
        units in
      let literal = "col Zero = 3" and literal_meaning = "Equal (Column Zero) (Literal (Next One))" in
      let fifteen = settled 15 literal literal_meaning and thirty = settled 30 literal literal_meaning in
      check (Printf.sprintf "twice the clauses cost at most quadratically more work (%d units for 30 against %d for 15)" thirty fifteen)
        (thirty <= 5 * fifteen);
      ignore (settled 30 "col Zero = col (Suc Zero)" "Equal (Column Zero) (Column (Suc Zero))");
      let input = Source.whole (Source.make ~uri:"file:///Clauses.grd" ~version:0 (chain 3 "col Zero = col Zero")) in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) input with
      | Ok _ -> check "a chain whose type nothing settles is ambiguous" false
      | Error diagnostic ->
          check_eq "a chain whose type nothing settles is ambiguous" ~show:Fun.id "elaboration.ambiguous"
            (Diagnostic.code_name diagnostic.code));

  run "an ascription settles each overloaded numeral where it is written" (fun () ->
      (* As in a table keyed by positive binary numbers: a numeral is both
         the prelude's, at any type with its classes, and a chain of binary
         digits at [num]. The type an ascription or the enclosing term gives
         a numeral settles it there, with no branch of the search for each. *)
      let t = Theory.import ~name:(Theory_name.of_string "Keys") (Numeral_prelude.over base) []
        |> fun t -> execute t "data seq α = End | Push α (seq α)"
        |> fun t -> execute t {|notation binary_numeral : n:numeral at 1001 = binary One Bit0 Bit1 n|} in
      let rec digits n = if n = 1 then "One" else Printf.sprintf "%s (%s)" (if n mod 2 = 0 then "Bit0" else "Bit1") (digits (n / 2)) in
      let chain count entry = List.fold_right (fun key rest -> Printf.sprintf "Push (%s) (%s)" (entry key) rest)
          (List.init count (fun index -> index + 2)) "End" in
      let settled count written =
        let term, units = work (fun () -> Theory.parse_term t written) in
        check (Printf.sprintf "%d keys read as binary digits" count)
          (Kernel.alpha_equal term (Theory.parse_term t (chain count digits)));
        units in
      check "an ascribed numeral is its digits" (equal t "(13 : num)" "Bit1 (Bit0 (Bit1 One))");
      let ascribed count = settled count (chain count (Printf.sprintf "(%d : num)")) in
      let twenty = ascribed 20 and forty = ascribed 40 in
      check (Printf.sprintf "twice the ascribed keys cost about twice the work (%d units for 40 against %d for 20)" forty twenty)
        (forty <= 3 * twenty);
      ignore (settled 40 (Printf.sprintf "(%s : seq num)" (chain 40 string_of_int)));
      (* A definition's declared type reaches its entries the same way, below
         a constructor whose own type is polymorphic too: at [num] only the
         digits read, so the definition is accepted. *)
      let t = execute t "data maybe α = Nothing | Just α" in
      ignore (execute t (Printf.sprintf "def keyed : seq (maybe num) where\n  keyed = %s"
                           (chain 40 (Printf.sprintf "Just %d"))));
      let input = Source.whole (Source.make ~uri:"file:///Keys.grd" ~version:0 "Push 2 End") in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) input with
      | Ok _ -> check "a numeral whose type nothing settles is ambiguous" false
      | Error diagnostic ->
          check_eq "a numeral whose type nothing settles is ambiguous" ~show:Fun.id "elaboration.ambiguous"
            (Diagnostic.code_name diagnostic.code));

  run "preferred notation cannot choose from an incomplete search" (fun () ->
      let t = theory "PreferredLimit"
        |> fun t -> execute t {|notation preferred_op : infixr "⊗" at 50 preferred = (∧)|}
        |> fun t -> execute t {|notation other_op : infixr "⊗" at 50 = (∨)|} in
      let formula count op = String.concat " ∧ " (List.init count (fun i -> Printf.sprintf "(p%d %s q%d)" i op i)) in
      check "an exhaustive search still selects the preferred reading"
        (Kernel.alpha_equal (Theory.parse_term t (formula 7 "⊗")) (Theory.parse_term t (formula 7 "∧")));
      let source = formula 9 "⊗" in
      let input = Source.whole (Source.make ~uri:"file:///PreferredLimit.grd" ~version:0 source) in
      match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) input with
      | Ok _ -> check "an unexplored preferred reading cannot be chosen" false
      | Error diagnostic ->
          check_eq "the exploration limit is reported" ~show:Fun.id "elaboration.ambiguous" (Diagnostic.code_name diagnostic.code);
          check "the diagnostic explains that more readings remain"
            (contains diagnostic.message "more than 256 readings remain"));

  run "two notations with one meaning are one reading, never a search" (fun () ->
      let t = theory "Synonyms"
        |> fun t -> execute t {|notation first_spelling : infixr "⊗" at 5 = (∧)|}
        |> fun t -> execute t {|notation second_spelling : infixr "⊗" at 5 = (∧)|} in
      let conjunction count operator = String.concat " \u{2228} " (List.init count (fun _ -> "p " ^ operator ^ " q")) in
      let synonyms, overloaded = work (fun () -> Theory.parse_term t (conjunction 12 "\u{2297}")) in
      let plain, written = work (fun () -> Theory.parse_term t (conjunction 12 "\u{2227}")) in
      check "each reads as its one meaning" (Kernel.alpha_equal synonyms plain);
      check (Printf.sprintf "at the cost of one reading each (%d units against %d without the notation)" overloaded written)
        (overloaded <= 3 * written));

  run "synonyms that solve a binder's type alike are one reading" (fun () ->
      let t = theory "Solving"
        |> fun t -> execute t {|notation first_spelling : infixr "⊗" at 5 = (∧)|}
        |> fun t -> execute t {|notation second_spelling : infixr "⊗" at 5 = (∧)|} in
      (* The binder's type is issued before every operator and solved by the
         first: each reading of that one solves it alike, and the later ones
         meet it solved. *)
      let quantified count operator = "∀z. " ^ String.concat " \u{2228} " (List.init count (fun _ -> "z " ^ operator ^ " z")) in
      let synonyms, overloaded = work (fun () -> Theory.parse_term t (quantified 12 "\u{2297}")) in
      let plain, written = work (fun () -> Theory.parse_term t (quantified 12 "\u{2227}")) in
      check "each reads as its one meaning" (Kernel.alpha_equal synonyms plain);
      check (Printf.sprintf "at the cost of one reading each (%d units against %d without the notation)" overloaded written)
        (overloaded <= 3 * written));

  run "long chains of right-open notation read within the per-token allowances" (fun () ->
      let t = theory "Chains"
        |> fun t -> execute t "def pick : prop → prop → prop → prop where pick c a b = (c ∧ a) ∨ (¬c ∧ b)"
        |> fun t -> execute t {|notation conditional : "if" condition:0 "then" yes:0 "else" no:0 at 0 = pick condition yes no|}
        |> fun t -> execute t "def bind : prop → (prop → prop) → prop where bind p f = f p"
        |> fun t -> execute t {|notation binding : "let" binder x over body "←" p:1 "in" body:0 at 0 = bind p (λx. body)|} in
      let refusal text = match Theory.parse_term t text with _ -> "none" | exception Refusal.Refused {reason = message; _} -> message in
      let chain count piece = String.concat "" (List.init count piece) ^ "z" in
      check_eq "two thousand conditionals read and elaborate" ~show:Fun.id "none"
        (refusal (chain 2000 (Printf.sprintf "if x = y%d then f z else ")));
      check_eq "five thousand binds read and elaborate" ~show:Fun.id "none"
        (refusal (chain 5000 (Printf.sprintf "let a%d ← f b in "))));

  run "a reading that is not well formed gives way to one that is" (fun () ->
      let t = theory "Hygiene"
        |> fun t -> execute t {|notation bounded : "ALLIN" binders x over body "∈" s:7 "." body:0 at 0 = ∀x. x = s ⇒ body|}
        |> fun t -> execute t {|notation loose : "ALLIN" binders x "∈" s:7 "." body:0 at 0 = ∀x. x = s ∧ body|} in
      (* The scoped reading would capture the set's x, which its declaration
         forbids; the unscoped one is the only reading left. *)
      check "the reading whose set reaches into its binder is dropped"
        (equal t "ALLIN x ∈ f x. x = x" "∀x. x = f x ∧ x = x");
      let notation = Notation.in_scope (Theory.scope t) (Theory.syntax t).notation in
      check "and so is the tree that reads it"
        (match Math_syntax.parse notation Math_syntax.Term
                 (Source.whole (Source.make ~uri:"file:///Hygiene.grd" ~version:0 "ALLIN x ∈ f x. x = x")) with
         | Ok [_] -> true
         | Ok _ | Error _ -> false);
      let scoped = execute (theory "Scoped") {|notation bounded : "ALLIN" binders x over body "∈" s:7 "." body:0 at 0 = ∀x. x = s ⇒ body|} in
      refused_at "with no other reading the capture is reported" ~at:"1:11"
        "f x is outside the scope of the bound variable x here; rename the bound variable [parse.capture]"
        (fun () -> Theory.parse_term scoped "ALLIN x ∈ f x. x = x"));

  run "a binder extends to the right edge of the whole term, not of its operand" (fun () ->
      let t = theory "Rightmost" in
      let notation = Notation.in_scope (Theory.scope t) (Theory.syntax t).notation in
      let readings text = Math_syntax.parse notation Math_syntax.Term
          (Source.whole (Source.make ~uri:"file:///Rightmost.grd" ~version:0 text)) |> success in
      check_eq "a negated quantifier before a conjunction has one reading" ~show:string_of_int
        1 (List.length (readings "¬∀x. P x ∧ Q x"));
      check "and the quantifier takes the conjunction"
        (equal t "¬∀x. P x ∧ Q x" "¬(∀x. (P x ∧ Q x))");
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check_eq "a left operand that ends in a binder parenthesises the binder" ~show:Fun.id
        "¬(∀x. P x) ∧ Q x" (print "(¬∀x. P x) ∧ Q x"));

  run "operators of one precedence group as they read back" (fun () ->
      let t = theory "Grouping"
        |> fun t -> execute t {|notation scaled : infixr "⊛" at 9 = (∧)|}
        |> fun t -> execute t {|notation times : infixl "⊙" at 9 = (∨)|}
        |> fun t -> execute t {|notation implied : infixr "⊘" at 9 = (⇒)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      let round_trips text = check_eq ("prints as written: " ^ text) ~show:Fun.id text (print text) in
      round_trips "p ⊛ (q ⊙ r)";
      round_trips "(p ⊛ q) ⊙ r";
      round_trips "(p ⊛ q) ⊙ (r ⊛ s)";
      round_trips "p ⊙ (q ⊛ r)";
      round_trips "p ⊛ q ⊘ r";
      round_trips "(p ⊛ q) ⊘ r";
      round_trips "p ⊙ q ⊙ r";
      round_trips "p ⊛ q ⊛ r");

  run "the logic's own operator is not displayed by a spelling that means something else too" (fun () ->
      let t = theory "Spellings"
        |> fun t -> execute t "def pick : nat → nat → nat where pick m n = m"
        |> fun t -> execute t {|notation picked : infixr "⊕" at 5 = pick|}
        |> fun t -> execute t {|notation joined : infixr "⊕" at 5 = (∧)|} in
      let print t text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      check_eq "a conjunction prints as one" ~show:Fun.id "p ∧ q" (print t "p ∧ q");
      check_eq "and the constant with no other notation keeps the shared spelling" ~show:Fun.id
        "Zero ⊕ Zero" (print t "pick Zero Zero");
      let own = execute (theory "Own") {|notation also : infixr "⩓" at 4 = (∧)|} in
      check_eq "a theory's own spelling with one meaning is still preferred" ~show:Fun.id "p ⩓ q" (print own "p ∧ q"));

  run "a subterm the reader cannot recover is written explicitly alone" (fun () ->
      let t = theory "Unrecoverable"
        |> fun t -> execute t "def both : prop → prop → prop where both p q = p ∧ q"
        |> fun t -> execute t "def either : prop → prop → prop where either p q = p ∨ q"
        |> fun t -> execute t {|notation left_op : infixr "⊕" at 5 = both|}
        |> fun t -> execute t {|notation right_op : infixr "⊕" at 5 = either|} in
      let term = Theory.parse_term t "r ⇒ ¬(both p q)" in
      let printed = Printer.Round_trip.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) term in
      let flat = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) printed))) in
      check "the rest of the goal keeps its notation"
        (String.starts_with ~prefix:"r ⇒ ¬@c(" flat && String.ends_with ~suffix:") p q" flat);
      check "the ambiguous operator alone is explicit"
        (let explicit = "@c(" in
         let n = String.length explicit in
         let rec count i = if i + n > String.length printed then 0
           else (if String.sub printed i n = explicit then 1 else 0) + count (i + 1) in
         count 0 = 1);
      check "and the display reads back" (Kernel.alpha_equal term (Theory.parse_term t printed));
      let term = Theory.parse_term t "∀p r. r ⇒ ¬(both p q)" in
      let printed = Printer.Round_trip.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) term in
      let flat = String.concat " " (List.filter (( <> ) "") (String.split_on_char ' ' (String.map (function '\n' -> ' ' | c -> c) printed))) in
      check "a quantifier keeps its notation, its variable named in the explicit part"
        (String.starts_with ~prefix:"∀p r. r ⇒ ¬@c(" flat && String.ends_with ~suffix:") p q" flat);
      check "and that display reads back" (Kernel.alpha_equal term (Theory.parse_term t printed)));

  run "binders slots iterate through the final argument" (fun () ->
      let t = theory "Iterated"
        |> fun t -> execute t {|notation some_of : "SOME" binders x "." body:0 at 0 = (?) (λx. body)|} in
      check "several binders nest" (equal t "SOME x y. x = y" "∃x y. x = y");
      refused_at "iteration needs a final argument slot or one quantifier" ~at:"1:10" "notation Iterated.bad: a pattern iterating over binders must end with an argument slot, or bind them by one closed quantifier [notation.invalid]" (fun () -> execute t
          {|notation bad : "{{" binders x "|" body:0 "}}" at 1001 = (?) (λx. body) ∧ (!) (λx. body)|});
      refused_at "the quantifier is closed" ~at:"1:10" "notation Iterated.bad: a pattern iterating over binders must end with an argument slot, or bind them by one closed quantifier [notation.invalid]" (fun () -> execute t
          {|notation bad : "{{" q:0 "|" binders x "|" body:0 "}}" at 1001 = q (λx. body)|});
      refused_at "binders is the only binder slot" ~at:"1:10" "notation Iterated.bad: binders must be the only binder slot [notation.invalid]" (fun () -> execute t
          {|notation bad : "PAIR" binders x binder y "." body:0 at 0 = (?) (λx. (?) (λy. body))|}));

  run "binders slots before a closing literal nest their quantifier" (fun () ->
      let t = theory "Quantified"
        |> fun t -> execute t {|notation witnessed : "{{" e:0 "|" binders x over e body "." body:0 "}}" at 1001 = (?) (λx. body ∧ e)|} in
      check "one binder" (equal t "{{x = Zero | x. ⊤}}" "∃x. ⊤ ∧ x = Zero");
      check "several binders nest the quantifier, not the notation" (equal t "{{x = y | x y. x = Zero}}" "∃x. ∃y. x = Zero ∧ x = y");
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      let printed = print "∃x. ∃y. x = Zero ∧ x = y" in
      check ("the nested quantifiers are written as one instance: " ^ printed) (printed = "{{x = y | x y. x = Zero}}");
      let printed = print "∃x. ∃y. x = y" in
      check ("quantifiers whose body is not the template's are not: " ^ printed) (not (contains printed "{{"));
      check "the display reads back" (equal t "{{x = y | x y. x = Zero}}" (print "{{x = y | x y. x = Zero}}")));

  run "type shorthands append their operands" (fun () ->
      let t = theory "TypeShorthands"
        |> fun t -> execute t {|notation type arrow : infixr "⇝" | "~~>" at 0 = fun|} in
      let ty = Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) "nat ~~> nat ⇝ prop" in
      check "operands follow the constructor's arguments"
        (equal_type ty (Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) "nat → (nat → prop)"));
      check "the ASCII spelling prints in ASCII" (Printer.string_of_type_in
          {(Printer.options (Theory.syntax t)) with unicode = false} (Theory.scope t) ty = "nat ~~> nat ~~> prop"));

  run "a document's type notation may expand to the function type" (fun () ->
      let source = Source.make ~uri:"file:///Arrows.grd" ~version:0 {|
theory Arrows where

notation type arrow : infixr "⇝" | "~>" at 0 = fun

def c : prop ⇝ prop ~> prop where c p q = p


|} in
      let checked = Theory_document.check (theory "Arrows") (parse_theory source |> success) |> success in
      let scope = Theory.scope checked.theory in
      check "the command after the expansion is still its own"
        (Kernel.type_equal (Kernel.type_of (Theory.parse_term checked.theory "c"))
           (Parser.parse_type (Theory.syntax checked.theory) ~scope "prop → prop → prop")));

  run "binder templates cannot capture constants" (fun () ->
      let scoped = theory "Bind"
        |> fun t -> execute t {|notation all : "ALL" binder variable "." body:0 at 0 = (!) (λvariable. body)|}
        |> fun t -> execute t {|notation successor : "successor" argument:1001 at 900 = Suc argument|} in
      check "typed binder" (equal scoped "ALL x:nat. x = x" "∀x:nat. x = x");
      check "use-site binder shadows a constant" (equal scoped "ALL Suc:nat. Suc = Suc" "∀x:nat. x = x");
      check "template constants retain their declaration" (equal scoped
          "λSuc:nat. successor Zero" "λx:nat. @c(\"Suc\", nat → nat) Zero");
      check "binder scope ends at its body" (equal scoped
          {|(ALL x:nat. x = x) ∧ x = Zero|} {|(∀y:nat. y = y) ∧ x = Zero|});
      let reserved = Kernel.make_variable ("successor", Kernel.prop_type) in
      let printed = Printer.Round_trip.string_of_term_in (Printer.options (Theory.syntax scoped)) (Theory.scope scoped) reserved in
      check "printing escapes a notation keyword used as a variable"
        (Kernel.alpha_equal reserved (Theory.parse_term scoped printed));
      refused_at "undeclared template variable" ~at:"1:34" "unknown constant, fixed parameter or slot unknown [notation.invalid]" (fun () -> execute scoped
          {|notation bad : "oops" x:0 at 0 = unknown x|});
      let vacuous = execute scoped {|notation vacuous : "VACUOUS" body:0 at 0 = (!) (λx. body)|} in
      check "a template's own binder cannot capture the source"
        (equal vacuous "VACUOUS x = Zero" "∀y. x = Zero"));

  run "namespace opens and ambiguity are independent of import order" (fun () ->
      let left = execute (theory "Left") {|notation neutral : "neutral" at 1001 = Zero|} in
      let right = execute (theory "Right") {|notation neutral : "neutral" at 1001 = ⊤|} in
      let joined imports = Theory.import ~name:(Theory_name.of_string "Use") base imports in
      let unopened = joined [left; right] in
      check "import alone does not open syntax" ((function Kernel.Variable _ -> true | _ -> false) (Theory.parse_term unopened "neutral"));
      let open_both t = execute (execute t "open Left") "open Right" in
      let a = open_both (joined [left; right]) and b = open_both (joined [right; left]) in
      List.iteri (fun order t ->
          let joined = Printf.sprintf " (import order %d)" order in
          refused_at ("two well-typed meanings are rejected" ^ joined) ~at:"1:1" "multiple well-typed readings of overloaded notation (reading 1 reads through Left.neutral at type nat; reading 2 reads through Right.neutral at type prop); add a type annotation or use the underlying qualified constants [elaboration.ambiguous]" (fun () -> Theory.parse_term t "neutral");
          check ("annotation selects natural zero" ^ joined) (equal t "(neutral:nat)" "Zero");
          check ("expected proposition selects truth" ^ joined)
            (Kernel.alpha_equal (Parser.parse_prop (Theory.syntax t) ~scope:(Theory.scope t) "neutral") Syntax.truth_term)) [a; b];
      let own = execute (execute (joined [left]) "open Left") {|notation neutral : "neutral" at 1001 = ⊤|} in
      refused_at "a notation declared where it is read goes by its own name" ~at:"1:1" "multiple well-typed readings of overloaded notation (reading 1 reads through Left.neutral at type nat; reading 2 reads through neutral at type prop); add a type annotation or use the underlying qualified constants [elaboration.ambiguous]" (fun () -> Theory.parse_term own "neutral");
      let alias = execute unopened "import Left as L" in
      check "alias alone does not open syntax" ((function Kernel.Variable _ -> true | _ -> false) (Theory.parse_term alias "neutral"));
      check "opening an alias selects its namespace" (equal (execute alias "open L") "neutral" "Zero");
      let nested = execute (execute unopened "namespace Local where") "open Left" |> fun t -> execute t "end" in
      check "local opens do not escape" ((function Kernel.Variable _ -> true | _ -> false) (Theory.parse_term nested "neutral")));

  run "type mixfix supports declarations, precedence and checked use" (fun () ->
      let source = Source.make ~uri:"file:///Types.grd" ~version:0 {|
theory Types where

notation type arrow : domain:21 "~>" codomain:20 at 20 = domain → codomain

notation type boxed : "box" element:1001 at 900 = element → prop

def identity : (nat ~> prop) → nat ~> prop where identity f = f

lemma (at grade I) identity_law: shows identity f = f by (intro; simp add: identity.def)


|} in
      let checked = Theory_document.check (theory "Types") (parse_theory source |> success) |> success in
      let parse text = Parser.parse_type (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory) text in
      check "right associative type notation"
        (equal_type (parse "nat ~> prop ~> nat") (parse "nat → (prop → nat)"));
      check "type notation binds above arrows"
        (equal_type (parse "nat ~> prop → nat") (parse "(nat → prop) → nat"));
      check "prefix type argument" (equal_type (parse "box (nat ~> prop)") (parse "(nat → prop) → prop"));
      check "type literals do not reserve term variables"
        (equal checked.theory "box" {|@v("box", α)|});
      let term_notation = execute checked.theory {|notation value : "Value" at 1001 = ⊤|} in
      check "term literals do not reserve type variables"
        (equal_type (Parser.parse_type (Theory.syntax term_notation) ~scope:(Theory.scope term_notation) "Value") (Kernel.make_type_variable "Value"));
      refused_at "type expansion cannot invent variables" ~at:"1:46" "a type expansion cannot introduce the variable α [notation.invalid]" (fun () -> execute checked.theory
          {|notation type invented : "unknown" at 1001 = α|});
      refused_at "type constructor arity checked" ~at:"1:41" "type constructor nat takes 0 arguments, not 1 [notation.invalid]" (fun () -> execute checked.theory
          {|notation type arity : "wrong" at 1001 = nat prop|});
      refused_at "type binder slots rejected" ~at:"1:15" "notation Types.binder: type notation cannot contain term binders or sequence slots [notation.invalid]" (fun () -> execute checked.theory
          {|notation type binder : "bound" binder x at 1001 = nat|});
      refused_with "structured type constructor arity checked at registration" "notation wrong: type constructor fun takes 2 arguments, not 0" (fun () ->
          let notation = Mixfix.make ~name:(Ident.of_string "wrong") ~precedence:1001
              ~pattern:[Literal ["wrong"]] ~expansion:(Type (Type_constructor ("fun", []))) () in
          Theory.apply checked.theory (Command.Notation notation)));

  run "type syntax visibility and ambiguity survive import permutations" (fun () ->
      let left = execute (theory "Left") {|notation type number : "scalar" at 1001 = nat|} in
      let right = execute (theory "Right") {|notation type truth : "scalar" at 1001 = prop|} in
      let same = execute (theory "Same") {|notation type number : "scalar" at 1001 = nat|} in
      let joined imports = Theory.import ~name:(Theory_name.of_string "Use") base imports in
      let parse t text = Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) text in
      let alias = execute (joined [left; right]) "import Left as L" in
      check "import and alias do not activate type syntax" (equal_type (parse alias "scalar") (Kernel.make_type_variable "scalar"));
      check "opening alias activates type syntax" (equal_type (parse (execute alias "open L") "scalar") (parse alias "nat"));
      List.iter (fun imports ->
          let opened = execute (execute (joined imports) "open Left") "open Right" in
          refused_at "different type meanings are ambiguous" ~at:"1:1" "multiple well-typed readings of overloaded notation (reading 1 reads through Left.number; reading 2 reads through Right.truth); add a type annotation or use the underlying qualified constants [elaboration.ambiguous]" (fun () -> parse opened "scalar")) [[left; right]; [right; left]];
      let identical = execute (execute (joined [same; left]) "open Left") "open Same" in
      check "identical type meanings coalesce" (equal_type (parse identical "scalar") (parse identical "nat"));
      let scoped = execute (execute (execute (joined [left]) "namespace Inner where") "open Left") "end" in
      check "type opens do not escape scope" (equal_type (parse scoped "scalar") (Kernel.make_type_variable "scalar"));
      let variable = Kernel.make_type_variable "scalar" in
      let printed = Printer.Round_trip.string_of_type_in (Printer.options (Theory.syntax identical)) (Theory.scope identical) variable in
      check "printed type variable cannot be captured by notation" (equal_type (parse identical printed) variable));

  run "sequence slots expand structurally and retain element locations" (fun () ->
      let source = Source.make ~uri:"file:///Sequences.grd" ~version:0 {|
theory Sequences where

notation conjunctions : "[" items:0 separated by ";" "]" at 1001
  = fold (∧) ⊤ items

lemma (at grade I) first: shows [p; q] ⇒ p by iprover


|} in
      let checked = Theory_document.check (theory "Sequences") (parse_theory source |> success) |> success in
      let t = checked.theory in
      check "empty sequence" (equal t "[]" "true");
      check "nonempty sequence folds right" (equal t "[p; q; r]" {|p ∧ (q ∧ (r ∧ ⊤))|});
      check "nested sequences" (equal t "[p; [q; r]]" {|p ∧ ((q ∧ (r ∧ ⊤)) ∧ ⊤)|});
      refused_at "trailing separator rejected" ~at:"1:4" "found “]” [parse.expected]" (fun () -> Theory.parse_term t "[p;]");
      refused_at "missing element rejected" ~at:"1:4" "found “;” [parse.expected]" (fun () -> Theory.parse_term t "[p;;q]");
      refused_at "ill-typed element rejected" ~at:"1:5" "cannot unify prop with nat [elaboration.application]" (fun () -> Theory.parse_term t "[p; Zero]");
      let bad = Source.make ~uri:"file:///bad.grd" ~version:1 "[p; Zero]" in
      (match Parser.parse_term_range (Theory.syntax t) ~scope:(Theory.scope t) (Source.whole bad) with
       | Ok _ -> check "ill-typed sequence diagnosed" false
       | Error diagnostic -> check "error highlights the original element" (Source.slice diagnostic.primary = "Zero"));
      let printed = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t)
          (Theory.parse_term t "[p; q]") in
      check "sequence printer uses declared delimiters" (printed = "[p; q]");
      check "sequence printer round trip" (equal t printed "[p; q]");
      refused_at "sequence cannot be used as one term" ~at:"1:56" "unknown constant, fixed parameter or slot xs [notation.invalid]" (fun () -> execute t
          {|notation bad : "<" xs:0 separated by ";" ">" at 1001 = xs|});
      refused_at "fold requires a sequence slot" ~at:"1:20" "notation Sequences.bad: wrong kind of slot x [notation.invalid]" (fun () -> execute t
          {|notation bad : "<" x:0 ">" at 1001 = fold (∧) ⊤ x|});
      refused_at "type notation cannot declare a sequence" ~at:"1:15" "notation Sequences.bad: type notation cannot contain term binders or sequence slots [notation.invalid]" (fun () -> execute t
          {|notation type bad : "<" xs:0 separated by ";" ">" at 1001 = nat|}));

  run "sequence notation remains scoped and ambiguity preserving" (fun () ->
      let left = execute (theory "Left") {|notation sequence : "[" xs:0 separated by ";" "]" at 1001 = fold (∧) ⊤ xs|} in
      let right = execute (theory "Right") {|notation sequence : "[" xs:0 separated by ";" "]" at 1001 = fold (∨) ⊥ xs|} in
      let joined imports = Theory.import ~name:(Theory_name.of_string "Use") base imports in
      refused_at "unopened sequence has no production" ~at:"1:1" "found “[” [parse.expected]" (fun () -> Theory.parse_term (joined [left]) "[p]");
      List.iteri (fun order imports ->
          let opened = execute (execute (joined imports) "open Left") "open Right" in
          let input = Source.make ~uri:"sequence:ambiguous" ~version:0 "[p]" in
          rejected (Printf.sprintf "competing sequence expansions report elaboration ambiguity (import order %d)" order) ~code:"elaboration.ambiguous" ~message:"multiple well-typed readings of overloaded notation (reading 1 reads through Left.sequence; reading 2 reads through Right.sequence); add a type annotation or use the underlying qualified constants" (Parser.parse_term_range (Theory.syntax opened) ~scope:(Theory.scope opened) (Source.whole input)))
        [[left; right]; [right; left]]);

  run "independent sequence slots compose" (fun () ->
      let t = theory "Sequences"
        |> fun t -> execute t {|notation conjunctions : "[" xs:0 separated by ";" "]" at 1001 = fold (∧) ⊤ xs|}
        |> fun t -> execute t {|notation disjunctions : "<" ys:0 separated by "," ">" at 1001 = fold (∨) ⊥ ys|}
        |> fun t -> execute t {|notation pair : "BOTH" "{" xs:0 separated by ";" "}" "{" ys:0 separated by "," "}" at 1001 = (∧) (fold (∧) ⊤ xs) (fold (∨) ⊥ ys)|} in
      check "ordinary terms remain readable" (equal t "true" "true");
      check "ordinary types remain readable"
        (equal_type (Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) "nat") (Kernel.make_type (Theory.signature t) ("nat", [])));
      check "distinct delimiters select their own fold"
        (equal t "[p; q]" {|p ∧ (q ∧ ⊤)|} && equal t "<p, q>" {|p ∨ (q ∨ ⊥)|});
      check "each slot has its own empty and nonempty productions"
        (equal t "BOTH {p; q} {r, s}" {|(p ∧ (q ∧ ⊤)) ∧ (r ∨ (s ∨ ⊥))|}
         && equal t "BOTH {} {}" {|⊤ ∧ ⊥|}));

  run "declared notation prints with precedence and round-trip checks" (fun () ->
      let t = theory "Printing"
        |> fun t -> execute t {|notation conjunction : left:52 "**" right:51 at 51 = (∧) left right|}
        |> fun t -> execute t {|notation identity : "wrap" x:1001 at 1001 = x|}
        |> fun t -> execute t {|notation type arrow : left:21 "~>" right:20 at 20 = left → right|}
        |> fun t -> execute t {|notation type unicode_arrow : left:21 "↝" right:20 at 20 = left → right|}
        |> fun t -> execute t {|notation type identity_type : "wrapped" x:1001 at 1001 = x|} in
      let options = Printer.options (Theory.syntax t) in
      let term text = Printer.string_of_term_in options (Theory.scope t) (Theory.parse_term t text) in
      check "operator printing retains parentheses" (term "(p ** q) ** r" = "(p ** q) ** r");
      check "identity term templates cannot recurse in the printer" (term "wrap p" = "p");
      let annotated = term "(x:nat) = (y:nat)" in
      check "readable type annotations precede explicit fallback"
        (annotated = "(x:nat) = (y:nat)" && equal t annotated "(x:nat) = (y:nat)");
      let ty = Parser.parse_type (Theory.syntax t) ~scope:(Theory.scope t) "(nat → prop) → nat" in
      check "type printing chooses Unicode and retains parentheses"
        (Printer.string_of_type_in options (Theory.scope t) ty = "(nat ↝ prop) ↝ nat");
      check "type printing can choose ASCII"
        (Printer.string_of_type_in {options with unicode = false} (Theory.scope t) ty = "(nat ~> prop) ~> nat");
      check "unopened type notation is not printed"
        (Printer.string_of_type options ty = "(nat → prop) → nat");
      let left = execute (theory "Left") {|notation type value : "scalar" at 1001 = nat|} in
      let right = execute (theory "Right") {|notation type value : "scalar" at 1001 = prop|} in
      List.iter (fun imports ->
          let joined = Theory.import ~name:(Theory_name.of_string "Use") base imports
            |> fun t -> execute (execute t "open Left") "open Right" in
          let options = Printer.options (Theory.syntax joined) in
          let printed = Printer.string_of_type_in options (Theory.scope joined) Kernel.prop_type in
          check ("ambiguous notation falls back to an exact checked type: " ^ printed)
            (equal_type (Parser.parse_type (Theory.syntax joined) ~scope:(Theory.scope joined) printed) Kernel.prop_type))
        [[left; right]; [right; left]]);

  run "binder notation prints original binding with checked round trips" (fun () ->
      let t = theory "BindPrinting"
        |> fun t -> execute t {|notation all : "ALL" binder variable "." body:0 at 0 = (!) (λvariable. body)|}
        |> fun t -> execute t {|notation function_ : "FN" binder variable "." body:0 at 0 = λvariable. body|}
        |> fun t -> execute t {|notation next : "successor" argument:1001 at 900 = Suc argument|} in
      let print term = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) term in
      let roundtrip term =
        let printed = print term in
        check "printed binder preserves its kernel term" (Kernel.alpha_equal term (Theory.parse_term t printed));
        printed in
      check "binder template is printed"
        (roundtrip (Theory.parse_term t "∀p:prop. p ⇒ p") = "ALL p. p ⇒ p");
      check "abstraction template is printed"
        (roundtrip (Theory.parse_term t "λp:prop. p ⇒ p") = "FN p. p ⇒ p");
      check "annotations retain otherwise unconstrained binder types"
        (roundtrip (Theory.parse_term t "∀x:nat. x = x") = "ALL (x : nat). x = x");
      ignore (roundtrip (Theory.parse_term t {|∀x:nat. ∃x:prop. x ∧ (∀x:nat. x = Zero)|}));
      ignore (roundtrip (Theory.parse_term t {|λSuc:nat. @c("Suc", nat → nat) Suc|}));
      let variable = Kernel.make_variable ("ALL", Kernel.prop_type) in
      let reserved_binder = Kernel.make_abstraction (variable, variable) in
      ignore (roundtrip reserved_binder);
      let hidden = Printer.string_of_term (Printer.options (Theory.syntax t))
          (Theory.parse_term t "∀p:prop. p ⇒ p") in
      check "unopened binder notation stays hidden" (hidden = "∀p. p ⇒ p");
      let competitor = execute (theory "Competitor")
          {|notation all : "ALL" binder variable "." body:0 at 0 = (?) (λvariable. body)|} in
      List.iter (fun imports ->
          let joined = Theory.import ~name:(Theory_name.of_string "Use") base imports
            |> fun t -> execute (execute t "open BindPrinting") "open Competitor" in
          let original = Theory.parse_term joined "∀p:prop. p ⇒ p" in
          let printed = Printer.string_of_term_in (Printer.options (Theory.syntax joined)) (Theory.scope joined) original in
          check ("ambiguous binder display falls back without changing quantifier: " ^ printed)
            (Kernel.alpha_equal original (Theory.parse_term joined printed))) [[t; competitor]; [competitor; t]]);

  run "notation captures are typed, polymorphic and hygienic" (fun () ->
      let t = theory "Captures" in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      let alpha = Kernel.make_type_variable "α" in
      let x = Kernel.make_variable ("x", alpha) in
      let collision = Kernel.make_variable ("__named_abbreviation_0", alpha) in
      let aliases = Term_alias.empty
        |> Term_alias.add syntax.signature (Ident.of_string "Captures.identity") (Kernel.make_abstraction (x, x)) in
      let syntax = {syntax with aliases} in
      let add syntax fixed text =
        let input = Source.make ~uri:"notation:capture" ~version:0 text in
        let declaration = Notation_syntax.parse ~fixed syntax ~scope (Source.whole input) in
        {syntax with Syntax_context.notation = Notation.add_mixfix syntax.notation declaration} in
      let syntax = add syntax [x] {|notation captured : "held" at 1001 = x|}
        |> fun s -> add s [] {|notation identity_word : "identity_word" at 1001 = identity|}
        |> fun s -> add s [collision] {|notation collision : "collision_word" at 1001 = __named_abbreviation_0|}
        |> fun s -> add s [] {|notation composed : "held_again" at 1001 = held|}
        |> fun s -> add s [] {|notation binder : "FN" binder v "." body:0 at 0 = λv. body|} in
      let parse = Parser.parse_term syntax ~scope in
      List.iter (fun text ->
          let variable, body = Syntax.destruct_abstraction (parse text) in
          check ("binders cannot capture declaration-site parameters in " ^ text) (not (equal_term variable x) && equal_term body x))
        ["λx:α. held"; "FN x:α. held_again"];
      refused_at "captured types are rigid" ~at:"1:8" "cannot unify α with prop [elaboration.application]" (fun () -> Parser.parse_prop syntax ~scope "held = ⊤");
      let mixed = Parser.parse_prop syntax ~scope "identity_word ⊤ = ⊤ ∧ identity_word Zero = Zero" in
      let normalised = mixed |> Conversion.beta_normalise_conversion |> Kernel.conclusion |> Syntax.destruct_equation |> snd in
      check "closed alias captures instantiate independently"
        (Kernel.alpha_equal normalised (Parser.parse_prop syntax ~scope "⊤ = ⊤ ∧ Zero = Zero"));
      check "captures reserve placeholder names even without fixed variables"
        (equal_term (parse "held = collision_word") (Syntax.make_equation (x, collision)));
      check "explicit use-site names cannot collide with placeholders"
        (equal_term (parse {|held = @v("__named_abbreviation_0", α)|}) (Syntax.make_equation (x, collision)));
      let f, argument = Syntax.destruct_application (parse "f held") in
      check "fresh result types cannot alias rigid captured types"
        (equal_term argument x && not (equal_type (Kernel.type_of (parse "f held")) alpha)
         && not (equal_type (Kernel.type_of f) alpha));
      List.iter (fun value ->
          let printed = Printer.string_of_term_in (Printer.options syntax) scope value in
          check ("captured notation printing round-trips under binders: " ^ printed) (Kernel.alpha_equal value (parse printed)))
        [x; Kernel.make_abstraction (x, x); Kernel.make_abstraction (Kernel.make_variable ("y", alpha), x)];
      check "printer uses an unambiguous captured notation"
        (Printer.string_of_term_in (Printer.options syntax) scope x = "held");
      let shadow = Kernel.make_variable ("identity", alpha) in
      let shadowed = add syntax [shadow] {|notation local_identity : "local_identity" at 1001 = identity|} in
      check "fixed parameters take precedence over named views"
        (equal_term (Parser.parse_term shadowed ~scope "local_identity") shadow));

  run "expansions use infix operators" (fun () ->
      let t = theory "Infixes"
        |> fun t -> execute t {|notation implies : x:3 "⟹" y:2 at 2 = x ⇒ y|}
        |> fun t -> execute t {|notation differs : x:7 "≢" y:7 at 6 = x ≠ y|}
        |> fun t -> execute t {|notation iff : x:2 "⟺" y:1 at 1 = x ⇔ y|}
        |> fun t -> execute t {|notation iff_operator : x:1001 "iff_of" y:1001 at 900 = (⇔) x y|} in
      check "an applied infix" (equal t "p ⟹ q ⟹ p" "p ⇒ q ⇒ p");
      check "a negated infix" (equal t "Zero ≢ Suc Zero" "¬(Zero = Suc Zero)");
      check "equivalence as an infix" (equal t "p ⟺ q" "p ⇔ q");
      check "equivalence as an operator" (equal t "p iff_of q" "p ⇔ q");
      refused_at "equivalence keeps its restriction to propositions" ~at:"1:1" "cannot unify prop with nat [elaboration.application]" (fun () -> Theory.parse_term t "Zero ⟺ Zero");
      refused_at "and so does its operator" ~at:"1:1" "cannot unify prop with nat [elaboration.application]" (fun () -> Theory.parse_term t "Zero iff_of Zero");
      let options = Printer.options (Theory.syntax t) in
      let print text = Printer.string_of_term_in options (Theory.scope t) (Theory.parse_term t text) in
      check "equivalence notation round-trips" (equal t (print "p ⇔ q") "p ⇔ q");
      refused_reporting "an ascription is named as outside the expansion language"
        "an expansion may contain only slots, constants, typed constants, fixed parameters, named views, notation, applications and abstractions, not a type ascription"
        (fun () -> execute t {|notation bad : "oops" x:0 at 0 = (x : nat)|}));

  run "a duplicating notation expands in linear work and within a bound" (fun () ->
      let t = execute (theory "Square") {|notation square : x:1001 "²" at 1001 = (∧) x x|} in
      let squares n = "p" ^ String.concat "" (List.init n (fun _ -> "²")) in
      let rec expected n = if n = 0 then Kernel.make_variable ("p", Kernel.prop_type)
        else let inner = expected (n - 1) in Syntax.make_conjunction (inner, inner) in
      let ten, accepted = work (fun () -> Theory.parse_term t (squares 10)) in
      check "ten squares expand to their meaning" (Kernel.alpha_equal ten (expected 10));
      let refusal, refused = work (fun () -> match Theory.parse_term t (squares 24) with
          | _ -> "accepted" | exception Refusal.Refused {reason = message; _} -> message) in
      check ("twenty-four squares exceed the expansion limit: " ^ refusal)
        (contains refusal "notation expansion exceeds its size limit of 100000 nodes");
      (* Expanding them would cost 2^14 times the work of ten squares. *)
      check (Printf.sprintf "and are rejected without expanding them (%d units of work against %d for ten)" refused accepted)
        (refused <= 10 * accepted);
      let source = Source.make ~uri:"file:///Square.grd" ~version:0 (squares 24) in
      let polls = ref 0 in
      check "decoding polls for cancellation"
        (match Math_syntax.parse ~cancelled:(fun () -> incr polls; !polls > 400)
                 (Notation.in_scope (Theory.scope t) (Theory.syntax t).notation) Math_syntax.Term (Source.whole source) with
         | _ -> false
         | exception Control_exception.Cancelled -> true));

  run "a bar separates alternatives only where the grammar allows" (fun () ->
      let t = theory "Bars"
        |> fun t -> execute t "def magnitude : nat → nat where magnitude n = n"
        |> fun t -> execute t {|notation magnitude_bars : "|" x:0 "|" at 1001 = magnitude x|}
        |> fun t -> execute t "def sign : nat → nat where sign n = n" in
      let syntax = Theory.syntax t and scope = Theory.scope t in
      let term text = Theory.parse_term t text in
      let show = Printer.string_of_term (Printer.options syntax) in
      let lemma text = Parser.parse_lemma syntax ~scope text in
      let continuations text =
        let presentation = lemma text in
        Option.value ~default:[] presentation.case_names,
        List.filter_map (fun (name, body) ->
            if List.mem name (Option.value ~default:[] presentation.case_names) then Some body else None)
          presentation.assumptions in
      let premise (names, bodies) name =
        List.assoc name (List.combine names (List.map (fun body -> snd (Syntax.strip_forall body)) bodies)) in
      let implies left right = Kernel.alpha_equal left right in
      (* obtains *)
      let single = continuations {|fixes s : nat → nat and l e : nat
          obtains N where ∀n. N = n ⇒ |s n| = e|} in
      check_eq "an obtains condition may use bars" ~show:(String.concat ", ") ["that"] (fst single);
      let two = continuations {|fixes x : nat
          obtains (small) where |x| = Zero and Zero = |x| | (large) y where Zero = |x| ∧ |y| = x|} in
      check_eq "bars inside and between obtains cases" ~show:(String.concat ", ") ["small"; "large"] (fst two);
      check "the second case keeps its bars"
        (Syntax.is_implication (premise two "large")
         && implies (fst (Syntax.destruct_implication (premise two "large"))) (term "Zero = magnitude x ∧ magnitude y = x"));
      let applied = continuations {|fixes f : nat → nat and x : nat
          obtains (applied) where sign |x| = x | (plain) where x = x|} in
      check_eq "an application to a bar term is not cut before it" ~show:(String.concat ", ") ["applied"; "plain"] (fst applied);
      check "the applied case reads the application"
        (implies (fst (Syntax.destruct_implication (premise applied "applied"))) (term "sign (magnitude x) = x"));
      let plain = continuations {|fixes p q : prop obtains (left) where p | (right) where q|} in
      check_eq "bar-free alternatives still separate" ~show:(String.concat ", ") ["left"; "right"] (fst plain);
      (* fun equations *)
      let definition text = Parser.parse_definition syntax ~scope text in
      let bodies (spec : Definition_spec.t) = List.map (fun (clause : Definition_spec.clause) -> show clause.body) spec.clauses in
      check_eq "fun equations with bars in their bodies" ~show:(String.concat "; ")
        (List.map (fun body -> show (term body)) ["sign (magnitude Zero) = Zero"; "magnitude (sign n) = magnitude n"])
        (bodies (definition {|fun clip : nat → prop where
            clip Zero = (sign |Zero| = Zero) |
            clip (Suc n) = |sign n| = |n||}));
      check_eq "a definition ending in a bar term" ~show:(String.concat "; ") [show (term "sign (magnitude n)")]
        (bodies (definition {|def twice : nat → nat where twice n = sign |n||}));
      check_eq "bar-free fun equations still separate" ~show:(String.concat "; ") [show (term "Zero"); show (term "(n : nat)")]
        (bodies (definition {|fun pred : nat → nat where pred Zero = Zero | pred (Suc n) = n|}));
      (* A literal out of scope is no token of a declaration: the reader
         lexes as the term parser does, so [||] is a closing bar and a
         separator here, not the hidden notation's one symbol. *)
      let hidden = execute (execute (execute t "namespace Hidden where")
                              {|notation norm : "||" x:1001 at 1001 = sign x|}) "end" in
      check_eq "a hidden literal does not join a closing bar to a separator" ~show:(String.concat "; ")
        (List.map (fun body -> show (term body)) ["magnitude Zero"; "(n : nat)"])
        (bodies (Parser.parse_definition (Theory.syntax hidden) ~scope:(Theory.scope hidden)
                   {|fun clip : nat → nat where clip Zero = |Zero|| clip (Suc n) = n|}));
      (* inductive rules *)
      let rules = (Parser.parse_relation syntax ~scope {|inductive bounded : nat → prop where
          bounded |Zero| | bounded n ⇒ bounded |Suc n| | bounded Zero|}).rules in
      check_eq "inductive rules with bars" ~show:string_of_int 3 (List.length rules);
      let labelled = (Parser.parse_relation syntax ~scope {|inductive bounded : nat → prop where
          start: bounded |Zero| | bounded n ⇒ bounded |Suc n| | stop: bounded Zero|}).rules in
      check "labels are preserved on the intended side of bars"
        (List.map (fun rule -> rule.Relation_spec.label) labelled = [Some "start"; None; Some "stop"]);
      (* consider *)
      let source = Source.make ~uri:"file:///Consider.grd" ~version:0 {|(a) |x| = Zero | (b) y where |y| = x | sign |x| = x|} in
      let read text = Proof_text.alternatives ~symbols:(Parser.symbols syntax ~scope)
          ~complete:(Parser.reads_as_term syntax ~scope) (Source.whole text) |> success in
      let spans = List.map (fun (alternative : Proof_text.alternative) ->
          alternative.name, Source.slice alternative.proposition) (read source) in
      check_eq "consider alternatives with bars" ~show:(fun l -> String.concat "; " (List.map (fun (n, p) -> n ^ ": " ^ p) l))
        ["a", "|x| = Zero"; "b", "|y| = x"; "case3", "sign |x| = x"] spans;
      let plain = Source.make ~uri:"file:///Plain.grd" ~version:0 {|(p) | (¬p)|} in
      check_eq "bar-free consider alternatives still separate" ~show:string_of_int 2 (List.length (read plain)));

  run "a word that opens a notation stays a name where the notation cannot follow" (fun () ->
      (* As the binary maximum [max] beside the finite maximum
         [max(a; i ∈ S. f i)]: the word is the notation only where the
         notation's whole shape follows it. *)
      let t = theory "Words"
        |> fun t -> execute t "def larger : α → α → α where larger a b = a"
        |> fun t -> execute t "def larger_of : α → α → α where larger_of a b = b"
        |> fun t -> execute t {|notation larger_family : "larger" "(" a:0 ";" b:0 ")" at 1001 = larger_of a b|}
        |> fun t -> execute t "def boxed : α → α where boxed a = a"
        |> fun t -> execute t "def box : α → α where box a = a"
        |> fun t -> execute t {|notation boxed_form : "box" "(" a:0 ")" at 1001 = boxed a|}
        |> fun t -> execute t {|notation guarded : "if" c:0 "then" a:0 "else" b:0 at 0 = larger c (larger a b)|}
        |> fun t -> execute t "def negated : α → α where negated a = a"
        |> fun t -> execute t {|notation negation : "neg" a:900 at 900 = negated a|} in
      let equal left right = check (left ^ " reads as " ^ right) (equal t left right) in
      equal "larger a b" "Words.larger a b";
      equal "larger (a) b" "Words.larger a b";
      equal "f larger" "f Words.larger";
      equal "larger(a; b)" "larger_of a b";
      equal "larger (a; b)" "larger_of a b";
      equal "larger a (larger(a; b))" "Words.larger a (larger_of a b)";
      (* Where both readings parse, the notation's is taken. *)
      equal "box (a)" "boxed a";
      equal "box(a)" "boxed a";
      equal "(box) (a)" "Words.box a";
      equal "box a" "Words.box a";
      (* A word written later in a notation stays reserved, as does one
         that opens a notation before an operand. *)
      let rejected text = match Theory.parse_term t text with
        | _ -> false
        | exception (Diagnostic.Rejected _ | Refusal.Refused _) -> true in
      check "a later word is not a name" (rejected "f then");
      check "a prefix word is not a name" (rejected "f neg");
      equal "if p then a else b" "Words.larger p (Words.larger a b)";
      equal "neg a" "negated a";
      let printed text =
        Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      (* The printer keeps the qualified name, which reads back whatever
         argument follows it, as [box (a)] would not. *)
      List.iter (fun text -> equal (printed text) text) ["Words.larger a b"; "Words.box (f a)"; "larger_of a b"];
      check_eq "the notation prints as itself" ~show:Fun.id "larger(a; b)" (printed "larger_of a b"));

  run "a bar binds a touching bracket only where it closes an operand" (fun () ->
      (* The bar both opens and closes [|x|], and the bracket both glues to
         an operand, as the image [f[s]], and opens an interval. *)
      let t = theory "Brackets"
        |> fun t -> execute t "def magnitude : α → α where magnitude x = x"
        |> fun t -> execute t {|notation magnitude_bars : "|" x:0 "|" at 1001 = magnitude x|}
        |> fun t -> execute t "def image : (α → β) → α → β where image f s = f s"
        |> fun t -> execute t {|notation function_image : f:1001 glued "[" s:0 "]" at 1001 = image f s|}
        |> fun t -> execute t "def interval : α → α → α where interval a b = a"
        |> fun t -> execute t {|notation closed_interval : "[" a:0 "," b:0 "]" at 1001 = interval a b|}
        |> fun t -> execute t {|notation open_interval : "]" a:0 "," b:0 "[" at 1001 = interval b a|} in
      let equal left right = check (left ^ " reads as " ^ right) (equal t left right) in
      equal "|[a, b]|" "magnitude (interval a b)";
      equal "|]a, b[|" "magnitude (interval b a)";
      equal "|f[s]|" "magnitude (image f s)";
      equal "|f|[s]" "image (magnitude f) s";
      equal "f[s]" "image f s";
      equal "f [a, b]" "f (interval a b)";
      equal "f[[a, b]]" "image f (interval a b)";
      equal "g |x|" "g (magnitude x)";
      equal "g |x| = |f[s]|" "g (magnitude x) = magnitude (image f s)";
      (* The middle bar closes [|x |] in a reading that fails, and opens the
         inner bars in the one that succeeds, where the bracket after it
         opens an interval. *)
      equal "|x |[a, b]| |" "magnitude (x (magnitude (interval a b)))");

  run "consider tells separating bars from notation in a proof" (fun () ->
      let source = Source.make ~uri:"file:///Considered.grd" ~version:0 {|
theory Considered where

notation held : "|" x:0 "|" at 1001 = x ∧ ⊤

lemma chosen:
  assumes p
    shows ⊤
proof -
  consider (a) |p| | (b) |p| ∧ |p| | (c) q where |q| ∧ q = p
    using assms by blast
  then show ?thesis by truth
qed


|} in
      check_ok "consider with bars" (parse_theory source |> success |> Theory_document.check (theory "Considered")));

  run "a term spells command and proof-step words where no command or step begins" (fun () ->
      let check_source name text =
        let source = Source.make ~uri:("file:///" ^ name ^ ".grd") ~version:0 text in
        parse_theory source |> success |> Theory_document.check (theory name) in
      let accepted name text = match check_source name text with
        | Ok _ -> ()
        | Error diagnostic -> check (name ^ ": " ^ Diagnostic.to_string diagnostic) false in
      accepted "Reused" {|
theory Reused where

notation closure : "fun" binder x "->" body:1 at 1 = (λx. body)

notation guarded : "match" s:0 "with" "|" a:1 at 1 = s ∧ a

data wrapped = Wrap prop

def both : prop → prop → prop where
  both = fun x -> fun y -> x ∧ y

fun unwrap : wrapped → prop where
  unwrap (Wrap x) = x

lemma unwrapped:
  shows unwrap (Wrap q) = q
  by (simp add: unwrap.simps)

lemma matched:
  assumes h: p ∧ q
  shows (fun x -> match x with | q) p
proof -
  let ?m = match p with | q
  note h with h have m: ?m
    by (exact h)
  from m show ?thesis
    by simp
qed
|};
      (* A step word that begins a line still begins a step. *)
      (match check_source "Broken" {|
theory Broken where

notation guarded : "match" s:0 "with" "|" a:1 at 1 = s ∧ a

lemma split:
  assumes h: p ∧ q
  shows p ∧ q
proof -
  let ?m = match p
    with | q
  show ?thesis
    by (exact h)
qed
|} with
       | Ok _ -> check "a line-initial with ends the term before it" false
       | Error diagnostic ->
           check "the term ends before a line-initial with"
             (String.starts_with ~prefix:"file:///Broken.grd:10:19: expected" (Diagnostic.to_string diagnostic))));

  run "invalid structured notation cannot enter the grammar" (fun () ->
      let make pattern expansion =
        try Mixfix.make ~name:(Ident.of_string "bad") ~precedence:10 ~pattern ~expansion:(Mixfix.term_expansion expansion) ()
        with Mixfix.Invalid {message; _} -> Refusal.refuse message in
      refused_with "empty literal" "notation bad: a literal cannot be empty or contain whitespace" (fun () -> make [Literal [""]] (Constant "T"));
      refused_with "whitespace in literal" "notation bad: a literal cannot be empty or contain whitespace" (fun () -> make [Literal ["%% %%"]] (Constant "T"));
      refused_with "a separator of a command is reserved" "notation bad: reserved keyword where" (fun () -> make [Literal ["where"]] (Constant "T"));
      refused_with "so is a separator of a statement" "notation bad: reserved keyword shows" (fun () -> make [Literal ["shows"]] (Constant "T"));
      refused_with "and one of a claim and its proof" "notation bad: reserved keyword by" (fun () -> make [Literal ["by"]] (Constant "T"));
      refused_with "and a spelling among others" "notation bad: reserved keyword and" (fun () -> make [Literal ["∧∧"; "and"]] (Constant "T"));
      ignore (make [Literal ["fun"]] (Constant "T"));
      ignore (make [Literal ["with"]] (Constant "T"));
      refused_with "a term keyword cannot spell an infix operator" "notation bad: term keyword in cannot continue a term"
        (fun () -> make [Mixfix.Argument ("x", 7); Literal ["∈"; "in"]; Mixfix.Argument ("s", 7)] (Mixfix.Parameter "x"));
      ignore (make [Literal ["Σ"]; Binder "i"; Literal ["in"]; Mixfix.Argument ("s", 7); Literal ["."]; Mixfix.Argument ("b", 0)]
                (Application (Parameter "s", Abstraction ("i", Parameter "b"))));
      refused_with "literal required" "notation bad: a pattern needs a literal token, a numeral, a character or a string" (fun () -> make [Mixfix.Argument ("x", 0)] (Mixfix.Parameter "x"));
      refused_with "slot kinds checked" "notation bad: wrong kind of slot x" (fun () -> make [Literal ["bind"]; Binder "x"] (Parameter "x"));
      refused_with "unused argument rejected" "notation bad: unused slot x" (fun () -> make [Literal ["empty"]; Argument ("x", 0)] (Constant "T"));
      refused_with "unused binder rejected" "notation bad: unused slot x" (fun () -> make [Literal ["bind"]; Binder "x"] (Constant "T"));
      ignore (make [Literal ["both"]; Binder "x"; Argument ("a", 0); Argument ("b", 0)]
                (Application (Abstraction ("x", Parameter "a"), Abstraction ("x", Parameter "b"))));
      refused_with "a binder labels no abstraction inside its own"
        "notation bad: binder x labels an abstraction inside another it labels" (fun () ->
          make [Literal ["nest"]; Binder "x"; Argument ("a", 0)] (Abstraction ("x", Abstraction ("x", Parameter "a"))));
      refused_with "a pattern's template abstracts over a slot once"
        "notation bad: binder a is used more than once in a pattern's template" (fun () ->
          try Mixfix.make ~name:(Ident.of_string "bad") ~precedence:Mixfix.atom_precedence
                ~pattern:[Literal ["<"]; Binder "a"; Literal [">"]]
                ~expansion:(Mixfix.Pattern {category = "binder"; body = "body"; template = Application (Abstraction ("a", Parameter "body"), Abstraction ("a", Parameter "body"))})
                ()
          with Mixfix.Invalid {message; _} -> Refusal.refuse message);
      refused_with "duplicate slots rejected" "notation bad: duplicate slot x" (fun () -> make [Literal ["duplicate"]; Argument ("x", 0); Argument ("x", 0)] (Parameter "x"));
      refused_with "a literal is UTF-8 text" "notation bad: a literal must be UTF-8 text" (fun () -> make [Literal ["\xff"]] (Constant "T"));
      check "the item at fault is identified"
        (match Mixfix.make ~name:(Ident.of_string "bad") ~precedence:10 ~pattern:[Literal ["unused"]; Argument ("x", 0)]
                 ~expansion:(Mixfix.term_expansion (Constant "T")) () with
         | _ -> false
         | exception Mixfix.Invalid {item = Some 1; message} -> message = "notation bad: unused slot x"
         | exception Mixfix.Invalid _ -> false);
      refused_with "foreign constants rejected at registration" "notation bad: constant Missing.constant is not declared" (fun () ->
          let notation = make [Literal ["foreign"]] (Constant "Missing.constant") in
          Theory.apply (theory "Use") (Command.Notation notation)));
  run "a notation's local binders are scoped to their own abstractions" (fun () ->
      let t = theory "LocalBinders"
        |> fun t -> execute t {|def exits : prop → (nat → prop) → (prop → prop) → prop where
  exits p early fault = (p ∨ early Zero ∨ fault ⊤)|}
        |> fun t -> execute t {|notation normal : "NORMAL" p:1001 at 1001 = exits p (λ_. ⊥) (λ_. ⊥)|}
        |> fun t -> execute t {|notation tested : "TESTED" p:1001 at 1001 = exits p (λx. x = Zero) (λx. x)|} in
      let print text =
        let term = Theory.parse_term t text in
        let printed = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) term in
        check ("reads back " ^ text) (Kernel.alpha_equal term (Theory.parse_term t printed));
        printed in
      check_eq "the two wildcards can bind different types" ~show:Fun.id "NORMAL ⊤"
        (print "exits ⊤ (λn. ⊥) (λp. ⊥)");
      check_eq "each reference uses its own local binder" ~show:Fun.id "TESTED ⊤"
        (print "exits ⊤ (λn. n = Zero) (λp. p)");
      check "a non-constant postcondition cannot be omitted"
        (not (contains (print "exits ⊤ (λn. ⊥) (λp. p)") "NORMAL")));
  run "a binder slot may label several abstractions" (fun () ->
      let t = theory "Shared"
        |> fun t -> execute t {|def asymptotic : γ → (α → β) → (α → β) → prop where asymptotic L f g = (f = g)|}
        |> fun t -> execute t {|def both : (α → prop) → (β → prop) → prop where both p q = ((∀x. p x) ∧ (∀y. q y))|}
        |> fun t -> execute t {|notation asymptotic : left:7 "=O[" binder n over left right "→" L:0 "]" right:7 at 6 =
  asymptotic L (λn. left) (λn. right)|}
        |> fun t -> execute t {|notation both : "BOTH" binder n over p q "." p:5 "AND" q:5 at 0 = both (λn. p) (λn. q)|} in
      let print text = Printer.string_of_term_in (Printer.options (Theory.syntax t)) (Theory.scope t) (Theory.parse_term t text) in
      let prints text expected =
        check_eq ("prints " ^ text) ~show:Fun.id expected (print text);
        check ("reads back " ^ text) (equal t expected text) in
      check "each abstraction binds the written variable"
        (equal t "f n =O[n → L] g n" "asymptotic L (λn. f n) (λn. g n)");
      check "the abstractions bind it at one type"
        (equal t "BOTH n. (n : nat) = n AND n = n" "both (λn : nat. n = n) (λn : nat. n = n)");
      check "an annotation types every abstraction"
        (equal t "BOTH (n : nat). n = n AND n = n" "both (λn : nat. n = n) (λn : nat. n = n)");
      refused_at "the types must agree" ~at:"1:27" "cannot unify nat with prop [elaboration.failed]" (fun () -> Theory.parse_term t "BOTH n. (n : nat) = n AND (n : prop) = n");
      check "the filter lies outside the abstractions"
        (equal t "f n =O[n → h n] g n" "asymptotic (h n) (λm. f m) (λm. g m)");
      prints "asymptotic L (λn. f n) (λn. g n)" "f n =O[n → L] g n";
      prints "asymptotic L (λn. f n) (λm. g m)" "f n =O[n → L] g n";
      prints "both (λn : nat. n = n) (λm : nat. m = m)" "BOTH (n : nat). n = n AND n = n";
      prints "asymptotic L (λn. f n) (λm. g m n)" "f n' =O[n' → L] g n' n";
      prints "asymptotic (h n) (λn. f n) (λn. g n)" "f n' =O[n' → h n] g n'";
      prints "asymptotic L f g" "asymptotic L f g";
      prints "asymptotic L (λn. f n) g" "asymptotic L (λn. f n) g");
  run "long statements read back where a tighter notation shares their connectives" (fun () ->
      (* A formula syntax overloads [⊥], [∧] and [∀], its conjunction binding
         more tightly than the logic's, as a first-order syntax does. The
         equation bundles of the definitions over a sixteen-constructor type,
         one of them of more than a hundred equations of a polymorphic type,
         are each a chain of overloaded conjunctions: each choice in them is
         settled by the types of the term it is an operand of, and their
         display reads back. *)
      let shapes = List.init 15 (Printf.sprintf "Shape%d") in
      let text = String.concat "\n" ([
          "theory Overloaded where";
          "";
          "data form α = Falsum | Both (form α) (form α) | Every α (form α)";
          "";
          "notation form_falsity : \"⊥\" at 1001 = Falsum";
          "";
          "notation form_conjunction : infixr \"∧\" at 35 = Both";
          "";
          "notation form_universal : \"∀\" name:1001 \".\" body:0 at 0 = Every name body";
          "";
          "data shape α = Point α | " ^ String.concat " | " shapes;
          "";
          "fun holds : shape (α → prop) → α → prop where";
          "  holds (Point relation) p = relation p |";
          "  holds _ p = ⊥";
          "";
          "fun meet : α → shape α → shape α → shape α where";
          "  meet a (Point x) (Point y) = Point a |" ] @
          List.init 6 (fun i -> Printf.sprintf "  meet a Shape%d Shape%d = Shape%d |" i i i) @ [
          "  meet a _ _ = Shape0";
          "" ]) in
      let read name =
        if Theory_name.to_string name = "Overloaded" then Ok (Source.make ~uri:"memory:///Overloaded.grd" ~version:0 text)
        else Error "no source" in
      let _, entry = Theory_loader.load ~jobs:1 (Theory_loader.create base) ~read (Theory_name.of_string "Overloaded") |> success in
      match Theory_loader.checked entry with
      | None -> check "the overloaded theory checks" false
      | Some checked ->
          let report = Statement_round_trip.check checked in
          (* The first bundle as written without binder types: each [⊥] can
             be read only as the logic's, for the [⇔] it is an operand of. *)
          let plain = String.concat " ∧ " ("(∀relation p. holds (Point relation) p ⇔ relation p)"
                                           :: List.map (Printf.sprintf "(∀p. holds %s p ⇔ ⊥)") shapes) in
          (match Parser.parse_prop (Theory.syntax checked.theory) ~scope:(Theory.scope checked.theory) plain with
           | _ -> ()
           | exception Refusal.Refused {reason = message; _} -> check ("the bundle reads without binder types: " ^ message) false);
          check "the equation bundles are examined" (report.theorems >= 2);
          check_eq "every statement reads back" ~show:(String.concat "\n") [] report.failures);

  run "a literal spelt with a dot is one token, and a qualified name still splits" (fun () ->
      let t = theory "Dotted"
        |> fun t -> execute t {|def holds : prop where holds = ⊤|}
        |> fun t -> execute t {|notation branch_not_equal : "B.NE" at 1001 = Dotted.holds|} in
      check "the dotted literal reads as a notation" (equal t "B.NE" "Dotted.holds");
      check "a qualified name still reads as a name" (equal t "Dotted.holds" "Dotted.holds");
      check "the literal stands as an operand" (equal t "B.NE ∧ B.NE" "Dotted.holds ∧ Dotted.holds");
      check "an unregistered dotted name is still split at its dot"
        (match Theory.parse_term t "B.EQ" with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} -> Text.contains message "B"));

  run "translation coverage bounds the product before enumerating it" (fun () ->
      let declaration n =
        let names = List.init n (fun i -> "x" ^ string_of_int i) in
        "notation bulk : \"bulk\" "
        ^ String.concat " \";\" " (List.map (fun name -> name ^ ":choice") names)
        ^ " at 1001 where bulk " ^ String.concat " " names ^ " = "
        ^ String.concat " ∧ " (List.map (fun name -> "(Coverage.decode " ^ name ^ ")") names) in
      let t = theory "Coverage"
        |> fun t -> execute t {|syntax left : choice ::= "L" x:1001|}
        |> fun t -> execute t {|syntax right : choice ::= "R" x:1001|}
        |> fun t -> execute t {|notation decode : "decode" c:choice at 1001
  where decode (left x) = x | decode (right x) = x|} in
      ignore (execute t (declaration 12));
      List.iter (fun n ->
          refused_at "oversized coverage product" ~at:"1:10"
            "too many combinations of productions to check [notation.invalid]"
            (fun () -> execute t (declaration n))) [13; 32]);
  run "a declaration is found by its canonical name in every table built from others" (fun () ->
      let words = ref 0 in
      let declare name = incr words; Mixfix.make ~name:(Ident.of_string name) ~precedence:1001
          ~pattern:[Literal [Printf.sprintf "word%d" !words]] ~expansion:(Type (Type_constructor ("nat", []))) () in
      let names = ["Left.one"; "Left.Inner.two"; "Right.three"; "four"; "a'"; "a.b"] in
      let left = Notation.add_mixfixes Notation.empty (List.map declare ["Left.one"; "Left.Inner.two"; "four"]) in
      let right = Notation.add_mixfixes Notation.empty (List.map declare ["Right.three"; "a'"; "a.b"]) in
      let found table name = Option.map (fun (m : Mixfix.t) -> Ident.to_string m.name) (Notation.find table name) in
      let all name = [name] in
      check "an empty table finds nothing" (List.for_all (fun name -> found Notation.empty name = None) names);
      check "declarations added in one pass are found"
        (List.for_all (fun name -> found left name = Some name) (all "Left.one" @ all "Left.Inner.two" @ all "four"));
      check "a declaration of another table is not" (found left "Right.three" = None);
      let merged = Notation.merge [left; right] in
      check "a merged table finds every declaration" (List.for_all (fun name -> found merged name = Some name) names);
      let added = Notation.add_mixfix merged (declare "late.five") in
      check "a declaration added later is found beside the earlier ones"
        (found added "late.five" = Some "late.five" && List.for_all (fun name -> found added name = Some name) names);
      check "and the table it was added to is unchanged" (found merged "late.five" = None);
      check "a table with a declaration removed no longer finds it"
        (found (Notation.difference merged right) "Right.three" = None
         && found (Notation.difference merged right) "four" = Some "four");
      check "a name is matched as spelled, not as a prefix" (found merged "Left" = None && found merged "Left.one." = None);
      let moved = Notation.map_origins (fun range -> range) merged in
      check "relocating origins keeps the names" (List.for_all (fun name -> found moved name = Some name) names));
  run "tables that agree are one object, and tables that nearly agree share what they agree on" (fun () ->
      let declare index = Mixfix.make ~name:(Ident.of_string (Printf.sprintf "Shared.operation%d" index)) ~precedence:1001
          ~pattern:[Literal [Printf.sprintf "operation%d" index]] ~expansion:(Type (Type_constructor ("nat", []))) () in
      let declarations = List.init 512 declare in
      (* What each theory of a library contributes, joined afresh by every
         theory that imports it, in whatever order. *)
      let contributions = List.map (fun declaration -> Notation.add_mixfix Notation.empty declaration) declarations in
      let ancestry = Notation.merge contributions in
      check "joined in another order, the table is the same object" (Notation.merge (List.rev contributions) == ancestry);
      check "so is one made by declaring" (Notation.add_mixfixes Notation.empty (List.rev declarations) == ancestry);
      let theory index = Notation.merge (Notation.add_mixfix Notation.empty (declare index) :: contributions) in
      let first = theory 1000 and second = theory 1001 in
      check "tables of different declarations are not" (first != second);
      check "a table less its own declarations is its ancestry's" (Notation.difference first (Notation.difference first ancestry) == ancestry);
      let words value = Obj.reachable_words (Obj.repr value) in
      let alone = words ancestry - words declarations in
      let beside = words (ancestry, first, second) - words ancestry in
      check (Printf.sprintf "two descendants take little beside the table they share (%d words beside %d)" beside alone)
        (10 * beside < alone);
      let kept = Notation.in_scope Namespace.empty ancestry in
      check "one scope of equal tables is one table" (Notation.in_scope Namespace.empty (Notation.merge (List.rev contributions)) == kept));
  run "theories that share an ancestor share its grammar" (fun () ->
      let declare index =
        let operator = Printf.sprintf "operator%d" index in
        Mixfix.make ~name:(Ident.of_string ("Shared." ^ operator)) ~precedence:(10 * (index mod 20) + 10)
          ~pattern:[Argument ("x", 10 * (index mod 20) + 11); Literal [operator]; Argument ("y", 10 * (index mod 20) + 10)]
          ~expansion:(Mixfix.term_expansion (Application (Application (Constant "f", Parameter "x"), Parameter "y"))) () in
      let ancestry = Notation.activate_mixfixes Notation.empty (List.init 400 declare) in
      let theory index = Notation.activate_mixfix ancestry (declare index) in
      let first = theory 1000 and second = theory 1001 in
      let ancestor = Math_syntax.compiled ancestry in
      let descendants = Math_syntax.compiled first, Math_syntax.compiled second in
      let words value = Obj.reachable_words (Obj.repr value) in
      let alone = words (ancestor, ancestry) - words ancestry in
      let beside = words (ancestor, descendants, ancestry, first, second) - words (ancestor, ancestry, first, second) in
      check (Printf.sprintf "two descendants' tables take little beside their ancestor's (%d words beside %d)" beside alone)
        (4 * beside < alone));
  run "a notation that associates both ways is refused for its ambiguity as a limit, not a verdict" (fun () ->
      let either = Mixfix.make ~name:(Ident.of_string "either") ~precedence:50
          ~pattern:[Argument ("x", 50); Literal ["⊗"]; Argument ("y", 50)]
          ~expansion:(Mixfix.term_expansion (Application (Application (Constant "f", Parameter "x"), Parameter "y"))) () in
      let notation = Notation.activate_mixfix Notation.empty either in
      let read operands = Math_syntax.parse_term notation (Source.whole (Source.make ~uri:"file:///Either.grd" ~version:0
          (String.concat " ⊗ " (List.init operands (Printf.sprintf "x%d"))))) in
      check "three operands read in both ways" (Result.is_ok (read 3));
      let refusal () = match read 400 with
        | Ok _ -> None
        | Error diagnostic -> Some (Diagnostic.code_name diagnostic.code, diagnostic.exhausted, diagnostic.primary.stop, diagnostic.message) in
      let first = refusal () in
      check "four hundred spend the allowance" (match first with
          | Some ("parse.resource", true, _, message) -> Text.contains message Parse_allowance.variable
          | Some _ | None -> false);
      check "at the same place every time" (refusal () = first));
  run "spacing is asked of any text, and text that is not UTF-8 is not read apart" (fun () ->
      let t = theory "Spacing" in
      let notation = Notation.in_scope (Theory.scope t) (Theory.syntax t).notation in
      check "two names written together are one token" (not (Math_syntax.lexes_apart notation "a" "b"));
      check "a name against a parenthesis is two" (Math_syntax.lexes_apart notation "a" "(");
      check "a name begins a longer text" (Math_syntax.begins_apart notation "a" "(b");
      List.iter (fun (left, right) ->
          check "lexes apart is false, and raises nothing" (not (Math_syntax.lexes_apart notation left right));
          check "begins apart is false, and raises nothing" (not (Math_syntax.begins_apart notation left right)))
        ["a", "\xFF"; "\xC3", "("; "(", "\x80"]);
  finish ()
