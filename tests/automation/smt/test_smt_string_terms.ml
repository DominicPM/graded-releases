(** Quotation of source words through the strings interface: literal words
    of the alphabet, concatenations, lengths and slices at the natural
    numbers, and memberships at the bound coding quote to the engine's
    string operators, and every such position denotes exactly its kernel
    term. A letter outside SMT-LIB's alphabet, an expression with a free
    variable, or an interface without the optional roles leaves the term
    uninterpreted. *)
open Graded
open Check
open Kernel

module Engine = Graded_solvers.Smt_engine
module SMT = Engine.Logic.SMT
module Table = SMT.Terms.Table
module Operator = SMT.Terms.Operator
module Sort = SMT.Terms.Sort
module Str = SMT.Strings.Theory.Operator
module Regex = Engine.Computability.FormalLanguage.Regular.Expression.Extended.Basic

let regex = "Computability.FormalLanguage.Regular.Expression.Extended.Basic"
let classes = "Computability.FormalLanguage.Regular.Expression.Extended.Classes"
let reglan = "Logic.SMT.Strings.Theory.RegLan"
let imports =
    ["Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Semiring";
     "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic";
     "Arithmetic.Natural.Bounds";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
     "Arithmetic.Natural.Subtraction";
     "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality";
     "Data.List.Basic"; "Data.List.Equality"; "Data.List.Prefix"; "Data.Nat.Equality"; "Data.String.Basic";
     "Foundations.DecidableEquality";
     "Logic.SMT.Strings.Reflection"; "Order.Linear"; "Sets.Set.Basic"]
module Fixture = Fixture.Make (struct let theories = imports @ [regex; classes; reglan] end)

let theory = (success (check_document Fixture.theory
    ("theory StringTermsFixture where\n"
     ^ String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)
     ^ String.concat "" (List.map (fun name -> "import " ^ name ^ "\n") [regex; classes; reglan])))).theory
let signature = Theory.signature theory
let parse text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text
let typed text ty = parse ("(" ^ text ^ " : " ^ ty ^ ")")
let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems
let control () = Search_control.start {Search_control.default with max_steps = 1_000_000}
let environment () =
  Theory.algebra theory ~control:(control ()) ~show:(Printer.string_of_term (Printer.options (Theory.syntax theory)))
let datatypes = Environment.datatypes Fixture.environment

let base_roles =
  List.map (fun (role, (text, ty)) -> role, typed text ty)
    (["source_append", ("Data.List.Basic.append", "string → string → string");
      "source_length", ("Data.List.Basic.length", "string → ℕ");
      "empty_word", ("Data.List.Basic.Nil", "string");
      "source_take", ("Data.List.Basic.take", "ℕ → string → string");
      "source_drop", ("Data.List.Basic.drop", "ℕ → string → string")])
let string_roles =
  ["coding", typed (reglan ^ ".unicode_coding") (regex ^ ".coding char");
   "word_cons", typed "Data.List.Basic.Cons" "char → string → string";
   "character", typed "Data.Char.Basic.char_of" "ℕ → char";
   "regex_language", typed (regex ^ ".regex_language") (regex ^ ".coding char → " ^ regex ^ ".regex → set string");
   "word_member", typed "Sets.Set.Basic.member" "string → set string → prop"]
let slicing_facts = ["take_drop", fact "Data.List.Basic.take_drop";
                     "take_append_length", fact "Data.List.Prefix.take_append_length";
                     "drop_append_length", fact "Data.List.Prefix.drop_append_length"]

let interface ?(roles = string_roles) () =
  Reflective_strings.create signature
    (Reflection_registry.entry signature ~name:(Ident.of_string "StringTermsFixture.words") ~handler:"string"
       ~carrier:(type_of (parse "(\"\" : string)"))
       ~checker:(parse "Logic.SMT.Strings.Reflection.checked")
       ~interpretation:(parse "Logic.SMT.Strings.Reflection.valid")
       ~soundness:(fact "Logic.SMT.Strings.Reflection.soundness")
       ~terms:(roles @ base_roles)
       ~facts:slicing_facts ())

let quote_all ?strings terms =
  let environment = environment () in
  let context = Kernel.free_variables_of_list terms in
  let carrier ty = Result.to_option
      (Linear_arithmetic.ordered_carrier environment ~context ~bound:World.intuitionistic ty) in
  let strings = match strings with Some strings -> strings | None -> interface () in
  let quotation = Smt_terms.create ~control:(control ()) ~signature ~carrier ~datatypes ~strings () in
  quotation, List.map (Smt_terms.quote quotation) terms

let node quotation position = Smt_terms.node quotation position
let argument_position quotation position k =
  Option.get (Graded_rational.natural_index (List.nth (node quotation position).Table.arguments k))
let argument quotation position k = node quotation (argument_position quotation position k)
let operator quotation position = (node quotation position).Table.operator

(* Every position that quotation reads, rather than leaves uninterpreted,
   denotes exactly its term. *)
let faithful quotation =
  let term = Smt_terms.term quotation in
  for position = 2 to Smt_terms.size quotation - 1 do
    let n = node quotation position in
    match n.Table.operator with
    | Operator.Constant _ | Operator.Function _ -> ()
    | _ -> check (Printf.sprintf "position %d denotes its term" position)
             (Kernel.alpha_equal (Smt_terms.denote quotation term n) (term position))
  done

let star_ab = regex ^ ".Star (" ^ regex ^ ".Characters [" ^ classes ^ ".Interval 97 98])"
let natural = Graded_rational.natural_of_small

let () =
  run "a concatenation with a literal word quotes to Concatenate and Literal at String" (fun () ->
      let quotation, positions = quote_all [parse "(s : string) ++ \"ab\" = t"] in
      let equation = List.hd positions in
      let sum = argument quotation equation 0 in
      check "the concatenation is Concatenate at String"
        (sum.Table.operator = Operator.Text Str.Concatenate && sum.sort = Sort.String);
      let literal = node quotation (Option.get (Graded_rational.natural_index (List.nth sum.Table.arguments 1))) in
      check "\"ab\" is the literal of codes 97 and 98"
        (literal.Table.operator = Operator.Text (Str.Literal [natural 97; natural 98]));
      check "the empty word is the empty literal"
        (let quotation, positions = quote_all [parse "(s : string) = []"] in
         (argument quotation (List.hd positions) 1).Table.operator = Operator.Text (Str.Literal []));
      faithful quotation);
  run "lengths and slices quote at the natural numbers, and denote their terms" (fun () ->
      let quotation, positions =
        quote_all [parse "length (s : string) ≤ 3"; parse "take 2 (s : string) = drop 1 s"] in
      let length = argument quotation (List.nth positions 0) 0 in
      check "the length is Length at Integer" (length.Table.operator = Operator.Text Str.Length
                                              && length.sort = Sort.Integer);
      let slices = List.nth positions 1 in
      check "take and drop are substrings"
        ((argument quotation slices 0).Table.operator = Operator.Text Str.Substring
         && (argument quotation slices 1).Table.operator = Operator.Text Str.Substring);
      faithful quotation;
      let term = Smt_terms.term quotation in
      let s = Smt_terms.quote quotation (parse "(s : string)") in
      let one = Smt_terms.quote quotation (parse "(1 : ℕ)") in
      check "a certificate's character at a position is one letter of the suffix there"
        (Kernel.alpha_equal
           (Smt_terms.denote quotation term
              {Table.operator = Operator.Text Str.At; arguments = [natural s; natural one]; sort = Sort.String})
           (parse "take 1 (drop 1 (s : string))")));
  run "a membership at the bound coding quotes to Member of its expression" (fun () ->
      let quotation, positions =
        quote_all [parse ("(s : string) ∈ " ^ regex ^ ".regex_language " ^ reglan ^ ".unicode_coding ("
                          ^ star_ab ^ ")")] in
      let membership = List.hd positions in
      check "the membership is Member" (operator quotation membership = Operator.Text Str.Member);
      let expression = argument quotation membership 1 in
      check "its expression is the engine's star of the class [97, 98]"
        (expression.Table.operator
         = Operator.Text (Str.Regex (Regex.Star (Regex.Characters [Engine.Interval (natural 97, natural 98)])))
         && expression.sort = Sort.RegularLanguage);
      faithful quotation);
  run "letters outside the alphabet, open expressions and missing roles stay uninterpreted" (fun () ->
      let uninterpreted quotation position = match operator quotation position with
        | Operator.Constant _ | Operator.Function _ -> true
        | _ -> false in
      let quotation, positions =
        quote_all [parse "(\"\\u{30000}\" : string) = s"; parse "(\"\\u{D7FF}\" : string) = s"] in
      check "a letter beyond U+2FFFF is no literal"
        (uninterpreted quotation (argument_position quotation (List.nth positions 0) 0));
      check "U+D7FF, the last letter below the surrogates, is a literal"
        ((argument quotation (List.nth positions 1) 0).Table.operator = Operator.Text (Str.Literal [natural 0xD7FF]));
      let quotation, positions =
        quote_all [parse ("(s : string) ∈ " ^ regex ^ ".regex_language " ^ reglan ^ ".unicode_coding (" ^ regex
                          ^ ".Star r)")] in
      check "an expression with a free variable is no membership" (uninterpreted quotation (List.hd positions));
      let bare = interface ~roles:[] () in
      let quotation, positions = quote_all ~strings:bare [parse "(s : string) ++ \"ab\" = t"] in
      let sum = argument_position quotation (List.hd positions) 0 in
      check "without the letter roles a literal is uninterpreted"
        (operator quotation sum = Operator.Text Str.Concatenate
         && uninterpreted quotation (argument_position quotation sum 1));
      check "an interface without the coding role is refused memberships"
        (match interface ~roles:(List.remove_assoc "coding" string_roles) () with
         | _ -> false
         | exception Refusal.Refused {reason = message; _} -> contains message "memberships need the coding role"));
  finish ()
