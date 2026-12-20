(** A string interface admits only its exact checked roles, source laws and coding. *)
open Graded
open Check
open Kernel

let imports =
    ["Algebra.Monoid"; "Algebra.OrderedSemiring"; "Algebra.Semiring";
     "Arithmetic.Natural.Addition"; "Arithmetic.Natural.Algebra"; "Arithmetic.Natural.Basic";
     "Arithmetic.Natural.Bounds";
     "Arithmetic.Natural.Comparison"; "Arithmetic.Natural.Decision";
     "Arithmetic.Natural.Subtraction";
     "Data.Boolean.Basic"; "Data.Char.Basic"; "Data.Char.Equality";
     "Data.List.Basic"; "Data.List.Equality"; "Data.List.Prefix"; "Data.Nat.Equality"; "Data.String.Basic";
     "Foundations.DecidableEquality";
     "Logic.SMT.Strings.Reflection"]
let regex = "Computability.FormalLanguage.Regular.Expression.Extended.Basic"
module Fixture = Fixture.Make (struct let theories = imports @ [regex] end)

let theory = (success (check_document Fixture.theory
    ("theory StringFixture where\n" ^ String.concat "" (List.map (fun name -> "open import " ^ name ^ "\n") imports)
     ^ "import " ^ regex ^ "\n"))).theory
let signature = Theory.signature theory
let parse text = Parser.parse_term (Theory.syntax theory) ~scope:(Theory.scope theory) text
let typed text ty = parse ("(" ^ text ^ " : " ^ ty ^ ")")
let role_sources =
  ["source_append", ("Data.List.Basic.append", "string → string → string");
   "source_length", ("Data.List.Basic.length", "string → ℕ");
   "empty_word", ("Data.List.Basic.Nil", "string")]
let roles = List.map (fun (role, (text, ty)) -> role, typed text ty) role_sources

let fact name = List.hd (Theory.fact theory (Ident.of_string name)).theorems
let reversal_term = "source_reverse", typed "Data.List.Basic.reverse" "string → string"
let reversal_facts = ["reverse_append", fact "Data.List.Basic.reverse_append"; "reverse_reverse", fact "Data.List.Basic.reverse_reverse"]
let slicing_terms = ["source_take", typed "Data.List.Basic.take" "ℕ → string → string";
                     "source_drop", typed "Data.List.Basic.drop" "ℕ → string → string"]
let slicing_facts = ["take_drop", fact "Data.List.Basic.take_drop";
                     "take_append_length", fact "Data.List.Prefix.take_append_length";
                     "drop_append_length", fact "Data.List.Prefix.drop_append_length"]
let whole_slice_facts = ["take_length", fact "Data.List.Basic.take_length";
                         "drop_length", fact "Data.List.Basic.drop_length"]
let slice_length_terms = ["natural_le", typed "(≤)" "ℕ → ℕ → prop";
                          "natural_subtract", typed "(-)" "ℕ → ℕ → ℕ"]
let slice_length_facts = ["length_take", fact "Data.List.Basic.length_take";
                          "length_take_le", fact "Data.List.Basic.length_take_le";
                          "length_drop", fact "Data.List.Basic.length_drop"]
let make ?(signature = signature) ?(terms = reversal_term :: roles) ?(reversal = reversal_facts) ?(lengths = [])
    ?(slicing = []) () =
  Reflection_registry.entry signature ~name:(Ident.of_string "StringFixture.words") ~handler:"string"
    ~carrier:(type_of (parse "(\"\" : string)"))
    ~checker:(parse "Logic.SMT.Strings.Reflection.checked")
    ~interpretation:(parse "Logic.SMT.Strings.Reflection.valid")
    ~soundness:(fact "Logic.SMT.Strings.Reflection.soundness")
    ~terms ~facts:(reversal @ lengths @ slicing) ()

let entry = make ()
let descriptor = Reflective_strings.create signature entry

let () =
  run "slice capabilities require exact complete source laws" (fun () ->
      let create ?(terms = slicing_terms) ?(facts = slicing_facts) () =
        Reflective_strings.create signature (make ~terms:(terms @ (reversal_term :: roles)) ~slicing:facts ()) in
      refused_with "a partial slicing capability cannot be registered"
        "string reflection: slicing needs source_take, source_drop, take_drop, take_append_length and drop_append_length together"
        (fun () -> create ~facts:(List.remove_assoc "take_drop" slicing_facts) ());
      refused_with "the source take operation cannot silently be replaced by drop"
        "string reflection: take_drop has another source operation or law scheme"
        (fun () -> create ~terms:["source_take", List.assoc "source_drop" slicing_terms;
                                "source_drop", List.assoc "source_drop" slicing_terms] ());
      refused_with "a swapped prefix law is refused by its exact source scheme"
        "string reflection: take_append_length has another source operation or law scheme"
        (fun () -> create ~facts:(("take_append_length", List.assoc "drop_append_length" slicing_facts)
            :: List.remove_assoc "take_append_length" slicing_facts) ()));
  run "whole-word law pairs remain explicit and exact" (fun () ->
      let create facts = Reflective_strings.create signature
          (make ~terms:(slicing_terms @ (reversal_term :: roles)) ~slicing:(slicing_facts @ facts) ()) in
      refused_with "whole-word laws cannot bypass the required source slicing operations"
        "string reflection: slice length and whole-word laws require the source slicing capability"
        (fun () -> Reflective_strings.create signature (make ~slicing:whole_slice_facts ()));
      refused_with "a partial whole-word pair is refused"
        "string reflection: whole-word cuts need take_length and drop_length together"
        (fun () -> create [List.hd whole_slice_facts]);
      refused_with "a recomposition theorem cannot stand in for a whole-word prefix theorem"
        "string reflection: take_length has another universal operand count"
        (fun () -> create ["take_length", List.assoc "take_drop" slicing_facts;
                          "drop_length", List.assoc "drop_length" whole_slice_facts]);
      let terms = ("empty_word", parse "\"nonempty\"") :: List.remove_assoc "empty_word"
          (slicing_terms @ (reversal_term :: roles)) in
      refused_with "the registered empty suffix must match the actual whole-word law"
        "string reflection: drop_length has another source operation or law scheme"
        (fun () -> Reflective_strings.create signature
            (make ~terms ~slicing:(slicing_facts @ whole_slice_facts) ())));
  run "slice-length capabilities preserve exact operations" (fun () ->
      let terms = slice_length_terms @ slicing_terms @ (reversal_term :: roles) in
      let create ?(terms = terms) facts = Reflective_strings.create signature
          (make ~terms ~slicing:(slicing_facts @ facts) ()) in
      refused_with "slice-length laws cannot bypass the required source slice operations"
        "string reflection: slice length and whole-word laws require the source slicing capability"
        (fun () -> Reflective_strings.create signature
            (make ~terms:(slice_length_terms @ (reversal_term :: roles)) ~slicing:slice_length_facts ()));
      refused_with "a partial slice-length capability is refused"
        "string reflection: slice lengths need natural_le, natural_subtract, length_take, length_take_le and length_drop together"
        (fun () -> create (List.remove_assoc "length_take" slice_length_facts));
      refused_with "addition cannot silently replace natural truncated subtraction"
        "string reflection: length_drop has another source operation or law scheme"
        (fun () -> create ~terms:(("natural_subtract", typed "(+)" "ℕ → ℕ → ℕ")
            :: List.remove_assoc "natural_subtract" terms) slice_length_facts);
      refused_with "strict comparison cannot replace the source non-strict guard"
        "string reflection: length_take has another source operation or law scheme"
        (fun () -> create ~terms:(("natural_le", typed "(<)" "ℕ → ℕ → prop")
            :: List.remove_assoc "natural_le" terms) slice_length_facts));
  run "symbolic length capabilities preserve schemas and dictionaries" (fun () ->
      let addition = typed "((+) : ℕ → ℕ → ℕ)" "ℕ → ℕ → ℕ" in
      let lengths = ["length_append", fact "Data.List.Basic.length_append"] in
      let terms = ("natural_add", addition) :: reversal_term :: roles in
      let create ?(terms = terms) ?(lengths = lengths) () =
        Reflective_strings.create signature (make ~terms ~lengths ()) in
      refused_with "symbolic length operation without its source proof is refused"
        "string reflection: symbolic append lengths need natural_add and length_append together"
        (fun () -> create ~lengths:[] ());
      refused_with "symbolic length proof without its operation is refused"
        "string reflection: symbolic append lengths need natural_add and length_append together"
        (fun () -> create ~terms:(reversal_term :: roles) ());
      refused_with "an unrelated closed natural operation cannot borrow length_append"
        "string reflection: length_append has another source operation or law scheme"
        (fun () -> create ~terms:(("natural_add", parse "(λm n : ℕ. m)") :: reversal_term :: roles) ());
      refused_with "a different closed word theorem is not the length-sum schema"
        "string reflection: length_append has another universal operand count"
        (fun () -> create ~lengths:["length_append", fact "Data.List.Basic.length_reverse"] ());
      let a = make_variable ("length_a", type_of (parse {|("" : string)|}))
      and b = make_variable ("length_b", type_of (parse {|("" : string)|})) in
      let permuted = Logic.specialise_matching_list [a; b] (fact "Data.List.Basic.length_append")
          |> Logic.generalise_list [b; a] in
      check "independent universal order is matched by the checked schema"
        (match create ~lengths:["length_append", permuted] () with _ -> true | exception Refusal.Refused _ -> false);
      let head, arguments = Syntax.strip_applications addition in
      let dictionary = match arguments with [dictionary] -> dictionary | _ -> failwith "expected the actual closed plus dictionary" in
      let name = "StringFixture.other_plus_dictionary" in
      let extended, _ = new_basic_definition signature
          (Syntax.make_equation (make_variable (name, type_of dictionary), dictionary)) in
      let alternate = make_application (head, make_constant extended (name, [])) in
      let entry = make ~signature:extended ~terms:(("natural_add", alternate) :: reversal_term :: roles) ~lengths () in
      refused_with "a fresh closed dictionary cannot borrow a theorem about the canonical dictionary"
        "string reflection: length_append has another source operation or law scheme"
        (fun () -> Reflective_strings.create extended entry));
  run "the explicit ABI rejects missing and mistyped source roles" (fun () ->
      refused_with "a missing source role is not guessed from names"
        "reflection interface: missing term role empty_word"
        (fun () -> Reflective_strings.create signature (make ~terms:(reversal_term :: List.remove_assoc "empty_word" roles) ()));
      let terms = reversal_term :: ("source_length", parse "Logic.SMT.Strings.Reflection.valid") :: List.remove_assoc "source_length" roles in
      refused_with "operation role types are checked before quotation"
        "string reflection: wrong type for role source_length"
        (fun () -> Reflective_strings.create signature (make ~terms ())));
  run "reversal roles validate exact closed laws" (fun () ->
      refused_with "a partial reversal vocabulary is refused"
        "string reflection: right cancellation needs source_reverse, reverse_append and reverse_reverse together"
        (fun () -> Reflective_strings.create signature (make ~reversal:[] ()));
      let identity = parse "(λword : string. word)" in
      let wrong_terms = ("source_reverse", identity) :: roles in
      refused_with "an admitted same-typed foreign operation cannot borrow the reversal laws"
        "string reflection: reverse_append has another source operation or law scheme"
        (fun () -> Reflective_strings.create signature (make ~terms:wrong_terms ()));
      refused_with "reversal evidence remains nominally admitted by the receiving signature"
        "reflection interface: the carrier is foreign to this signature"
        (fun () -> Reflective_strings.create Signature.initial entry);
      let wrong_laws = ["reverse_append", fact "Data.List.Basic.reverse_map";
                        "reverse_reverse", fact "Data.List.Basic.reverse_reverse"] in
      refused_with "another closed source law is not the registered reversal scheme"
        "string reflection: reverse_append has another source operation or law scheme"
        (fun () -> Reflective_strings.create signature (make ~reversal:wrong_laws ())));
  run "the optional coding role codes the carrier's letters" (fun () ->
      let create role = Reflective_strings.create signature
          (make ~terms:(("coding", role) :: reversal_term :: roles) ()) in
      let coding = parse ("(" ^ regex ^ ".Coding Data.Char.Basic.code [] : " ^ regex ^ ".coding char)") in
      check "an interface without the role binds no coding"
        (Option.is_none (Reflective_strings.coding descriptor));
      check "the bound coding is the role term itself"
        (match Reflective_strings.coding (create coding) with
         | Some bound -> Kernel.alpha_equal bound coding
         | None -> false);
      refused_with "a coding of another letter type is refused"
        "string reflection: wrong type for role coding"
        (fun () -> create (parse ("(" ^ regex ^ ".Coding (λn. n) [] : " ^ regex ^ ".coding ℕ)")));
      refused_with "a role of the carrier's own type is refused"
        "string reflection: wrong type for role coding"
        (fun () -> create (parse "(\"\" : string)"));
      refused_with "an open coding is refused"
        "reflection interface: quotation terms must be closed"
        (fun () -> create (parse ("(k : " ^ regex ^ ".coding char)"))));

  finish ()
