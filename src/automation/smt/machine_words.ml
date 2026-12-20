[@@@warning "+4"]

(* A match over the generated SMT engine's operators, sorts or certificate
   steps that recognises some constructors and refuses or passes over the
   rest is marked [@warning "-4"]: a constructor a later export adds falls to
   that catch-all, as it should. *)

open Kernel

module Bv = Graded_solvers.Smt_engine.Logic.SMT.BitVector.Theory.Operator

let refuse message = Refusal.refuse ("smt words: " ^ message)

(* The steps of the auxiliary scalar tests of the interface's natural
   evidence in one evaluation. *)
let natural_work = 1_000_000
let require condition message = if not condition then refuse message

(* How a law reads its operands: as words of the type ([Words]); with the
   second the literal of a shift amount ([Literal]); with the second a word
   of a type no wider resized to the type, the amount of a shift by that
   word's value ([Resized]); or as words of the type or of other types
   whose operation's parameters the law's source or the widths determine
   ([Foreign]), such as a word that the law extends, a word whose digits it
   extracts, repeats or rotates, or the words of a concatenation read
   resized to the type. A law of a resized amount, of an extension, a
   repetition, an extraction or a concatenation, or of a shift at a wider
   type holds under a premise that relates the widths. *)
type operands = Words | Literal | Resized | Foreign

(* The operators that the laws read, by role, and how the laws read their
   operands. The parameters of an operator that a law of [Foreign] operands
   reads, written here as zero, are computed from the law's instance when
   reading reads them ([parameters]). A law whose source is a resize of an
   operation comes before the laws of a resize, which would read it as the
   resize of an operand of the operation's own type. The extraction of a
   word's low digits comes after its zero extension, which reads the word
   of a type no wider, so that it reads a word of a wider type: an
   extraction within the word. A shift at a wider type comes after the
   shift by a narrower amount. *)
let operations =
  let zero = Graded_rational.natural_of_small 0 in
  let extension = Bv.ZeroExtend zero and extraction = Bv.Extract (zero, zero) in [
  "embed_not", Bv.Not, Words; "embed_and", Bv.And, Words; "embed_or", Bv.Or, Words;
  "embed_xor", Bv.Xor, Words; "embed_negate", Bv.Negate, Words; "embed_add", Bv.Add, Words;
  "embed_subtract", Bv.Subtract, Words; "embed_multiply", Bv.Multiply, Words;
  "embed_remainder", Bv.UnsignedRemainder, Words; "embed_signed_remainder", Bv.SignedRemainder, Words;
  "embed_divide_or_ones", Bv.UnsignedDivide, Words; "embed_signed_quotient", Bv.SignedDivide, Words;
  "embed_signed_modulo", Bv.SignedModulo, Words;
  "embed_shift_left", Bv.ShiftLeft, Words; "embed_shift_right", Bv.ShiftRight, Words;
  "embed_shift_left_literal", Bv.ShiftLeft, Literal; "embed_shift_right_literal", Bv.ShiftRight, Literal;
  "embed_shift_left_resized", Bv.ShiftLeft, Resized; "embed_shift_right_resized", Bv.ShiftRight, Resized;
  "embed_arithmetic_shift_right", Bv.ArithmeticShiftRight, Words;
  "embed_arithmetic_shift_right_literal", Bv.ArithmeticShiftRight, Literal;
  "embed_arithmetic_shift_right_resized", Bv.ArithmeticShiftRight, Resized;
  "embed_concatenate_resized", Bv.Concatenate, Foreign;
  "embed_shift_left_widened", extraction, Foreign; "embed_shift_right_widened", extraction, Foreign;
  "embed_arithmetic_shift_right_widened", extraction, Foreign;
  "embed_zero_extend", extension, Foreign; "embed_sign_extend", Bv.SignExtend zero, Foreign;
  "embed_extract_low", extraction, Foreign; "embed_extract", extraction, Foreign;
  "embed_repeat", Bv.Repeat zero, Foreign;
  "embed_rotate_left", Bv.RotateLeft zero, Foreign; "embed_rotate_right", Bv.RotateRight zero, Foreign]

(* The comparisons that the laws read, by role: each law,
   [(test of the embedded words' values) = True ⇔ x ≺ y], reads the
   proposition on its right as the comparison of the words [x] and [y]. *)
let comparisons = [
  "compare_less", Bv.UnsignedLess; "compare_less_equal", Bv.UnsignedLessEqual;
  "compare_signed_less", Bv.SignedLess; "compare_signed_less_equal", Bv.SignedLessEqual]

(* A law at the type's dictionary, opened at fresh variables: the operator
   it reads, how it reads its operands, and the theorem,
   [premises ⇒ apply f arguments = Just (embed source)]. *)
type law = {operator : Bv.operator; operands : operands; opened : thm}

(* A comparison law at the type's dictionary, opened at the fresh variables
   [left] and [right] of the words it compares. *)
type comparison = {compared : Bv.operator; law : thm; left : var; right : var}

type t = {
  interface : Reflection_registry.entry;
  computation : Computation.environment;
  closed : Computation.evaluator;
  carrier : simple_type;
  embed : term;
  embed_name : string option;
  dictionary_name : string option;
  resolve : simple_type -> term option;
  source_literal : term;
  width : int;
  numerals : Evaluation.numerals;
  zero : term option;
  one : term option;
  zero_law : thm option;
  one_law : thm option;
  numeral : thm option;
  reading : law list;
  comparing : comparison list;
  literal_law : thm option;
  literal_bits : thm option;
  size_law : thm;
}

let interface words = words.interface
let carrier words = words.carrier
let width words = words.width
let embed words = words.embed
let size_law words = words.size_law
let computation words = words.computation

(* The elements of a list written by its constructors. *)
let rec elements term =
  match Syntax.strip_applications term with
  | _, [x; rest] -> x :: elements rest
  | _, [] -> []
  | _ -> refuse "a law's operator arguments are not a written list"

(* The statement of a theorem after its premises. *)
let rec consequent statement =
  if Syntax.is_implication statement then consequent (snd (Syntax.destruct_implication statement)) else statement

(* The operator arguments of a law, [apply f arguments = …]. *)
let arguments_of theorem =
  match Syntax.strip_applications (Syntax.left_side (consequent (conclusion theorem))) with
  | _, [_; listed] -> elements listed
  | _ -> refuse "a law's left side is not an operator's application"

(* The source word of a law, [… = Just (embed source)]. *)
let source_of theorem =
  match Syntax.strip_applications (Syntax.right_side (consequent (conclusion theorem))) with
  | _, [embedded] ->
      (match embedded with
       | Application (_, source, _) -> source
       | Variable _ | Constant _ | Abstraction _ -> refuse "a law's value embeds no source word")
  | _ -> refuse "a law's value is not one application"

(* A law with its free variables that occur free in the terms renamed apart
   from them, so that matching its arguments to the terms one at a time
   never meets a variable of an earlier term in a later pattern, as the
   law's [y] would be the [y] of the operands [y] and [128] once [x] had
   taken [y]. *)
let apart law actuals =
  let avoid = free_variables_of_list actuals in
  let own = free_variables_of_list (conclusion law :: hypotheses law) in
  match List.filter (fun v -> List.exists (alpha_equal v) avoid) own with
  | [] -> law
  | clashing ->
      let renamed = List.rev (List.fold_left (fun made v -> variant (made @ avoid @ own) v :: made) [] clashing) in
      Conversion.instantiate_substitution (List.map2 (fun v' v -> v', to_variable v) renamed clashing, []) law

(* A law with its operator arguments matched, in order, to the terms given.
   @raise Matching.Match_miss when one does not match. *)
let at_arguments law actuals =
  let law = apart law actuals in
  snd (List.fold_left (fun (index, theorem) actual ->
      let pattern = List.nth (arguments_of theorem) index in
      index + 1, Conversion.instantiate_substitution (Matching.first_order [] pattern actual) theorem)
      (0, law) actuals)

(* The word that an embedding at the dictionary is applied to. *)
let embedded words term =
  match term with
  | Application (head, x, _) when alpha_equal head words.embed -> Some x
  | Application _ | Variable _ | Constant _ | Abstraction _ -> None

(* The word of another type that the embedding at that type's dictionary
   is applied to. *)
let foreign words term =
  match term, words.embed_name with
  | Application (Application (head, _, _), x, _), Some name
    when Syntax.is_constant head && String.equal (fst (Syntax.destruct_constant head)) name -> Some x
  | (Application _ | Variable _ | Constant _ | Abstraction _), _ -> None

(* An instance of a law with the dictionaries that matching its source
   leaves open, such as that of a resized amount's type, which no operand
   of the source mentions, resolved under the goal's context; [None] when
   one does not resolve. *)
let resolved words instance =
  let dictionary v = match v, Syntax.as_type (type_of v), words.dictionary_name with
    | Variable var, Some (name, _), Some dictionary when String.equal name dictionary -> Some var
    | (Variable _ | Constant _ | Application _ | Abstraction _), _, _ -> None in
  let open_dictionaries = List.filter_map dictionary (free_variables (conclusion instance)) in
  let found = List.filter_map (fun var ->
      Option.map (fun d -> d, var) (words.resolve var.var_ty)) open_dictionaries in
  if List.compare_lengths found open_dictionaries <> 0 then None
  else Some (Conversion.instantiate_substitution (found, []) instance)

(* Whether a type is a type of words, as the carrier is. *)
let is_word words ty =
  match Syntax.as_type ty, Syntax.as_type words.carrier with
  | Some (name, _), Some (carrier, _) -> String.equal name carrier
  | _ -> false

(* The natural number of a closed natural numeral, of any size: a literal
   of a 64-bit word may exceed the machine integers. *)
let natural_value words term =
  match Evaluation.natural_machine_value words.numerals term with
  | Some value -> Some (Graded_rational.natural_of_index value)
  | None when type_equal (type_of term) Syntax.nat_type ->
      Option.bind (Evaluation.numeral_decimal words.numerals term) Graded_rational.natural_of_decimal
  | None -> None

(* The natural numeral of a value, in the form a telescope's literal entry
   writes it; [None] when the numeral laws are unavailable. *)
let natural_term words value =
  match Graded_rational.natural_index value with
  | Some small -> Evaluation.natural_machine_term_opt words.numerals small
  | None -> Evaluation.numeral_term words.numerals Syntax.nat_type (Graded_rational.natural_decimal value)

(* Whether a value is below two to the width. *)
let fits words value =
  match Graded_rational.natural_index value with
  | Some small when small < 1 lsl (Sys.int_size - 2) ->
      words.width >= Sys.int_size - 2 || small < 1 lsl words.width
  | Some _ | None ->
      let rec power k bound = if k = 0 then bound else power (k - 1) (Graded_rational.add_natural bound bound) in
      not (Graded_rational.less_equal_natural (power words.width (Graded_rational.natural_of_small 1)) value)

let matches pattern term =
  match Matching.first_order [] pattern term with
  | _ -> true
  | exception Matching.Match_miss _ -> false

(* The premise of an instance of a law that compares the widths,
   discharged by computation, when it computes to truth. *)
let discharged words instance =
  if not (Syntax.is_implication (conclusion instance)) then Some instance
  else
    let premise, _ = Syntax.destruct_implication (conclusion instance) in
    match Computation.evaluate words.closed premise with
    | decided when alpha_equal (Syntax.right_side (conclusion decided)) Syntax.truth_term ->
        Some (Logic.modus_ponens instance (Logic.from_equals_truth decided))
    | _ -> None
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

(* The operator of an instance of a law of [Foreign] operands, its
   parameters computed from the instance: the amount of an extension, the
   difference of the widths; the positions of an extraction; the count of a
   repetition, the quotient of the widths; and the amount of a rotation.
   An operator without parameters, such as a concatenation, is the law's. *)
let parameters words law instance =
  match Syntax.strip_applications (Syntax.left_side (consequent (conclusion instance))) with
  | _, [operator; _] ->
      let value term = match Computation.evaluate ~allow_unchanged:true words.closed term with
        | computed -> natural_value words (Syntax.right_side (conclusion computed))
        | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None in
      (match[@warning "-4"] law.operator, List.map value (snd (Syntax.strip_applications operator)) with
       | Bv.ZeroExtend _, [Some k] -> Some (Bv.ZeroExtend k)
       | Bv.SignExtend _, [Some k] -> Some (Bv.SignExtend k)
       | Bv.Repeat _, [Some k] -> Some (Bv.Repeat k)
       | Bv.RotateLeft _, [Some k] -> Some (Bv.RotateLeft k)
       | Bv.RotateRight _, [Some k] -> Some (Bv.RotateRight k)
       | Bv.Extract _, [Some high; Some low] -> Some (Bv.Extract (high, low))
       | operator, [] -> Some operator
       | _ -> None)
  | _ -> None

(* The operator that an instance of a law reads, when the instance holds:
   a law that relates the widths needs its premise, and a law of [Foreign]
   operands computes its operator's parameters. *)
let admitted words law instance =
  match law.operands with
  | Words | Literal -> Some law.operator
  | Resized -> Option.map (fun _ -> law.operator) (discharged words instance)
  | Foreign -> Option.bind (discharged words instance) (fun _ -> parameters words law instance)

(* The value of a literal of the type below two to the width: zero, one, a
   numeral, or the literal of a numeral. *)
let literal_value words term =
  let value =
    if Option.fold ~none:false ~some:(fun zero -> matches zero term) words.zero
    then Some (Graded_rational.natural_of_small 0)
    else if Option.fold ~none:false ~some:(fun one -> matches one term) words.one
    then Some (Graded_rational.natural_of_small 1)
    else match term with
      | Application (head, n, _) when alpha_equal head words.source_literal -> natural_value words n
      | Application _ | Variable _ | Constant _ | Abstraction _ ->
          Option.bind words.numeral (fun law ->
              match Matching.first_order [] (Syntax.left_side (conclusion law)) term with
              | exception Matching.Match_miss _ -> None
              | substitution ->
                  match Syntax.right_side (conclusion (Conversion.instantiate_substitution substitution law)) with
                  | Application (_, n, _) -> natural_value words n
                  | Variable _ | Constant _ | Abstraction _ -> None) in
  match value with
  | Some value when fits words value -> Some value
  | Some _ | None -> None

let natural = Graded_rational.natural_of_small

(* The operator and the operand words that a law reads from an instance of
   it, when its operands are words it reads and the instance holds. *)
let reading_of words law instance =
  let operand index argument =
    match embedded words argument, law.operands, index with
    | Some x, _, _ when type_equal (type_of x) words.carrier -> Some x
    | Some _, _, _ -> None
    | None, Literal, 1 ->
        (match Syntax.strip_applications argument with
         | _, [_; amount] ->
             Option.bind (natural_value words amount) (fun value ->
                 if fits words value then Some (make_application (words.source_literal, amount)) else None)
         | _ -> None)
    | None, Foreign, _ -> foreign words argument
    | None, (Words | Literal | Resized), _ -> None in
  let operands = List.mapi operand (arguments_of instance) in
  if not (List.for_all Option.is_some operands) then None
  else Option.map (fun operator -> operator, List.map Option.get operands) (admitted words law instance)

let read ~control words term =
  if not (type_equal (type_of term) words.carrier) then None
  else match literal_value words term with
    | Some value -> Some (Bv.Constant (natural words.width, value), [])
    | None ->
        List.find_map (fun law ->
            Search_control.step control;
            match Matching.first_order [] (source_of law.opened) term with
            | exception Matching.Match_miss _ -> None
            | substitution ->
                Option.bind (resolved words (Conversion.instantiate_substitution substitution law.opened))
                  (reading_of words law)) words.reading

(* The two compared words of a comparison, the last arguments of its
   proposition. *)
let compared_words proposition =
  match List.rev (snd (Syntax.strip_applications proposition)) with
  | right :: left :: _ -> Some (left, right)
  | [] | [_] -> None

let read_comparison ~control words term =
  List.find_map (fun c ->
      Search_control.step control;
      match Matching.first_order [] (Syntax.right_side (conclusion c.law)) term with
      | exception Matching.Match_miss _ -> None
      | substitution ->
          let instance = Conversion.instantiate_substitution substitution c.law in
          Option.map (fun (x, y) -> c.compared, [x; y]) (compared_words (Syntax.right_side (conclusion instance))))
    words.comparing

let comparison_law words compared x y =
  Option.map (fun c -> Conversion.instantiate_theorem [x, c.left; y, c.right] c.law)
    (List.find_opt (fun c -> c.compared = compared) words.comparing)

let denote words operator operands =
  match[@warning "-4"] operator, operands with
  | _, [x; y] when List.exists (fun (_, compared) -> compared = operator) comparisons ->
      Option.map (fun law -> Syntax.right_side (conclusion law)) (comparison_law words operator x y)
  | Bv.Constant (_, value), [] ->
      Option.map (fun n -> make_application (words.source_literal, n)) (natural_term words value)
  | _ ->
      (* The same operator, a law of [Foreign] operands at the same
         parameters, or the law's own operator when it has none. *)
      let equal = Graded_rational.equal_natural in
      let same law_operator = match[@warning "-4"] law_operator, operator with
        | Bv.ZeroExtend k, Bv.ZeroExtend l | Bv.SignExtend k, Bv.SignExtend l | Bv.Repeat k, Bv.Repeat l
        | Bv.RotateLeft k, Bv.RotateLeft l | Bv.RotateRight k, Bv.RotateRight l -> equal k l
        | Bv.Extract (high, low), Bv.Extract (high', low') -> equal high high' && equal low low'
        | _ -> law_operator = operator in
      (* A law with each operator argument's word matched to an operand, at
         the operand's own type. *)
      let rec matched theorem index = function
        | [] -> Some theorem
        | x :: rest ->
            Option.bind (foreign words (List.nth (arguments_of theorem) index)) (fun pattern ->
                match Matching.first_order [] pattern x with
                | exception Matching.Match_miss _ -> None
                | substitution -> matched (Conversion.instantiate_substitution substitution theorem) (index + 1) rest) in
      List.find_map (fun law ->
          if List.length (arguments_of law.opened) <> List.length operands then None
          else match law.operands, arguments_of law.opened, operands with
            | Words, _, _ when law.operator = operator ->
                (match at_arguments law.opened (List.map (fun x -> make_application (words.embed, x)) operands) with
                 | instance -> Some (source_of instance)
                 | exception Matching.Match_miss _ -> None)
            | Foreign, _, _ ->
                Option.bind (matched (apart law.opened operands) 0 operands) (fun instance ->
                    Option.bind (resolved words instance) (fun instance ->
                        match admitted words law instance with
                        | Some f when same f -> Some (source_of instance)
                        | Some _ | None -> None))
            | (Words | Literal | Resized), _, _ -> None) words.reading

(* The operation of the source word of a law, at its leading arguments such
   as its dictionary. *)
let operation theorem =
  let head, arguments = Syntax.strip_applications (source_of theorem) in
  let rec leading = function
    | [] | Variable _ :: _ -> []
    | ((Constant _ | Application _ | Abstraction _) as argument) :: rest -> argument :: leading rest in
  Syntax.make_applications (head, leading arguments)

(* The operations of a law's source word and of the words within it, such
   as the concatenation that a resize of a concatenation resizes, each at
   its leading arguments. *)
let source_operations words theorem =
  let rec within term =
    let head, arguments = Syntax.strip_applications term in
    let nested = List.concat_map (fun argument ->
        if is_word words (type_of argument) then within argument else []) arguments in
    match head with
    | Constant _ -> operation_of term :: nested
    | Variable _ | Application _ | Abstraction _ -> nested
  and operation_of term =
    let head, arguments = Syntax.strip_applications term in
    let rec leading = function
      | [] | Variable _ :: _ -> []
      | ((Constant _ | Application _ | Abstraction _) as argument) :: rest -> argument :: leading rest in
    Syntax.make_applications (head, leading arguments) in
  within (source_of theorem)

(* The laws of words of another type give their operations at the types
   they read, with their cross laws ([cross_law]). *)
let opaque words =
  words.embed :: words.source_literal
  :: List.filter_map (fun law ->
      match law.operands with
      | Words | Literal -> Some (operation law.opened)
      | Resized | Foreign -> None) words.reading

let laws words =
  List.filter_map (fun law ->
      if law.operands <> Words then None
      else
        let names = List.mapi (fun i _ -> make_variable (Printf.sprintf "word%d" i, words.carrier))
            (arguments_of law.opened) in
        match at_arguments law.opened (List.map (fun x -> make_application (words.embed, x)) names) with
        | instance -> Some (Logic.generalise_list names instance)
        | exception Matching.Match_miss _ -> None) words.reading
  @ Option.to_list words.literal_law

let shift_law words operator amount =
  List.find_map (fun law ->
      if law.operands <> Literal || law.operator <> operator then None
      else
        let amount_variable = match arguments_of law.opened with
          | [_; written] ->
              (match Syntax.strip_applications written with
               | _, [_; Variable k] -> Some k
               | _, [_; (Constant _ | Application _ | Abstraction _)] | _, ([] | [_] | _ :: _ :: _ :: _) -> None)
          | _ -> None in
        match amount_variable, Evaluation.natural_machine_term_opt words.numerals amount with
        | Some k, Some n when fits words (Graded_rational.natural_of_index amount)
                              && Syntax.is_implication (conclusion law.opened) ->
            let instance = Conversion.instantiate_theorem [n, k] law.opened in
            let premise, _ = Syntax.destruct_implication (conclusion instance) in
            let decided = Computation.evaluate words.closed premise in
            if not (alpha_equal (Syntax.right_side (conclusion decided)) Syntax.truth_term) then None
            else
              let discharged = Logic.modus_ponens instance (Logic.from_equals_truth decided) in
              (* The amount's bitvector written as the embedding of its literal,
                 as a telescope's constant entry evaluates. *)
              let bits = match words.literal_bits with
                | Some law -> law
                | None -> refuse "the interface binds no law embed_literal_bits of the bits of a literal" in
              let rewrite term =
                match Matching.first_order [] (Syntax.right_side (conclusion bits)) term with
                | substitution -> Conversion.sym (Conversion.instantiate_substitution substitution bits)
                | exception Matching.Match_miss _ -> Refusal.refuse "another term" in
              let rewritten = Conversion.conversion_rule (Conversion.once_depth_conversion rewrite) discharged in
              let operand = List.filter (fun v -> type_equal (type_of v) words.carrier)
                  (free_variables (conclusion rewritten)) in
              Some (Logic.generalise_list operand rewritten)
        | _ -> None) words.reading

(* [⊢ n = m], [m] the numeral of the natural [n]'s value, as a
   telescope's literal entry writes it. *)
let canonical words n =
  let evaluate = Computation.evaluate ~allow_unchanged:true words.closed in
  let value = evaluate n in
  match Option.bind (natural_value words (Syntax.right_side (conclusion value))) (natural_term words) with
  | None -> refuse "a literal of the type has no numeral value"
  | Some numeral ->
      if alpha_equal n numeral then reflexivity n
      else
        let written = evaluate numeral in
        if not (alpha_equal (Syntax.right_side (conclusion value)) (Syntax.right_side (conclusion written))) then
          refuse "a literal's value and its numeral compute apart";
        transitivity value (Conversion.sym written)

(* The laws that read a word [source] of the type from a word of a type no
   wider or of another type, at the types and dictionaries they read it at,
   each premise discharged and the parameters of each operator written as
   their numerals, universally quantified over their operand words: both
   the zero extension and the extraction of the low digits of a word of a
   type of the same width, which a rewrite may write. *)
let cross_law ~control words source =
  (* A closed natural, such as the amount of a zero extension or a position
     of an extraction, written as its numeral. *)
  let numeral term =
    if type_equal (type_of term) Syntax.nat_type && free_variables term = []
       && not (Evaluation.numeral_literal words.numerals term)
    then canonical words term
    else Refusal.refuse "another term" in
  let general holds =
    let written = Conversion.conversion_rule
        (Conversion.try_conversion (Conversion.once_depth_conversion ~control numeral)) holds in
    Logic.generalise_list (List.filter (fun v -> is_word words (type_of v)) (free_variables (conclusion written)))
      written,
    source_operations words written in
  List.filter_map (fun law ->
      match law.operands with
      | Words | Literal -> None
      | Resized | Foreign ->
          match Matching.first_order [] (source_of law.opened) source with
          | exception Matching.Match_miss _ -> None
          | terms, types ->
              (* The types and dictionaries of the match, not its words. *)
              let typed = List.filter (fun (_, v) -> not (is_word words v.var_ty)) terms in
              let instance = Conversion.instantiate_substitution (typed, types) law.opened in
              Option.map general (Option.bind (resolved words instance) (discharged words))) words.reading

(* [⊢ n = m] for a closed natural [n] other than a numeral, such as the
   amount [1] of a shift, [m] the numeral of its value; [None] for
   another term. *)
let natural_equation words term =
  if free_variables term <> [] || Evaluation.numeral_literal words.numerals term then None
  else match canonical words term with
    | equation when alpha_equal (Syntax.right_side (conclusion equation)) term -> None
    | equation -> Some equation
    | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None

(* [⊢ t = source_literal n] for a literal [t] of the type, [n] the
   numeral of its value, and [⊢ n = m] for a closed natural
   ([natural_equation]); [None] for another term. *)
let literal_equation words term =
  if type_equal (type_of term) Syntax.nat_type then natural_equation words term
  else if not (type_equal (type_of term) words.carrier) then None
  else
    let instance pattern law =
      match Matching.first_order [] pattern term with
      | substitution -> Some (Conversion.instantiate_substitution substitution law)
      | exception Matching.Match_miss _ -> None in
    let written =
      match Option.bind words.zero (fun zero -> Option.bind words.zero_law (fun law -> instance zero law)) with
      | Some law -> Some (Conversion.sym law)
      | None ->
          match Option.bind words.one (fun one -> Option.bind words.one_law (fun law -> instance one law)) with
          | Some law -> Some (Conversion.sym law)
          | None ->
              match term with
              | Application (head, _, _) when alpha_equal head words.source_literal -> Some (reflexivity term)
              | Application _ | Variable _ | Constant _ | Abstraction _ ->
                  Option.bind words.numeral (fun law -> instance (Syntax.left_side (conclusion law)) law) in
    Option.map (fun written ->
        let n = match Syntax.right_side (conclusion written) with
          | Application (_, n, _) -> n
          | Variable _ | Constant _ | Abstraction _ -> refuse "a literal law writes no natural" in
        transitivity written
          (Conversion.operand_conversion (fun _ -> canonical words n) (Syntax.right_side (conclusion written))))
      written

(* Bottom up, so that the literals of a closed natural, such as the amount
   [unsigned 2] of a shift by a word's value, are written first and the
   natural is computed from them. *)
let normal ~control descriptors term =
  let rewrite term =
    match List.find_map (fun words -> literal_equation words term) descriptors with
    | Some equation -> equation
    | None -> Refusal.refuse "no literal" in
  Conversion.try_conversion (Conversion.depth_conversion ~control rewrite) term

(* The first instantiation that takes an application in a statement of a
   head to the embedding at the dictionary. *)
let rec embedding embed term =
  match term with
  | Application (head, x, _) ->
      (match Matching.first_order [] head embed with
       | substitution -> Some substitution
       | exception Matching.Match_miss _ ->
           match embedding embed head with
           | Some _ as found -> found
           | None -> embedding embed x)
  | Abstraction (_, body, _) -> embedding embed body
  | Variable _ | Constant _ -> None

let create ~control ~computation ~context ~bound ~instantiation (entry : Reflection_registry.entry) =
  Search_control.observe control @@ fun () ->
  require (String.equal entry.handler "bitvector_theory") "the interface has another handler";
  let signature = computation.Computation.algebra.signature in
  Reflection_registry.validate ~control signature entry;
  let role name = match List.assoc_opt name entry.terms with
    | Some term -> instantiate instantiation term
    | None -> refuse ("the interface binds no term " ^ name) in
  let generic_embed = role "embed" and source_width = role "source_width"
  and source_literal = role "source_literal" in
  let dictionary_type, rest = Syntax.destruct_function_type (type_of generic_embed) in
  let scope = List.map Syntax.destruct_variable context in
  let carrier, _ = Syntax.destruct_function_type rest in
  let natural = try Natural_evidence.create ~control ~signature ~roles:entry.terms ~facts:entry.facts
    with Natural_evidence.Refused message -> refuse message in
  let computation = Natural_evidence.environment ~work:natural_work computation natural in
  let goal = Tactics.mk_goal ~bound ~ctx:context Syntax.falsity_term in
  let evaluator = Computation.evaluator computation goal [] in
  let numerals = match Computation.numerals evaluator with
    | Some numerals -> numerals
    | None -> refuse "the goal has no numerals for the width" in
  (* The words at a dictionary of the goal and a positive width. *)
  let words dictionary width_term dimension width =
    let embed = make_application (generic_embed, dictionary)
    and source_literal = make_application (source_literal, dictionary) in
    (* A fact at the type's dictionary, opened at fresh variables, with the
       width written as its numeral wherever it writes the dimension. *)
    let at_carrier ?(operands = Words) name theorem =
      let _, opened = Logic.specialise_all_variables [] theorem in
      (* A law of words of another type embeds its operand at the
         operand's type, and its source at the carrier. *)
      let embedded = match operands with
        | Foreign -> Syntax.right_side (consequent (conclusion opened))
        | Words | Literal | Resized -> conclusion opened in
      match embedding embed embedded with
      | None -> refuse ("the law " ^ name ^ " embeds no word of the type")
      | Some substitution ->
          let instance = Conversion.instantiate_substitution substitution opened in
          let rewrite term = if alpha_equal term width_term then dimension else Refusal.refuse "another term" in
          Conversion.conversion_rule (Conversion.try_conversion (Conversion.once_depth_conversion ~control rewrite))
            instance in
    let fact name = List.assoc_opt name entry.facts in
    let reading = List.filter_map (fun (name, operator, operands) ->
        Option.map (fun theorem -> {operator; operands; opened = at_carrier ~operands name theorem}) (fact name))
        operations in
    let comparing = List.filter_map (fun (name, compared) ->
        Option.map (fun theorem ->
            let law = at_carrier name theorem in
            match compared_words (Syntax.right_side (conclusion law)) with
            | Some (Variable left, Variable right) -> {compared; law; left; right}
            | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) | None ->
                refuse ("the law " ^ name ^ " compares no two words")) (fact name))
        comparisons in
    let opened name = Option.map (fun theorem -> snd (Logic.specialise_all_variables [] theorem)) (fact name) in
    let zero_law = opened "literal_zero" and one_law = opened "literal_one" in
    let zero = Option.map (fun law -> Syntax.right_side (conclusion law)) zero_law
    and one = Option.map (fun law -> Syntax.right_side (conclusion law)) one_law in
    (* A law universally quantified again over its variables of a type. *)
    let general ty theorem =
      Logic.generalise_list (List.filter (fun v -> type_equal (type_of v) ty) (free_variables (conclusion theorem)))
        theorem in
    let literal_law = Option.map (fun theorem -> general Syntax.nat_type (at_carrier "embed_literal" theorem))
        (fact "embed_literal") in
    let size_law = match fact "embed_size" with
      | Some theorem -> general carrier (at_carrier "embed_size" theorem)
      | None -> refuse "the interface binds no law embed_size of the width of an embedding" in
    let literal_bits = Option.map (at_carrier "embed_literal_bits") (fact "embed_literal_bits") in
    let embed_name = Option.map fst (Syntax.as_constant generic_embed)
    and dictionary_name = Option.map fst (Syntax.as_type dictionary_type)
    and resolve ty = computation.algebra.resolve ~scope ty in
    {interface = entry; computation; closed = evaluator; carrier; embed; embed_name; dictionary_name; resolve;
     source_literal; width; numerals; zero; one; zero_law; one_law; numeral = opened "literal_numeral";
     reading; comparing; literal_law; literal_bits; size_law} in
  Option.bind (computation.algebra.resolve ~scope dictionary_type) (fun dictionary ->
      let width_term = Matching.beta_norm (make_application (source_width, dictionary)) in
      match Computation.evaluate ~allow_unchanged:true evaluator width_term with
      | exception (Failure _ | Kernel.Refused _ | Refusal.Refused _) -> None
      | dimension ->
          match Evaluation.natural_machine_value numerals (Syntax.right_side (conclusion dimension)) with
          | Some width when width > 0 -> Some (words dictionary width_term dimension width)
          | Some _ | None -> None)
