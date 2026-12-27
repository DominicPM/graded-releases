(** Certified unsat answers for the text of an SMT-LIB script; see
    smtlib_validation.mli. *)
module Branches = Graded_research.Research_branches

type vocabulary = { imports : string list; registrations : string list }

(* A diagnostic's text on one line, and at most 600 bytes of it. *)
let one_line text =
  Graded.Text.truncate ~bytes:600 (String.concat " " (List.filter (( <> ) "")
    (String.split_on_char ' ' (String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c) text))))

let read_vocabulary workspace vocabulary =
  match Graded.Theory_name.of_string_opt vocabulary with
  | None -> Error ("the vocabulary " ^ vocabulary ^ " is no theory name")
  | Some name ->
      match Graded_editor.Workspace.read workspace name with
      | Error reason -> Error ("the vocabulary " ^ vocabulary ^ " cannot be read: " ^ one_line reason)
      | Ok source ->
          match Graded.Theory_syntax.parse source with
          | Error (diagnostic, _) ->
              Error ("the vocabulary " ^ vocabulary ^ " does not parse: "
                     ^ one_line (Graded.Diagnostic.to_string diagnostic))
          | Ok document ->
              let registration (command : Graded.Theory_syntax.command) = match[@warning "-4"] command.node with
                | Declaration (Registration, range) -> Some (Graded.Source.slice range)
                | _ -> None in
              Ok {imports = List.map (fun (import : Graded.Theory_syntax.import) ->
                  Graded.Theory_name.to_string import.path) document.imports;
                  registrations = List.filter_map registration document.commands}

(* Each assumption of the obligation, and its conclusion, is displayed as
   checked theorems are ({!Graded.Statement_round_trip}), with the
   statement's variables fixed, and must parse back to the same term up to
   alpha-equivalence. A lemma's obligation is closed, since fixing its
   variables and assuming its assumptions are the first steps of its proof:
   its variables are bound by [∀] and its assumptions are antecedents. They
   are read back as the statement writes them, each clause on its own, as the
   statement is read: the whole proposition of a large statement is no
   clause, and reading it would exceed what one reading may spend. *)
let read_back (branch : Branches.branch) =
  let theory = Branches.language branch in
  let syntax = Graded.Theory.syntax theory and scope = Graded.Theory.scope theory in
  let checking = {syntax with notation = Graded.Notation.readable syntax.notation} in
  match branch.prepared with
  | None -> Some "the statement has no obligation"
  | Some prepared ->
      let goal = Graded.Theory_document.obligation prepared in
      let variables, body = Graded.Syntax.strip_forall goal.w in
      let antecedents, conclusion = Graded.Syntax.strip_implications body in
      let fixed = goal.ctx @ variables in
      let options = {(Graded.Printer.options syntax) with fixed} in
      let propositions = List.map (fun (_, theorem) -> Graded.Kernel.conclusion theorem) goal.asl
                         @ antecedents @ [conclusion] in
      List.find_map (fun proposition ->
          let shown = Graded.Printer.Round_trip.string_of_term_in options scope proposition in
          let explicit = List.exists (fun prefix -> Graded.Text.find shown prefix <> None)
              Graded.Statement_round_trip.explicit_syntax in
          if explicit then Some ("the statement cannot be displayed in readable notation: "
                                 ^ one_line shown)
          else match Graded.Parser.parse_prop checking ~scope ~fixed shown with
            | back when Graded.Kernel.alpha_equal back proposition -> None
            | _ -> Some ("the statement's display reads back as a different proposition: "
                         ^ one_line shown)
            | exception exn when not (Graded.Control_exception.is_control exn) ->
                Some ("the statement's display cannot be read back: " ^ one_line shown))
        propositions

(* Raised with the reason a certificate is withheld. *)
exception Withheld of string

let withhold reason = raise (Withheld reason)

(* The handler checks the declaration as its theory does, so that the name a
   law is cited by is the vocabulary's, never the prover's. *)
let law_names theory (vocabulary : vocabulary) =
  let handler = Graded.Smtlib_registration.name in
  let syntax = Graded.Theory.syntax theory and scope = Graded.Theory.scope theory in
  let read text = match[@warning "-4"] Graded.Parser.parse_command syntax ~scope text with
    | Graded.Command.Registration spec when spec.handler = handler -> Some spec
    | _ | exception Graded.Diagnostic.Rejected _ -> None in
  match List.filter_map read vocabulary.registrations with
  | [] -> Error ("the vocabulary makes no readable register " ^ handler
                 ^ " declaration, which names the laws a proof cites")
  | _ :: _ :: _ -> Error ("the vocabulary makes more than one register " ^ handler ^ " declaration")
  | [spec] ->
      let cited = List.map (fun (name, _) ->
          name, Option.map (fun (fact : Graded.Theory.fact) -> fact.theorems)
            (Graded.Theory.resolve_fact theory name)) spec.facts in
      match List.find_opt (fun (_, theorems) -> Option.is_none theorems) cited with
      | Some (name, _) ->
          Error ("the vocabulary's law " ^ Graded.Ident.to_string name ^ " is not visible in its imports")
      | None ->
          let cited = List.map (fun (name, theorems) -> name, Option.value theorems ~default:[]) cited in
          (* A registration of the handler, made in a copy of the theory's
             environment that is then dropped, so that it is checked as
             the vocabulary's own is. *)
          let environment = Graded.Environment.create (Graded.Theory.environment theory) in
          match Graded.Registration.register environment ~scope ~parameters:[] ~assumptions:[] spec
                  ~facts:(List.concat_map snd cited) with
          | exception Graded.Refusal.Refused {reason; _} ->
              Error ("the vocabulary's register " ^ handler ^ " declaration is refused: " ^ one_line reason)
          | registration ->
              let name law =
                let theorem = Graded.Derivation_registry.fact registration (Smtlib_statement.role law) in
                match List.find_opt (fun (_, theorems) ->
                    List.exists (fun cited -> Graded.Kernel.alpha_equal (Graded.Kernel.conclusion cited)
                                    (Graded.Kernel.conclusion theorem))
                      (List.concat_map Graded.Logic.conjuncts theorems)) cited with
                | Some (name, _) -> Graded.Ident.to_string name
                | None -> Graded.Internal_error.violated "smtlib: a registered law is one of the facts cited" in
              Ok name

let cited theory vocabulary (statement : Smtlib_statement.statement) =
  match statement.facts with
  | Error reason -> Error reason
  | Ok [] -> Ok []
  | Ok facts ->
      Result.map (fun name ->
          let cite : Smtlib_statement.fact -> string = function
            | Law law -> name law
            | Instance (law, condition) -> name law ^ "[of " ^ condition ^ "]" in
          List.fold_left (fun cited fact ->
              let fact = cite fact in
              if List.mem fact cited then cited else cited @ [fact]) [] facts)
        (law_names theory vocabulary)

let shallow_proof ~work facts =
  Printf.sprintf "using %s\nby (smt (work %d))\n" (String.concat " " ("assms" :: facts)) work

let account theory theorem =
  let options = Graded.Printer.options (Graded.Theory.syntax theory) in
  let listed = function
    | [] -> "none"
    | items -> String.concat "; " items in
  Printf.sprintf "// The kernel proves this theorem at grade %s.\n// Hypotheses: %s.\n\
                  // Foundational axioms: %s.\n"
    (Graded.World_name.name (Graded.Kernel.grade theorem))
    (listed (List.map (fun hypothesis ->
         one_line (Graded.Printer.string_of_term options hypothesis))
         (Graded.Kernel.hypotheses theorem)))
    (listed (Graded.Kernel.axiom_dependencies theorem))

(** {1 Scope} *)

(* Scripts up to this size read in the kernel within a minute; a script of
   100 KB takes more than a quarter of an hour. *)
let default_size_limit = 10240

(* The symbols the script writes, in order, outside comments, string
   literals and quoted symbols. *)
let symbols text =
  let length = String.length text in
  let delimiter = function
    | ' ' | '\t' | '\n' | '\r' | '(' | ')' | ';' | '"' | '|' -> true
    | _ -> false in
  let rec skip_to c i = if i >= length then length else if text.[i] = c then i + 1 else skip_to c (i + 1) in
  let rec symbol_end i = if i < length && not (delimiter text.[i]) then symbol_end (i + 1) else i in
  let rec scan i symbols =
    if i >= length then List.rev symbols
    else match text.[i] with
      | ';' -> scan (skip_to '\n' i) symbols
      | '"' -> scan (skip_to '"' (i + 1)) symbols
      | '|' -> scan (skip_to '|' (i + 1)) symbols
      | c when delimiter c -> scan (i + 1) symbols
      | _ ->
          let stop = symbol_end i in
          scan stop (String.sub text i (stop - i) :: symbols) in
  scan 0 []

let digits part = part <> "" && String.for_all (fun c -> c >= '0' && c <= '9') part

(* Whether a symbol is a decimal, such as [1.5]. *)
let decimal symbol =
  match String.split_on_char '.' symbol with
  | [whole; fraction] -> digits whole && digits fraction
  | _ -> false

(* Whether the script's numerals are reals: in the logics of real
   arithmetic alone, as the library's [numeral_sort] says. *)
let real_numerals symbols =
  let rec logic = function
    | "set-logic" :: name :: _ -> Some name
    | _ :: rest -> logic rest
    | [] -> None in
  match logic symbols with
  | Some name -> List.exists (fun part -> Graded.Text.find name part <> None) ["LRA"; "NRA"; "RDL"]
  | None -> false

(* Whether the script has reals: a decimal, the sort [Real], or a numeral
   in a logic of real arithmetic. *)
let has_reals symbols =
  real_numerals symbols || List.exists (fun symbol -> symbol = "Real" || decimal symbol) symbols

let trusted_reason ~size_limit text =
  if String.length text > size_limit then
    Some (Printf.sprintf "the script's %d bytes exceed the %d that are read in the kernel"
            (String.length text) size_limit)
  else if not (String.is_valid_utf_8 text) then
    Some "the script is not UTF-8, so no string literal spells it"
  else
    let symbols = symbols text in
    if List.exists (fun symbol -> symbol = "exists" || symbol = "forall") symbols then
      Some "the library's semantics of SMT-LIB reads no quantifier"
    else if has_reals symbols && List.mem "/" symbols then
      (* The meaning of a quotient tests its divisor by the oracle and takes
         the oracle's reciprocal, which the validation does not yet read. *)
      Some "the validation does not yet read the quotient of reals"
    else None

(** {1 The certificate} *)

let validation_imports = [
  "import Arithmetic.Natural.Cast as NaturalCast";
  "import Arithmetic.Natural.Division";
  "import Arithmetic.Natural.Subtraction";
  "open import Data.String.Basic";
  "import Data.Boolean.Equality as BooleanEquality";
  "import Data.Bytes.Basic as Bytes";
  "import Data.Maybe.Basic as Maybe";
  "import Data.Word.Bitvector.Basic as Bitvector";
  "import Data.Nat.Equality as NaturalEquality";
  "import Logic.SMT.BitVector.Theory.Operator as Bits";
  "import Logic.SMT.BitVector.Theory.Semantics as Reference";
  "import Logic.SMT.BitVector.Theory.Words as Words";
  "import Logic.SMT.SMTLIB.Semantics.Arithmetic as SmtlibArithmetic";
  "import Logic.SMT.SMTLIB.Semantics.Validation as Validation";
  "import Logic.SMT.SMTLIB.Semantics.Values as Values"]

(* The lists of a certificate. An unsat certificate writes them by their
   constructors, since the theory of lists, opened, would make the name
   [drop] of a statement's classical decisions ambiguous; a sat certificate
   has no statement and writes its tables as list literals. *)
let unsatisfiable_imports = validation_imports @ ["import Data.List.Basic as List"]

let satisfiable_imports = validation_imports @ ["open import Data.List.Basic"]

(* A list's term by its constructors. *)
let list_term items =
  List.fold_right (fun item rest -> Printf.sprintf "(List.Cons (%s) %s)" item rest) items "List.Nil"

(* The type variables the proposer names sorts by, in its order. *)
let letters = ["α"; "β"; "γ"; "δ"; "ε"; "ζ"; "η"; "θ"; "ι"; "κ"; "μ"; "ν"; "ξ"; "π"; "ρ";
               "σ"; "τ"; "υ"; "φ"; "χ"; "ψ"; "ω"]

(* The universe is [δ], as the library's semantics names it, unless a
   declared sort takes that letter. *)
let universe (statement : Smtlib_statement.statement) =
  let used = List.map fst statement.sorts in
  match List.find_opt (fun letter -> not (List.mem letter used)) ("δ" :: List.rev letters) with
  | Some letter -> letter
  | None -> "δ_universe"

(* Whether the meaning of the script consults the oracle: at the reals, and
   at the equations of elements of declared sorts. Only then does the
   theorem assume the oracle faithful. *)
let consults_oracle (statement : Smtlib_statement.statement) =
  statement.classical || statement.sorts <> []

(* The semantics' value of an argument, for the fixed variable that stands
   for it: a word is read as its bitvector. *)
let argument_value (sort : Smtlib_statement.value_sort) parameter = match sort with
  | Boolean -> "Values.Boolean " ^ parameter | Integer -> "Values.Integer " ^ parameter
  | Real -> "Values.Real " ^ parameter | Declared k -> Printf.sprintf "Values.Element %d %s" k parameter
  | BitVector _ -> Printf.sprintf "Values.BitVector (Bitvector.of_word %s)" parameter

(* The value a model's family gives a symbol of a sort at its arguments, as
   the statement's type reads it: a bit-vector symbol's natural is the word
   of its width that it spells. *)
let family_value (sort : Smtlib_statement.value_sort) application = match sort with
  | Boolean -> "Values.booleans M " ^ application | Integer -> "Values.integers M " ^ application
  | Real -> "Values.reals M " ^ application | Declared k -> Printf.sprintf "Values.elements M %d %s" k application
  | BitVector width -> Printf.sprintf "(from_natural (Values.bit_vectors M %s) : word %d)" application width

(* The value the model [M] gives a symbol, as a term for its fixed
   variable: a function of the arguments' values for a function symbol. *)
let model_value (symbol : Smtlib_statement.symbol) =
  let parameters = List.mapi (fun index _ -> Printf.sprintf "a%d" (index + 1)) symbol.arguments in
  let arguments = List.map2 (fun parameter sort -> argument_value sort parameter)
      parameters symbol.arguments in
  let application = family_value symbol.result
      (Printf.sprintf "%s %s" (Graded.Lexer.quote symbol.name) (list_term arguments)) in
  match parameters with
  | [] -> application
  | _ :: _ -> Printf.sprintf "λ%s. %s" (String.concat " " parameters) application

(* The sorts of the declared symbols' arguments and values. *)
let sorts (statement : Smtlib_statement.statement) =
  List.concat_map (fun (symbol : Smtlib_statement.symbol) -> symbol.result :: symbol.arguments)
    statement.symbols

(* The operations that computing a meaning keeps folded, so that it says
   [x - 2] rather than unfolding subtraction into the representation of the
   integers, and [p == q] of truth values rather than comparing the indices
   of their constructors. None has a closed use in the semantics that
   computing must reduce. At the reals, numerals and the order are kept
   too, and a decimal is computed only by the equations that give each
   literal of the script its value ([real_literals]). *)
let arithmetic carrier =
  List.map (fun operator -> Printf.sprintf "((%s) : %s → %s → %s)" operator carrier carrier carrier)
    ["+"; "-"; "⋅"]
  @ [Printf.sprintf "(λx : %s. -x)" carrier]

let real_operations =
  arithmetic "ℝ" @ ["((/) : ℝ → ℝ → ℝ)"; "((<) : ℝ → ℝ → prop)"; "((≤) : ℝ → ℝ → prop)";
                    "(numeral : num → ℝ)"; "SmtlibArithmetic.decimal"]

let opaque ~reals (statement : Smtlib_statement.statement) =
  let sorts = sorts statement in
  List.map (Printf.sprintf "(opaque %s)")
    ((if List.mem Smtlib_statement.Boolean sorts then ["((==) : bool → bool → bool)"] else [])
     @ (if List.mem Smtlib_statement.Integer sorts then
          arithmetic "ℤ" @ ["(λx y : ℤ. x div y)"; "(λx y : ℤ. x mod y)"] else [])
     @ (if reals then real_operations else []))

(* Each real literal the script writes, each once, as the decimal that its
   meaning reads, [SmtlibArithmetic.decimal m k] for [k] digits after the point,
   with the value the statement writes, in lowest terms. *)
let real_literals symbols =
  let real_numerals = real_numerals symbols in
  let literal symbol =
    if decimal symbol then
      match String.split_on_char '.' symbol with
      | [whole; fraction] -> Some (Z.of_string (whole ^ fraction), String.length fraction)
      | _ -> None
    else if real_numerals && digits symbol then Some (Z.of_string symbol, 0)
    else None in
  let equation (digits, places) =
    let denominator = Z.pow (Z.of_int 10) places in
    let divisor = Z.gcd digits denominator in
    let numerator = Z.div digits divisor and denominator = Z.div denominator divisor in
    let value =
      if Z.equal denominator Z.one then Printf.sprintf "(%s : ℝ)" (Z.to_string numerator)
      else Printf.sprintf "(%s / %s : ℝ)" (Z.to_string numerator) (Z.to_string denominator) in
    Printf.sprintf "SmtlibArithmetic.decimal %s %d = %s" (Z.to_string digits) places value in
  List.sort_uniq compare (List.filter_map (fun symbol -> Option.map equation (literal symbol)) symbols)

(* The proof of a literal's equation: [SmtlibArithmetic.decimal_value] gives the
   quotient of the cast of its digits by a power of ten, the casts become
   numerals, and computing decides the equation of the two fractions.
   The equations are cited by the [simp only] after the meaning is computed.
   COMPUTE-ADD-CUTPOINT: compute refuses them as [add:] equations, reading
   the numeral cutpoint on their right side as a variable; once it accepts
   them, the meaning's computation can apply them itself. *)
let literal_proof =
  "by (simp only: SmtlibArithmetic.decimal_value NaturalCast.cast_numeral NaturalCast.cast_zero \
   NaturalCast.cast_one; compute)"

(* The laws by which both the meaning and the instantiated statement are
   put in one form: those that fold what computing unfolds of the
   decisions, those that turn a decision into its proposition, and [true_iff],
   by which a Boolean symbol, which the statement reads as [p = True], is
   [lift p] on both sides. A Boolean equation left over is then the
   equivalence of its sides ([boolean_eq_iff]). *)
let normal_form ~faithful =
  ["decidable_order_int.unfoldings[symmetric]"; "eq_int.unfoldings[symmetric]"; "negate.def[symmetric]";
   "conjunction.def[symmetric]"; "disjunction.def[symmetric]"; "compare_less.def[symmetric]";
   "numeral.simps(1)"; "lift_negate"; "lift_conjunction"; "lift_disjunction"; "lift_conditional";
   "lift_compare_less"; "lift_compare"; "lift_equal"; "BooleanEquality.lift_equal_iff"; "true_iff"]
  @ (if faithful then ["Values.lift_decide[OF faithful]"; "Values.lift_equal_elements[OF faithful]"] else [])

(* At each bit-vector width [w] the script uses, the meaning is computed
   over words: a bitvector of width [w] is the bitvector of the word its
   value spells ([width_w]), of [w] bits ([size_w]), and the reference
   semantics of an operator on the bitvectors of words is the bitvector of
   the word operation ([Words.apply_word_add] and the others, at [w]). The
   word operations, the embedding and the bitvectors' sizes and values stay
   folded, so that the meaning computes to equations of word terms. *)
let word_laws = ["and"; "or"; "xor"; "not"; "add"; "subtract"; "negate"; "multiply"; "remainder";
                 "signed_remainder"; "divide_or_ones"; "signed_quotient"; "signed_modulo"; "shift_left";
                 "shift_right"; "arithmetic_shift_right"; "rotate_left"; "rotate_right"]

(* The laws whose amount is a word, at the width of the shifted word. *)
let shifts = ["shift_left"; "shift_right"; "arithmetic_shift_right"]

let word_opaque width =
  let w = Printf.sprintf "word %d" width in
  let binary operator = Printf.sprintf "((%s) : %s → %s → %s)" operator w w w in
  List.map binary ["+"; "-"; "*"; "AND"; "OR"; "XOR"; "mod"]
  @ [Printf.sprintf "(λx : %s. -x)" w; Printf.sprintf "(λx : %s. NOT x)" w;
     Printf.sprintf "(signed_remainder : %s → %s → %s)" w w w;
     Printf.sprintf "(divide_or_ones : %s → %s → %s)" w w w;
     Printf.sprintf "(Words.signed_quotient : %s → %s → %s)" w w w;
     Printf.sprintf "(signed_modulo : %s → %s → %s)" w w w;
     Printf.sprintf "((<<) : %s → ℕ → %s)" w w; Printf.sprintf "((>>) : %s → ℕ → %s)" w w;
     Printf.sprintf "((>>>) : %s → ℕ → %s)" w w; Printf.sprintf "(rotate_left : %s → ℕ → %s)" w w;
     Printf.sprintf "(rotate_right : %s → ℕ → %s)" w w;
     Printf.sprintf "(unsigned : %s → ℕ)" w; Printf.sprintf "(from_natural : ℕ → %s)" w;
     Printf.sprintf "(Bitvector.of_word : %s → Bitvector.bitvector)" w]

let width_facts width =
  [Printf.sprintf "width_%d" width,
   Printf.sprintf "∀n. Bitvector.bitvector %d n = Bitvector.of_word (from_natural n : word %d)" width width,
   "by (simp add: Bitvector.of_word_from_natural)";
   Printf.sprintf "size_%d" width,
   Printf.sprintf "∀x : word %d. Bitvector.size (Bitvector.of_word x) = %d" width width,
   "by (simp add: Bitvector.size_of_word_dimension)"]

let width_equations width =
  [Printf.sprintf "width_%d" width; Printf.sprintf "size_%d" width]
  @ List.map (fun law ->
      let instance = if List.mem law shifts
        then Printf.sprintf "[where α = %d and β = %d]" width width
        else Printf.sprintf "[where α = %d]" width in
      "Words.apply_word_" ^ law ^ instance) word_laws

(* An operation that changes a width, at the widths and indices the script
   gives it: the word operation at those types, kept folded, and the law of
   the reference semantics on the bitvectors of its words, as a fact with
   its premise on the widths discharged, the parameters of its operator
   written as the script's numerals. An extension's amount is the
   difference of the widths in its law, and a repetition's count their
   quotient, so the law at the script's widths is simplified, its
   parameter computed to the script's numeral, before it gives the fact. *)
let resizing_name (r : Smtlib_statement.resizing) =
  String.concat "_" (r.operation :: List.map string_of_int (r.parameters @ r.operands @ [r.width]))

let resizing_opaque (r : Smtlib_statement.resizing) =
  let word = Printf.sprintf "word %d" in
  let result = word r.width in
  match r.operation, r.operands with
  | "extract", [w] -> [Printf.sprintf "(subrange : %s → ℕ → ℕ → %s)" (word w) result]
  | "zero_extend", [w] -> [Printf.sprintf "(resize : %s → %s)" (word w) result]
  | "sign_extend", [w] -> [Printf.sprintf "(signed_resize : %s → %s)" (word w) result]
  | "repeat", [w] -> [Printf.sprintf "(repeat_digits : %s → %s)" (word w) result]
  | "concatenate", [a; b] ->
      let sum = Printf.sprintf "word (Data.Sum.Basic.sum %d %d)" a b in
      [Printf.sprintf "(concatenate : %s → %s → %s)" (word a) (word b) sum;
       Printf.sprintf "(resize : %s → %s)" sum result]
  | _ -> invalid_arg "resizing_opaque"

let resizing_fact (r : Smtlib_statement.resizing) =
  let word = Printf.sprintf "word %d" in
  let result = word r.width in
  let one = list_term ["Bitvector.of_word x"]
  and two = list_term ["Bitvector.of_word x"; "Bitvector.of_word y"] in
  let rewrite law = Printf.sprintf "by (simp add: %s)" law
  and simplified law = Printf.sprintf "using %s\n    by simp" law in
  let statement, proof = match r.operation, r.parameters, r.operands with
    | "extract", [high; low], [w] ->
        Printf.sprintf "∀x : %s. Reference.apply (Bits.Extract %d %d) %s = \
                        Maybe.Just (Bitvector.of_word (x[%d : %d] : %s))" (word w) high low one high low result,
        rewrite (Printf.sprintf "Words.apply_word_extract[where α = %d and β = %d]" w r.width)
    | ("zero_extend" | "sign_extend" as operation), [k], [w] ->
        let constructor, f = if operation = "zero_extend" then "ZeroExtend", "resize"
          else "SignExtend", "signed_resize" in
        Printf.sprintf "∀x : %s. Reference.apply (Bits.%s %d) %s = Maybe.Just (Bitvector.of_word (%s x : %s))"
          (word w) constructor k one f result,
        simplified (Printf.sprintf "Words.apply_word_%s[where α = %d and β = %d]" operation r.width w)
    | "repeat", [k], [w] ->
        Printf.sprintf "∀x : %s. Reference.apply (Bits.Repeat %d) %s = \
                        Maybe.Just (Bitvector.of_word (repeat_digits x : %s))" (word w) k one result,
        simplified (Printf.sprintf "Words.apply_word_repeat[where α = %d and β = %d]" w r.width)
    | "concatenate", [], [a; b] ->
        Printf.sprintf "∀(x : %s) (y : %s). Reference.apply Bits.Concatenate %s = \
                        Maybe.Just (Bitvector.of_word (resize (x ∥ y) : %s))" (word a) (word b) two result,
        rewrite (Printf.sprintf "Words.apply_word_concatenate_resized[where α = %d and β = %d and γ = %d]"
                   a b r.width)
    | _ -> invalid_arg "resizing_fact" in
  resizing_name r, statement, proof

(* The laws by which an equation or a comparison of the values or the
   biased values of words' bitvectors, as computing leaves it, is the
   equation or the comparison of the words: the decisions of naturals are
   folded, so that a comparison of values is one of naturals, and the
   unsigned and signed orders follow from the values and biased values.
   Normalise signed comparisons through the signed integers so that
   complementary comparisons use the same order law in both cases. *)
let word_normal_form = ["NaturalEquality.eq_nat.unfoldings[symmetric]"; "decidable_order_nat.unfoldings[symmetric]";
                        "Bitvector.value_of_word"; "unsigned_eq_iff[symmetric]"; "unsigned_less_iff[symmetric]";
                        "unsigned_le[symmetric]"; "Words.biased_less_iff"; "Words.biased_less_equal_iff";
                        "signed_below_iff"; "signed_at_most_iff"; "not_le_iff"]

let deep_source ~text ~universe ~shallow (statement : Smtlib_statement.statement) =
  let faithful = consults_oracle statement in
  let booleans = List.mem Smtlib_statement.Boolean (sorts statement) in
  let symbols = symbols text in
  let reals = has_reals symbols in
  let literals = List.mapi (fun index equation ->
      Printf.sprintf "literal_%d" (index + 1), equation) (real_literals symbols) in
  let instances = List.map (fun (symbol : Smtlib_statement.symbol) ->
      Printf.sprintf "%s = (%s)" symbol.variable (model_value symbol)) statement.symbols in
  let instantiated = match instances with
    | [] -> "script"
    | _ :: _ -> "script[where " ^ String.concat " and " instances ^ "]" in
  let words = statement.widths <> [] in
  let compute =
    String.concat " " ("compute" :: opaque ~reals statement
                       @ (if words then
                            "(opaque Reference.apply)" :: "(opaque Reference.biased)" :: "(opaque Bitvector.value)"
                            :: "(opaque Bitvector.size)"
                            :: List.map (Printf.sprintf "(opaque %s)")
                                 (List.concat_map word_opaque statement.widths
                                  @ List.concat_map resizing_opaque statement.resizings)
                          else [])
                       @ (match List.concat_map width_equations statement.widths
                                @ List.map resizing_name statement.resizings with
                          | [] -> []
                          | equations -> "add:" :: equations)) in
  let steps =
    [compute;
     "simp only: " ^ String.concat " " (normal_form ~faithful @ (if words then word_normal_form else [])
                                         @ List.map fst literals)]
    @ (if booleans then ["(try (simp only: boolean_eq_iff))"] else [])
    @ ["blast"] in
  let grade = if statement.classical then " (at grade C)" else "" in
  let route = String.concat "\n" [
      "/// The bytes of the script.";
      "def script_text : Bytes.bytes where";
      "  script_text = Bytes.of_string " ^ Graded.Lexer.quote text;
      "";
      "/// The proposer's statement of the script's assertions, refuted by smt:";
      "/// the route of the theorem below, which checks it against the script.";
      statement.declaration;
      shallow] in
  route, String.concat "\n" ([
      "/// The text of the script is unsatisfiable.";
      Printf.sprintf "theorem%s script_unsatisfiable:" grade;
      Printf.sprintf "    fixes o : Values.oracle %s" universe]
    @ (if faithful then ["  assumes faithful: Values.faithful o"] else [])
    @ ["    shows Validation.unsatisfiable_text o script_text";
       "proof (rule Validation.unsatisfiable_text_by_computation)"]
    @ List.concat_map (fun (name, equation) ->
        [Printf.sprintf "  have %s: %s" name equation; "    " ^ literal_proof]) literals
    @ List.concat_map (fun (name, equation, proof) ->
        [Printf.sprintf "  have %s: %s" name equation; "    " ^ proof])
      (List.concat_map width_facts statement.widths @ List.map resizing_fact statement.resizings)
    @ ["  show ∀M. Validation.computed_refutation o script_text M";
       "  proof";
       "    fix M";
       "    show Validation.computed_refutation o script_text M";
       "      using " ^ instantiated;
       "      by (" ^ String.concat "; " steps ^ ")";
       "  qed";
       "qed"])
  ^ "\n"

(** {1 Certified sat answers} *)

let satisfiable_reason ~size_limit text (model : Smt_solve.Model.entry list option) =
  match trusted_reason ~size_limit text, model with
  | Some reason, _ -> Some reason
  | None, None ->
      Some "the engine's model is not checked in full, or gives a value that a certificate does not write"
  | None, Some entries ->
      if List.exists (fun (entry : Smt_solve.Model.entry) ->
          List.exists (function[@warning "-4"] Smt_solve.Model.Real _ -> true | _ -> false) entry.arguments) entries
      then Some "a function is applied to a real, which a table does not compare by computation"
      else None

(* A model's value as a term of its family's type: a truth value, an
   integer, a real, the natural a bit-vector spells or an element's number. *)
let result_term : Smt_solve.Model.value -> string = function
  | Truth b -> if b then "True" else "False"
  | Integer n -> Printf.sprintf "(%s : ℤ)" (Z.to_string n)
  | Real (p, q) when Z.equal q Z.one -> Printf.sprintf "(%s : ℝ)" (Z.to_string p)
  | Real (p, q) -> Printf.sprintf "(%s / %s : ℝ)" (Z.to_string p) (Z.to_string q)
  | Word (_, n) -> Printf.sprintf "(%s : ℕ)" (Z.to_string n)
  | Element (_, e) -> Printf.sprintf "(%d : ℕ)" e

(* A model's value as the semantics' value of an argument. *)
let argument_term : Smt_solve.Model.value -> string = function
  | Truth b -> "Values.Boolean " ^ result_term (Truth b)
  | Integer _ as v -> "Values.Integer " ^ result_term v
  | Real _ as v -> "Values.Real " ^ result_term v
  | Word (width, n) -> Printf.sprintf "Values.BitVector (Bitvector.bitvector %d %s)" width (Z.to_string n)
  | Element (k, e) -> Printf.sprintf "Values.Element %d %d" k e

(* The definition of a model given by its entries, as finite tables over
   the universe ℕ, one for each family of results. *)
let model_source (entries : Smt_solve.Model.entry list) =
  let rows family = List.filter_map (fun (entry : Smt_solve.Model.entry) ->
      if family entry.result then
        Some (Printf.sprintf "(%s, [%s], %s)" (Graded.Lexer.quote entry.symbol)
                (String.concat "; " (List.map argument_term entry.arguments)) (result_term entry.result))
      else None) entries in
  let table family = "[" ^ String.concat "; " (rows family) ^ "]" in
  let truth = function[@warning "-4"] Smt_solve.Model.Truth _ -> true | _ -> false
  and integer = function[@warning "-4"] Smt_solve.Model.Integer _ -> true | _ -> false
  and real = function[@warning "-4"] Smt_solve.Model.Real _ -> true | _ -> false
  and word = function[@warning "-4"] Smt_solve.Model.Word _ -> true | _ -> false
  and element = function[@warning "-4"] Smt_solve.Model.Element _ -> true | _ -> false in
  String.concat "\n" [
    "/// The engine's model of the script, as finite tables.";
    "def script_model : Values.model ℕ where";
    "  script_model =";
    "    Values.table_model " ^ String.concat " " (List.map table [truth; integer; real; word; element])]

let satisfiable_source ~text (entries : Smt_solve.Model.entry list) =
  let symbols = symbols text in
  let reals = has_reals symbols in
  let faithful = reals || List.mem "declare-sort" symbols in
  let literals = List.mapi (fun index equation ->
      Printf.sprintf "literal_%d" (index + 1), equation) (real_literals symbols) in
  (* The meaning computes in the model, its decisions read as propositions
     and the decimals as their values, to propositions about numbers that
     computing decides. At the reals, the first computation keeps their
     operations folded, so that the decimals are found by their equations. *)
  let steps =
    (if reals then [String.concat " " ("compute" :: List.map (Printf.sprintf "(opaque %s)") real_operations)]
     else ["compute"])
    @ (if faithful then
         ["simp only: " ^ String.concat " " (normal_form ~faithful @ List.map fst literals); "compute"]
       else []) in
  let grade = if reals then " (at grade C)" else "" in
  String.concat "\n" ([
      "/// The bytes of the script.";
      "def script_text : Bytes.bytes where";
      "  script_text = Bytes.of_string " ^ Graded.Lexer.quote text;
      "";
      model_source entries;
      "";
      "/// The text of the script is satisfiable: the engine's model satisfies it.";
      Printf.sprintf "theorem%s script_satisfiable:" grade;
      "    fixes o : Values.oracle ℕ"]
    @ (if faithful then ["  assumes faithful: Values.faithful o"] else [])
    @ ["    shows Validation.satisfiable_text o script_text";
       "proof (rule Validation.satisfiable_text_by_computation[where M = script_model])"]
    @ List.concat_map (fun (name, equation) ->
        [Printf.sprintf "  have %s: %s" name equation; "    " ^ literal_proof]) literals
    @ ["  show Validation.computed_satisfaction o script_text script_model";
       (match steps with
        | [step] when not (String.contains step ' ') -> "    by " ^ step
        | _ -> "    by (" ^ String.concat "; " steps ^ ")");
       "qed"])
  ^ "\n"

(* Whether the literal of the text reads back as the text. *)
let literal_reads_back text =
  let quoted = Graded.Lexer.quote text in
  let source = Graded.Source.make ~uri:"smtlib-literal" ~version:0 quoted in
  match Graded.Lexer.scan (Graded.Source.whole source) with
  | [|token|] -> Graded.Lexer.string_text token.kind = Some text
  | _ -> false
  | exception exn when not (Graded.Control_exception.is_control exn) -> false

type certificate = { source : string; account : string }

let statement_comments (statement : Smtlib_statement.statement) =
  List.map (fun (variable, written) ->
      Printf.sprintf "// %s is the declared sort %s" variable (Graded.Lexer.quote written)) statement.sorts
  @ List.map (fun (name, written) ->
      Printf.sprintf "// %s is the declared symbol %s" name (Graded.Lexer.quote written)) statement.renamed

let statement_source ~imports (statement : Smtlib_statement.statement) =
  let imports = List.map (fun theory -> "open import " ^ theory) imports in
  String.concat "\n\n" (List.filter (fun part -> part <> "") [
      String.concat "\n" imports; String.concat "\n" (statement_comments statement); statement.declaration])
  ^ "\n"

(* A failure while a proof runs, such as an exhausted resource, is the
   proof's, not the statement's. *)
let extend environment context ~failure text =
  match Branches.extend environment context text with
  | extended -> extended
  | exception Graded.Diagnostic.Rejected diagnostic ->
      withhold (failure ^ ": " ^ one_line (Graded_research.Research_diagnostic.text diagnostic))
  | exception (Graded.Search_control.Cancelled as cancelled) -> raise cancelled
  | exception exn ->
      match Graded_research.Tool_failure.of_exception exn with
      | Some tool -> withhold (failure ^ ": " ^ one_line tool.error)
      | None -> raise exn

let theorem_named (context : Branches.context) name =
  match Graded.Theory.resolve_fact context.theory (Graded.Ident.of_string name) with
  | Some {theorems = [theorem]; _} -> theorem
  | Some _ | None -> withhold ("the proof gives no theorem " ^ name)

let certify environment context vocabulary ~work ~validate ~text (statement : Smtlib_statement.statement) =
  let imports = List.map (fun theory -> "open import " ^ theory) vocabulary.imports in
  let comments = statement_comments statement in
  let source parts = String.concat "\n\n" (List.filter (( <> ) "") parts) in
  try
    let checked context =
      let branch = Branches.formulate context statement.declaration in
      (match read_back branch with Some reason -> withhold reason | None -> ());
      match cited (Branches.language branch) vocabulary statement with
      | Ok cited -> shallow_proof ~work cited
      | Error reason -> withhold reason in
    if not validate then begin
      let shallow = checked context in
      let proved = extend environment context ~failure:"the proof is refused"
          (statement.declaration ^ "\n" ^ shallow) in
      Ok {source = source [String.concat "\n" imports; String.concat "\n" comments;
                           statement.declaration ^ "\n" ^ shallow];
          account = account proved.theory (theorem_named proved "script")}
    end else begin
      if not (literal_reads_back text) then withhold "the script's string literal does not read back as its text";
      (* The laws are named in the vocabulary's imports alone, where its
         registration is read: the validation's own imports could make a
         name it uses ambiguous. *)
      let shallow = checked context in
      let joined = extend environment context ~failure:"the validation's theories cannot be joined"
          (String.concat "\n" unsatisfiable_imports) in
      let route, theorem = deep_source ~text ~universe:(universe statement) ~shallow statement in
      let routed = extend environment joined ~failure:"the proof is refused" route in
      let proved = extend environment routed
          ~failure:"the translation is not validated: the proof is refused" theorem in
      Ok {source = source [String.concat "\n" (imports @ unsatisfiable_imports); String.concat "\n" comments;
                           route ^ "\n" ^ theorem];
          account = account proved.theory (theorem_named proved "script_unsatisfiable")}
    end
  with Withheld reason -> Error reason

let certify_satisfiable environment context vocabulary ~text entries =
  let imports = List.map (fun theory -> "open import " ^ theory) vocabulary.imports in
  try
    if not (literal_reads_back text) then withhold "the script's string literal does not read back as its text";
    let joined = extend environment context ~failure:"the validation's theories cannot be joined"
        (String.concat "\n" satisfiable_imports) in
    let source = satisfiable_source ~text entries in
    let proved = extend environment joined ~failure:"the model is not validated: the proof is refused" source in
    Ok {source = String.concat "\n\n" [String.concat "\n" (imports @ satisfiable_imports); source];
        account = account proved.theory (theorem_named proved "script_satisfiable")}
  with Withheld reason -> Error reason
