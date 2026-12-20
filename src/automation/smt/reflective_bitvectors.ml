[@@@warning "+4"]

open Kernel
open Syntax

module Native_compiler = Graded_solvers.Bitvector_compiler
module Native_syntax = Native_compiler.Logic.SMT.BitVector.Syntax
module Native_translation = Native_compiler.Logic.SMT.BitVector.Compilation.Basic
module Engine = Graded_solvers.Smt_engine
module Engine_problem = Engine.Logic.Propositional.SAT.Problem
module Engine_answer = Engine.Logic.Propositional.SAT.Certify

type operand_kind = Word_kind | Natural_kind
type 'a word_operand = {value : 'a; dictionary : 'a}
type 'a operand = Word of 'a word_operand | Natural of 'a
type schema = { name : string; pattern : term; operands : term operand list; constructor : term; operation : term }
type literal = { source_pattern : term; literal_value : term; equation : thm }
type reduction = { redex : term; replacement : term; rewrite : thm }
type zero_schema = { theorem : thm; pattern : term; first : term; second : term }
(* The checked checker and the theorems that make its verdicts proofs. *)
type checking = {
  checker : term;
  interpretation : term;
  soundness : thm;
  refutation : Reflective_cnf.t;
  refutation_sound : thm;
  system_soundness : thm;
  zero_soundness : thm;
  zero_values : zero_schema;
}

(* What a quoted problem is written in. *)
type language = {
  equations : thm list;
  facts : (string * thm) list;
  carrier : simple_type;
  roles : (string * term) list;
  schemas : schema list;
  literals : literal list;
  reductions : reduction list;
  observations : term list;
      (* The left sides of the embedding laws that observe one embedded
         word, as [value (embed w)] of [value (embed w) = unsigned w], with
         their variables free. *)
  signature : signature;
  support : World.t;
}

(* The rewriting that quotation and width computation run on. *)
type rewriting = {
  syntax_rules : Simp.simpset;
  transport_rules : Simp.simpset;
  width_rules : Simp.simpset;
  natural : Natural_evidence.t;
}

(* The operations stated generically in the width. *)
type generic_operations = {
  generic_embed : term;
  generic_source_width : term;
  generic_source_literal : term;
}

type t = {
  checking : checking;
  language : language;
  rewriting : rewriting;
  generic : generic_operations;
}
type limits = { syntax : Quotation_bounds.limits; inputs : int; width : int; nodes : int; wires : int; fuel : int; work : int }
(* [wires] is an admission ceiling, not an allocation: quotation measures the
   exact problem and passes that smaller bound to the checked compiler. Keep it
   independent of [work], which bounds actual native and kernel processing. *)
let default_limits =
  {syntax = Quotation_bounds.default_limits; inputs = 64; width = 256;
   nodes = 4096; wires = 1_000_000; fuel = 10_000; work = 1_000_000}
type native_query =
  | Equality_query of {compilation : term; expression : Native_syntax.term}
  | System_query of {
      premises : (Native_syntax.term * Native_syntax.term) list;
      left : Native_syntax.term;
      right : Native_syntax.term;
    }
  | Zero_query of {left : Native_syntax.term; right : Native_syntax.term}
type quoted_premise = {
  proof : thm;
  source_left : term;
  source_right : term;
  ast_left : term;
  ast_right : term;
}
type quotation = {
  problem : term; native_query : native_query; bounds : term; wire_bound : int; node_bound : int;
  width : int; widths : term; left : term; right : term;
  environment : term; leaves : term list; dictionary : term; width_proof : thm;
  premises : quoted_premise list;
  leaf_widths : int list; leaf_dictionaries : term list;
  leaf_width_proofs : thm list; leaf_embeddings : term list;
}
type quoted_leaf = {
  source : term;
  dictionary : term;
  width_value : term;
  width : int;
  width_proof : thm;
  embedded : term;
}
exception Refused of string
let refuse message = raise (Refused ("bitvector reflection: " ^ message))
let require condition message = if not condition then refuse message
let arrow arguments result = List.fold_right (fun ty result -> make_function_type (ty, result)) arguments result
let role roles name = match List.assoc_opt name roles with Some term -> term | None -> refuse ("missing term role " ^ name)
let term descriptor name = role descriptor.language.roles name
let instantiate_at_argument operation argument =
  let expected, _ = destruct_function_type (type_of operation) in
  try instantiate (type_match expected (type_of argument) []) operation
  with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "a generic source operation does not accept the actual dictionary"
let generic_embedding descriptor dictionary value =
  make_applications (instantiate_at_argument descriptor.generic.generic_embed dictionary, [dictionary; value])
let generic_source_width descriptor dictionary =
  make_application (instantiate_at_argument descriptor.generic.generic_source_width dictionary, dictionary)
let generic_source_literal descriptor dictionary =
  make_application (instantiate_at_argument descriptor.generic.generic_source_literal dictionary, dictionary)
let head value = fst (strip_applications value)
let same_head left right = match head left, head right with
  | Constant (a, _), Constant (b, _) -> symbol_equal a b
  | (Variable _ | Constant _ | Application _ | Abstraction _), (Variable _ | Constant _ | Application _ | Abstraction _) -> false
let arguments amount operation =
  let rec collect count ty args =
    if count = 0 then List.rev args, ty else
      let argument, result = destruct_function_type ty in collect (count - 1) result (argument :: args) in
  collect amount (type_of operation) []
let explicit_simplifier ~control ~work original rules =
  Simp.with_scope rules original.Tactics.ctx
  |> fun rules -> Simp.with_bound rules original.bound
  |> fun rules -> Simp.set_split_limit rules 0
  |> fun rules -> Simp.configure rules {Search_control.default with max_steps = work}
  |> fun rules -> Simp.with_control rules control
let source_roles = ["embed"; "restore"; "source_width"; "source_literal"]

let computation_environment ~work environment descriptor =
  Natural_evidence.environment ~work environment descriptor.rewriting.natural

let schema ~control roles theorem name kinds constructor =
  let arity = List.length kinds in
  let variables, theorem = Logic.specialise_all_variables [] theorem in
  let left, right = destruct_equation (conclusion theorem) in
  let embedding, values = strip_applications left in
  require (same_head embedding (role roles "embed")) ("wrong embedding in " ^ name);
  let dictionary, source = match values with [dictionary; source] -> dictionary, source | _ -> refuse "embedding law has another dictionary arity" in
  let rec operands count value found =
    if count = 0 then value, found else
      let operation, operand = destruct_application value in operands (count - 1) operation (operand :: found) in
  let operation, values = operands arity right [] in
  let bitvector_type = type_of right in
  require (type_equal (type_of operation)
      (arrow (List.map (function Word_kind -> bitvector_type | Natural_kind -> nat_type) kinds) bitvector_type))
    ("wrong backend operation type in " ^ name);
  let operands = List.map2 (fun kind value ->
      Search_control.step control;
      match kind with
      | Natural_kind ->
          require (is_variable value && type_equal (type_of value) nat_type)
            ("a scalar parameter is not a natural variable in " ^ name);
          Natural value
      | Word_kind ->
          let embedding', arguments = strip_applications value in
          require (same_head embedding embedding') ("another embedding in " ^ name);
          match arguments with
          | [dictionary'; operand] when is_variable dictionary' && is_variable operand ->
              Word {value = operand; dictionary = dictionary'}
          | _ -> refuse ("backend operands must be actual embedded source variables in " ^ name)) kinds values in
  let parameters = List.map (function Word operand -> operand.value | Natural value -> value) operands in
  let expected_variables = List.fold_left (fun expected -> function
      | Word operand ->
          List.fold_left (fun expected value ->
              if term_member value expected then expected else value :: expected)
            expected [operand.dictionary; operand.value]
      | Natural value -> if term_member value expected then expected else value :: expected)
      [dictionary] operands in
  require (is_variable dictionary && List.for_all is_variable expected_variables
           && List.length variables = List.length expected_variables
           && List.for_all (fun variable -> term_member variable expected_variables) variables
           && (match parameters with [left; right] -> not (term_equal left right) | _ -> true))
    ("unexpected quantified operands in " ^ name);
  require (not (is_variable source) && (match head source with Constant _ -> true | Variable _ | Application _ | Abstraction _ -> false))
    ("source operation must have a fixed constant head in " ^ name);
  require (List.for_all (fun operand -> is_free_in operand source) parameters)
    ("a source operand is absent from " ^ name);
  {name; pattern = left; operands; constructor; operation}

let semantic_cases ~control roles equations =
  let semantics = role roles "semantics" in
  let rec collect count variables value cases =
    Work_budget.step ();
    Search_control.step control;
    if is_forall value then
      if count = 4 then cases
      else let variable, body = destruct_forall value in
        collect (count + 1) (variable :: variables) body cases
    else if is_conjunction value then
      let left, right = destruct_conjunction value in
      collect count variables right (collect count variables left cases)
    else if is_equation value then
      let left, right = destruct_equation value in
      match strip_applications left with
      | operation, [environment; ast] when alpha_equal operation semantics && is_variable environment ->
          let constructor, operands = strip_applications ast in
          (variables, environment, constructor, operands, right) :: cases
      | _ -> cases
    else cases in
  List.fold_left (fun cases theorem -> collect 0 [] (conclusion theorem) cases) [] equations

let admit_semantic_case ~control roles cases schema =
  let semantics = role roles "semantics" in
  let arity = List.length schema.operands in
  let matches (variables, environment, constructor, operands, right) =
    Work_budget.step ();
    Search_control.step control;
    if not (alpha_equal constructor (Matching.eta_norm schema.constructor)) then false
    else if List.length operands <> arity || List.length variables <> arity + 1
            || not (List.for_all is_variable operands)
            || not (List.for_all (fun variable -> term_member variable (environment :: operands)) variables)
            || List.exists (fun operand -> term_equal operand environment) operands
            || (match operands with [left; right] -> term_equal left right | _ -> false)
    then false
    else match snd (strip_applications right) with
      | operation :: values when List.length values = arity ->
          let rec matching_values kinds operands values = match kinds, operands, values with
            | [], [], [] -> true
            | Word _ :: kinds, operand :: operands, value :: values ->
                alpha_equal value (make_applications (semantics, [environment; operand]))
                && matching_values kinds operands values
            | Natural _ :: kinds, operand :: operands, value :: values ->
                alpha_equal value operand && matching_values kinds operands values
            | [], _, _ | (Word _ | Natural _) :: _, _, _ -> false in
          alpha_equal (Matching.eta_norm operation) (Matching.eta_norm schema.operation)
          && matching_values schema.operands operands values
      | [operation; value] when arity = 2 ->
          (match schema.operands, operands with
           | [Word _; Natural _], [input; amount] ->
               let inputs, _ = arguments 1 (role roles "value_just") in
               let input_type = match inputs with
                 | input_type :: _ -> input_type
                 | [] -> Internal_error.violated "a one-argument role has no argument" in
               let variable = make_variable ("shifted_word", input_type) in
               let expected = make_abstraction (variable,
                   make_applications (schema.operation, [variable; amount])) in
               Matching.eta_equal operation expected
               && alpha_equal value (make_applications (semantics, [environment; input]))
           | [], _ | (Word _ | Natural _) :: _, _ -> false)
      | [operation; first_value; second_value] when arity = 3 ->
          (match schema.operands, operands with
           | [Word _; Word _; Natural _], [input; amount; scalar] ->
               let inputs, _ = arguments 1 (role roles "value_just") in
               let input_type = match inputs with
                 | input_type :: _ -> input_type
                 | [] -> Internal_error.violated "a one-argument role has no argument" in
               let first = make_variable ("shifted_word", input_type)
               and second = make_variable ("shift_amount", input_type) in
               let expected = make_abstraction (first, make_abstraction (second,
                   make_applications (schema.operation, [first; second; scalar]))) in
               Matching.eta_equal operation expected
               && alpha_equal first_value (make_applications (semantics, [environment; input]))
               && alpha_equal second_value (make_applications (semantics, [environment; amount]))
           | [], _ | (Word _ | Natural _) :: _, _ -> false)
      | _ -> false in
  require (List.exists matches cases)
    (schema.name ^ " constructor does not match its checked backend-operation case")

let admit_binding_case ~control roles cases =
  let semantics = role roles "semantics" in
  let matches (variables, environment, constructor, operands, right) =
    Search_control.step control;
    if not (alpha_equal constructor (Matching.eta_norm (role roles "binding"))) then false
    else match operands with
      | [input; body] when List.length variables = 3
          && List.for_all is_variable (environment :: operands)
          && List.for_all (fun variable -> term_member variable (environment :: operands)) variables
          && not (term_equal input body || term_equal input environment || term_equal body environment) ->
          (match strip_applications right with
           | operation, [_; Abstraction (word, _, _)]
               when is_variable (var_term word) && alpha_equal operation (role roles "value_bind") ->
               let extended = make_applications (role roles "words_append", [environment;
                   make_applications (role roles "words_cons", [var_term word; role roles "words_nil"])]) in
               let expected = make_applications (role roles "value_bind", [
                   make_applications (semantics, [environment; input]);
                   make_abstraction (var_term word, make_applications (semantics, [extended; body]))]) in
               Matching.eta_equal right expected
           | _, ([] | (Variable _ | Constant _ | Application _ | Abstraction _) :: _) -> false)
      | _ -> false in
  require (List.exists matches cases)
    "binding constructor does not match its checked lexical semantic case"

let source_reductions ~control ~signature carrier entry =
  let clauses = Logic.conjuncts (Reflection_registry.fact entry "source_reductions") in
  require (List.length clauses = 1) "expected the source negation reduction";
  let step () = Search_control.step control in
  let symbols = List.map (fun name -> constant_symbol signature (Algebra_laws.operations ^ name))
      ["negate"] in
  List.map2 (fun (name, arity) equation ->
      step ();
      let _, body = strip_forall (conclusion equation) in
      require (is_equation body) "a source reduction is not an equation";
      let left, _ = destruct_equation body in
      let types = type_match (type_of left) carrier [] in
      Quotation_bounds.check ~types ~step [conclusion equation];
      let variables, specialised = Logic.specialise_all_variables [] equation in
      let pattern, replacement = destruct_equation (conclusion specialised) in
      let operation, arguments = strip_applications pattern in
      require (match operation with Constant (symbol, _) ->
          symbol_equal symbol (constant_symbol signature (Algebra_laws.operations ^ name))
        | Variable _ | Application _ | Abstraction _ -> false) ("source reduction has another " ^ name ^ " operation");
      let operands = List.filteri (fun index _ -> index >= List.length arguments - arity) arguments in
      require (List.length arguments > arity && List.length operands = arity &&
          List.for_all is_variable operands &&
          (match operands with [left; right] -> not (term_equal left right) | _ -> true) &&
          List.for_all (fun variable -> is_free_in variable pattern) variables &&
          free_variables_within variables replacement)
        "source reduction has an unmatched or repeated parameter";
      let rec occurrences operand bound value =
        step ();
        match value with
        | Variable _ -> if term_equal operand value && not (term_member value bound) then 1 else 0
        | Constant _ -> 0
        | Application (left, right, _) -> occurrences operand bound left + occurrences operand bound right
        | Abstraction (variable, body, _) -> occurrences operand (var_term variable :: bound) body in
      require (List.for_all (fun operand -> occurrences operand [] replacement = 1) operands)
        "source reduction must use each source operand once";
      let seen = Term_nodes.create 16 in
      let rec decreasing = function
        | [] -> ()
        | value :: rest ->
            step ();
            if Term_nodes.mem seen value then decreasing rest else begin
              Term_nodes.add seen value ();
              require (not (match head value with
                | Constant (symbol, _) -> List.exists (symbol_equal symbol) symbols
                | Variable _ | Application _ | Abstraction _ -> false))
                "source reduction retains negation";
              match value with
              | Application (left, right, _) -> decreasing (left :: right :: rest)
              | Abstraction (left_binder, right, _) -> let left = var_term left_binder in decreasing (left :: right :: rest)
              | Variable _ | Constant _ -> decreasing rest
            end in
      decreasing [replacement];
      {redex = pattern; replacement; rewrite = equation}) ["negate", 1] clauses

let create ?(instantiation = []) ~control ~signature entry =
  Search_control.poll control;
  Search_control.observe control @@ fun () ->
  begin
    Reflection_registry.validate ~control signature entry;
    require (entry.Reflection_registry.handler = "bitvector") "the interface has another handler";
    let source = List.map (Reflection_registry.term entry) source_roles in
    let generic_embed = Reflection_registry.term entry "embed"
    and generic_source_width = Reflection_registry.term entry "source_width"
    and generic_source_literal = Reflection_registry.term entry "source_literal" in
    let roots = make_variable ("bitvector_carrier", entry.carrier) :: source in
    Callback_guard.protect (fun () -> Search_control.step control) (fun step ->
      try Quotation_bounds.check ~types:instantiation ~step roots
      with Quotation_bounds.Limit_exceeded message -> refuse message);
    let roles = List.map (fun (name, value) ->
        Search_control.step control;
        name, if List.mem name source_roles then instantiate instantiation value else value) entry.terms in
    let carrier = substitute_types instantiation entry.carrier in
    require (Signature.admits_term signature (make_variable ("bitvector_carrier", carrier))
             && List.for_all (fun name -> Signature.admits_term signature (role roles name)) source_roles)
      "the instantiated source carrier or embedding is outside the receiving signature";
    let typed name ty = require (type_equal (type_of (role roles name)) ty) ("wrong type for role " ^ name) in
    let problem_type, _ = Reflective.types entry.procedure in
    let query_arguments, result = arguments 4 (role roles "query") in
    require (type_equal result problem_type) "query must construct the checked problem type";
    let bounds_type, widths_type, ast_type = match query_arguments with
      | [bounds; widths; left; right] when type_equal left right -> bounds, widths, left
      | _ -> refuse "query fields must be bounds, input widths and two source expressions" in
    typed "bounds" (arrow [nat_type; nat_type] bounds_type);
    typed "widths_cons" (arrow [nat_type; widths_type] widths_type);
    typed "widths_nil" widths_type;
    typed "variable" (arrow [nat_type] ast_type);
    typed "numeral" (arrow [nat_type; nat_type] ast_type);
    List.iter (fun name -> typed name (arrow [ast_type; ast_type] ast_type))
      ["conjunction"; "disjunction"; "exclusive_disjunction"; "addition"; "multiplication";
       "unsigned_division"; "unsigned_remainder"; "signed_division"; "signed_remainder";
       "subtraction"; "variable_shift_left"; "variable_shift_right"; "binding"];
    typed "complement" (arrow [ast_type] ast_type);
    List.iter (fun name -> typed name (arrow [ast_type; nat_type] ast_type))
      ["shift_left"; "shift_right"];
    List.iter (fun name -> typed name (arrow [ast_type; ast_type; nat_type] ast_type))
      ["masked_shift_left"; "masked_shift_right"];
    let embed_args, bitvector_type = arguments 2 (role roles "embed") in
    let dictionary_type = match embed_args with [dictionary; word] when type_equal word carrier -> dictionary
      | _ -> refuse "embedding must accept the actual dictionary and source carrier" in
    typed "restore" (arrow [dictionary_type; bitvector_type] carrier);
    typed "source_width" (arrow [dictionary_type] nat_type);
    typed "source_literal" (arrow [dictionary_type; nat_type] carrier);
    let environment_type = type_of (role roles "words_nil") in
    typed "words_cons" (arrow [bitvector_type; environment_type] environment_type);
    typed "words_append" (arrow [environment_type; environment_type] environment_type);
    typed "widths" (arrow [environment_type] widths_type);
    typed "size" (arrow [bitvector_type] nat_type);
    typed "bitvector" (arrow [nat_type; nat_type] bitvector_type);
    let value_args, maybe_type = arguments 2 (role roles "semantics") in
    require (match value_args with [environment; ast] -> type_equal environment environment_type && type_equal ast ast_type | _ -> false)
      "semantic evaluation has another input type";
    typed "value_just" (arrow [bitvector_type] maybe_type);
    typed "value_bind" (arrow [maybe_type; arrow [bitvector_type] maybe_type] maybe_type);
    typed "equivalent" (arrow [widths_type; ast_type; ast_type] prop_type);
    typed "zero_clauses" (arrow [bounds_type; widths_type; ast_type; ast_type]
        (type_of (role roles "clauses_nil")));
    typed "zero_equivalent" (arrow [widths_type; ast_type; ast_type] prop_type);
    let pair_arguments, pair_type = arguments 2 (role roles "equation_pair") in
    require (List.for_all2 type_equal pair_arguments [ast_type; ast_type])
      "equation pairs must contain two compiler terms";
    let equations_type = type_of (role roles "equations_nil") in
    typed "equations_cons" (arrow [pair_type; equations_type] equations_type);
    typed "equations_member" (arrow [pair_type; equations_type] prop_type);
    typed "source_equation" (arrow [environment_type; pair_type] prop_type);
    typed "system_clauses" (arrow [bounds_type; widths_type; equations_type; ast_type; ast_type]
        (type_of (role roles "clauses_nil")));
    typed "system_variables" (arrow [bounds_type; widths_type; equations_type; ast_type; ast_type]
        nat_type);
    typed "system_equivalent" (arrow [widths_type; equations_type; ast_type; ast_type] prop_type);
    let translate_args, maybe_translation = arguments 3 (role roles "translate") in
    require (List.for_all2 type_equal translate_args [bounds_type; widths_type; ast_type]) "compiler inputs have different types";
    let translated_args, translated_result = arguments 1 (role roles "translated") in
    let translation_type = match translated_args with
      | translation_type :: _ -> translation_type
      | [] -> Internal_error.violated "a one-argument role has no argument" in
    require (type_equal translated_result maybe_translation) "translation result has another maybe type";
    typed "clauses" (arrow [translation_type] (type_of (role roles "clauses_nil")));
    typed "next_wire" (arrow [translation_type] nat_type);
    typed "natural_zero" nat_type;
    typed "natural_one" nat_type;
    typed "natural_add" (arrow [nat_type; nat_type] nat_type);
    typed "natural_multiply" (arrow [nat_type; nat_type] nat_type);
    List.iter (fun name -> if List.mem_assoc name roles then typed name (arrow [nat_type; nat_type] nat_type))
      ["natural_quotient"; "natural_remainder"];
    List.iter (fun name -> if List.mem_assoc name roles then typed name (arrow [nat_type; nat_type] prop_type))
      ["natural_le"; "natural_less"];
    let refutation = Reflective_cnf.create ~control ~signature entry in
    let bounds = make_variable ("word_bounds", bounds_type)
    and widths = make_variable ("word_widths", widths_type)
    and left = make_variable ("word_left", ast_type)
    and right = make_variable ("word_right", ast_type)
    and result = make_variable ("word_compiled", translation_type) in
    let refutation_schema = make_iterated_forall ([bounds; widths; left; right; result],
        make_implication (make_equation
          (make_applications (role roles "translate", [bounds; widths;
             make_applications (role roles "exclusive_disjunction", [left; right])]),
           make_application (role roles "translated", result)),
          make_implication
            (make_application (role roles "cnf_unsatisfiable", make_application (role roles "clauses", result)),
             make_applications (role roles "equivalent", [widths; left; right])))) in
    let refutation_sound = Reflection_registry.fact entry "refutation_sound" in
    let _, specialised = Logic.specialise_all_variables [] refutation_sound in
    let statement = snd (strip_forall refutation_schema) in
    let substitutions, types = try Matching.first_order [] (conclusion specialised) statement
      with Matching.Match_miss _ -> refuse "the compilation refutation theorem has another semantic contract" in
    Quotation_bounds.check ~types ~step:(fun () -> Search_control.step control) [conclusion specialised; statement];
    let refutation_sound = Conversion.instantiate_substitution (substitutions, types) specialised in
    require (hypotheses refutation_sound = [] &&
        List.for_all (fun variable -> term_member variable [bounds; widths; left; right; result]) (context refutation_sound))
      "the compilation refutation theorem requires an unmatched parameter";
    require (Matching.eta_equal (conclusion refutation_sound) statement)
      "the compilation refutation theorem has another semantic contract";
    let refutation_sound = Logic.generalise_list [bounds; widths; left; right; result]
        (Matching.eta_bridge statement refutation_sound) in
    let equations = make_variable ("word_equations", equations_type) in
    let system_clauses = make_applications (role roles "system_clauses",
        [bounds; widths; equations; left; right]) in
    let system_equivalent = make_applications (role roles "system_equivalent",
        [widths; equations; left; right]) in
    let system_statement = make_implication
        (make_application (role roles "cnf_unsatisfiable", system_clauses), system_equivalent) in
    let system_soundness = Reflection_registry.fact entry "system_soundness" in
    let _, specialised = Logic.specialise_all_variables [] system_soundness in
    let substitutions, types = try Matching.first_order [] (conclusion specialised) system_statement
      with Matching.Match_miss _ -> refuse "the equation-system refutation theorem has another semantic contract" in
    Quotation_bounds.check ~types ~step:(fun () -> Search_control.step control)
      [conclusion specialised; system_statement];
    let system_soundness = Conversion.instantiate_substitution (substitutions, types) specialised in
    require (hypotheses system_soundness = [] &&
        List.for_all (fun variable -> term_member variable [bounds; widths; equations; left; right])
          (context system_soundness))
      "the equation-system refutation theorem requires an unmatched parameter";
    require (Matching.eta_equal (conclusion system_soundness) system_statement)
      "the equation-system refutation theorem has another semantic contract";
    let system_soundness = Logic.generalise_list [bounds; widths; equations; left; right]
        (Matching.eta_bridge system_statement system_soundness) in
    let zero_clauses = make_applications (role roles "zero_clauses", [bounds; widths; left; right]) in
    let zero_equivalent = make_applications (role roles "zero_equivalent", [widths; left; right]) in
    let zero_statement = make_implication
        (make_application (role roles "cnf_unsatisfiable", zero_clauses), zero_equivalent) in
    let zero_soundness = Reflection_registry.fact entry "zero_soundness" in
    let _, specialised = Logic.specialise_all_variables [] zero_soundness in
    let substitutions, types = try Matching.first_order [] (conclusion specialised) zero_statement
      with Matching.Match_miss _ -> refuse "the zero-observation refutation theorem has another semantic contract" in
    Quotation_bounds.check ~types ~step:(fun () -> Search_control.step control)
      [conclusion specialised; zero_statement];
    let zero_soundness = Conversion.instantiate_substitution (substitutions, types) specialised in
    require (hypotheses zero_soundness = [] &&
        List.for_all (fun variable -> term_member variable [bounds; widths; left; right]) (context zero_soundness))
      "the zero-observation refutation theorem requires an unmatched parameter";
    require (Matching.eta_equal (conclusion zero_soundness) zero_statement)
      "the zero-observation refutation theorem has another semantic contract";
    let zero_soundness = Logic.generalise_list [bounds; widths; left; right]
        (Matching.eta_bridge zero_statement zero_soundness) in
    let zero_values_theorem = Reflection_registry.fact entry "zero_values" in
    let _, zero_values_instance = Logic.specialise_all_variables [] zero_values_theorem in
    let zero_premises, zero_pattern = strip_implications (conclusion zero_values_instance) in
    let valid, width_guard, first_guard, second_guard = match zero_premises with
      | [valid; width_guard; first_guard; second_guard] -> valid, width_guard, first_guard, second_guard
      | _ -> refuse "the zero-observation source theorem must have four ordered premises" in
    let valid_operation, valid_arguments = strip_applications valid in
    let zero_signature, zero_left, zero_right = match valid_arguments with
      | [zero_signature; zero_left; zero_right]
          when alpha_equal valid_operation (role roles "zero_equivalent") ->
          zero_signature, zero_left, zero_right
      | _ -> refuse "the zero-observation source theorem has another validity premise" in
    let width_left, width_right = destruct_equation width_guard in
    let _, width_arguments = strip_applications width_left in
    let words = match List.rev width_arguments with
      | words :: _ when Matching.eta_equal width_left
          (Matching.beta_norm (make_application (role roles "widths", words)))
          && alpha_equal width_right zero_signature -> words
      | _ -> refuse "the zero-observation source theorem has another width premise" in
    let source_guard side expected_ast =
      let evaluated, represented = destruct_equation side in
      let semantic_operation, semantic_arguments = strip_applications evaluated in
      let just_operation, just_arguments = strip_applications represented in
      let embedded = match just_arguments with
        | [embedded] when alpha_equal just_operation (role roles "value_just") -> embedded
        | _ -> refuse "a zero-observation value premise has another result constructor" in
      let embed_operation, embed_arguments = strip_applications embedded in
      match semantic_arguments, embed_arguments with
      | [actual_words; actual_ast], [dictionary; source] ->
          require (Matching.eta_equal semantic_operation (role roles "semantics"))
            "a zero-observation value premise uses another evaluator";
          require (alpha_equal actual_words words)
            "a zero-observation value premise uses another environment";
          require (alpha_equal actual_ast expected_ast)
            "a zero-observation value premise evaluates another expression";
          require (same_head embed_operation (role roles "embed"))
            "a zero-observation value premise uses another source embedding";
          dictionary, source
      | _ -> refuse "a zero-observation value premise has another semantic contract" in
    let first_dictionary, first_source = source_guard first_guard zero_left
    and second_dictionary, second_source = source_guard second_guard zero_right in
    require (alpha_equal first_dictionary second_dictionary && is_variable first_source
        && is_variable second_source && not (term_equal first_source second_source))
      "the zero-observation source theorem must compare two source variables at one dictionary";
    (try ignore (type_match entry.carrier (type_of first_source) [])
     with Failure _ | Kernel.Refused _ | Refusal.Refused _ -> refuse "the zero-observation source theorem has another carrier");
    require (type_equal (type_of first_source) (type_of second_source)
        && is_equation zero_pattern
        && is_free_in first_source zero_pattern && is_free_in second_source zero_pattern)
      "the zero-observation conclusion is not a Boolean equation of both source operands";
    let zero_values = {theorem = zero_values_theorem; pattern = zero_pattern;
                       first = first_source; second = second_source} in
    (* Law type variables are independent of the registration's carrier. *)
    let specifications = ["conjunction", [Word_kind; Word_kind]; "disjunction", [Word_kind; Word_kind];
      "exclusive_disjunction", [Word_kind; Word_kind]; "complement", [Word_kind];
      "addition", [Word_kind; Word_kind]; "multiplication", [Word_kind; Word_kind];
      "unsigned_division", [Word_kind; Word_kind]; "unsigned_remainder", [Word_kind; Word_kind];
      "signed_division", [Word_kind; Word_kind]; "signed_remainder", [Word_kind; Word_kind];
      "shift_left", [Word_kind; Natural_kind]; "shift_right", [Word_kind; Natural_kind];
      "variable_shift_left", [Word_kind; Word_kind];
      "variable_shift_right", [Word_kind; Word_kind];
      "masked_shift_left", [Word_kind; Word_kind; Natural_kind];
      "masked_shift_right", [Word_kind; Word_kind; Natural_kind];
      "subtraction", [Word_kind; Word_kind]] in
    let operations = Logic.conjuncts (Reflection_registry.fact entry "embed_operations") in
    require (List.length operations = List.length specifications)
      "expected the seventeen ordered source operation laws";
    let schemas = List.map2 (fun theorem (name, kinds) ->
        schema ~control roles theorem name kinds (role roles name)) operations specifications in
    let reductions = source_reductions ~control ~signature carrier entry in
    let cases = semantic_cases ~control roles entry.equations in
    List.iter (admit_semantic_case ~control roles cases) schemas;
    admit_binding_case ~control roles cases;
    let literals = List.filter_map (fun (name, theorem) ->
        if not (String.starts_with ~prefix:"literal_" name) then None else
        let variables, theorem = Logic.specialise_all_variables [] theorem in
        let left, right = destruct_equation (conclusion theorem) in
        if same_head left (role roles "source_literal") then
          Some {source_pattern = right; literal_value = left;
                equation = Logic.generalise_list variables (Conversion.sym theorem)}
        else if same_head right (role roles "source_literal") then
          Some {source_pattern = left; literal_value = right;
                equation = Logic.generalise_list variables theorem}
        else refuse "a literal law does not use the admitted source literal operation") entry.facts in
    let embed = role roles "embed" in
    let observations = List.concat_map (fun (name, theorem) ->
        if not (String.starts_with ~prefix:"embed_" name) then [] else
        List.filter_map (fun law ->
            Search_control.step control;
            match as_equation (snd (strip_forall (conclusion law))) with
            | Some ((Application (_, embedded, _) as observation), _)
              when same_head embedded embed && not (same_head observation embed) -> Some observation
            | Some ((Variable _ | Constant _ | Application _ | Abstraction _), _) | None -> None) (Logic.conjuncts theorem)) entry.facts in
    let natural = try Natural_evidence.create ~control ~signature ~roles ~facts:entry.facts
      with Natural_evidence.Refused message -> refuse message in
    let support = List.fold_left (fun bound theorem -> Search_control.step control;
        World.join bound (Tactics.support theorem)) World.intuitionistic
        (entry.soundness :: List.map snd entry.facts @ entry.equations) in
    let support = List.fold_left (fun bound value -> Search_control.step control;
        World.join bound (term_support value)) support
        (make_variable ("bitvector_carrier", carrier) :: entry.checker :: entry.interpretation :: List.map snd roles) in
    let syntax_rules = Simp.addsimps Simp.basic_ss entry.equations in
    let transport = List.filter_map (fun (name, theorem) ->
        if String.starts_with ~prefix:"embed_" name then Some theorem else None) entry.facts
        @ List.map (fun literal -> literal.equation) literals in
    (* Dimension equations construct unary naturals. Rewriting every successor
       back into class addition before reducing the surrounding dimension sum
       creates a quadratic chain. Keep the constructor form until the checked
       numeral reader consumes the final bounded width. *)
    let syntax_rules = Simp.delsimps syntax_rules
        (Simp.rules_for syntax_rules (Natural_evidence.successor_head natural)) in
    (* Executable equations are for the checked evaluator, not a terminating
       simplifier packet: in particular unfolding a binary scalar literal
       during source transport may expose an enormous unary computation. *)
    let transport_rules = Simp.addsimps Simp.basic_ss
        (List.map (fun reduction -> reduction.rewrite) reductions @ transport) in
    let widths = Matching.eta_norm (role roles "widths") in
    let width_equations = List.filter (fun theorem ->
        Search_control.step control;
        match as_equation (snd (strip_forall (conclusion theorem))) with
        | Some (left, _) -> same_head left widths
        | None -> false) (List.concat_map Logic.conjuncts entry.equations) in
    let width_rules = Simp.addsimps transport_rules width_equations in
    {checking = {checker = entry.checker; interpretation = entry.interpretation; soundness = entry.soundness;
                 refutation; refutation_sound; system_soundness; zero_soundness; zero_values};
     language = {equations = entry.equations; facts = entry.facts; carrier; roles; schemas; literals; reductions;
                 observations; signature; support};
     rewriting = {syntax_rules; transport_rules; width_rules; natural};
     generic = {generic_embed; generic_source_width; generic_source_literal}}
  end

let with_work ~limits environment action =
  Computation.protect_callbacks environment @@ fun environment ->
  let parent = environment.Computation.algebra.control in
  Search_control.poll parent;
  require (limits.work > 0 && limits.fuel >= 0) "native proof limits are invalid";
  Search_control.with_work_limit ~steps:limits.work
    ~exhausted:(fun () -> Search_control.Resource_limit
      "bitvector reflection: checked reconstruction exceeds the invocation work allowance")
    parent (fun _ -> action environment)

let admit_environment environment descriptor original =
  let signature = environment.Computation.algebra.signature
  and control = environment.algebra.control in
  Search_control.poll control;
  let step () = Search_control.step control in
  if signature != descriptor.language.signature then begin
    require (List.for_all (fun (_, value) -> step (); Signature.admits_term signature value) descriptor.language.roles
             && List.for_all (fun theorem -> step (); Signature.admits signature theorem)
                  (descriptor.checking.soundness :: List.map snd descriptor.language.facts @ descriptor.language.equations)
             && Signature.admits_term signature descriptor.checking.checker
             && Signature.admits_term signature descriptor.checking.interpretation)
      "the checked interface is outside the receiving signature";
    require (Signature.admits_term signature (make_variable ("bitvector_carrier", descriptor.language.carrier))
             && List.for_all (fun name -> Signature.admits_term signature (term descriptor name)) source_roles)
      "the source instance is outside the receiving signature"
  end;
  Tactics.admit_grade "bitvector source evidence" original descriptor.language.support;
  ignore (Proof_state.start signature original)

let with_computation_environment_with_work ~work environment descriptor original action =
  Computation.protect_callbacks environment @@ fun environment ->
  Quotation_bounds.check ~step:(fun () -> Search_control.step environment.algebra.control)
    (original.Tactics.w :: original.ctx);
  admit_environment environment descriptor original;
  action (computation_environment ~work environment descriptor)

let with_computation_environment environment descriptor original action =
  with_computation_environment_with_work ~work:default_limits.work
    environment descriptor original action

let clausal_interface descriptor = descriptor.checking.refutation


type sharing_node = {
  expression : term;
  constructor : term;
  parameters : term list;
  children : sharing_node list;
  kind : string;
  mutable references : int;
  mutable rewritten : term option;
}

let bounded_sum cap left right =
  require (left <= cap && right <= cap - left) "expanded compilation exceeds its declared resource bound";
  left + right

let bounded_product cap left right =
  require (left = 0 || right <= cap / left)
    "expanded compilation exceeds its declared resource bound";
  left * right

(* The wires of a symbolic barrel shift of a nonempty block by a nonempty amount, as the
   source compiler allocates them: the false filler, one data-width stage for each amount
   bit while the stage distance is below the width, and, for any amount bits left over, a
   disjunction wire for each but the first and one data-width overflow stage. *)
let barrel_wires cap width amount_width =
  let rec stages count distance =
    if count < amount_width && distance < width then stages (count + 1) (2 * distance)
    else count in
  let stages = stages 0 1 in
  let rest = amount_width - stages in
  let overflow = if rest = 0 then 0 else bounded_sum cap (rest - 1) width in
  bounded_sum cap 1 (bounded_sum cap (bounded_product cap width stages) overflow)

let ast_view descriptor =
  let kinds = ["variable", 0, 1; "numeral", 0, 2; "conjunction", 2, 2;
    "disjunction", 2, 2; "exclusive_disjunction", 2, 2; "complement", 1, 1;
    "addition", 2, 2; "multiplication", 2, 2;
    "unsigned_division", 2, 2; "unsigned_remainder", 2, 2;
    "signed_division", 2, 2; "signed_remainder", 2, 2; "subtraction", 2, 2;
    "shift_left", 1, 2; "shift_right", 1, 2;
    "variable_shift_left", 2, 2; "variable_shift_right", 2, 2;
    "masked_shift_left", 2, 3; "masked_shift_right", 2, 3;
    "binding", 2, 2]
    |> List.map (fun (name, children, arity) ->
        name, children, arity, Matching.eta_norm (term descriptor name)) in
  fun value ->
    let constructor, parameters = strip_applications value in
    let constructor = Matching.eta_norm constructor in
    match List.find_opt (fun (_, _, _, expected) -> alpha_equal constructor expected) kinds with
    | Some (name, children, arity, _) when List.length parameters = arity ->
        name, constructor, parameters, children
    | _ -> refuse "quotation contains an unrecognised term constructor"

(* Bind shared computed words in dependency order. An earlier binding's slot
   is appended after every opaque input, and is visible only in its body.
   This transformation proposes syntax; the source semantic guards below
   still reconstruct its meaning against the actual requested words. *)
let share_expression ~limits ~control ~number descriptor ~inputs expression =
  let nodes = Term_table.create 32 and ordered = ref [] and count = ref 0 in
  let view = ast_view descriptor in
  let rec intern depth expression =
    Search_control.step control;
    require (depth <= limits.syntax.depth) "shared expression exceeds the quotation depth";
    match Term_table.find_opt nodes expression with
    | Some node -> node
    | None ->
        require (!count < limits.nodes) "shared expression exceeds the quotation node bound";
        incr count;
        let kind, constructor, parameters, child_count = view expression in
        require (kind <> "binding") "sharing expects a binding-free quoted expression";
        let children = List.filteri (fun index _ -> index < child_count) parameters
          |> List.map (intern (depth + 1)) in
        List.iter (fun child -> Search_control.step control; child.references <- child.references + 1) children;
        let node = {expression; constructor; parameters; children; kind; references = 0; rewritten = None} in
        Term_table.add nodes expression node;
        ordered := node :: !ordered;
        node in
  let root = intern 0 expression in
  let replacements = Term_table.create 16 in
  let rec rewrite node =
    Search_control.step control;
    match Term_table.find_opt replacements node.expression with
    | Some reference -> reference
    | None ->
        match node.rewritten with
        | Some rewritten -> rewritten
        | None ->
            let children = List.map rewrite node.children in
            let count = List.length children in
            let rest = List.drop count node.parameters in
            let rewritten = if List.for_all2 ( == ) children (List.take count node.parameters)
              then node.expression else make_applications (node.constructor, children @ rest) in
            node.rewritten <- Some rewritten;
            rewritten in
  let definitions = ref [] and count = ref 0 in
  List.iter (fun node ->
      Search_control.step control;
      if node.references > 1 && node.kind <> "variable" then begin
        require (!count < limits.syntax.depth) "shared bindings exceed the quotation depth";
        let definition = rewrite node in
        let index = bounded_sum max_int inputs !count in
        let reference = make_application (term descriptor "variable", number index) in
        definitions := definition :: !definitions;
        incr count;
        Term_table.add replacements node.expression reference
      end) (List.rev !ordered);
  List.fold_left (fun body definition ->
      Search_control.step control;
      make_applications (term descriptor "binding", [definition; body]))
    (rewrite root) !definitions

let quoted_natural ~control ~numerals descriptor value =
  Search_control.step control;
  let numeral_head = head (Evaluation.natural_machine_term numerals 2) in
  let parsed = match Evaluation.natural_machine_value numerals value with
    | Some _ as parsed -> parsed
    | None -> Option.bind (Evaluation.numeral_value numerals value) (fun equation ->
        Evaluation.natural_machine_value numerals (right_side (conclusion equation))) in
  match parsed with
  | Some value -> Graded_rational.natural_of_small value
  | None ->
      let operation, arguments = strip_applications value in
      let arbitrary = match Numeral.digits descriptor.language.signature, List.rev arguments with
        | Some digits, encoded :: _ when alpha_equal operation numeral_head ->
            Option.map (fun value -> Graded_rational.natural_literal (Big_natural.to_string value))
              (Numeral.value digits encoded)
        | _ -> None in
      (match arbitrary with
       | Some value -> value
       | None -> refuse ("quoted compiler syntax contains a non-natural scalar: "
           ^ Trace_printing.term value))

let bounded_natural_index ~control ~numerals descriptor ~bound value =
  let value = quoted_natural ~control ~numerals descriptor value in
  require (Graded_rational.less_equal_natural value (Graded_rational.natural_of_small bound))
    "quoted compiler syntax contains an oversized bounded natural";
  match Graded_rational.natural_index value with
  | Some value -> value
  | None -> refuse "quoted compiler syntax contains an oversized bounded natural"

let capped_natural_index ~control ~numerals descriptor ~cap value =
  let value = quoted_natural ~control ~numerals descriptor value in
  if Graded_rational.less_equal_natural value (Graded_rational.natural_of_small cap) then
    match Graded_rational.natural_index value with
    | Some value -> value
    | None -> refuse "quoted compiler syntax contains an oversized bounded natural"
  else cap

let expression_resources ~limits ~control ~numerals descriptor ~widths expression =
  let view = ast_view descriptor in
  let equal_width left right =
    require (left = right) "quoted compiler syntax combines unequal word widths";
    left in
  let variable_width widths index =
    match List.nth_opt widths index with
    | Some width -> width
    | None -> refuse "quoted compiler syntax contains an out-of-range variable" in
  let rec measure depth widths expression =
    Search_control.step control;
    require (depth <= limits.syntax.depth) "shared expression exceeds the quotation depth";
    let kind, _, parameters, _ = view expression in
    let combine own_wires output children =
      let nodes, wires, height = List.fold_left (fun (nodes, wires, height) (child_nodes, child_wires, _, child_height) ->
          bounded_sum limits.nodes nodes child_nodes,
          bounded_sum limits.wires wires child_wires,
          max height (bounded_sum max_int 1 child_height))
        (1, own_wires, 0) children in
      require (height <= limits.syntax.depth - depth) "shared expression exceeds the quotation depth";
      nodes, wires, output, height in
    match kind, parameters with
    | "variable", [index] ->
        let index = bounded_natural_index ~control ~numerals descriptor
            ~bound:(List.length widths) index in
        combine 0 (variable_width widths index) []
    | "numeral", [width; _] ->
        let width = bounded_natural_index ~control ~numerals descriptor ~bound:limits.width width in
        combine width width []
    | ("conjunction" | "disjunction" | "exclusive_disjunction"), [left; right] ->
        let left = measure (depth + 1) widths left and right = measure (depth + 1) widths right in
        let width = equal_width (let _, _, width, _ = left in width)
            (let _, _, width, _ = right in width) in
        combine width width [left; right]
    | "complement", [input] ->
        let input = measure (depth + 1) widths input in
        let _, _, width, _ = input in
        combine width width [input]
    | "addition", [left; right] ->
        let left = measure (depth + 1) widths left and right = measure (depth + 1) widths right in
        let width = equal_width (let _, _, width, _ = left in width)
            (let _, _, width, _ = right in width) in
        combine (bounded_sum limits.wires width (bounded_sum limits.wires width 1)) width [left; right]
    | "multiplication", [left; right] ->
        let left = measure (depth + 1) widths left and right = measure (depth + 1) widths right in
        let width = equal_width (let _, _, width, _ = left in width)
            (let _, _, width, _ = right in width) in
        let own = if width = 0 then 0 else
            bounded_sum limits.wires 1
              (bounded_product limits.wires width
                (bounded_sum limits.wires width
                  (bounded_sum limits.wires width (bounded_sum limits.wires width 1)))) in
        combine own width [left; right]
    | (("unsigned_division" | "unsigned_remainder" | "signed_division" |
        "signed_remainder") as operation), [left; right] ->
        let left = measure (depth + 1) widths left and right = measure (depth + 1) widths right in
        let width = equal_width (let _, _, width, _ = left in width)
            (let _, _, width, _ = right in width) in
        let own = if width = 0 then 0 else
            let quadratic = bounded_product limits.wires 12
                (bounded_product limits.wires width width) in
            let coefficient, constant =
              if operation = "signed_division" || operation = "signed_remainder"
              then 23, 7 else 7, 4 in
            bounded_sum limits.wires quadratic
              (bounded_sum limits.wires
                (bounded_product limits.wires coefficient width) constant) in
        combine own width [left; right]
    | "subtraction", [left; right] ->
        let left = measure (depth + 1) widths left and right = measure (depth + 1) widths right in
        let width = equal_width (let _, _, width, _ = left in width)
            (let _, _, width, _ = right in width) in
        combine (bounded_sum limits.wires width
            (bounded_sum limits.wires width (bounded_sum limits.wires width 1))) width [left; right]
    | ("shift_left" | "shift_right"), [input; _] ->
        let input = measure (depth + 1) widths input in
        let _, _, width, _ = input in
        combine (if width = 0 then 0 else 1) width [input]
    | ("variable_shift_left" | "variable_shift_right"), [input; amount] ->
        let input = measure (depth + 1) widths input and amount = measure (depth + 1) widths amount in
        let _, _, width, _ = input and _, _, amount_width, _ = amount in
        let own = if width = 0 || amount_width = 0 then 0 else
            barrel_wires limits.wires width amount_width in
        combine own width [input; amount]
    | ("masked_shift_left" | "masked_shift_right"), [input; amount; bits] ->
        let input = measure (depth + 1) widths input and amount = measure (depth + 1) widths amount in
        let _, _, width, _ = input and _, _, amount_width, _ = amount in
        let amount_width = capped_natural_index ~control ~numerals descriptor ~cap:amount_width bits in
        let own = if width = 0 || amount_width = 0 then 0 else
            barrel_wires limits.wires width amount_width in
        combine own width [input; amount]
    | "binding", [input; body] ->
        let input = measure (depth + 1) widths input in
        let _, _, input_width, _ = input in
        let body = measure (depth + 1) (widths @ [input_width]) body in
        let _, _, width, _ = body in
        combine 0 width [input; body]
    | _ -> refuse "quoted compiler syntax has an unexpected constructor shape" in
  let nodes, wires, _, _ = measure 0 widths expression in
  nodes, wires

let native_expression ~control ~numerals descriptor expression =
  let view = ast_view descriptor in
  let natural = quoted_natural ~control ~numerals descriptor in
  let rec convert expression =
    Search_control.step control;
    let kind, _, parameters, _ = view expression in
    match kind, parameters with
    | "variable", [index] -> Native_syntax.Variable (natural index)
    | "numeral", [width; value] -> Native_syntax.Numeral (natural width, natural value)
    | "conjunction", [left; right] -> Native_syntax.Conjunction (convert left, convert right)
    | "disjunction", [left; right] -> Native_syntax.Disjunction (convert left, convert right)
    | "exclusive_disjunction", [left; right] ->
        Native_syntax.ExclusiveDisjunction (convert left, convert right)
    | "complement", [input] -> Native_syntax.Complement (convert input)
    | "addition", [left; right] -> Native_syntax.Addition (convert left, convert right)
    | "multiplication", [left; right] -> Native_syntax.Multiplication (convert left, convert right)
    | "unsigned_division", [left; right] ->
        Native_syntax.UnsignedDivision (convert left, convert right)
    | "unsigned_remainder", [left; right] ->
        Native_syntax.UnsignedRemainder (convert left, convert right)
    | "signed_division", [left; right] ->
        Native_syntax.SignedDivision (convert left, convert right)
    | "signed_remainder", [left; right] ->
        Native_syntax.SignedRemainder (convert left, convert right)
    | "subtraction", [left; right] -> Native_syntax.Subtraction (convert left, convert right)
    | "shift_left", [input; amount] -> Native_syntax.ShiftLeft (convert input, natural amount)
    | "shift_right", [input; amount] -> Native_syntax.ShiftRight (convert input, natural amount)
    | "variable_shift_left", [input; amount] ->
        Native_syntax.VariableShiftLeft (convert input, convert amount)
    | "variable_shift_right", [input; amount] ->
        Native_syntax.VariableShiftRight (convert input, convert amount)
    | "masked_shift_left", [input; amount; bits] ->
        Native_syntax.MaskedShiftLeft (convert input, convert amount, natural bits)
    | "masked_shift_right", [input; amount; bits] ->
        Native_syntax.MaskedShiftRight (convert input, convert amount, natural bits)
    | "binding", [input; body] -> Native_syntax.Let (convert input, convert body)
    | _ -> refuse "quoted compiler syntax has an unexpected constructor shape" in
  convert expression

let quote_with_environment ?sources ~limits environment descriptor original =
  Computation.protect_callbacks environment @@ fun environment ->
  let control = environment.Computation.algebra.control and signature = environment.algebra.signature in
  Search_control.poll control;
  Search_control.observe control @@ fun () ->
  try
    require (limits.inputs > 0 && limits.width >= 0 && limits.nodes > 0 && limits.wires > 0) "quotation limits are invalid";
    let step () = Search_control.step control in
    Quotation_bounds.check ~limits:limits.syntax ~step (original.Tactics.w :: original.ctx);
    (* The descriptor owns only immutable evidence. Reuse its exact nominal
       admission at the same signature, while checking each new goal's bound. *)
    admit_environment environment descriptor original;
    let zero_observation = Option.is_some sources in
    let left_source, right_source = match sources with
      | Some sources -> sources
      | None -> destruct_equation original.w in
    require (type_equal (type_of left_source) descriptor.language.carrier
        && type_equal (type_of right_source) descriptor.language.carrier)
      "the observed operands are not in the admitted source carrier";
    let premise_sources = if zero_observation then [] else
        List.filter_map (fun (_, proof) ->
          step ();
          match as_equation (conclusion proof) with
          | Some (left, right) when type_equal (type_of left) descriptor.language.carrier
              && type_equal (type_of right) descriptor.language.carrier -> Some (proof, left, right)
          | Some _ | None -> None) original.asl in
    let dictionary_type, _ = destruct_function_type (type_of (term descriptor "embed")) in
    let dictionary = match environment.algebra.resolve ~scope:(List.map destruct_variable original.ctx) dictionary_type with
      | Some dictionary -> dictionary | None -> refuse "the actual source dimension dictionary is unavailable" in
    require (type_equal (type_of dictionary) dictionary_type) "the source dimension resolver returned another type";
    require (Signature.admits_term signature dictionary && free_variables_within original.ctx dictionary) "the source dimension dictionary is outside the current context";
    let numerals = match Evaluation.numerals environment.algebra original with
      | Some numerals -> numerals | None -> refuse "the explicit natural numeral interface is unavailable" in
    let dimensions = Term_table.create 8 in
    let dimension dictionary =
      match Term_table.find_opt dimensions dictionary with
      | Some dimension -> dimension
      | None ->
          require (Signature.admits_term signature dictionary
              && free_variables_within original.ctx dictionary)
            "a source dimension dictionary is outside the current context";
          let width_term = Matching.beta_norm (generic_source_width descriptor dictionary) in
          require (Signature.admits_term signature width_term)
            "a source width operation is outside the receiving signature";
          Quotation_bounds.check ~limits:limits.syntax ~step [dictionary; width_term];
          let width_proof = Simp.simp_conversion
              (explicit_simplifier ~control ~work:limits.work original descriptor.rewriting.syntax_rules) width_term in
          let width_value = right_side (conclusion width_proof) in
          let width = match Evaluation.natural_machine_value numerals width_value with
            | Some width when width <= limits.width -> width
            | _ ->
                (* A checked dimension equation may deliberately use constructors.
                   Read that existing bounded value; input identifiers below are
                   still built through the admitted binary numeral interface. *)
                let successor = head (make_successor zero_term) in
                let rec read total value =
                  step ();
                  if alpha_equal value zero_term then total
                  else if total >= limits.width then refuse "source width exceeds the admitted bound"
                  else match value with
                    | Application (operation, value, _) when alpha_equal operation successor -> read (total + 1) value
                    | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "source width is not an admitted bounded natural literal" in
                read 0 width_value in
          let dimension = width_proof, width_value, width in
          Term_table.add dimensions dictionary dimension;
          dimension in
    let width_proof, width_value, width = dimension dictionary in
    if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
        "checked the actual source dimension";
    let number value = step (); Evaluation.natural_machine_term numerals value in
    let memo = Term_nodes.create 32 and leaves = ref [] and count = ref 0 in
    let leaf dictionary width_value width width_proof value embedded =
      let rec find index = function
        | [] ->
            require (index < limits.inputs) "too many symbolic source inputs";
            leaves := !leaves @ [{source = value; dictionary; width_value; width; width_proof; embedded}]; index
        | other :: rest ->
            step ();
            if alpha_equal embedded other.embedded then index else find (index + 1) rest in
      make_application (term descriptor "variable", number (find 0 !leaves)) in
    let rec visit depth dictionary width_value width value =
      step ();
      require (depth <= limits.syntax.depth) "source expression exceeds the quotation depth";
      let embedded = generic_embedding descriptor dictionary value in
      require (Signature.admits_term signature embedded)
        "an embedded source operand is outside the receiving signature";
      Quotation_bounds.check ~limits:limits.syntax ~step [dictionary; value; embedded];
      match Term_nodes.find_opt memo embedded with
      | Some result -> result
      | None ->
          require (!count < limits.nodes) "source expressions exceed the quotation node bound";
          incr count;
          let literal_term value =
            match value with
            | Application (operation, natural, _) when alpha_equal operation (generic_source_literal descriptor dictionary)
                                                       && free_variables natural = [] ->
                Some (make_applications (term descriptor "numeral", [width_value; natural]))
            | Variable _ | Constant _ | Application _ | Abstraction _ -> None in
          let literal = match literal_term value with
            | Some _ as found -> found
            | None -> List.find_map (fun literal ->
                step ();
                match Matching.first_order [] literal.source_pattern value with
                | substitutions, types ->
                    Quotation_bounds.check ~limits:limits.syntax ~types ~step [literal.literal_value];
                    literal_term (substitute substitutions (instantiate types literal.literal_value))
                | exception Matching.Match_miss _ -> None) descriptor.language.literals in
          let lowered = if Option.is_some literal then None else List.find_map (fun reduction ->
              step ();
              if not (same_head reduction.redex value) then None else
              match Matching.first_order [] reduction.redex value with
              | substitutions, types ->
                  Quotation_bounds.check ~limits:limits.syntax ~types ~step [reduction.replacement];
                  let replacement = substitute substitutions (instantiate types reduction.replacement) in
                  Quotation_bounds.check ~limits:limits.syntax ~step [replacement];
                  Some replacement
              | exception Matching.Match_miss _ -> None) descriptor.language.reductions in
          let result = match literal, lowered with
            | Some result, _ -> result
            | None, Some replacement -> visit (depth + 1) dictionary width_value width replacement
            | None, None ->
                let rec choose natural_blocked = function
                  | [] ->
                      if natural_blocked then refuse "logical shifts require a closed natural amount"
                      else leaf dictionary width_value width
                        (let proof, _, _ = dimension dictionary in proof) value embedded
                  | (schema : schema) :: rest ->
                      step ();
                      match Matching.first_order [] schema.pattern embedded with
                      | substitutions, types ->
                          let parameters = List.concat_map (function
                              | Word operand -> [operand.dictionary; operand.value]
                              | Natural value -> [value]) schema.operands in
                          Quotation_bounds.check ~limits:limits.syntax ~types ~step parameters;
                          let closed_naturals = List.for_all (function
                              | Word _ -> true
                              | Natural natural ->
                                  let operand = substitute substitutions (instantiate types natural) in
                                  type_equal (type_of operand) nat_type && free_variables operand = [])
                              schema.operands in
                          if not closed_naturals then choose true rest else
                          let children = List.map (fun parameter ->
                              match parameter with
                              | Word operand ->
                                  let child_dictionary_type = type_of
                                      (instantiate types operand.dictionary) in
                                  let child_dictionary = match environment.algebra.resolve
                                      ~scope:(List.map destruct_variable original.ctx)
                                      child_dictionary_type with
                                    | Some dictionary -> dictionary
                                    | None -> refuse
                                        "no checked dictionary resolves an embedded word operand" in
                                  let child = substitute substitutions (instantiate types operand.value) in
                                  require (Signature.admits_term signature child_dictionary)
                                    "embedding law proposed a dictionary outside the admitted signature";
                                  require (Signature.admits_term signature child)
                                    "embedding law proposed a source operand outside the admitted signature";
                                  require (free_variables_within original.ctx child_dictionary)
                                    ("embedding law proposed an escaping word dictionary: " ^
                                      Trace_printing.term child_dictionary);
                                  require (free_variables_within original.ctx child)
                                    "embedding law proposed an escaping source word";
                                  let child_embedded = generic_embedding descriptor child_dictionary child in
                                  require (not (alpha_equal child_embedded embedded))
                                    "embedding law proposed an escaping or nondecreasing operand";
                                  let _, child_width_value, child_width = dimension child_dictionary in
                                  visit (depth + 1) child_dictionary child_width_value child_width child
                              | Natural natural ->
                                  let operand = substitute substitutions (instantiate types natural) in
                                  operand) schema.operands in
                          make_applications (schema.constructor, children)
                      | exception Matching.Match_miss _ -> choose natural_blocked rest in
                choose false descriptor.language.schemas in
          Term_nodes.add memo embedded result;
          result in
    let left = visit 0 dictionary width_value width left_source
    and right = visit 0 dictionary width_value width right_source in
    let premises = List.map (fun (proof, source_left, source_right) ->
        let ast_left = visit 0 dictionary width_value width source_left
        and ast_right = visit 0 dictionary width_value width source_right in
        {proof; source_left; source_right; ast_left; ast_right}) premise_sources in
    let inputs = List.length !leaves in
    let left = share_expression ~limits ~control ~number descriptor ~inputs left
    and right = share_expression ~limits ~control ~number descriptor ~inputs right in
    let premises = List.map (fun premise ->
        {premise with
         ast_left = share_expression ~limits ~control ~number descriptor ~inputs premise.ast_left;
         ast_right = share_expression ~limits ~control ~number descriptor ~inputs premise.ast_right}) premises in
    let leaf_widths = List.map (fun leaf -> leaf.width) !leaves in
    let left_nodes, left_wires = expression_resources ~limits ~control ~numerals descriptor
        ~widths:leaf_widths left
    and right_nodes, right_wires = expression_resources ~limits ~control ~numerals descriptor
        ~widths:leaf_widths right in
    let premise_nodes, premise_wires = List.fold_left (fun (nodes, wires) premise ->
        let left_nodes, left_wires = expression_resources ~limits ~control ~numerals descriptor
            ~widths:leaf_widths premise.ast_left
        and right_nodes, right_wires = expression_resources ~limits ~control ~numerals descriptor
            ~widths:leaf_widths premise.ast_right in
        bounded_sum limits.nodes nodes (bounded_sum limits.nodes left_nodes right_nodes),
        bounded_sum limits.wires wires (bounded_sum limits.wires left_wires right_wires))
      (0, 0) premises in
    let list nil cons values = List.fold_right (fun value rest -> step (); make_applications (cons, [value; rest])) values nil in
    let widths = list (term descriptor "widths_nil") (term descriptor "widths_cons")
        (List.map (fun leaf -> leaf.width_value) !leaves) in
    let actual_environment = list (term descriptor "words_nil") (term descriptor "words_cons")
        (List.map (fun leaf -> leaf.embedded) !leaves) in
    let input_wires = List.fold_left (bounded_sum limits.wires) 0 leaf_widths in
    let equation_count = List.length premises + 1 in
    let output_wires = if zero_observation then 2 else
        if width = 0 then 0 else begin
          require (equation_count <= limits.wires / width) "equation-system outputs exceed the wire bound";
          equation_count * width
        end
    and output_nodes = if zero_observation then 0 else equation_count in
    let wire_bound = bounded_sum limits.wires input_wires
        (bounded_sum limits.wires output_wires
          (bounded_sum limits.wires premise_wires (bounded_sum limits.wires left_wires right_wires))) in
    let node_bound = bounded_sum limits.nodes inputs
        (bounded_sum limits.nodes output_nodes
          (bounded_sum limits.nodes premise_nodes (bounded_sum limits.nodes left_nodes right_nodes))) in
    (* Tight proposed bounds avoid repeatedly proving comparisons with a much
       larger maximum. They grant no authority: the source compiler still
       checks every allocation and rejects an underestimated proposal. *)
    let bounds = make_applications (term descriptor "bounds", [number wire_bound; number node_bound]) in
    let equation_pairs = list (term descriptor "equations_nil") (term descriptor "equations_cons")
        (List.map (fun premise -> make_applications (term descriptor "equation_pair",
          [premise.ast_left; premise.ast_right])) premises) in
    let problem = if zero_observation then
        make_applications (term descriptor "zero_clauses", [bounds; widths; left; right])
      else if premises = [] then make_applications (term descriptor "query", [bounds; widths; left; right])
      else make_applications (term descriptor "system_clauses", [bounds; widths; equation_pairs; left; right]) in
    require (free_variables problem = []) "the proposed compiler query is not closed";
    Quotation_bounds.check ~limits:limits.syntax ~step [problem; actual_environment];
    let native_query = if zero_observation then
        Zero_query {left = native_expression ~control ~numerals descriptor left;
                    right = native_expression ~control ~numerals descriptor right}
      else if premises = [] then
        let miter = make_applications (term descriptor "exclusive_disjunction", [left; right]) in
        Equality_query {compilation = make_applications (term descriptor "translate", [bounds; widths; miter]);
                        expression = native_expression ~control ~numerals descriptor miter}
      else System_query {
        premises = List.map (fun premise ->
          native_expression ~control ~numerals descriptor premise.ast_left,
          native_expression ~control ~numerals descriptor premise.ast_right) premises;
        left = native_expression ~control ~numerals descriptor left;
        right = native_expression ~control ~numerals descriptor right;
      } in
    Ok {problem; native_query; bounds; wire_bound; node_bound; width; widths; left; right;
        environment = actual_environment;
        leaves = List.map (fun leaf -> leaf.source) !leaves; dictionary; width_proof;
        leaf_widths; leaf_dictionaries = List.map (fun leaf -> leaf.dictionary) !leaves;
        leaf_width_proofs = List.map (fun leaf -> leaf.width_proof) !leaves;
        leaf_embeddings = List.map (fun leaf -> leaf.embedded) !leaves; premises}
  with Refused message | Quotation_bounds.Limit_exceeded message -> Error message

let quote ?(limits = default_limits) environment descriptor original =
  Computation.protect_callbacks environment @@ fun environment ->
  try with_work ~limits environment (fun environment ->
      quote_with_environment ~limits (computation_environment ~work:limits.work environment descriptor) descriptor original)
  with Refused message | Quotation_bounds.Limit_exceeded message -> Error message

let zero_sources descriptor original =
  let schema = descriptor.checking.zero_values in
  let substitutions, types = try Matching.first_order [] schema.pattern original.Tactics.w
    with Matching.Match_miss _ -> refuse "the goal is not an equality of admitted zero observations" in
  let source value = substitute substitutions (instantiate types value) in
  let first = source schema.first and second = source schema.second in
  require (type_equal (type_of first) descriptor.language.carrier
      && type_equal (type_of second) descriptor.language.carrier
      && free_variables_within original.ctx first && free_variables_within original.ctx second)
    "the zero observations are outside the admitted source carrier or scope";
  first, second

let quote_zero_with_environment ~limits environment descriptor original =
  let sources = zero_sources descriptor original in
  quote_with_environment ~sources ~limits environment descriptor original

let instantiate_fact ~work ~limits ~control ~signature original theorem expected =
  require (work > 0) "source-law replay work allowance is invalid";
  let _, specialised = Logic.specialise_all_variables [] theorem in
  let substitutions, types = Matching.first_order [] (conclusion specialised) expected in
  (* Source-law instances contain checked compiler output whose expansion is
     intentionally larger than the source quotation. Keep the quotation's
     depth and label ceilings, while charging these internally constructed
     targets against the positive replay work allowance that already bounds
     compiler output and traversal. *)
  let syntax = {limits.syntax with nodes = max limits.syntax.nodes work} in
  Quotation_bounds.check ~limits:syntax ~types ~step:(fun () -> Search_control.step control)
    [conclusion specialised; expected];
  let proof = Conversion.instantiate_substitution (substitutions, types) specialised in
  Proof_state.certify signature {original with Tactics.w = expected} ~operation:"bitvector source law" proof

type compiled_kind = Equation of thm | Equation_system | Zero_observation
type compiled = {
  kind : compiled_kind;
  clauses_equation : thm;
  refutation : Reflective_cnf.prepared;
  problem : Engine_problem.problem_problem;
}
type prepared = {descriptor : t; quotation : quotation; compiled : compiled}

let generated_problem ~control (quotation : quotation) =
  let natural = Graded_rational.natural_of_small in
  let bounds : Native_compiler.limits =
    {wire_limit = natural quotation.wire_bound; node_limit = natural quotation.node_bound} in
  let widths = List.map natural quotation.leaf_widths in
  let result = Solver_control.with_charge
      ~charge:(fun steps -> Work_budget.charge steps; Search_control.charge control steps)
      (fun () -> match quotation.native_query with
        | Equality_query query ->
            Option.map (fun (result : Native_translation.translation) ->
                result.next_wire, Native_compiler.translation_clauses result)
              (Native_compiler.translate bounds widths query.expression)
        | System_query query ->
            Option.map (fun result -> Native_compiler.system_frontier result, Native_compiler.system_clauses result)
              (Native_compiler.compile_system bounds widths query.premises query.left query.right)
        | Zero_query query ->
            let compiled = Native_compiler.compile_zero bounds widths query.left query.right in
            Option.map (fun result -> Native_compiler.zero_variables compiled, Native_compiler.zero_clauses result)
              compiled) in
  match result with
  | None -> refuse "the generated bounded compiler rejected its checked quotation"
  | Some (variable_count, clauses) ->
      let literal = function
        | Native_compiler.Positive variable -> Search_control.step control; Engine.Positive variable
        | Native_compiler.Negative variable -> Search_control.step control; Engine.Negative variable in
      let clause_list = List.map (fun clause -> Search_control.step control; List.map literal clause) clauses in
      {Engine_problem.variable_count; clause_list}

let same_problem (left : Engine_problem.problem_problem) (right : Engine_problem.problem_problem) =
  let natural = Graded_rational.equal_natural in
  let literal left right = match left, right with
    | Engine.Positive left, Engine.Positive right
    | Engine.Negative left, Engine.Negative right -> natural left right
    | Engine.Positive _, Engine.Negative _
    | Engine.Negative _, Engine.Positive _ -> false in
  natural left.variable_count right.variable_count
  && List.equal (List.equal literal) left.clause_list right.clause_list

let computation_limit ?limit limits =
  match limit with Some limit -> limit | None -> limits.work

let problem_difference (left : Engine_problem.problem_problem) (right : Engine_problem.problem_problem) =
  let index value = match Graded_rational.natural_index value with
    | Some value -> string_of_int value | None -> "oversized" in
  let literal = function Engine.Positive value -> "+" ^ index value
    | Engine.Negative value -> "-" ^ index value in
  let clause values = "[" ^ String.concat "," (List.map literal values) ^ "]" in
  let rec first at left right = match left, right with
    | left :: lefts, right :: rights when List.equal ( = ) left right -> first (at + 1) lefts rights
    | left :: _, right :: _ -> Printf.sprintf "clause %d is %s versus %s" at (clause left) (clause right)
    | [], [] -> "no structural clause difference"
    | [], _ -> "the generated clause list is shorter"
    | _, [] -> "the checked clause list is shorter" in
  first 0 left.clause_list right.clause_list

let compile ~computation_limit ~limits environment (descriptor : t) (quotation : quotation) original =
  let control = environment.Computation.algebra.control in
  let problem = generated_problem ~control quotation in
  let frame = {original with Tactics.ctx = []; asl = []; ambient = []; w = truth_term} in
  let evaluator = Computation.evaluator ~limit:computation_limit ~simplifier_work:limits.work
      environment frame descriptor.language.equations in
  let compute = Computation.evaluate evaluator in
  let numerals = match Computation.numerals evaluator with Some numerals -> numerals
    | None -> refuse "internal natural numeral evidence is unavailable" in
  let kind, clauses_equation, dimension = match quotation.native_query with
    | Equality_query query ->
        let run = compute query.compilation in
        require (context run = [] && hypotheses run = []) "checked compilation must be closed";
        let result = match right_side (conclusion run) with
          | Application (constructor, result, _) when alpha_equal constructor (term descriptor "translated") -> result
          | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "the bounded source compiler did not return a translation" in
        let dimension_equation = compute (make_application (term descriptor "next_wire", result)) in
        let clauses_equation = compute (make_application (term descriptor "clauses", result)) in
        let dimension = match Evaluation.natural_machine_value numerals (right_side (conclusion dimension_equation)) with
          | Some value when value <= limits.wires && value <= max_int / 2 -> value
          | _ -> refuse "compiled wire count exceeds the admitted native range" in
        Equation run, clauses_equation, dimension
    | System_query _ ->
        let rec equations = function
          | [] -> term descriptor "equations_nil"
          | premise :: rest -> make_applications (term descriptor "equations_cons", [
                make_applications (term descriptor "equation_pair", [premise.ast_left; premise.ast_right]);
                equations rest]) in
        let equations = equations quotation.premises in
        let clauses_equation = compute quotation.problem in
        let dimension_equation = compute (make_applications (term descriptor "system_variables",
            [quotation.bounds; quotation.widths; equations; quotation.left; quotation.right])) in
        let dimension = match Evaluation.natural_machine_value numerals
            (right_side (conclusion dimension_equation)) with
          | Some value when value <= limits.wires && value <= max_int / 2 -> value
          | _ -> refuse "compiled equation-system wire count exceeds the admitted native range" in
        Equation_system, clauses_equation, dimension
    | Zero_query _ ->
        let clauses_equation = compute quotation.problem in
        let dimension = match Graded_rational.natural_index problem.variable_count with
          | Some value when value >= 0 && value <= limits.wires && value <= max_int / 2 -> value
          | _ -> refuse "compiled zero-observation wire count exceeds the admitted native range" in
        Zero_observation, clauses_equation, dimension in
  let refutation = Proof_trace.span Proof_trace.Phase "bitvector source CNF projection" (fun () ->
      Reflective_cnf.prepare ~control ~signature:environment.algebra.signature ~bound:original.bound
        ~numerals ~dimension descriptor.checking.refutation (right_side (conclusion clauses_equation))) in
  let checked = Reflective_cnf.source_problem refutation in
  let count value = match Graded_rational.natural_index value with
    | Some value -> string_of_int value | None -> "oversized" in
  require (same_problem problem checked)
    (Printf.sprintf "the generated compiler disagrees with checked source reconstruction (%s variables/%d clauses versus %s variables/%d clauses)"
       (count problem.variable_count) (List.length problem.clause_list)
       (count checked.variable_count) (List.length checked.clause_list)
       ^ "; " ^ problem_difference problem checked);
  {kind; clauses_equation; refutation; problem = Reflective_cnf.problem refutation}

let prepare ?(limits = default_limits) ?limit environment descriptor (quotation : quotation) original =
  Computation.protect_callbacks environment @@ fun environment ->
  with_work ~limits environment @@ fun environment ->
  let computation_limit = computation_limit ?limit limits in
  let environment = computation_environment ~work:limits.work environment descriptor in
  {descriptor; quotation;
   compiled = compile ~computation_limit ~limits environment descriptor quotation original}

let problem prepared = prepared.compiled.problem

type source_guards = {widths : thm; left_value : thm; right_value : thm}

let source_guards_with_environment ~computation_limit ~limits environment descriptor (quotation : quotation)
    ?(left_ast = quotation.left) ?(right_ast = quotation.right)
    ~left:left_source ~right:right_source original =
  let control = environment.Computation.algebra.control and signature = environment.algebra.signature in
  require (List.for_all (fun value -> type_equal (type_of value) descriptor.language.carrier
      && free_variables_within original.Tactics.ctx value && Signature.admits_term signature value)
      [left_source; right_source]) "actual source operands are outside the receiving carrier or scope";
  Quotation_bounds.check ~limits:limits.syntax ~step:(fun () -> Search_control.step control)
    [left_source; right_source];
  let embedding value = generic_embedding descriptor quotation.dictionary value in
  let first = embedding left_source and second = embedding right_source in
  let just value = make_application (term descriptor "value_just", value) in
  let evaluate ast = make_applications (term descriptor "semantics", [quotation.environment; ast]) in
  let width_guard = make_equation
      (Matching.beta_norm (make_application (term descriptor "widths", quotation.environment)), quotation.widths) in
  let first_guard = make_equation (evaluate left_ast, just first)
  and second_guard = make_equation (evaluate right_ast, just second) in
  let rules = explicit_simplifier ~control ~work:limits.work original
      (Simp.addsimps descriptor.rewriting.transport_rules
        (quotation.width_proof :: quotation.leaf_width_proofs)) in
  let width_rules = explicit_simplifier ~control ~work:limits.work original
      (Simp.addsimps descriptor.rewriting.width_rules
        (quotation.width_proof :: quotation.leaf_width_proofs)) in
  let width_conversion = Simp.simp_conversion width_rules width_guard in
  require (alpha_equal (right_side (conclusion width_conversion)) truth_term)
    "a source width guard did not reduce to truth";
  let dictionaries = List.concat_map (fun schema -> snd (strip_applications schema.operation)) descriptor.language.schemas in
  (* What transport reads back of a leaf, as [value (embed k)] of a shift
     amount, stays as it is, like the embedding itself: the observation's
     own equations would inspect the opaque embedding and leave a stuck
     projection that no embedding law reads. *)
  let observed = List.concat_map (fun embedded -> List.filter_map (fun observation ->
      Search_control.step control;
      match observation with
      | Application (_, pattern, _) ->
          (match Matching.first_order [] pattern embedded with
           | substitutions, types -> Some (substitute substitutions (instantiate types observation))
           | exception Matching.Match_miss _ -> None)
      | Variable _ | Constant _ | Abstraction _ -> None) descriptor.language.observations) quotation.leaf_embeddings in
  let fixed = dictionaries @ List.map (fun schema -> schema.operation) descriptor.language.schemas
      @ quotation.leaves @ quotation.leaf_dictionaries @ quotation.leaf_embeddings @ observed in
  let stops = Term_table.create 16 in
  List.iter (fun value -> Search_control.step control; Term_table.replace stops value ()) fixed;
  let numerals = match Evaluation.numerals environment.algebra original with
    | Some numerals -> numerals | None -> refuse "internal natural numeral evidence is unavailable" in
  let scalar value =
    if Term_table.mem stops value then reflexivity value
    else if type_equal (type_of value) nat_type && free_variables value = [] then
      match Evaluation.numeral_value numerals value with
      | Some proof -> proof
      | None -> Refusal.refuse "not a closed scalar computation"
    else Refusal.refuse "not a scalar term" in
  let normalize = Conversion.once_depth_conversion ~control scalar in
  let conversions = List.map (fun target ->
      let simplified = Simp.simp_conversion rules target in
      transitivity simplified (normalize (right_side (conclusion simplified)))) [first_guard; second_guard] in
  let payload conversion =
    let target = right_side (conclusion conversion) in
    if alpha_equal target truth_term then [] else
    let _, expected = destruct_equation target in
    match expected with
    | Application (constructor, value, _) when alpha_equal constructor (term descriptor "value_just") -> [value]
    | Variable _ | Constant _ | Application _ | Abstraction _ -> refuse "a source semantic guard has another result shape" in
  (* These are the actual checked backend operations. Their dictionary
     prefixes must stay in the same representation as the embedding laws;
     computing an otherwise opaque operation does not require inspecting
     its implementation dictionary. *)
  let opaque = fixed @ List.concat_map payload conversions in
  let evaluator = Computation.evaluator ~limit:computation_limit
      ~simplifier_work:limits.work ~opaque
      environment original descriptor.language.equations in
  let guard conversion =
    let target = left_side (conclusion conversion) in
    let normalized = right_side (conclusion conversion) in
    let conversion = if alpha_equal normalized truth_term then conversion else
        let computed =
          try Computation.evaluate evaluator normalized with
          | Failure message | Kernel.Refused message | Refusal.Refused message when String.starts_with ~prefix:"compute: " message ->
              (* The invocation's callback scope is still open here. A
                 caller's similarly spelled failure remains guarded until
                 it passes this local semantic-refusal boundary. *)
              refuse ("a source semantic guard did not reduce to truth: " ^ message) in
        let transported = Simp.simp_conversion rules (right_side (conclusion computed)) in
        transitivity conversion (transitivity computed transported) in
    require (alpha_equal (right_side (conclusion conversion)) truth_term) "a source semantic guard did not reduce to truth";
    Proof_state.certify signature {original with w = target} ~operation:"bitvector semantic guard" (Logic.from_equals_truth conversion) in
  let left_value, right_value = match conversions with
    | [left; right] -> guard left, guard right
    | _ -> Internal_error.violated "a comparison has other than two sides" in
  {widths = Proof_state.certify signature {original with Tactics.w = width_guard}
       ~operation:"bitvector source widths" (Logic.from_equals_truth width_conversion);
   left_value = left_value; right_value = right_value}

let source_guards ?(limits = default_limits) ?limit environment descriptor quotation ~left ~right original =
  let computation_limit = computation_limit ?limit limits in
  with_computation_environment_with_work ~work:limits.work environment descriptor original @@ fun environment ->
  with_work ~limits environment (fun environment ->
    source_guards_with_environment ~computation_limit ~limits
      environment descriptor quotation ~left ~right original)

let replay ~computation_limit ~limits environment (descriptor : t) (quotation : quotation)
    compiled certificate original =
  let control = environment.Computation.algebra.control and signature = environment.algebra.signature in
  let fact name = match List.assoc_opt name descriptor.language.facts with
    | Some theorem -> theorem | None -> refuse ("missing fact role " ^ name) in
  let equivalent = make_applications (term descriptor "equivalent", [quotation.widths; quotation.left; quotation.right]) in
  let closed = {original with Tactics.ctx = []; asl = []; ambient = []; w = equivalent} in
  let run = match compiled.kind with Equation run -> run
    | Equation_system -> refuse "a single-equation replay received an equation system"
    | Zero_observation -> refuse "an equation replay received a zero-observation problem" in
  let validity = Proof_trace.span Proof_trace.Phase "bitvector kernel clausal refutation" (fun () ->
      let refuted = Reflective_cnf.reconstruct ~control compiled.refutation certificate in
      let correspondence = Conversion.apply_to_term (term descriptor "cnf_unsatisfiable") compiled.clauses_equation in
      let refuted = equality_modus_ponens (Conversion.sym correspondence) refuted in
      let statement = make_implication (conclusion run,
          make_implication (left_side (conclusion correspondence), equivalent)) in
      let soundness = instantiate_fact ~work:computation_limit ~limits ~control ~signature
          closed descriptor.checking.refutation_sound statement in
      Logic.modus_ponens (Logic.modus_ponens soundness run) refuted) in
  Proof_trace.span Proof_trace.Phase "bitvector source transport" @@ fun () ->
  let left_source, right_source = destruct_equation original.Tactics.w in
  let guards = source_guards_with_environment ~computation_limit ~limits environment descriptor quotation
      ~left:left_source ~right:right_source original in
  let embedding value = make_applications (term descriptor "embed", [quotation.dictionary; value]) in
  let first = embedding left_source and second = embedding right_source in
  let width_guard = conclusion guards.widths
  and first_guard = conclusion guards.left_value and second_guard = conclusion guards.right_value in
  let bridge_statement = make_implication (equivalent, make_implication (width_guard,
      make_implication (first_guard, make_implication (second_guard, make_equation (first, second))))) in
  let bridge = instantiate_fact ~work:computation_limit ~limits ~control ~signature
      original (fact "equivalent_values") bridge_statement in
  let equality = List.fold_left Logic.modus_ponens bridge
      [validity; guards.widths; guards.left_value; guards.right_value] in
  let restore = make_application (term descriptor "restore", quotation.dictionary) in
  let inverse value = instantiate_fact ~work:computation_limit ~limits ~control ~signature
      original (fact "embed_inverse")
      (make_equation (make_application (restore, embedding value), value)) in
  let lifted = Conversion.apply_to_term restore equality in
  Proof_state.certify signature original ~operation:"bitvector reflection"
    (transitivity (Conversion.sym (inverse left_source)) (transitivity lifted (inverse right_source)))

let replay_system ~computation_limit ~limits environment (descriptor : t) (quotation : quotation)
    compiled certificate original =
  let control = environment.Computation.algebra.control and signature = environment.algebra.signature in
  require (match compiled.kind with Equation_system -> true | Equation _ | Zero_observation -> false)
    "an equation-system replay received another problem";
  let fact name = match List.assoc_opt name descriptor.language.facts with
    | Some theorem -> theorem | None -> refuse ("missing fact role " ^ name) in
  let rec equations = function
    | [] -> term descriptor "equations_nil"
    | premise :: rest -> make_applications (term descriptor "equations_cons", [
          make_applications (term descriptor "equation_pair", [premise.ast_left; premise.ast_right]);
          equations rest]) in
  let equation_list = equations quotation.premises in
  let equivalent = make_applications (term descriptor "system_equivalent",
      [quotation.widths; equation_list; quotation.left; quotation.right]) in
  let validity = Proof_trace.span Proof_trace.Phase "bitvector equation-system clausal refutation" (fun () ->
      let refuted = Reflective_cnf.reconstruct ~control compiled.refutation certificate in
      let correspondence = Conversion.apply_to_term (term descriptor "cnf_unsatisfiable")
          compiled.clauses_equation in
      let refuted = equality_modus_ponens (Conversion.sym correspondence) refuted in
      let statement = make_implication (left_side (conclusion correspondence), equivalent) in
      let closed = {original with Tactics.ctx = []; asl = []; ambient = []; w = equivalent} in
      let soundness = instantiate_fact ~work:computation_limit ~limits ~control ~signature
          closed descriptor.checking.system_soundness statement in
      Logic.modus_ponens soundness refuted) in
  Proof_trace.span Proof_trace.Phase "bitvector equation-system source transport" @@ fun () ->
  let left_source, right_source = destruct_equation original.Tactics.w in
  let guards = source_guards_with_environment ~computation_limit ~limits environment descriptor quotation
      ~left:left_source ~right:right_source original in
  let embedding value = make_applications (term descriptor "embed", [quotation.dictionary; value]) in
  let source_equation premise =
    let guards = source_guards_with_environment ~computation_limit ~limits environment descriptor quotation
        ~left_ast:premise.ast_left ~right_ast:premise.ast_right
        ~left:premise.source_left ~right:premise.source_right original in
    let first = embedding premise.source_left and second = embedding premise.source_right in
    let embedded = Conversion.apply_to_term (make_application (term descriptor "embed", quotation.dictionary))
        premise.proof in
    let pair = make_applications (term descriptor "equation_pair", [premise.ast_left; premise.ast_right]) in
    let target = make_applications (term descriptor "source_equation", [quotation.environment; pair]) in
    let statement = make_implication (conclusion guards.left_value,
        make_implication (conclusion guards.right_value,
          make_implication (make_equation (first, second), target))) in
    let intro = instantiate_fact ~work:computation_limit ~limits ~control ~signature original
        (fact "system_source_equation") statement in
    List.fold_left Logic.modus_ponens intro [guards.left_value; guards.right_value; embedded] in
  let source_equations = List.map source_equation quotation.premises in
  let _, pair_type = arguments 2 (term descriptor "equation_pair") in
  let condition list =
    let equation = make_variable ("system_equation", pair_type) in
    make_forall (equation, make_implication (
      make_applications (term descriptor "equations_member", [equation; list]),
      make_applications (term descriptor "source_equation", [quotation.environment; equation]))) in
  let nil_equation = make_variable ("empty_system_equation", pair_type) in
  let nil_body = make_implication (
      make_applications (term descriptor "equations_member",
        [nil_equation; term descriptor "equations_nil"]),
      make_applications (term descriptor "source_equation",
        [quotation.environment; nil_equation])) in
  let nil_instance = instantiate_fact ~work:computation_limit ~limits ~control ~signature
      {original with Tactics.ctx = nil_equation :: original.ctx}
      (fact "system_equations_nil") nil_body in
  let held = Logic.generalise nil_equation nil_instance in
  let _, held = List.fold_right2 (fun premise source (rest, proof) ->
      let pair = make_applications (term descriptor "equation_pair", [premise.ast_left; premise.ast_right]) in
      let list = make_applications (term descriptor "equations_cons", [pair; rest]) in
      let target = condition list in
      let statement = make_implication (conclusion source,
          make_implication (conclusion proof, target)) in
      let intro = instantiate_fact ~work:computation_limit ~limits ~control ~signature original
          (fact "system_equations_cons") statement in
      list, Logic.modus_ponens (Logic.modus_ponens intro source) proof)
    quotation.premises source_equations (term descriptor "equations_nil", held) in
  let statement = make_implication (equivalent, make_implication (conclusion guards.widths,
      make_implication (conclusion held, make_implication (conclusion guards.left_value,
        make_implication (conclusion guards.right_value,
          make_equation (embedding left_source, embedding right_source)))))) in
  let values = instantiate_fact ~work:computation_limit ~limits ~control ~signature original
      (fact "system_equivalent_values") statement in
  let embedded = List.fold_left Logic.modus_ponens values
      [validity; guards.widths; held; guards.left_value; guards.right_value] in
  let restore = make_application (term descriptor "restore", quotation.dictionary) in
  let inverse value = instantiate_fact ~work:computation_limit ~limits ~control ~signature
      original (fact "embed_inverse")
      (make_equation (make_application (restore, embedding value), value)) in
  let lifted = Conversion.apply_to_term restore embedded in
  Proof_state.certify signature original ~operation:"bitvector equation-system reflection"
    (transitivity (Conversion.sym (inverse left_source)) (transitivity lifted (inverse right_source)))

let replay_zero ~computation_limit ~limits environment (descriptor : t) (quotation : quotation)
    compiled certificate
    ~left:left_source ~right:right_source original =
  let control = environment.Computation.algebra.control and signature = environment.algebra.signature in
  require (match compiled.kind with Zero_observation -> true | Equation _ | Equation_system -> false)
    "a zero-observation replay received an equation problem";
  let equivalent = make_applications (term descriptor "zero_equivalent",
      [quotation.widths; quotation.left; quotation.right]) in
  let validity = Proof_trace.span Proof_trace.Phase "bitvector zero kernel clausal refutation" (fun () ->
      let refuted = Reflective_cnf.reconstruct ~control compiled.refutation certificate in
      let correspondence = Conversion.apply_to_term (term descriptor "cnf_unsatisfiable")
          compiled.clauses_equation in
      let refuted = equality_modus_ponens (Conversion.sym correspondence) refuted in
      let statement = make_implication (left_side (conclusion correspondence), equivalent) in
      let closed = {original with Tactics.ctx = []; asl = []; ambient = []; w = equivalent} in
      let soundness = instantiate_fact ~work:computation_limit ~limits ~control ~signature
          closed descriptor.checking.zero_soundness statement in
      Logic.modus_ponens soundness refuted) in
  Proof_trace.span Proof_trace.Phase "bitvector zero source transport" @@ fun () ->
  let guards = source_guards_with_environment ~computation_limit ~limits environment descriptor quotation
      ~left:left_source ~right:right_source original in
  let bridge_statement = make_implication (equivalent, make_implication (conclusion guards.widths,
      make_implication (conclusion guards.left_value,
        make_implication (conclusion guards.right_value, original.Tactics.w)))) in
  let bridge = instantiate_fact ~work:computation_limit ~limits ~control ~signature original
      descriptor.checking.zero_values.theorem bridge_statement in
  Proof_state.certify signature original ~operation:"bitvector zero reflection"
    (List.fold_left Logic.modus_ponens bridge
      [validity; guards.widths; guards.left_value; guards.right_value])


let reconstruct ?(limits = default_limits) ?limit environment prepared ~certificate original =
  Computation.protect_callbacks environment @@ fun environment ->
  with_work ~limits environment @@ fun environment ->
  let computation_limit = computation_limit ?limit limits in
  match prepared.compiled.kind with
  | Equation _ -> replay ~computation_limit ~limits environment prepared.descriptor
      prepared.quotation prepared.compiled certificate original
  | Equation_system ->
      replay_system ~computation_limit ~limits environment prepared.descriptor
        prepared.quotation prepared.compiled certificate original
  | Zero_observation -> refuse "ordinary reconstruction received a zero-observation problem"

(* The generated engine's decision queue begins with the highest-numbered
   variable, while a compiled circuit numbers its inputs before the gates
   built from them. The engine therefore searches the problem with its
   variables numbered in reverse, so that its first decisions fall on the
   inputs and propagation derives the gates: on the word identities and the
   ALU its refutations are several times shorter to replay. The renumbering
   is an involution, applied again to the answer, so the certificate speaks
   of the exact checked problem that replay checks it against; a literal
   outside the problem is left as it is, for replay to refuse. The engine runs
   with its default parameters, which trim the refutation, and renumbering
   keeps it trimmed. *)
let search ~control ~limits (problem : Engine_problem.problem_problem) =
  let count = match Graded_rational.natural_index problem.variable_count with
    | Some count -> count
    | None -> refuse "the compiled problem has more variables than the native range" in
  let renumber variable = match Graded_rational.natural_index variable with
    | Some index when index >= 0 && index < count -> Graded_rational.natural_of_small (count - 1 - index)
    | Some _ | None -> variable in
  let literal = function
    | Engine.Positive variable -> Search_control.step control; Engine.Positive (renumber variable)
    | Engine.Negative variable -> Search_control.step control; Engine.Negative (renumber variable) in
  let reversed = {problem with clause_list = List.map (List.map literal) problem.clause_list} in
  let answer = Solver_control.with_charge
      ~charge:(fun steps -> Work_budget.charge steps; Search_control.charge control steps) (fun () ->
        Engine.solve (Graded_rational.natural_of_small limits.fuel) reversed) in
  let module Step = Engine.Logic.Propositional.CNF.Proof.LRAT in
  match answer with
  | Engine_answer.Sat model -> Engine_answer.Sat (List.rev model)
  | Engine_answer.Unknown -> Engine_answer.Unknown
  | Engine_answer.Unsat steps ->
      Engine_answer.Unsat (List.map (function
          | Step.Add (identifier, literals, hints) -> Step.Add (identifier, List.map literal literals, hints)
          | Step.Lemma (identifier, literals, lemma) -> Step.Lemma (identifier, List.map literal literals, lemma)
          | Step.Delete identifiers -> Step.Delete identifiers) steps)

let prove ?(limits = default_limits) ?limit environment descriptor original =
  Computation.protect_callbacks environment @@ fun environment ->
  try with_work ~limits environment @@ fun environment ->
    let control = environment.Computation.algebra.control in
    let computation_limit = computation_limit ?limit limits in
    let environment = computation_environment ~work:limits.work environment descriptor in
    match quote_with_environment ~limits environment descriptor original with
    | Error _ as error -> error
    | Ok quotation ->
        if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
            "quoted a bounded symbolic word equation";
        let compiled = Proof_trace.span Proof_trace.Phase "bitvector compilation"
            (fun () -> compile ~computation_limit ~limits environment descriptor quotation original) in
        if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
            "checked compilation produced the exact native clause problem";
        let answer = Proof_trace.span Proof_trace.Engine "bitvector native SAT" (fun () ->
          search ~control ~limits compiled.problem) in
        match answer with
        | Engine_answer.Sat _ -> Error "bitvector reflection: native search returned a candidate model"
        | Engine_answer.Unknown -> Error "bitvector reflection: native search returned no certificate"
        | Engine_answer.Unsat steps ->
            let certificate = Clausal_refutation.Trimmed steps in
            if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
                "native search proposed a refutation certificate";
            let theorem = Proof_trace.span Proof_trace.Engine "bitvector kernel replay"
                (fun () -> match compiled.kind with
                  | Equation _ -> replay ~computation_limit ~limits
                      environment descriptor quotation compiled certificate original
                  | Equation_system -> replay_system ~computation_limit ~limits
                      environment descriptor quotation compiled certificate original
                  | Zero_observation -> refuse "ordinary word search produced a zero-observation problem") in
            if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
                "kernel replay accepted the symbolic word equation";
            Ok theorem
  with Refused message | Quotation_bounds.Limit_exceeded message -> Error message

type zero_refusal = Candidate_model of string | Unproved of string

let prove_zero ?(limits = default_limits) ?limit environment descriptor original =
  Computation.protect_callbacks environment @@ fun environment ->
  try with_work ~limits environment @@ fun environment ->
    let control = environment.Computation.algebra.control in
    let computation_limit = computation_limit ?limit limits in
    let environment = computation_environment ~work:limits.work environment descriptor in
    let left_source, right_source = zero_sources descriptor original in
    match quote_zero_with_environment ~limits environment descriptor original with
    | Error message -> Error (Unproved message)
    | Ok quotation ->
        if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
            "quoted a bounded symbolic zero-observation equality";
        let compiled = Proof_trace.span Proof_trace.Phase "bitvector zero compilation"
            (fun () -> compile ~computation_limit ~limits environment descriptor quotation original) in
        if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
            "checked zero-observation compilation produced the exact native clause problem";
        let answer = Proof_trace.span Proof_trace.Engine "bitvector zero native SAT" (fun () ->
          search ~control ~limits compiled.problem) in
        match answer with
        | Engine_answer.Sat _ ->
            Error (Candidate_model "bitvector reflection: native zero-observation search returned a candidate model")
        | Engine_answer.Unknown ->
            Error (Unproved "bitvector reflection: native zero-observation search returned no certificate")
        | Engine_answer.Unsat steps ->
            let certificate = Clausal_refutation.Trimmed steps in
            if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
                "native zero-observation search proposed a refutation certificate";
            let theorem = Proof_trace.span Proof_trace.Engine "bitvector zero kernel replay"
                (fun () -> replay_zero ~computation_limit ~limits
                  environment descriptor quotation compiled certificate
                  ~left:left_source ~right:right_source original) in
            if Search_control.tracing control then Search_control.report control ~engine:"bitvector reflection"
                "kernel replay accepted the symbolic zero-observation equality";
            Ok theorem
  with Refused message | Quotation_bounds.Limit_exceeded message -> Error (Unproved message)
